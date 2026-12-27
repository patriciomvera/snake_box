import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s27695 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3457359) (lf 155653) (lf 155653)) (node (lf 3825541157) (lf 9371873833230728282170) (lf 3825541157) (lf 3825541157)) (node (lf 55531042086981) (lf 6789194529629104635916) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407277777063) (lf 990888685782925360) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 11476787339) (lf 3383707) (lf 11476787339) (lf 11476787339)) (node (lf 131403519221927) (lf 1135026961187029076) (lf 131403519221927) (lf 131403519221927)) (node (lf 1679437) (lf 747675609777618958) (lf 1679437) (lf 1679437)) (node (lf 7449927727) (lf 8560280138883256778800) (lf 7449927727) (lf 7449927727))) (node (node (lf 810731505810817156) (lf 783720898799976492) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93696104730989123407855638) (lf 124804502634516) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6107619411) (lf 7674638249566820237332) (lf 6107619411) (lf 6107619411)) (lf 136905641238713)) (node (node (lf 1279072875734794252) (lf 100067638165556) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 8389107771) (lf 138001326522428) (lf 8389107771) (lf 8389107771)) (node (lf 1810525) (lf 855766398881218582) (lf 1810525) (lf 1810525)) (lf 3277079))) (node (node (node (lf 1597579) (lf 3178841) (lf 1597579) (lf 1597579)) (node (lf 3154468899) (lf 9372080998813587701818) (lf 3154468899) (lf 3154468899)) (node (lf 98531217785703672605851654) (lf 8117414146134136815628) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1117020816129425608) (lf 936856485370658884) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 918828891648401540) (lf 12080021509) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318524526761) (lf 9371972927815693402198) (lf 97318524526761) (lf 97318524526761)) (node (lf 130306960662733) (lf 882783598598979598) (lf 130306960662733) (lf 130306960662733)) (node (lf 974931) (lf 1044936275599802424) (lf 974931) (lf 974931))) (node (node (lf 963870385950048390) (lf 9371864818334892130348) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1515577) (lf 124805576917028) (lf 1515577) (lf 1515577)) (node (lf 102762974708232082422267924) (lf 7231979442191768993812) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 2072701)) (node (node (lf 10805772432) (lf 12080283700) (lf 10805772432) (lf 10805772432)) (node (lf 138551150198956) (lf 720654015100207116) (lf 138551150198956) (lf 138551150198956)) (node (lf 6376087639) (lf 990879889287249946) (lf 6376087639) (lf 6376087639)) (lf 3326245))) (node (node (node (lf 581639) (lf 3506533) (lf 581639) (lf 581639)) (node (lf 33538124849165) (lf 136353133035596) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436416069) (lf 6124985643284297842702) (lf 5436416069) (lf 5436416069)) (node (lf 109412288176133264657432618) (lf 7969840206738331500580) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 3288473613) (lf 963883579015348302) (lf 3288473613) (lf 3288473613)) (node (lf 12148170899) (lf 9372063002007264231514) (lf 12148170899) (lf 12148170899)) (node (lf 52232238784527) (lf 7674521155976508391444) (lf 52232238784527) (lf 52232238784527)) (node (lf 8389599349) (lf 8117450202418946539582) (lf 8389599349) (lf 8389599349))) (node (node (lf 14563942553) (lf 9372062976718496792620) (lf 14563942553) (lf 14563942553)) (node (lf 833265998702641304) (lf 1022418281489170468) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 972895731106496662) (lf 6493947550754970746902) (lf 972895731106496662) (lf 972895731106496662)) (lf 17114808510)) (node (node (lf 99517413499043) (lf 9372062981116543303732) (lf 99517413499043) (lf 99517413499043)) (node (lf 8523341883) (lf 7231790286609372577804) (lf 8523341883) (lf 8523341883)) (node (lf 120960776274080) (lf 7969822186842263846938) (lf 120960776274080) (lf 120960776274080)) (lf 3506485))) (node (node (node (lf 1253509) (lf 3473779) (lf 1253509) (lf 1253509)) (node (lf 8707655931444491223180) (lf 9298140911126400680014) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1663051) (lf 7010456380421731205134) (lf 1663051) (lf 1663051)) (node (lf 8389501029) (lf 7305757426680649449520) (lf 8389501029) (lf 8389501029))) (node (node (lf 10134659219) (lf 14630469639) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447573) (lf 1022418279878557708) (lf 103916265447573) (lf 103916265447573)) (node (lf 1712209) (lf 882793497827508244) (lf 1712209) (lf 1712209)) (node (lf 1135043461982748852) (lf 972886377472131142) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 119859250946194) (lf 11677630510) (lf 119859250946194) (lf 119859250946194)) (node (lf 105015911276699) (lf 1022424879364341808) (lf 105015911276699) (lf 105015911276699)) (node (lf 16711885001) (lf 6936723451720333836310) (lf 16711885001) (lf 16711885001)) (lf 3178761)) (node (node (lf 127005338443943) (lf 117659958689846) (lf 127005338443943) (lf 127005338443943)) (node (lf 499769) (lf 747685508469276684) (lf 499769) (lf 499769)) (node (lf 134705812644005) (lf 8117450182627737239578) (lf 134705812644005) (lf 134705812644005)) (lf 3522881)))) (node (node (node (node (lf 548899) (lf 3244369) (lf 548899) (lf 548899)) (node (lf 11342766245) (lf 117660227125306) (lf 11342766245) (lf 11342766245)) (node (lf 97926681115943860034904068) (lf 7674638245168773726220) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1044962122311188646) (lf 972878685319921720) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 7453250302387237781643) (lf 3506559) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7010555477762724118670) (lf 1144040757645852756) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 51132458639373) (lf 7674638246268285353998) (lf 51132458639373) (lf 51132458639373)) (node (lf 17114718439) (lf 846777891324133432) (lf 17114718439) (lf 17114718439))) (node (node (lf 98966248267908) (lf 7527082324569524437036) (lf 98966248267908) (lf 98966248267908)) (node (lf 101717107957927) (lf 1130506870629826582) (lf 101717107957927) (lf 101717107957927)) (node (lf 14698569923) (lf 6936804515414115024916) (lf 14698569923) (lf 14698569923)) (lf 136905574121656)) (node (node (lf 4228079631) (lf 102266661453876) (lf 4228079631) (lf 4228079631)) (node (lf 499757) (lf 1022438074846249028) (lf 499757) (lf 499757)) (node (lf 6241869901) (lf 891795195900248086) (lf 6241869901) (lf 6241869901)) (lf 3440925))) (node (node (node (lf 7158066364012550996100) (lf 3342681) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550774955) (lf 963882476215369804) (lf 12550774955) (lf 12550774955)) (node (lf 118211393151171) (lf 8117423153333391573004) (lf 118211393151171) (lf 118211393151171)) (node (lf 1117020816129196200) (lf 108862389338182) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 81605370723237347941498886) (lf 981884780365135877) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 797232803100295312) (lf 138552827412566) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 121509793800333) (lf 7969930266636251168782) (lf 121509793800333) (lf 121509793800333)) (node (lf 679987) (lf 8560145037491505184828) (lf 679987) (lf 679987))) (node (node (lf 5972893719) (lf 1116987273641623596) (lf 5972893719) (lf 5972893719)) (node (lf 3825655849) (lf 124806919094328) (lf 3825655849) (lf 3825655849)) (node (lf 52232775721031) (lf 8117450179329202356244) (lf 52232775721031) (lf 52232775721031)) (lf 139104664395965)) (node (node (lf 11476967587) (lf 9298122882434240004148) (lf 11476967587) (lf 11476967587)) (node (lf 4228341807) (lf 6936615359831718608908) (lf 4228341807) (lf 4228341807)) (node (lf 69825364418639) (lf 7010510430214329516058) (lf 69825364418639) (lf 69825364418639)) (lf 3440941))) (node (node (node (lf 1630343) (lf 3506535) (lf 1630343) (lf 1630343)) (node (lf 90673421238057828838834188) (lf 9372062994310682837068) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7047094345) (lf 7010429358823966933006) (lf 7047094345) (lf 7047094345)) (node (lf 1941707) (lf 7010555472807673069606) (lf 1941707) (lf 1941707))) (node (node (lf 10805715087) (lf 117656804573268) (lf 10805715087) (lf 10805715087)) (node (lf 12550824099) (lf 138553766936676) (lf 12550824099) (lf 12550824099)) (node (lf 100949364644900102929465358) (lf 6789095454835348815892) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389566565) (lf 972881979425620030) (lf 8389566565) (lf 8389566565))) (node (node (lf 221203) (lf 98967723868206) (lf 221203) (lf 221203)) (node (lf 1116994424628641944) (lf 1022435873675477028) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 48934106603593) (lf 693636812295585814) (lf 48934106603593) (lf 48934106603593)) (lf 1040505)) (node (node (lf 125906229502117) (lf 7896125297933001785398) (lf 125906229502117) (lf 125906229502117)) (node (lf 105015911309487) (lf 6789077436038792790028) (lf 105015911309487) (lf 105015911309487)) (node (lf 811043) (lf 7010609509406131847194) (lf 811043) (lf 811043)) (lf 3424567))) (node (node (node (lf 1384593) (lf 3408249) (lf 1384593) (lf 1384593)) (node (lf 1433647) (lf 136353267253326) (lf 1433647) (lf 1433647)) (node (lf 6107521091) (lf 792721504877281294) (lf 6107521091) (lf 6107521091)) (node (lf 8389500973) (lf 846773493277622320) (lf 8389500973) (lf 8389500973))) (node (node (lf 10403111059) (lf 15436144742) (lf 10403111059) (lf 10403111059)) (node (lf 134702322458773) (lf 1044959917515800588) (lf 134702322458773) (lf 134702322458773)) (node (lf 1513254010252525584) (lf 990879888884596756) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 8523800663) (lf 972891875030270032) (lf 8523800663) (lf 8523800663))) (node (node (lf 4093861909) (lf 119858445107246) (lf 4093861909) (lf 4093861909)) (node (lf 9224227824150619963546) (lf 846777893270290488) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 104576584825608357357961290) (lf 8117360108436166410262) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3293449)) (node (node (lf 127005875364007) (lf 125356540198966) (lf 127005875364007) (lf 127005875364007)) (node (lf 4765294659) (lf 855771899526365196) (lf 4765294659) (lf 4765294659)) (node (lf 134705543946405) (lf 8117504225823265783834) (lf 134705543946405) (lf 134705543946405)) (lf 3260741)))) (node (node (node (node (lf 1335429) (lf 3473749) (lf 1335429) (lf 1335429)) (node (lf 11879653541) (lf 9298140900131284402234) (lf 11879653541) (lf 11879653541)) (node (lf 1026930679425286276) (lf 6936804511016068513804) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108807751456828358694338600) (lf 882808891795603516) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5167521805) (lf 94563637493767) (lf 5167521805) (lf 5167521805)) (node (lf 8781505959783715618958) (lf 1135043453861691476) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912724082885) (lf 7010609502809062080526) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114718383) (lf 855785090578890808) (lf 17114718383) (lf 17114718383))) (node (node (lf 5838921751) (lf 9371756731943835041836) (lf 5838921751) (lf 5838921751)) (node (lf 101717107859607) (lf 124805308432410) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133264076869) (lf 828743701605318676) (lf 51133264076869) (lf 51133264076869)) (lf 1024123)) (node (node (lf 6375530511) (lf 9150503893848021368884) (lf 6375530511) (lf 6375530511)) (node (lf 8389107765) (lf 1022435876628267088) (lf 8389107765) (lf 8389107765)) (node (lf 8389369941) (lf 747685509408800794) (lf 8389369941) (lf 8389369941)) (lf 3359007))) (node (node (node (lf 565253) (lf 3473755) (lf 565253) (lf 565253)) (node (lf 11745452171) (lf 117661435084876) (lf 11745452171) (lf 11745452171)) (node (lf 8486466154191170060422) (lf 8560172032700990390284) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 893003) (lf 120957017243740) (lf 893003) (lf 893003))) (node (node (lf 927820697673220230) (lf 12214919222) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1466419) (lf 9150612001129799385178) (lf 1466419) (lf 1466419)) (node (lf 8117504253868195217548) (lf 990869989656068110) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007219) (lf 891816086621175868) (lf 2007219) (lf 2007219))) (node (node (lf 10268893333) (lf 119858310889516) (lf 10268893333) (lf 10268893333)) (node (lf 66524279119913) (lf 124807724400708) (lf 66524279119913) (lf 66524279119913)) (node (lf 103367511432038939215151174) (lf 7969930269934786052116) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1139548161054572732)) (node (node (lf 1351717) (lf 125356405981236) (lf 1351717) (lf 1351717)) (node (lf 516151) (lf 7674485122781442850828) (lf 516151) (lf 516151)) (node (lf 14832836817) (lf 6936768489915630878746) (lf 14832836817) (lf 14832836817)) (lf 3359023))) (node (node (node (lf 598041) (lf 3391851) (lf 598041) (lf 598041)) (node (lf 103915460059277) (lf 13825114190) (lf 103915460059277) (lf 103915460059277)) (node (lf 14564270279) (lf 666610816484802574) (lf 14564270279) (lf 14564270279)) (node (lf 1958091) (lf 7674737338654227218470) (lf 1958091) (lf 1958091))) (node (node (lf 11879456909) (lf 1106004) (lf 11879456909) (lf 11879456909)) (node (lf 93091568025198314593337380) (lf 138553901154406) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 131405666967751) (lf 8117261028144852451348) (lf 131405666967751) (lf 131405666967751)) (node (lf 7852564533) (lf 8560181070686570725444) (lf 7852564533) (lf 7852564533))) (node (node (lf 3959644179) (lf 9371765740242601426990) (lf 3959644179) (lf 3959644179)) (node (lf 94905178124558541550665754) (lf 1022413883576811558) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 103972048106303450790821912) (lf 855771900197453846) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3195139)) (node (node (lf 8412526040113556504708) (lf 113261912113206) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 105015844192430) (lf 675616916227932172) (lf 105015844192430) (lf 105015844192430)) (node (lf 1859747) (lf 8117414153830718210074) (lf 1859747) (lf 1859747)) (lf 3359035))) (node (node (node (lf 1646761) (lf 3375485) (lf 1646761) (lf 1646761)) (node (lf 34637770711055) (lf 9372062995410194464846) (lf 34637770711055) (lf 34637770711055)) (node (lf 14698520779) (lf 972865489972428814) (lf 14698520779) (lf 14698520779)) (node (lf 15906676909) (lf 8117450194722365145136) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161240211) (lf 16912523388) (lf 14161240211) (lf 14161240211)) (node (lf 9002839869819446395028) (lf 1022438071222370318) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14027448521) (lf 8117306064141126238228) (lf 14027448521) (lf 14027448521)) (node (lf 7986667575) (lf 1044953867785846872) (lf 7986667575) (lf 7986667575))) (node (node (lf 6241624091) (lf 138550143057966) (lf 6241624091) (lf 6241624091)) (node (lf 4094124085) (lf 990893079735795768) (lf 4094124085) (lf 4094124085)) (node (lf 104576584825607806998102042) (lf 7231970436092025864214) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3244303)) (node (node (lf 8486322024707362447494) (lf 138550679928886) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 13624729795) (lf 990879888347725836) (lf 13624729795) (lf 13624729795)) (node (lf 9003056068993060733092) (lf 990876586725834778) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3260743)))) (node (node (node (node (lf 1335431) (lf 3424599) (lf 1335431) (lf 1335431)) (node (lf 15637815465) (lf 126456320278586) (lf 15637815465) (lf 15637815465)) (node (lf 47834058006599) (lf 7010609501709550452748) (lf 47834058006599) (lf 47834058006599)) (node (lf 136904835915977) (lf 103364831199292) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 112711552868493) (lf 11678048302) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719401) (lf 9298140915524447191126) (lf 3288719401) (lf 3288719401)) (node (lf 121509793849485) (lf 846754801579950094) (lf 121509793849485) (lf 121509793849485)) (node (lf 958563) (lf 891813887597920312) (lf 958563) (lf 958563))) (node (node (lf 118209782145171) (lf 9371765739143089799212) (lf 118209782145171) (lf 118209782145171)) (node (lf 855785096552530070) (lf 1022438072027676698) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 51132995510293) (lf 7674692292762348781588) (lf 51132995510293) (lf 51132995510293)) (lf 2072827)) (node (node (lf 1288081174635429910) (lf 113261777895476) (lf 1288081174635429910) (lf 1288081174635429910)) (node (lf 139100906021037) (lf 1044959922884509788) (lf 139100906021037) (lf 139100906021037)) (node (lf 139103053766861) (lf 855771900465889306) (lf 139103053766861) (lf 139103053766861)) (lf 3522847))) (node (node (node (lf 1613957) (lf 3514795) (lf 1613957) (lf 1613957)) (node (lf 26941055131685) (lf 9371927886321861476428) (lf 26941055131685) (lf 26941055131685)) (node (lf 4899528773) (lf 8117540246923703418892) (lf 4899528773) (lf 4899528773)) (node (lf 909355) (lf 6936768495413189017636) (lf 909355) (lf 909355))) (node (node (lf 1187857) (lf 12483338298) (lf 1187857) (lf 1187857)) (node (lf 3691405347) (lf 136354072559706) (lf 3691405347) (lf 3691405347)) (node (lf 8707854109071898083468) (lf 6789077440436839301140) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1859763) (lf 8560262131081817030716) (lf 1859763) (lf 1859763))) (node (node (lf 10805780629) (lf 9371981911925203976236) (lf 10805780629) (lf 10805780629)) (node (lf 136901614297257) (lf 124809335013468) (lf 136901614297257) (lf 136901614297257)) (node (lf 119311441748119) (lf 8560262109091584475156) (lf 119311441748119) (lf 119311441748119)) (lf 8523604031)) (node (node (lf 88253503491431971867082756) (lf 136351522422836) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1040447) (lf 720657313635139596) (lf 1040447) (lf 1040447)) (node (lf 14765719760) (lf 7969786158045244817434) (lf 14765719760) (lf 14765719760)) (lf 3522863))) (node (node (node (lf 1253511) (lf 3482023) (lf 1253511) (lf 1253511)) (node (lf 130304812916909) (lf 9298122896727891165262) (lf 130304812916909) (lf 130304812916909)) (node (lf 15638012101) (lf 675618015739559950) (lf 15638012101) (lf 15638012101)) (node (lf 2056395) (lf 828759094768107568) (lf 2056395) (lf 2056395))) (node (node (lf 14027202705) (lf 1144031962157006934) (lf 14027202705) (lf 14027202705)) (node (lf 103916265447603) (lf 138555109113976) (lf 103916265447603) (lf 103916265447603)) (node (lf 8781587041621250719886) (lf 792721505279934484) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16712114357) (lf 8560280149878373056580) (lf 16712114357) (lf 16712114357))) (node (node (lf 120409073868947) (lf 8043699246124900122670) (lf 120409073868947) (lf 120409073868947)) (node (lf 105016045559979) (lf 1022424878693253158) (lf 105016045559979) (lf 105016045559979)) (node (lf 16711885015) (lf 990879889018814486) (lf 16711885015) (lf 16711885015)) (lf 3482023)) (node (node (lf 56628540153895) (lf 1116992771199762486) (lf 56628540153895) (lf 56628540153895)) (node (lf 139650796011694) (lf 6936669403027247153164) (lf 139650796011694) (lf 139650796011694)) (node (lf 107598678076773038304280612) (lf 7969849208440028119066) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3506491))) (node (node (node (lf 10403029131) (lf 3473789) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943850287122137102) (lf 1135024762163740756) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13893197963) (lf 6936714440123032567822) (lf 13893197963) (lf 13893197963)) (node (lf 1135037413527748780) (lf 936845485825196080) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 3556974613) (lf 17046741118) (lf 3556974613) (lf 3556974613)) (node (lf 31339772796967) (lf 1022424877485293588) (lf 31339772796967) (lf 31339772796967)) (node (lf 941365585509941392) (lf 6789194534027151147028) (lf 941365585509941392) (lf 941365585509941392)) (lf 8120901689)) (node (node (lf 6241624077) (lf 9372080992216517935150) (lf 6241624077) (lf 6241624077)) (node (lf 4094124085) (lf 1022424880169648188) (lf 4094124085) (lf 4094124085)) (node (lf 1126020867820241050) (lf 8117414151631694954518) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3293461)) (node (node (lf 3288670247) (lf 112162668904506) (lf 3288670247) (lf 3288670247)) (node (lf 1613893) (lf 8117306059743079727116) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798918) (lf 846768000148668454) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457357))))) (node (node (node (node (node (lf 548869) (lf 3490127) (lf 548869) (lf 548869)) (node (lf 7046766629) (lf 12482936890) (lf 7046766629) (lf 7046766629)) (node (lf 97926090784102505085681668) (lf 6936768482219049484300) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108608413863) (lf 96767761432624) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 13624270987) (lf 3408255) (lf 13624270987) (lf 13624270987)) (node (lf 105015240155279) (lf 15301640276) (lf 105015240155279) (lf 105015240155279)) (node (lf 51132727140421) (lf 6789194530728616263694) (lf 51132727140421) (lf 51132727140421)) (node (lf 8523735119) (lf 1044931877553291312) (lf 8523735119) (lf 8523735119))) (node (node (lf 83572884127876) (lf 8043564137036567134252) (lf 83572884127876) (lf 83572884127876)) (node (lf 93696104730989123407757334) (lf 1044959918052671508) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14698602707) (lf 8117360107336654782484) (lf 14698602707) (lf 14698602707)) (lf 136905641107641)) (node (node (lf 1812127759) (lf 9150404814656219037748) (lf 1812127759) (lf 1812127759)) (node (lf 4094074925) (lf 1044959920737026108) (lf 4094074925) (lf 4094074925)) (node (lf 51133398294605) (lf 7674728322658879438870) (lf 51133398294605) (lf 51133398294605)) (lf 3326231))) (node (node (node (lf 1335443) (lf 3211609) (lf 1335443) (lf 1335443)) (node (lf 3959808043) (lf 927853679062138956) (lf 3959808043) (lf 3959808043)) (node (lf 98531217821732469624815622) (lf 846753702068322316) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1117020816129425576) (lf 990899680899203140) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1171471) (lf 12080685108) (lf 1171471) (lf 1171471)) (node (lf 97318524526737) (lf 126458199326806) (lf 97318524526737) (lf 97318524526737)) (node (lf 121510062301325) (lf 8560172033800502018062) (lf 121510062301325) (lf 121510062301325)) (node (lf 974899) (lf 7231979464182001549372) (lf 974899) (lf 974899))) (node (node (lf 1253401) (lf 927836086876094508) (lf 1253401) (lf 1253401)) (node (lf 3825655861) (lf 124805711134758) (lf 3825655861) (lf 3825655861)) (node (lf 102762974726246480931749908) (lf 7674701299961603538964) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 8389566557)) (node (node (lf 2617548835) (lf 1116991671688134708) (lf 2617548835) (lf 2617548835)) (node (lf 138551150149804) (lf 6124958620587021942796) (lf 138551150149804) (lf 138551150149804)) (node (lf 69825364451407) (lf 87971265757210) (lf 69825364451407) (lf 69825364451407)) (lf 3227943))) (node (node (node (lf 1171591) (lf 3408231) (lf 1171591) (lf 1171591)) (node (lf 90671650296583557193433100) (lf 138552156323916) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5973286981) (lf 6493920524759159963662) (lf 5973286981) (lf 5973286981)) (node (lf 1958125) (lf 846766896207855652) (lf 1958125) (lf 1958125))) (node (node (lf 5435957261) (lf 13825515598) (lf 5435957261) (lf 5435957261)) (node (lf 12550856883) (lf 9372081016405773746266) (lf 12550856883) (lf 12550856883)) (node (lf 43435743043599) (lf 8117243013746342936596) (lf 43435743043599) (lf 43435743043599)) (node (lf 8121131109) (lf 882809986878046270) (lf 8121131109) (lf 8121131109))) (node (node (lf 14564139161) (lf 9372080991117006307372) (lf 14564139161) (lf 14564139161)) (node (lf 1116994424628740264) (lf 1022420480512458788) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 118761685827734) (lf 6936669408524805292054) (lf 118761685827734) (lf 118761685827734)) (lf 140204511707326)) (node (node (lf 125905692565667) (lf 9372080995515052818484) (lf 125905692565667) (lf 125905692565667)) (node (lf 4228309039) (lf 666609716973174796) (lf 4228309039) (lf 4228309039)) (node (lf 827491) (lf 8117396139432208695322) (lf 827491) (lf 827491)) (lf 3522869))) (node (node (node (lf 1384581) (lf 3506547) (lf 1384581) (lf 1384581)) (node (lf 8707709976289488486540) (lf 9371927887421373104206) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5302231115) (lf 7231817309306648477710) (lf 5302231115) (lf 5302231115)) (node (lf 7315693645) (lf 7674692308155511570480) (lf 7315693645) (lf 7315693645))) (node (node (lf 10403094675) (lf 15301640197) (lf 10403094675) (lf 10403094675)) (node (lf 101716973625493) (lf 1022424876948422668) (lf 101716973625493) (lf 101716973625493)) (node (lf 1513254010252525640) (lf 891800697082265620) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 8121147479) (lf 8560262136579375169606) (lf 8121147479) (lf 8121147479))) (node (node (lf 119859250946186) (lf 1116988373153251374) (lf 119859250946186) (lf 119859250946186)) (node (lf 105015911211163) (lf 1022435874480783408) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711884953) (lf 747680007824130070) (lf 16711884953) (lf 16711884953)) (lf 3211529)) (node (node (lf 100617059360931) (lf 9371909859828724056118) (lf 100617059360931) (lf 100617059360931)) (node (lf 499761) (lf 792721504743063564) (lf 499761) (lf 499761)) (node (lf 128108474179749) (lf 882790195668746266) (lf 128108474179749) (lf 128108474179749)) (lf 3547567)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293521) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879653543) (lf 9298122885732774887482) (lf 11879653543) (lf 11879653543)) (node (lf 125907840311491) (lf 8117360102938608271372) (lf 125907840311491) (lf 125907840311491)) (node (lf 1071983720075411622) (lf 990893083829436472) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1155085) (lf 3539327) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715651750) (lf 16643981396) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344827939109294114947140) (lf 6936804512115580141582) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911055) (lf 8560136028093227171896) (lf 16040911055) (lf 16040911055))) (node (node (lf 1237015) (lf 810742496564248620) (lf 1237015) (lf 1237015)) (node (lf 101717107957911) (lf 1022421579084578838) (lf 101717107957911) (lf 101717107957911)) (node (lf 14698569875) (lf 7231952420594004721684) (lf 14698569875) (lf 14698569875)) (lf 136905573990584)) (node (node (lf 6375563279) (lf 9297996781644673400884) (lf 6375563279) (lf 6375563279)) (node (lf 1024061) (lf 124807723860036) (lf 1024061) (lf 1024061)) (node (lf 8389369947) (lf 7969930271034297679894) (lf 8389369947) (lf 8389369947)) (lf 3473693))) (node (node (node (lf 106501) (lf 3359067) (lf 106501) (lf 106501)) (node (lf 11611234443) (lf 981896874993287244) (lf 11611234443) (lf 11611234443)) (node (lf 127008023109831) (lf 855760901323079692) (lf 127008023109831) (lf 127008023109831)) (node (lf 1117020815994978472) (lf 990906277968969808) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 113811198713999) (lf 12214255621) (lf 113811198713999) (lf 113811198713999)) (node (lf 97318457409680) (lf 139652339056726) (lf 97318457409680) (lf 97318457409680)) (node (lf 130305886822541) (lf 8117504219226196017166) (lf 130305886822541) (lf 130305886822541)) (node (lf 111830139851395718072385586) (lf 8117450201319434911804) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3825410069) (lf 1144008871808499756) (lf 3825410069) (lf 3825410069)) (node (lf 8120639543) (lf 124807187529788) (lf 8120639543) (lf 8120639543)) (node (lf 52232775720983) (lf 8560172037099036901396) (lf 52232775720983) (lf 52232775720983)) (lf 139104127525053)) (node (node (lf 12013838499) (lf 119858847760436) (lf 12013838499) (lf 12013838499)) (node (lf 516155) (lf 7010402336126691033100) (lf 516155) (lf 516155)) (node (lf 6376054863) (lf 8117315074638915878938) (lf 6376054863) (lf 6376054863)) (lf 3457325))) (node (node (node (lf 204817) (lf 3211625) (lf 204817) (lf 204817)) (node (lf 90673421238059478307602444) (lf 9372081008709192351820) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7047159881) (lf 7231790287708884205582) (lf 7047159881) (lf 7047159881)) (node (lf 1941675) (lf 8117414160427787976742) (lf 1941675) (lf 1941675))) (node (node (lf 11879456911) (lf 119852807913477) (lf 11879456911) (lf 11879456911)) (node (lf 12550824083) (lf 139653278580836) (lf 12550824083) (lf 12550824083)) (node (lf 100949364644900102929432590) (lf 6936669407425293664276) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389566549) (lf 8560262132181328658494) (lf 8389566549) (lf 8389566549))) (node (node (lf 221195) (lf 9371756733043346669614) (lf 221195) (lf 221195)) (node (lf 1116994424494424216) (lf 1022438072698765348) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 66526426882133) (lf 792721505414152214) (lf 66526426882133) (lf 66526426882133)) (lf 1024121)) (node (node (lf 6641602578041397330052) (lf 112162400469046) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 140200551866551) (lf 6936651388628737638412) (lf 140200551866551) (lf 140200551866551)) (node (lf 1876195) (lf 7231970438291049119770) (lf 1876195) (lf 1876195)) (lf 3473719))) (node (node (node (lf 1646737) (lf 3449251) (lf 1646737) (lf 1646737)) (node (lf 34637904994343) (lf 138552290541646) (lf 34637904994343) (lf 34637904994343)) (node (lf 6107521035) (lf 828750301896310798) (lf 6107521035) (lf 6107521035)) (node (lf 7315497005) (lf 8560136023695180660784) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013723795) (lf 16644087928) (lf 12013723795) (lf 12013723795)) (node (lf 6936804533563976614036) (lf 1022421578547707918) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1513254010252492816) (lf 87970863104020) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 8523800631) (lf 8560262142076933308496) (lf 8523800631) (lf 8523800631))) (node (node (lf 6241345557) (lf 125356003328046) (lf 6241345557) (lf 6241345557)) (node (lf 9224218816401005428890) (lf 1022421581366280248) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 104576584825608357357961242) (lf 792716004097916950) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3326217)) (node (node (lf 6715398561535624495238) (lf 126456051843126) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13356277955) (lf 882793497290637324) (lf 13356277955) (lf 13356277955)) (node (lf 9003074085041039229124) (lf 936833391197290522) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3342661)))) (node (node (node (node (lf 1597573) (lf 3490133) (lf 1597573) (lf 1597573)) (node (lf 12416524453) (lf 9371927876426256826426) (lf 12416524453) (lf 12416524453)) (node (lf 1026932878448541828) (lf 7010591487311040937996) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13282196222757233557544) (lf 936852087324147772) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 5167751181) (lf 11543085061) (lf 5167751181) (lf 5167751181)) (node (lf 8781505959233624260750) (lf 1144050653250650196) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510062301387) (lf 7674692289463813898254) (lf 121510062301387) (lf 121510062301387)) (node (lf 16040714415) (lf 8560145035292481929272) (lf 16040714415) (lf 16040714415))) (node (node (lf 84023517546404981246148614) (lf 7527091331768779194412) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015642841239) (lf 137999447965722) (lf 105015642841239) (lf 105015642841239)) (node (lf 51133264076821) (lf 8560117993903508357140) (lf 51133264076821) (lf 51133264076821)) (lf 1040507)) (node (node (lf 6375858199) (lf 9371864822732938641460) (lf 6375858199) (lf 6375858199)) (node (lf 8389107757) (lf 124809066037336) (lf 8389107757) (lf 8389107757)) (node (lf 8389369933) (lf 792721505682587674) (lf 8389369933) (lf 8389369933)) (lf 3408159))) (node (node (node (lf 1155205) (lf 3490139) (lf 1155205) (lf 1155205)) (node (lf 12550758563) (lf 9150548943038434689100) (lf 12550758563) (lf 12550758563)) (node (lf 8486466157489772093574) (lf 8117459182130410602508) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 892971) (lf 1044956070567280732) (lf 892971) (lf 892971))) (node (node (lf 7600842263877932630150) (lf 102260219002885) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3691421747) (lf 9371972930014716657754) (lf 3691421747) (lf 3691421747)) (node (lf 8707800064226900869260) (lf 8560280120191559106574) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056419) (lf 7969930291925018607676) (lf 2056419) (lf 2056419))) (node (node (lf 10805780631) (lf 9371927868729675431980) (lf 10805780631) (lf 10805780631)) (node (lf 94300641405253634983526424) (lf 124807858618438) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 103367511432038939215151126) (lf 8117504222524730900500) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1139548160517701820)) (node (node (lf 55528894275619) (lf 9150611980239078457396) (lf 55528894275619) (lf 55528894275619)) (node (lf 8523341879) (lf 7969633027961332547596) (lf 8523341879) (lf 8523341879)) (node (lf 14832836769) (lf 7010555466210603302938) (lf 14832836769) (lf 14832836769)) (lf 3408175))) (node (node (node (lf 598057) (lf 3457387) (lf 598057) (lf 598057)) (node (lf 103915728511141) (lf 1117005965339295822) (lf 103915728511141) (lf 103915728511141)) (node (lf 15638012103) (lf 720658413281001486) (lf 15638012103) (lf 15638012103)) (node (lf 1958059) (lf 6936804530807277813808) (lf 1958059) (lf 1958059))) (node (node (lf 14026940557) (lf 139647037456468) (lf 14026940557) (lf 14026940557)) (node (lf 93091568025198314593337364) (lf 139653412798566) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 114912858267791) (lf 693635712783958036) (lf 114912858267791) (lf 114912858267791)) (node (lf 7852433461) (lf 936856480941473860) (lf 7852433461) (lf 7852433461))) (node (node (lf 3959644171) (lf 102266258800686) (lf 3959644171) (lf 3959644171)) (node (lf 94905178124558541550600218) (lf 1022418281623388198) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12691900403601495359512) (lf 882793497961725974) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3293443)) (node (node (lf 8412526040113757855876) (lf 9150512902146787754038) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1144019321196298414) (lf 720660612170072076) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1876069) (lf 846761398649716762) (lf 1876069) (lf 1876069)) (lf 3391803))) (node (node (node (lf 7379454317793767374980) (lf 3391869) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 91276186993368266130636814) (lf 9372081009808703979598) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 13758980235) (lf 990879888481943566) (lf 13758980235) (lf 13758980235)) (node (lf 16980484301) (lf 8560172052492199690288) (lf 16980484301) (lf 16980484301))) (node (node (lf 7748434236364146507923) (lf 16912449543) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 1022399588717477908) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14027448465) (lf 6494001592850987663380) (lf 14027448465) (lf 14027448465)) (lf 2039929)) (node (node (lf 4093812749) (lf 139649654702126) (lf 4093812749) (lf 4093812749)) (node (lf 4094124077) (lf 990893081346408504) (lf 4094124077) (lf 4094124077)) (node (lf 121510733439131) (lf 7305757412386998288406) (lf 121510733439131) (lf 121510733439131)) (lf 3178773)) (node (node (lf 8486322024707295297670) (lf 139650191573046) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14161600707) (lf 87970326233100) (lf 14161600707) (lf 14161600707)) (node (lf 9003074083391570215076) (lf 8560280126788628873242) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3342663)))) (node (node (node (node (lf 1597575) (lf 3473751) (lf 1597575) (lf 1597575)) (node (lf 15637881001) (lf 136351925076026) (lf 15637881001) (lf 15637881001)) (node (lf 47834057990211) (lf 7231970430594467725324) (lf 47834057990211) (lf 47834057990211)) (node (lf 136904835915945) (lf 1044938478381236284) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 774698310208405636) (lf 1144009971924451374) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288719377) (lf 9371927891819419615318) (lf 3288719377) (lf 3288719377)) (node (lf 121510062301381) (lf 855762000834707470) (lf 121510062301381) (lf 121510062301381)) (node (lf 958547) (lf 8117540271112959230008) (lf 958547) (lf 958547))) (node (node (lf 819738705199775878) (lf 102266124582956) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 828762948696850582) (lf 1130524463084568602) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 102762974726248130400632900) (lf 7969840197942238478356) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2089211)) (node (node (lf 1288081174635429902) (lf 9150512901047276126260) (lf 1288081174635429902) (lf 1288081174635429902)) (node (lf 139100905971885) (lf 127558583386206) (lf 139100905971885) (lf 139100905971885)) (node (lf 16980353229) (lf 882793498230161434) (lf 16980353229) (lf 16980353229)) (lf 3195173))) (node (node (node (lf 122887) (lf 3375461) (lf 122887) (lf 122887)) (node (lf 33538393350181) (lf 125358016593996) (lf 33538393350181) (lf 33538393350181)) (node (lf 5436416071) (lf 972854491634925580) (lf 5436416071) (lf 5436416071)) (node (lf 811083) (lf 8117360116132747804708) (lf 811083) (lf 811083))) (node (node (lf 1140973581) (lf 13690830853) (lf 1140973581) (lf 1140973581)) (node (lf 12282405043) (lf 138553095848026) (lf 12282405043) (lf 12282405043)) (node (lf 1695823) (lf 6936651393026784149524) (lf 1695823) (lf 1695823)) (node (lf 1728691) (lf 990895278423507004) (lf 1728691) (lf 1728691))) (node (node (lf 12416393365) (lf 136350985551916) (lf 12416393365) (lf 12416393365)) (node (lf 136901614297241) (lf 15235022942) (lf 136901614297241) (lf 136901614297241)) (node (lf 119311441649815) (lf 990873288190951444) (lf 119311441649815) (lf 119311441649815)) (lf 115457101795695841518534718)) (node (node (lf 88255274378863047984037892) (lf 138550545711156) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228341815) (lf 6789068428839538032652) (lf 4228341815) (lf 4228341815)) (node (lf 14765719712) (lf 8117360110635189665818) (lf 14765719712) (lf 14765719712)) (lf 3375413))) (node (node (node (lf 1384583) (lf 3359091) (lf 1384583) (lf 1384583)) (node (lf 103915460010125) (lf 9371909873022863589454) (lf 103915460010125) (lf 103915460010125)) (node (lf 14564335817) (lf 720660612304289806) (lf 14564335817) (lf 14564335817)) (node (lf 1663147) (lf 8560118009296671146032) (lf 1663147) (lf 1663147))) (node (node (lf 7674638256168252850316) (lf 1026940568519524357) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 101716973740197) (lf 139654620758136) (lf 101716973740197) (lf 101716973740197)) (node (lf 1071971074416656526) (lf 828750302298963988) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16980549861) (lf 1044942872669569092) (lf 16980549861) (lf 16980549861))) (node (node (lf 120409073868939) (lf 112161863598126) (lf 120409073868939) (lf 120409073868939)) (node (lf 105016045559963) (lf 1022420481317765168) (lf 105016045559963) (lf 105016045559963)) (node (lf 14564384921) (lf 87970997321750) (lf 14564384921) (lf 14564384921)) (lf 3514795)) (node (node (lf 56628540203047) (lf 1135007169977679926) (lf 56628540203047) (lf 56628540203047)) (node (lf 516153) (lf 7010456379322219577356) (lf 516153) (lf 516153)) (node (lf 107598678076771388835266596) (lf 8117423161029972967450) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3522875))) (node (node (node (lf 11476770955) (lf 3506557) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943849737030778894) (lf 1144031961552699476) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14698504387) (lf 7674584203072756809742) (lf 14698504387) (lf 14698504387)) (node (lf 1957999) (lf 8117540266714912718896) (lf 1957999) (lf 1957999))) (node (node (lf 5704458261) (lf 17046683655) (lf 5704458261) (lf 5704458261)) (node (lf 34638441930775) (lf 1022435872601735188) (lf 34638441930775) (lf 34638441930775)) (node (lf 1728595) (lf 6936768486617095995412) (lf 1728595) (lf 1728595)) (lf 66527500640313)) (node (node (lf 1279072875734843412) (lf 7600878312461798129716) (lf 1279072875734843412) (lf 1279072875734843412)) (node (lf 68723570860085) (lf 1022425979681292348) (lf 68723570860085) (lf 68723570860085)) (node (lf 1126020867820175514) (lf 846759199626461206) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3326229)) (node (node (lf 3825541159) (lf 9371864826031473524794) (lf 3825541159) (lf 3825541159)) (node (lf 55530505150531) (lf 738667311011233804) (lf 55530505150531) (lf 55530505150531)) (node (lf 108203214782563847118798886) (lf 828759099197292592) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3490125))))) (node (node (node (node (node (lf 548871) (lf 3178833) (lf 548871) (lf 548871)) (node (lf 3825606697) (lf 1116994970223018042) (lf 3825606697) (lf 3825606697)) (node (lf 97926681079912863791333380) (lf 7010555458514021908492) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1071984270166999238) (lf 846777895753318456) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 11476885643) (lf 3441023) (lf 11476885643) (lf 11476885643)) (node (lf 131404458762415) (lf 1117018059967332436) (lf 131404458762415) (lf 131404458762415)) (node (lf 44535388872717) (lf 6936768483318561112078) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735087) (lf 7969840217733447778360) (lf 8523735087) (lf 8523735087))) (node (node (lf 810731505810817156) (lf 95669054717996) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93696104730988573316399126) (lf 124805308399638) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14430134467) (lf 792714904586289172) (lf 14430134467) (lf 14430134467)) (lf 136904835801273)) (node (node (lf 4228079639) (lf 9297978767246163886132) (lf 4228079639) (lf 4228079639)) (node (lf 499765) (lf 1022424880303865918) (lf 499765) (lf 499765)) (node (lf 68725718605909) (lf 882787996645490710) (lf 68725718605909) (lf 68725718605909)) (lf 3375389))) (node (node (node (lf 1597587) (lf 3227993) (lf 1597587) (lf 1597587)) (node (lf 11745468587) (lf 113263388508236) (lf 11745468587) (lf 11745468587)) (node (lf 98531217821735768226848774) (lf 7231979437793722482700) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1049465172316979368) (lf 107762877710404) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5301739535) (lf 1144013270325116980) (lf 5301739535) (lf 5301739535)) (node (lf 797232803100295312) (lf 9371981935014948159574) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 130306155323533) (lf 8117459183229922230286) (lf 130306155323533) (lf 130306155323533)) (node (lf 811091) (lf 8117423179721670639676) (lf 811091) (lf 811091))) (node (node (lf 1677910037) (lf 113261241024556) (lf 1677910037) (lf 1677910037)) (node (lf 31339772813353) (lf 124806382223408) (lf 31339772813353) (lf 31339772813353)) (node (lf 102762974726248130400518164) (lf 8117423157731438084116) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 8389566525)) (node (node (lf 3422871587) (lf 117659824472116) (lf 3422871587) (lf 3422871587)) (node (lf 1564735) (lf 6493893502061884063756) (lf 1564735) (lf 1564735)) (node (lf 6376087631) (lf 1044923084815794202) (lf 6376087631) (lf 6376087631)) (lf 3309863))) (node (node (node (lf 1237127) (lf 3424615) (lf 1237127) (lf 1237127)) (node (lf 90673421238059478307651620) (lf 139651667968076) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7047028805) (lf 6789068429939049660430) (lf 7047028805) (lf 7047028805)) (node (lf 1941731) (lf 8117423166527531106340) (lf 1941731) (lf 1941731))) (node (node (lf 5436219409) (lf 13825531982) (lf 5436219409) (lf 5436219409)) (node (lf 12282388643) (lf 9371981942711529554020) (lf 12282388643) (lf 12282388643)) (node (lf 52232104501263) (lf 720660612706942996) (lf 52232104501263) (lf 52232104501263)) (node (lf 8121131093) (lf 891817186132803646) (lf 8121131093) (lf 8121131093))) (node (node (lf 7969822190145161576596) (lf 7527082325669036064814) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1116994424628740248) (lf 1022421580024102948) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 118211594469526) (lf 7010456384819777716246) (lf 118211594469526) (lf 118211594469526)) (lf 8523849849)) (node (node (lf 125906229436579) (lf 8043618185729653817398) (lf 125906229436579) (lf 125906229436579)) (node (lf 8523341879) (lf 720658413146783756) (lf 8523341879) (lf 8523341879)) (node (lf 843875) (lf 828747000140202010) (lf 843875) (lf 843875)) (lf 3359031))) (node (node (node (lf 1646725) (lf 3539315) (lf 1646725) (lf 1646725)) (node (lf 8707709974640019669132) (lf 125358150811726) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107537483) (lf 8117261024846317568014) (lf 6107537483) (lf 6107537483)) (node (lf 7315693613) (lf 7969840213335401267248) (lf 7315693613) (lf 7315693613))) (node (node (lf 12013707411) (lf 15301910628) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025317) (lf 1022435872064864268) (lf 134702591025317) (lf 134702591025317)) (node (lf 12396576851988690042896) (lf 936836693356052500) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8121147447) (lf 990900775981645894) (lf 8121147447) (lf 8121147447))) (node (node (lf 981886983751221386) (lf 117659421818926) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9224227824150620029098) (lf 1044959919931719728) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1117012018962432152) (lf 6936768487716607623190) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3227913)) (node (node (lf 127005338427555) (lf 119858981978166) (lf 127005338427555) (lf 127005338427555)) (node (lf 466993) (lf 828750301762093068) (lf 466993) (lf 466993)) (node (lf 134706081079461) (lf 8117459189826991996954) (lf 134706081079461) (lf 134706081079461)) (lf 3178821)))) (node (node (node (node (lf 1138821) (lf 3342673) (lf 1138821) (lf 1138821)) (node (lf 12416524455) (lf 9371909862027747311674) (lf 12416524455) (lf 12416524455)) (node (lf 918844288368394372) (lf 792710506539778060) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1908841) (lf 101165807943736) (lf 1908841) (lf 1908841))) (node (node (lf 5167489035) (lf 3211649) (lf 5167489035) (lf 5167489035)) (node (lf 8781442908838841073806) (lf 16912449620) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827939109294114947084) (lf 7305739393590442262542) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911023) (lf 7969849224932702535736) (lf 16040911023) (lf 16040911023))) (node (node (lf 5838675991) (lf 8043591158634331406380) (lf 5838675991) (lf 5838675991)) (node (lf 105015777091751) (lf 1022424877619511318) (lf 105015777091751) (lf 105015777091751)) (node (lf 981902380672499858) (lf 7969822183543728963604) (lf 981902380672499858) (lf 981902380672499858)) (lf 1121530463204868280)) (node (node (lf 6375858203) (lf 9371783757939645825076) (lf 6375858203) (lf 6375858203)) (node (lf 4094074925) (lf 1044959921273897028) (lf 4094074925) (lf 4094074925)) (node (lf 68725718556749) (lf 8117540252421261557782) (lf 68725718556749) (lf 68725718556749)) (lf 3490077))) (node (node (node (lf 172037) (lf 3391835) (lf 172037) (lf 172037)) (node (lf 11745452195) (lf 13690896460) (lf 11745452195) (lf 11745452195)) (node (lf 7896134315035445444742) (lf 8117450174931155845132) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909421) (lf 118757993988184) (lf 909421) (lf 909421))) (node (node (lf 113811198697611) (lf 12214902838) (lf 113811198697611) (lf 113811198697611)) (node (lf 97318457376912) (lf 9372081014206750490710) (lf 97318457376912) (lf 97318457376912)) (node (lf 130306960629901) (lf 936826794127523854) (lf 130306960629901) (lf 130306960629901)) (node (lf 2007267) (lf 882808887366418492) (lf 2007267) (lf 2007267))) (node (node (lf 5972893717) (lf 117659287601196) (lf 5972893717) (lf 5972893717)) (node (lf 3825639465) (lf 124807321747518) (lf 3825639465) (lf 3825639465)) (node (lf 48934106488855) (lf 7674737328758622568468) (lf 48934106488855) (lf 48934106488855)) (lf 1139548161054703836)) (node (node (lf 11476983971) (lf 9150566944242804670516) (lf 11476983971) (lf 11476983971)) (node (lf 8523341883) (lf 7231763265011608305676) (lf 8523341883) (lf 8523341883)) (node (lf 8523604055) (lf 747682206847385626) (lf 8523604055) (lf 8523604055)) (lf 3506477))) (node (node (node (lf 598033) (lf 3309929) (lf 598033) (lf 598033)) (node (lf 103915728511147) (lf 963883575726997582) (lf 103915728511147) (lf 103915728511147)) (node (lf 13490512069) (lf 7674512145478718750734) (lf 13490512069) (lf 13490512069)) (node (lf 1958115) (lf 846767995719483430) (lf 1958115) (lf 1958115))) (node (node (lf 14026940559) (lf 688133) (lf 14026940559) (lf 14026940559)) (node (lf 1482805) (lf 9372081021903331885156) (lf 1482805) (lf 1482805)) (node (lf 100949364644899552838074382) (lf 7010456383720266088468) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8389566517) (lf 7674737355146901635140) (lf 8389566517) (lf 8389566517))) (node (node (lf 483355) (lf 8043600166933097791534) (lf 483355) (lf 483355)) (node (lf 1531963) (lf 124805576376356) (lf 1531963) (lf 1531963)) (node (lf 48934106603545) (lf 828750302433181718) (lf 48934106603545) (lf 48934106603545)) (lf 211114689265784)) (node (node (lf 8412490009117514285188) (lf 9371864823832450269238) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140200551866543) (lf 7010438364923710062604) (lf 140200551866543) (lf 140200551866543)) (node (lf 1892579) (lf 7674692296060883664922) (lf 1892579) (lf 1892579)) (lf 3522871))) (node (node (node (lf 1384601) (lf 3187075) (lf 1384601) (lf 1384601)) (node (lf 26941189316623) (lf 139651802185806) (lf 26941189316623) (lf 26941189316623)) (node (lf 13893214411) (lf 846764700405825550) (lf 13893214411) (lf 13893214411)) (node (lf 16980484325) (lf 855780692532379696) (lf 16980484325) (lf 16980484325))) (node (node (lf 14161207443) (lf 16644104312) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 1022424877082640398) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1513254010118275088) (lf 1044923084413141012) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 7986798679) (lf 990906273539784784) (lf 7986798679) (lf 7986798679))) (node (node (lf 4093861901) (lf 126455514972206) (lf 4093861901) (lf 4093861901)) (node (lf 9224227823600260169882) (lf 1022424879901212728) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 104576584825608357357895706) (lf 6936804516513626652694) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3195149)) (node (node (lf 8486285992611741450374) (lf 9371981917422762115126) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13624713411) (lf 936836692819181580) (lf 13624713411) (lf 13624713411)) (node (lf 9003074085041039229092) (lf 8117540254620284813338) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3162439)))) (node (node (node (node (lf 1138823) (lf 3539285) (lf 1138823) (lf 1138823)) (node (lf 15637749925) (lf 125356808634426) (lf 15637749925) (lf 15637749925)) (node (lf 1026932878649892996) (lf 8117396131735627300876) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 136904835916005) (lf 972880884343177276) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 81000834017446539126980612) (lf 11543814188) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 1144052852273938516) (lf 1450033) (lf 1450033)) (node (lf 114912724082829) (lf 7969840194643703595022) (lf 114912724082829) (lf 114912724082829)) (node (lf 1144045712428351662) (lf 7969876246530466807864) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 118207768879251) (lf 819749695819005996) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015642742935) (lf 1130494776270176282) (lf 105015642742935) (lf 105015642742935)) (node (lf 64327403610181) (lf 7010609506107596963860) (lf 64327403610181) (lf 64327403610181)) (lf 1007707)) (node (node (lf 6375858191) (lf 7896134304032744914996) (lf 6375858191) (lf 6375858191)) (node (lf 103916399665325) (lf 1044959922616074328) (lf 103916399665325) (lf 103916399665325)) (node (lf 14832853197) (lf 828750302701617178) (lf 14832853197) (lf 14832853197)) (lf 3440927))) (node (node (node (lf 1220741) (lf 3539291) (lf 1220741) (lf 1220741)) (node (lf 12550758539) (lf 119860458373196) (lf 12550758539) (lf 12550758539)) (node (lf 8486466157489704943750) (lf 8117504218126684389388) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 909411) (lf 127554087092318) (lf 909411) (lf 909411))) (node (node (lf 927837190414786694) (lf 981886979388424197) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 3959857203) (lf 126458467762266) (lf 3959857203) (lf 3959857203)) (node (lf 8707854109071898132620) (lf 1044913185855619086) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056403) (lf 936852082894962748) (lf 2056403) (lf 2056403))) (node (node (lf 12416393367) (lf 125355869110316) (lf 12416393367) (lf 12416393367)) (node (lf 101717107974297) (lf 124808529707088) (lf 101717107974297) (lf 101717107974297)) (node (lf 103367511432038389123694614) (lf 936830092662407188) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 9335178535360133824700)) (node (node (lf 55528894308389) (lf 9371972909123995729972) (lf 55528894308389) (lf 55528894308389)) (node (lf 516143) (lf 8117206980551277395980) (lf 516143) (lf 516143)) (node (lf 14832771233) (lf 7231916395095520575514) (lf 14832771233) (lf 14832771233)) (lf 3440943))) (node (node (node (lf 79791760605869320014184452) (lf 3539307) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 130304007577765) (lf 1135020364117213262) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027399365) (lf 6936651389728249266190) (lf 14027399365) (lf 14027399365)) (node (lf 1859787) (lf 7231952435987167510576) (lf 1859787) (lf 1859787))) (node (node (lf 11879587985) (lf 14362001413) (lf 11879587985) (lf 11879587985)) (node (lf 93091568007182266614972436) (lf 9298276032309361573990) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1071971074416656582) (lf 738678309751390228) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16980582645) (lf 8560262135479863541828) (lf 16980582645) (lf 16980582645))) (node (node (lf 6107389979) (lf 9297996778346138517550) (lf 6107389979) (lf 6107389979)) (node (lf 94905178115550791936065562) (lf 1022420480646676518) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12691900403601361141784) (lf 891800697216483350) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3416479)) (node (node (lf 1368103) (lf 9371873831031705026614) (lf 1368103) (lf 1368103)) (node (lf 139650796044470) (lf 6493947545257412608012) (lf 139650796044470) (lf 139650796044470)) (node (lf 57731139018789) (lf 7231979445490303877146) (lf 57731139018789) (lf 57731139018789)) (lf 3440955))) (node (node (node (lf 1006739467) (lf 3416479) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943850287122169894) (lf 14362001492) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13893198019) (lf 87970460450830) (lf 13893198019) (lf 13893198019)) (node (lf 16980484269) (lf 7674737344151785357360) (lf 16980484269) (lf 16980484269))) (node (node (lf 1220629) (lf 16912539772) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424645268) (lf 124805308383252) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14027432137) (lf 7010510426915794632724) (lf 14027432137) (lf 14027432137)) (lf 8121032793)) (node (node (lf 6241296397) (lf 9298276001523035996206) (lf 6241296397) (lf 6241296397)) (node (lf 499771) (lf 1044959920468590648) (lf 499771) (lf 499771)) (node (lf 121510733373595) (lf 7674692293861860409366) (lf 121510733373595) (lf 121510733373595)) (lf 3195157)) (node (node (lf 1384489) (lf 9372062982216054931510) (lf 1384489) (lf 1384489)) (node (lf 14161633475) (lf 1044923083876270092) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 1044919782925385754) (lf 1892455) (lf 1892455)) (lf 3375437)))) (node (node (node (node (lf 1204363) (lf 3490135) (lf 1204363) (lf 1204363)) (node (lf 3154485291) (lf 138550948364346) (lf 3154485291) (lf 3154485291)) (node (lf 56630687948871) (lf 7674692288364302270476) (lf 56630687948871) (lf 56630687948871)) (node (lf 136904835899593) (lf 990896382364319806) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 918813498284261508) (lf 98961684070405) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3288703017) (lf 125358687682646) (lf 3288703017) (lf 3288703017)) (node (lf 130306155323589) (lf 7305793436785970806798) (lf 130306155323589) (lf 130306155323589)) (node (lf 958515) (lf 972878680890736696) (lf 958515) (lf 958515))) (node (node (lf 963853893275631750) (lf 9297996777246626889772) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 855785096552431766) (lf 124804905287706) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 102762089264516544363790356) (lf 8117414150532183326740) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2056411)) (node (node (lf 1288081174635397134) (lf 9298086853637220974644) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 103916332548268) (lf 5460875833932270125068) (lf 103916332548268) (lf 103916332548268)) (node (lf 138553297944780) (lf 936836693758705690) (lf 138553297944780) (lf 138553297944780)) (lf 3260709))) (node (node (node (lf 188423) (lf 3424613) (lf 188423) (lf 188423)) (node (lf 26941055082509) (lf 9371972922318135263308) (lf 26941055082509) (lf 26941055082509)) (node (lf 5973286983) (lf 990868890144440332) (lf 5973286983) (lf 5973286983)) (node (lf 811051) (lf 792723700679311396) (lf 811051) (lf 811051))) (node (node (lf 3288473615) (lf 13691297868) (lf 3288473615) (lf 3288473615)) (node (lf 12550840499) (lf 139652607492186) (lf 12550840499) (lf 12550840499)) (node (lf 52232238784583) (lf 7010438369321756573716) (lf 52232238784583) (lf 52232238784583)) (node (lf 1126034062429536434) (lf 8560280145480326545468) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 14563877013) (lf 138550008840236) (lf 14563877013) (lf 14563877013)) (node (lf 136901614280873) (lf 16845635678) (lf 136901614280873) (lf 136901614280873)) (node (lf 118761685926086) (lf 8560280123490093989908) (lf 118761685926086) (lf 118761685926086)) (lf 17114808558)) (node (node (lf 88255274414891845003001860) (lf 139650057355316) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 69823216705591) (lf 6936642381429482881036) (lf 69823216705591) (lf 69823216705591)) (node (lf 14765654176) (lf 792718203121172506) (lf 14765654176) (lf 14765654176)) (lf 3424565))) (node (node (node (lf 1646727) (lf 3391859) (lf 1646727) (lf 1646727)) (node (lf 6936768500368374268044) (lf 119860592590926) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15638077641) (lf 6125012664882062114830) (lf 15638077641) (lf 15638077641)) (node (lf 9224444023323630321834) (lf 7010609521500759752752) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1204243) (lf 14630469637) (lf 1204243) (lf 1204243)) (node (lf 99517816152213) (lf 139654889193596) (lf 99517816152213) (lf 99517816152213)) (node (lf 1071971074416623758) (lf 846764700808478740) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16980549813) (lf 8117504250012521594950) (lf 16980549813) (lf 16980549813))) (node (node (lf 102264984453258) (lf 9371864819434403758126) (lf 102264984453258) (lf 102264984453258)) (node (lf 103916399648923) (lf 1130506872374657072) (lf 103916399648923) (lf 103916399648923)) (node (lf 136903762043081) (lf 1044923084547358742) (lf 136903762043081) (lf 136903762043081)) (lf 3547567)) (node (node (lf 88858040197222780681601030) (lf 1144014369366638646) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 516145) (lf 8117261023746805940236) (lf 516145) (lf 516145)) (node (lf 130307766132901) (lf 855768597904474138) (lf 130307766132901) (lf 130307766132901)) (lf 3350935))) (node (node (node (lf 13624254603) (lf 3539325) (lf 13624254603) (lf 13624254603)) (node (lf 105015240155307) (lf 14630469716) (lf 105015240155307) (lf 105015240155307)) (node (lf 14698504331) (lf 6936723447322287325198) (lf 14698504331) (lf 14698504331)) (node (lf 8523735143) (lf 8560262124484747264048) (lf 8523735143) (lf 8523735143))) (node (node (lf 5704687637) (lf 17046757502) (lf 5704687637) (lf 5704687637)) (node (lf 31339772698647) (lf 1022438071625023508) (lf 31339772698647) (lf 31339772698647)) (node (lf 5839167571) (lf 7010555462912068419604) (lf 5839167571) (lf 5839167571)) (lf 113643491687329514818043960)) (node (node (lf 1279072875734843404) (lf 819754093865517108) (lf 1279072875734843404) (lf 1279072875734843404)) (node (lf 4094124077) (lf 1022435875286089788) (lf 4094124077) (lf 4094124077)) (node (lf 9224362949183415074970) (lf 8560136009401529499670) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3162391)) (node (node (lf 7046766631) (lf 113262180548666) (lf 7046766631) (lf 7046766631)) (node (lf 46734412161093) (lf 7010510422517748121612) (lf 46734412161093) (lf 46734412161093)) (node (lf 108203214782563297027211302) (lf 846773497706807344) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3539277))))) (node (node (node (node (node (lf 548883) (lf 3211601) (lf 548883) (lf 548883)) (node (lf 7046897705) (lf 1135009369000935482) (lf 7046897705) (lf 7046897705)) (node (lf 97926681115941660810297348) (lf 7231916387398939181068) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1071984270166999206) (lf 855785095008075832) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 13624369291) (lf 3473791) (lf 13624369291) (lf 13624369291)) (node (lf 105015105872015) (lf 15435874388) (lf 105015105872015) (lf 105015105872015)) (node (lf 51132727140365) (lf 7305703364793423233038) (lf 51132727140365) (lf 51132727140365)) (node (lf 7449731119) (lf 8117414170323392626744) (lf 7449731119) (lf 7449731119))) (node (node (lf 98966046916740) (lf 6862999537914772619308) (lf 98966046916740) (lf 98966046916740)) (node (lf 105015777091763) (lf 1022420479572934678) (lf 105015777091763) (lf 105015777091763)) (node (lf 14430134419) (lf 8560081965106489327636) (lf 14430134419) (lf 14430134419)) (lf 136905574121688)) (node (node (lf 6375563287) (lf 9371765743541136310324) (lf 6375563287) (lf 6375563287)) (node (lf 8389107765) (lf 1022435875822960708) (lf 8389107765) (lf 8389107765)) (node (lf 6241869909) (lf 8117459187627968741398) (lf 6241869909) (lf 6241869909)) (lf 3391773))) (node (node (node (lf 1597603) (lf 3277145) (lf 1597603) (lf 1597603)) (node (lf 11611234467) (lf 9371873843126332932172) (lf 11611234467) (lf 11611234467)) (node (lf 118211393167559) (lf 7674701295563557027852) (lf 118211393167559) (lf 118211393167559)) (node (lf 9150634525732254580904) (lf 1044942876427747396) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5301985295) (lf 100064618512438) (lf 5301985295) (lf 5301985295)) (node (lf 97318457409704) (lf 136353804124246) (lf 97318457409704) (lf 97318457409704)) (node (lf 130306960629957) (lf 891790797853736974) (lf 130306960629957) (lf 130306960629957)) (node (lf 811059) (lf 855787289602146364) (lf 811059) (lf 811059))) (node (node (lf 3825410071) (lf 11543412780) (lf 3825410071) (lf 3825410071)) (node (lf 66524279136309) (lf 101165807984696) (lf 66524279136309) (lf 66524279136309)) (node (lf 1761367) (lf 855765299369590804) (lf 1761367) (lf 1761367)) (lf 114852565098911132447113276)) (node (node (lf 11208532131) (lf 9150548929844295155764) (lf 11208532131) (lf 11208532131)) (node (lf 4228341815) (lf 6789041407241773760524) (lf 4228341815) (lf 4228341815)) (node (lf 8523604059) (lf 8117306067439661121562) (lf 8523604059) (lf 8523604059)) (lf 3375405))) (node (node (node (lf 1368199) (lf 3457383) (lf 1368199) (lf 1368199)) (node (lf 90673421238059478307651596) (lf 9298276018015710412876) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5973352521) (lf 6936642382528994508814) (lf 5973352521) (lf 5973352521)) (node (lf 2056429) (lf 6936768496512700645414) (lf 2056429) (lf 2056429))) (node (node (lf 9731956877) (lf 1144027564110495822) (lf 9731956877) (lf 9731956877)) (node (lf 12282388627) (lf 136354743648356) (lf 12282388627) (lf 12282388627)) (node (lf 100949364644900102929465414) (lf 6493947549655459119124) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8121131061) (lf 8117504245614475083838) (lf 8121131061) (lf 8121131061))) (node (node (lf 1269787) (lf 8043591159733843034158) (lf 1269787) (lf 1269787)) (node (lf 9150418326558640242840) (lf 1022424878559035428) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1777753) (lf 8117261029244364079126) (lf 1777753) (lf 1777753)) (lf 1040509)) (node (node (lf 99517413531813) (lf 7600977392753112088630) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341871) (lf 6493929530858903093260) (lf 8523341871) (lf 8523341871)) (node (lf 811075) (lf 8560117997202043240474) (lf 811075) (lf 811075)) (lf 3408183))) (node (node (node (lf 1253521) (lf 3252619) (lf 1253521) (lf 1253521)) (node (lf 8707709976289488437388) (lf 126457662455886) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107553867) (lf 693632414249074702) (lf 6107553867) (lf 6107553867)) (node (lf 8389501005) (lf 8117414165925346115632) (lf 8389501005) (lf 8389501005))) (node (node (lf 14161191059) (lf 15436128358) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025301) (lf 1022438071088152588) (lf 134702591025301) (lf 134702591025301)) (node (lf 12396576851988690042896) (lf 972865490375082004) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8523800679) (lf 1044943972181196870) (lf 8523800679) (lf 8523800679))) (node (node (lf 1812111373) (lf 8412697177994545545262) (lf 1812111373) (lf 1812111373)) (node (lf 9224227824150620029082) (lf 1022420481854636088) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1794139) (lf 7010555464011580047382) (lf 1794139) (lf 1794139)) (lf 3260681)) (node (node (lf 127005875298467) (lf 9150566945342316298294) (lf 127005875298467) (lf 127005875298467)) (node (lf 1441185969646010416) (lf 846764700271607820) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 130307497435301) (lf 891797394923503642) (lf 130307497435301) (lf 130307497435301)) (lf 3195205)))) (node (node (node (node (lf 1204357) (lf 3424597) (lf 1204357) (lf 1204357)) (node (lf 15637749927) (lf 119859250413626) (lf 15637749927) (lf 15637749927)) (node (lf 8412634141899923931268) (lf 8560081960708442816524) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500755045) (lf 855787294031331388) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 3020038157) (lf 94563637493765) (lf 3020038157) (lf 3020038157)) (node (lf 8781505959783715651726) (lf 17046683732) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344827939107644646129676) (lf 828740403070435342) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17114718415) (lf 8117423177522647384120) (lf 17114718415) (lf 17114718415))) (node (node (lf 5838659603) (lf 98967589650476) (lf 5838659603) (lf 5838659603)) (node (lf 105015777091735) (lf 1022438071759241238) (lf 105015777091735) (lf 105015777091735)) (node (lf 48933972369477) (lf 8117396136133673811988) (lf 48933972369477) (lf 48933972369477)) (lf 136904768684216)) (node (node (lf 4228046863) (lf 112162266251316) (lf 4228046863) (lf 4228046863)) (node (lf 68723570810925) (lf 1044959921408114758) (lf 68723570810925) (lf 68723570810925)) (node (lf 6241820749) (lf 990874387702579222) (lf 6241820749) (lf 6241820749)) (lf 3522845))) (node (node (node (lf 303109) (lf 3440987) (lf 303109) (lf 303109)) (node (lf 12550791339) (lf 1135019264605585484) (lf 12550791339) (lf 12550791339)) (node (lf 8486430125394151096454) (lf 882782499087351820) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 893027) (lf 1044953871544025176) (lf 893027) (lf 893027))) (node (node (lf 783705509597364358) (lf 12214255623) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 97318323159184) (lf 125358956118106) (lf 97318323159184) (lf 97318323159184)) (node (lf 8707854109071898132676) (lf 972855591146553358) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007251) (lf 7969885255928744820796) (lf 2007251) (lf 2007251))) (node (node (lf 5973155865) (lf 9371909854331165917228) (lf 5973155865) (lf 5973155865)) (node (lf 8120639541) (lf 138001461280830) (lf 8120639541) (lf 8120639541)) (node (lf 52232641372183) (lf 8117459186528457113620) (lf 52232641372183) (lf 52232641372183)) (lf 1139548161054703804)) (node (node (lf 8338730055520019054755) (lf 9371927873127721943092) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4228309039) (lf 7305550241306580729868) (lf 4228309039) (lf 4228309039)) (node (lf 8523604047) (lf 6789194537325686030362) (lf 8523604047) (lf 8523604047)) (lf 3522861))) (node (node (node (lf 335897) (lf 3359083) (lf 335897) (lf 335897)) (node (lf 95119232770189) (lf 981897974504915022) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027399367) (lf 8117234003248553295886) (lf 14027399367) (lf 14027399367)) (node (lf 2056431) (lf 882796792738512934) (lf 2056431) (lf 2056431))) (node (node (lf 10805715085) (lf 1089620) (lf 10805715085) (lf 10805715085)) (node (lf 31339638464533) (lf 136354877866086) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912858300559) (lf 7231817312605183361044) (lf 114912858300559) (lf 114912858300559)) (node (lf 7852564565) (lf 891820484667686980) (lf 7852564565) (lf 7852564565))) (node (node (lf 745499) (lf 100067235512366) (lf 745499) (lf 745499)) (node (lf 94905178124558541550665770) (lf 1044959919126413348) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12691760790363645214744) (lf 846764700942696470) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3162371)) (node (node (lf 8412526037914533249156) (lf 7896134305132256542774) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 140200551833775) (lf 8117243009348296425484) (lf 140200551833775) (lf 140200551833775)) (node (lf 1859779) (lf 7969840201240773361690) (lf 1859779) (lf 1859779)) (lf 3309881))) (node (node (node (lf 1646745) (lf 3219847) (lf 1646745) (lf 1646745)) (node (lf 34637904994319) (lf 9298276019115222040654) (lf 34637904994319) (lf 34637904994319)) (node (lf 13758980291) (lf 855771899660582926) (lf 13758980291) (lf 13758980291)) (node (lf 15906676941) (lf 7674728336952530599984) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013756563) (lf 16912449541) (lf 12013756563) (lf 12013756563)) (node (lf 9002857885867424759956) (lf 1022425976594284558) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14027448525) (lf 6936714443421567451156) (lf 14027448525) (lf 14027448525)) (node (lf 7986798647) (lf 8560280160873489334360) (lf 7986798647) (lf 7986798647))) (node (node (lf 6241345549) (lf 136351119769646) (lf 6241345549) (lf 6241345549)) (node (lf 1548349) (lf 1022435875017654328) (lf 1548349) (lf 1548349)) (node (lf 104576584816600607743361050) (lf 7010609507207108591638) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3244301)) (node (node (lf 8486322021408760414342) (lf 136351656640566) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14161584323) (lf 972865489838211084) (lf 14161584323) (lf 14161584323)) (node (lf 8707908163813707907236) (lf 972862188216320026) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3211591)))) (node (node (node (node (lf 1204359) (lf 3408215) (lf 1204359) (lf 1204359)) (node (lf 12416589993) (lf 9150611983537613340730) (lf 12416589993) (lf 12416589993)) (node (lf 1630279) (lf 828739303558807564) (lf 1630279) (lf 1630279)) (node (lf 128108608659625) (lf 990895282852692028) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 112711552835723) (lf 11678031918) (lf 112711552835723) (lf 112711552835723)) (node (lf 3288719405) (lf 119861129461846) (lf 3288719405) (lf 3288719405)) (node (lf 112713566560397) (lf 8117414147233648443406) (lf 112713566560397) (lf 112713566560397)) (node (lf 974965) (lf 8117450199120411656248) (lf 974965) (lf 974965))) (node (node (lf 118209782161559) (lf 100067101294636) (lf 118209782161559) (lf 118209782161559)) (node (lf 855785096552530086) (lf 1022424877887946778) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 48933972254741) (lf 7231970434992514236436) (lf 48933972254741) (lf 48933972254741)) (lf 1007675)) (node (node (lf 1288063580033433614) (lf 8043708256622689763380) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 139100906021045) (lf 124809334472796) (lf 139100906021045) (lf 139100906021045)) (node (lf 16980353243) (lf 846764701211131930) (lf 16980353243) (lf 16980353243)) (lf 3490079))) (node (node (node (lf 1351813) (lf 3318163) (lf 1351813) (lf 1351813)) (node (lf 1417261) (lf 9298140910026889052236) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 936825694615896076) (lf 1646665) (lf 1646665)) (node (lf 909387) (lf 6789194542823244169252) (lf 909387) (lf 909387))) (node (node (lf 927837190347636870) (lf 12482723845) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 3959873587) (lf 9371981937213971415130) (lf 3959873587) (lf 3959873587)) (node (lf 8707854107422429315212) (lf 720658413683654676) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859795) (lf 972880879913992252) (lf 1859795) (lf 1859795))) (node (node (lf 14563877015) (lf 126455380754476) (lf 14563877015) (lf 14563877015)) (node (lf 136901614297269) (lf 124809066578008) (lf 136901614297269) (lf 136901614297269)) (node (lf 119311441748167) (lf 8117540251321749930004) (lf 119311441748167) (lf 119311441748167)) (lf 2089087)) (node (node (lf 55528894341157) (lf 9371981916323250487348) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523341871) (lf 639588119208902668) (lf 8523341871) (lf 8523341871)) (node (lf 14564335777) (lf 7674638252865355120666) (lf 14564335777) (lf 14564335777)) (lf 3457327))) (node (node (node (lf 1187975) (lf 3285391) (lf 1187975) (lf 1187975)) (node (lf 103915728511117) (lf 117661569302606) (lf 103915728511117) (lf 103915728511117)) (node (lf 14564270277) (lf 7010438366023221690382) (lf 14564270277) (lf 14564270277)) (node (lf 1859755) (lf 7969822198936891752496) (lf 1859755) (lf 1859755))) (node (node (lf 14027071633) (lf 14362402902) (lf 14027071633) (lf 14027071633)) (node (lf 93091568025196665124454420) (lf 9372081023002843512934) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 936862535504150670) (lf 747685509006147604) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16712114405) (lf 990899676470018116) (lf 16712114405) (lf 16712114405))) (node (node (lf 6107389979) (lf 9371783754641110941742) (lf 6107389979) (lf 6107389979)) (node (lf 94905178124557991190806554) (lf 1022421580158320678) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14564384969) (lf 972865490509299734) (lf 14564384969) (lf 14564384969)) (lf 3449251)) (node (node (lf 25841275035683) (lf 12214501430) (lf 25841275035683) (lf 25841275035683)) (node (lf 139650796044462) (lf 6789095450437302304780) (lf 139650796044462) (lf 139650796044462)) (node (lf 107598678076773038304280644) (lf 7674701303260138422298) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3473723))) (node (node (node (lf 9597722763) (lf 3441021) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122169870) (lf 1117010363385823316) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14698537163) (lf 1044923084010487822) (lf 14698537163) (lf 14698537163)) (node (lf 15906480301) (lf 8117504237917893689392) (lf 15906480301) (lf 15906480301))) (node (node (lf 3556941843) (lf 17046683653) (lf 3556941843) (lf 3556941843)) (node (lf 1499191) (lf 828743701940862996) (lf 1499191) (lf 1499191)) (node (lf 14027432081) (lf 7674593213570546450452) (lf 14027432081) (lf 14027432081)) (lf 8121032761)) (node (node (lf 6241624085) (lf 9372062977818008420398) (lf 6241624085) (lf 6241624085)) (node (lf 8389107771) (lf 1022421581634715708) (lf 8389107771) (lf 8389107771)) (node (lf 1126020867820241098) (lf 7969840199041750106134) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3277077)) (node (node (lf 2751782949) (lf 9372080996614564446262) (lf 2751782949) (lf 2751782949)) (node (lf 8338874188302428700867) (lf 6936714439023520940044) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273252903) (lf 990882088713158692) (lf 57731273252903) (lf 57731273252903)) (lf 3440973)))) (node (node (node (node (lf 1335435) (lf 3539287) (lf 1335435) (lf 1335435)) (node (lf 3959791659) (lf 139650460008506) (lf 3959791659) (lf 3959791659)) (node (lf 98530627489893313900199942) (lf 7969840193544191967244) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835899561) (lf 104464342827070) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 918828891447050372) (lf 981883680853491717) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3288702993) (lf 9150611998930776129622) (lf 3288702993) (lf 3288702993)) (node (lf 114912724033677) (lf 7674728318260832927758) (lf 114912724033677) (lf 114912724033677)) (node (lf 974947) (lf 8560262128882793775160) (lf 974947) (lf 974947))) (node (node (lf 963870386017198214) (lf 112161729380396) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 855784546461073558) (lf 137999044821018) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 102762974726248130400632852) (lf 846758100114833428) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2056379)) (node (node (lf 10551960982613441822734) (lf 9371873829932193398836) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 138551150198964) (lf 5534662810227242549260) (lf 138551150198964) (lf 138551150198964)) (node (lf 69825364451415) (lf 972865490777735194) (lf 69825364451415) (lf 69825364451415)) (lf 3309861))) (node (node (node (lf 319495) (lf 3457381) (lf 319495) (lf 319495)) (node (lf 33538393350157) (lf 126457528238156) (lf 33538393350157) (lf 33538393350157)) (node (lf 7047028807) (lf 720657313769357326) (lf 7047028807) (lf 7047028807)) (node (lf 614443) (lf 7010609514903689986084) (lf 614443) (lf 614443))) (node (node (lf 5435957263) (lf 1144026464598868044) (lf 5435957263) (lf 5435957263)) (node (lf 12148170915) (lf 9298276025712291807322) (lf 12148170915) (lf 12148170915)) (node (lf 44535523106831) (lf 7305586274501646270484) (lf 44535523106831) (lf 44535523106831)) (node (lf 2007157) (lf 1044938474623057980) (lf 2007157) (lf 2007157))) (node (node (lf 12416458905) (lf 139649520484396) (lf 12416458905) (lf 12416458905)) (node (lf 136901614280857) (lf 127558583844968) (lf 136901614280857) (lf 136901614280857)) (node (lf 118761685926038) (lf 720660612841160726) (lf 118761685926038) (lf 118761685926038)) (lf 140204511707326)) (node (node (lf 88255274414894044227608580) (lf 9298276004821570879540) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4228341807) (lf 7010429357724455305228) (lf 4228341807) (lf 4228341807)) (node (lf 14497218720) (lf 8560081968405024210970) (lf 14497218720) (lf 14497218720)) (lf 3473717))) (node (node (node (lf 1187973) (lf 3424627) (lf 1187973) (lf 1187973)) (node (lf 8707709976289488486564) (lf 9150566958536455831630) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15638143177) (lf 6493947546356924235790) (lf 15638143177) (lf 15638143177)) (node (lf 1941613) (lf 7231970450385677025328) (lf 1941613) (lf 1941613))) (node (node (lf 1543675923) (lf 14630821978) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447589) (lf 124805308317708) (lf 103916265447589) (lf 103916265447589)) (node (lf 1071970524325265550) (lf 855771900063236116) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16443547829) (lf 8117540278809540624454) (lf 16443547829) (lf 16443547829))) (node (node (lf 119857170497674) (lf 113261375242286) (lf 119857170497674) (lf 119857170497674)) (node (lf 103916399583387) (lf 1022421580829409328) (lf 103916399583387) (lf 103916399583387)) (node (lf 136903762043033) (lf 6936714444521079078934) (lf 136903762043033) (lf 136903762043033)) (lf 3383707)) (node (node (lf 88859811120685952352403462) (lf 8043744286519220420662) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4094107697) (lf 693631314737446924) (lf 4094107697) (lf 4094107697)) (node (lf 134705812644037) (lf 7674728324857902694426) (lf 134705812644037) (lf 134705812644037)) (lf 3375425))) (node (node (node (lf 10403045515) (lf 3359103) (lf 10403045515) (lf 10403045515)) (node (lf 105015240155303) (lf 1117012562409111636) (lf 105015240155303) (lf 105015240155303)) (node (lf 8043708269824413548682) (lf 8117315068041846112270) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449927759) (lf 990888681353740336) (lf 7449927759) (lf 7449927759))) (node (node (lf 83418980840614172431630340) (lf 6641611587432091074604) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93696104730989123407855654) (lf 81370505003028) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6107603027) (lf 7231916391796985692180) (lf 6107603027) (lf 6107603027)) (lf 136905641238745)) (node (node (lf 10478164998019837231116) (lf 8043600170231632674868) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 68723570860077) (lf 1022438074309378108) (lf 68723570860077) (lf 68723570860077)) (node (lf 1126020317460381850) (lf 8117423158830949711894) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3211543)) (node (node (lf 3288670245) (lf 9298086856935755857978) (lf 3288670245) (lf 3288670245)) (node (lf 55530505183301) (lf 747674510265991180) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407277777095) (lf 855780696961564720) (lf 131407277777095) (lf 131407277777095)) (lf 3440975))))))
set_option maxRecDepth 524288 in
private def p27695 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3fc671185d51bed2a062a1853f07e610ba51bc5611fe128be5408a2f0b0e28da810c137026a1c2a80fc6b1203b1c1c38481430681406e2b185bea0330ce4039501797d2337c0ba8e1ca02b0114023831e98cf163c200900e98a3319c6288167176d404e6d08d59030631ca808c015002e057a540c58f0b122a02807cd291bc2059c616500d8d5e14e438547bf8f7e1eae42c87aa9f1b119c7814f099b2633640b38be289871a0437781db098536461118f8c99af088c7844be19b222f840b38cd6849b093432e4ea98a02167c2b54ea39d463aa2805c85910013a8e2ea8ea2a0132f9c0b38d96a00f14dc35e5003836e400a7ffc6d91ffd20fe168883f10b21efa802c21f06e63e32801c6d10b86199414b821d07061764122883d10d61ea213ac29704e94006159832305fd3cbe79786aa9fff00d401b82bb1ffd17ee34086ef03b617ec13c47b191021ec27ffc33705e13ff60db8b42854b017c03182a48fbf3c9c3ef4275843a09d27fdc5590e0d3fe616183169fef216441f4fe38cfa17e23b2c8670eca0152275c4eb1fc6015226cc41709b13fd641e886b10ed3fce13f81ec904320843bec86d0ef93fc62b1807290bb21d442e86aa8eeb21bc3ba4fef888615527f6c13702351f2643587c89fbb1b4442fc86b10be1aaa54ccfed1fba2a627f6c59f0b5229827c8c6ed0a623e442fc4807900e1db6437876c9fd7050406a80729fd3116c3834fe781ae01ca7f2c5550ecf01543b388269fc73f8c3b2482589da20947f1c86710113f86066807282c7050c039416182c600740b04fdf8ab214fa7eec5a314b10dfe10f837f06a53f6e093812f0a653f6618f831701d204d408e47db8fb61f8c41a43058de20c1240cc86b10313f5e41c88029e771c5c0aa85891e753f563f187da908f21644234fd3852e09da7e8cf2710e13e3638b83a71f193ce638b83ab02ae3f441a8863f1e713f461d58efe9f8f1c7c7e34fcf9f1e19727c9c5c51f253f360f4828c9f97032c058430582220c127e4c41d0bf13f1e1b286b10e5d3f16311821706953f0e0498401091d3f0623684ae9f7f11640394fbd8ece015277cc71f0cb608cc11a8ef88f9f20dc3e74fbb8a0214ca7dcc6030c4d214e42986409f6f165c39886af0aed3ed620e8ca69f670444053819c9f3b1c7c35d82c905963e742bf48738a1200a23aac75510e53ea67d488189f5b1c7c1e68fac905722044154f238e3e056c23e8f231f631c7c11a815b06d53ebe2158ef49f5b1a443a14fab814e32c2155c0e902410a9e1558069054d3ea643588849f4f11e423a80288bfb17142fe4fa58b9a1a2c215860a9f4711b43e9473f879e1cfa427c20f041217b23afc75f109e1902428c64104ea214443a87b2906719044388881109d1d6e3ad88329f4321d44164f9f810e05647cec47b00513e6e239846f00513c96792882c9f3300940af43f5810e0fd407880289f2f0e6433a825e9f2b21144424f8f8b9e174401447f990b21fe278ec59b1e391f4e33b8f608f7313fc2c185688eb3172c3388f60898717143e987d70eaa1d643d9884310a609ec2fe84c30c811d763ae87b88f6b1c4c7c745fb8bf61ed4422c86b10893e4e20e85fc9f23211c42c881a9f1f08741db82971f0f1cec7c382749f1b0adc1a747f5905622043fa4f8b82860d2a7c4c82b110221c23dbc8590f6d3e1e3db8859110d3e160f5868d03dd3e0e02381eb0d1a3d1a3b3c8570ecd3e0616386bd01da0c627bfc3eb085d3df60238601050207b27bdc0370412069c0e742f5861e0d02175c2eb0d620bd204dc03304ae026a7bcc5030af13dde07380e50d793dd615e83649ee70aec18c4f71806a1b640844f6f889e134427c4f6d8dbe0bba7b5c1a703993da617782eb0db21b7c10a86269ecf01241f8846d08593d960238225044e07b27b1c44d089e12ba7b0c71f045219727afc46d0cb93d5e1128f569ebb011c10680728203038c0804f5b87a21a441ea4f59827e06827abc68d05193d56024845300e53d4e1a38615039d3d461a483410db20bca7a7c0e305c604027a6cf49013a19dc12f4f4b819e06827a4c03301351e6e437879a9e8f082402381a703dd1fb643687ec9e8b13d40394f438fa621d43c94f418e221f442b6835110561a743af88710e4d1f4638887d10fb21d7c3ad8871106615ac2b6869b0c621c9a79fc3bf1e7b029c0cd4f3b86aa3ce6354856e9e6f06dc1c687569e6b1c6433686db0e5d3cce38986eb078a1cea798c45d00e518be317872710e21d7c3e8885b069e18f4355462f8c5e18cc355834f1e5f217c43587d49e5b03840834f138e3a3c4a3abc58f08021b3c04985c30bb620f43ab8f2b8f521fdc785863f091d3ca62ae853c9e0b140c38e8f050afe11ec2174f2791021f42792c75511053c8e35d857e9def3bdc2bf4f0b8cd63c2a790c2bd05e53c7e2e585ea9e3b19cc39947e18eba1f8278dc4570e0d3c660ab83569e2f04440cc4f158e3a140c789c4770aed3c4638e8f049e1f220c786c8750fa53c2e04982489e130ad41a74f0788b218a2782c477068b140c2bf4343868a01b41a14f038e2a13fc2c285689e030fac22686d708213bfe38a815706a521fe440887e9dfb1d6c4444efb8712024c0be4ef98afa3bde284850b00513bd62e6868d03d2182a779c3f10869188e033806d055d188631080710c45) (q (ReplayFast.packedGroup 6 0x412c7a789ef13c227ac4a786810d1e10cc4e8841d014e3b8c37b8e989dc727ac4f0841d13de171443288491fae13342318467139627942cc872d13ae159436d854b0c423b8a7a7c9e10daa1c2c3848f4f0b563d327a7c60d13d6253c2a389e10d02415c43a841d1e9b274473ec68f209503164588c8713d627844a7868113e616b41e38859110e2214441884710323e8473e89ef1e9a27842d689eb0b8a3cec06286db10ca183c4f44f4d93de3fdc4f5865f0cda19cc4f489cb0d86183c2eb840113ad39f673e894f13e627ac4588c87122f1b541e389e10b5a21644418fa1110e1c4c34085c51e76192432f86730cea272c48b821d107a118c4e8821d078e16b442c88870f6e1a0426d80a31fa53bae086810f1d3f1d3c3a94e7d929e27cc1e389e10b5a27ac42c88831f42221440c88b1190e1a043218695097603164f085ad13d61bb44558f3b0db61b544eb862113d227bc2b284fd0c1e152c74f8e7d10ea3bac1028fdb01893cee3968f198b36165c4e589d713ca1ee623287b8818b01040624f058082411a77bc3b11f653aa63898f8699af084c7a9462f8e2218ba440c5cb204d21d62e28f9090df119479d486da02a3f62435c71d1ded219e0198f4c8bd7172c2f545fb8b8a17ea432c6ed1f91218e38e8fb68f6b1a143da486180923c123abc66b0ead216e38b8f1890b31c4c814473f8e361cfa42bc71719ad214e2e28fe2909b011c7f948398e263aa21bfc71706fd0bd609a82f48f731c543dc47f182763d3a1a9c71706a5175e2e185d68bf317142fc41bb805e06ea0dec02f037906e601781b8880b00c420244038062100a203c031080d02560158094822700f408940ff805a03fa054c03b0151077601f81dc83bf00fc0ef4409806210220dfc02f037d1086020842088470104211441f8082107a212c04108491e1e43a87868ed322043b447c591021f123c8c8810f211fa642b87e88f3b215c3ce47e390ae1fc23d1c8670f451f363f187cc8f871f8c3e147af8fc61eba3ccc7e30f311e3e3f1878e903b20e440e48139072204a3fdc8390ff51e5e41c87968f1b20e43c6483d90b2214a3dec86b0f79203e435880e8fd721ac41e47dd8fba1faa414c7dd105120363ee880c8fe71f743f94837906e21323d2c8370f491e7e41b879e8ea321bc3a847e790de1f9a3a7c86d0e9d1aae43286aa90ab218c355476b90c21aaa3b4c85b0d55190642a864080ab1dac02a47638ed201523b0c76300a91d4e3b0805480171d4c00547518ea2002a829c4010cc61b3c247808b04ca06c42ed504991161cea7f6c5a70782055c1a886a90e260d4c31f86a30c721cec416c88310ea20b42b8434f8e2e0d3a1abc71706ad0d4638b835086ab1c5c1aa47278e221c9a39dc7130e7515b638a856c8ae31c542b845698e2a15a22b5c7150ad515be38a856e8bb3170c2ec45db8b86176a79bc66b1e6d020e02180829f9701147f64f9780863f2a7bec20b1ef93e0e1048f829f0b011c7c2409b81a2026a427c5cb109d3dfe0248f7e9ef308a47cb42ab808a0aaa78ec7191e390d1638e83449eeb1c747bc4f6b8e3e3dd2796c2091ed5040601a810083d7011c0f541ed808e07b20f7c04703dd07ce02381f2886301242184435809210d2217c049085d10b6024842c886701242194ef380923bca3a0c71b0e811d0e38d874283e3011c0f841cd806e07322bdc71d0af515e638e857886db1c7c1b6457f8e3a15fa2bbc71d0aed15f638e857c8e631c64398409f8066027a04ec033013906be2e881ae87ef173c1fb4107806a041a081c035020502ce02180b2816f010c05b460b8b9a182a780c0351e590476022811c82430114090411f808a047a05ac043016902be02180ae8163010c05840a180660282082c0350209046e022811a821300d408445ed8b9617b22f8c5cb0be118262e686088c0f173430346058b9a18120e5c0370395074e01b81d2839f00dc0e741d1806e0742207c039081d103601c840c882700e420944118072104220ac03908290d9638f836486cf1c7c1b343698e3e0da21b5c71f06d517be2e585ee8be7172c2f947358e321cd2399c7190e651cbe38c872e8e5b1c6439644cf8086133a646c0391e011cf6821904909a9191e32386430e79321e4f8905320a24154328864f13d62784376894f0d021a3c4e880a70b561074400860d20b218940348c8d190d41662e286d70e16151c7c8905789fa275a400c9e10e1e1c242a386af13ae13f4298881b10b22004266846308ce272c4f285950aed41563a589eea0a727c482590518e8e27ca646c3e51919413e053904d8b563ed2643c94f13c227ac21989d1016a029c20e8c868e9f1d3c00540c5818a411a646c94f13c227ac21989d1016a029c20e8c8ca0971c6c39e5049815e00842185047887613aa822c971052e24f2821c4dd09b60fc421850418862173c1f986bca07f2f1465b81671a7d40f632b8235046640ee35e90398a0a141c01450379c8e394c17e8d649dfb38141f28dfc90071c4c34184c90e763bf440144cf819a133c04150358d5a1c1a041c083016140ce11783c9051d40c636b85cb0bda1c24109901ca05f16bc2d68a58a05b19940db824495032a04815c0490a8540a634086e70e75409e2e88657039e098280cc3e51c193c6e19d90188bd71b5c78d85eaa04b14fc811c6af0e15) (ReplayFast.packedGroup 6 0x1b6c3964ee788a2114c3834ee18cbe19844f485eb8c3a17aa76dc66d20c13a862009028916301fc05747458daa415422f870a818b0314458884313d61d144f08f87116227bc39e89eb018a22c442187451cfa278442189ef13d62744219841d1dce1bd477081430ac93a660538ca68e8b27bc76d8e9913e616bc2d387451d42274274cd04b1cfa19444e885a513ca140c74c4edb93de1cf44f785f90e821d2c4f88fdb13ae3c7479a89cb13d2105430784011db53f6e1a18f3b872e0f42458c8b11e763e1c4f04f3b818a156483b8e7d13e6169c4f285031e2214fc781c0e91d8b04d408d48b1818a27ac458907113c23c0c4f98ec50e8e27c438c86d51e76279423b8fb50b2e132c4eb86bb0a121cb44e59041081a190c33684d513d213cc2008f591c493cee3a389f10daa19f43768fda9d8b27ac8388f0313e619f44f086ed13a210cc20e874713e21b541dc873b1d8a221c442888307aa402c40c8fa11e76416c32489e510c6165c1ad857aa0b7140423384cd0a6a060c82d4f039e062782838c0c513d6156483b8e7d13e619f48385077950204d408d8fd79fa600942174f0393d639f42fc89d10866253c20e80a7194e02d40648e289093086c3124843843618a240ec21706811e9633f85c50dda107426388650c1a14043d289f10daa1c1c2a3853113ae205c7d08fe28f4b22ac45781dd83ba275a263c4670a02210c4248fa11fae20742b884cd030614d20eec41d0cfe119c28087150dda17143658f03106220bc80588471032217c26684c710ca17f429880a7014a11240fe81a50a9a1d8c3d281dca0eb20644175073845e0d92838c9eb0dce1d1c1dc89f10e761b5444187071f42086c82e8624a0db01fc05b4ea193e227942cb8f14818b03148368fb6922f198c48b4e9d8df21bd4750480390063a72814c58320521ee2837c1c905d93ede73e873d13dd323e4418fa10f7103160628c8f13a2019c2d285ab0b5e27944f089f30a06156c825853f0ca204cc2bb85bf0b2a13e2647c0c500da3edc31489ef00ce21844e88c8f129d41b60628fb780da158c7db4f899f121c9a835c6690e4d41a61dc873aa0cf0fe420089e90cda3c7a832c6d905dd418e089877d0ea5418636d8f1e991f02d40538c8f0dee32d282fc06d0abe3ede3878fb70e15417636d866d1e75416e2808571107211942c089cb20b319cc396505780fe02c2422c6490e59031642289ef018a21862fc873c908b03142fc89f3108a16b42d389e110c22792422c9eb018a17e44f986e70cfa415c4f883b9108a1cea82bd057018921862ac90251fa6046c0748860a0af17e48284ff389de11b426a4fe38b0e411a7edc3b90a021cec4418fa11e7619cc4e58f4d88ca16242b445f98d22412a265c6730b321cb2062c0c5099617e44e88e7d13e616b42d389e113ca11dc7a64e998aee165c74c4f1984463c622fcc5a50b5616bc4f289e113e6412c3288f4c899717e44f7873d1cfa132a7dac4770b2e15da78cc3810e4e3f441a9473d8e9227ca265c0c51ea627ac4a789d1014e17e44f78c8f0dee32d431084cb13c210cc7da44cb93d6253c34080c509c2029c26589f320963c6432889d713e23d3439e89e49ea7033405a4f4d8a0615dc2bf85b11fb51cf6233873d1e053bc6805883090b319cc39748038dee3bc22fcc9eb129e200c4f885f913e60f1c42c8845910e220c7fb8fa11ea6275a401c0c509c227ac4a788b1115a17e44f983c710b2221c7fb84cb13a213cc27780731396199c4eb86cb0b1a187c4f484150802175c76b860d0b621c3a30fc6d70c3e1c22400c4650ad1132e1e38859110e402c3738681014e200c265846108ce118c20e89e51396278428187ff8b2a15da2fcc0c5129e27ac7f18f4d13c21bb438d84e10d02029c20e84cb0ffe21142fc860d10023a0e328904a8e7b20c480584c8818b031439e8e832096194434789d10b4a279428185771fc6165c4f78e998e9627c2741c73d129e27ac7f989f11e3227a47418f3d20aa27bc307904b0d1e27440538e991969415636a87089e7b08643124e83929e031439e8ff313e23c644f489eb1fc627bc310860f1d420f947414f198cda1b6c39685971e32412c3a089e5106a1a3c1d2814f0f323cf44e8504789fe410e23385689fe71d2c7f950298a36409e407882ea02b140c2bf86bd0a8a03bc7e54ff3818a1cf44f78fe38ab2412c7e990250d1e10bc012811a8e7b03144f9873d0b4e16bc4f289d108ee140c2bb857f0b2e27c43a289ef0ab23f6e29f8fd981d2046a39ec73d01893f4e2a1853d0a0e046a7e4c5030aed1cf64f98fb3129e27cc1e389eb10b2220c3aa8fa1110e3fdc4eb8f530e7a27c27dbc6d70c493d4e36a8f3b0e12197c33686730c1a27a44e58f4f8d9e245e20085d68e7b275c36585590e161b6436b8591130227a41c886610e4d0316062873d1e9e031439e8f5313e227ac4f989171f671d244f74917929e27cc36a83c710b2220c7d089170c863cea39ec9e1116216b42d585a113e627444f2868f208611dc065873c9f23088c1ab4f5393c23d4c7c3c5ad0b563d344f94f53818a41447a7c9e1129e27ac825868f0866274420e80a7194e3a6606580b4990f087441e44d78ca2135a062c9e11162321c0628f4f1d3216844f285970aca16e274cc0c50c8e3a62771c3eb08613a664588c87018a))) (q (q (ReplayFast.packedGroup 6 0x17840e751638e0a18a28b0c6030c49457e0718102a2bb0c2c35e515b8bc610428acc0790139455e2ef8c8d0c554556042815ea2a70fac77186150821381e03384f8815301d40544dff9c0e0f946ff51518bbe10428a7c077018e02c28a6c6b90635452e23b857e9f7f084c0e647f380723efa003cfbd00aa1e043f98113000e107a8a4c5030a7d451e28686bca28b3cbc42b44e982760b841a544e389c601342744837861a0a1c1ec480b906e202a3b1c79f0ec5450e187811ea28340e429f49eb8d9a27aa771c44d1dc544fe0d181b8a27b0efc1118f3f1e860d4a40ac1810f1e205289dc229226643d2872c71f21c944e609e8108a26f08a41b45135951e29144de8acb1e6e24fa899c6b106d544c60498180a2030b0c880512f85960daa896c0cf014144ae099811ea253032405a51278d1644960f3860aa2471a2c32e47c58f8a1eea890c07f02bd447e1e386850e7544661c29118a23b1ef4169511b8dba0e5c15e872f0c960daa88cc7bd222f1b4c88ac3230566444e07e82d2a1df0ec487751118566426a887c2c3063144364d58f37126142b636590aca2170e4c83551098d1e43aa835c6cb20d543a616183cb21d243aa883c6632189441615a837106a1440e03382aca2030f24117836ca1ff119424750fd81fa148a410c8210aa143ee4158784996b2a3c65a89bca1f303c4286802102bd43be08886f121dd43de36a8706a1eb19d41cc872e900f030c2768807012943ce074811ca1e30e144dd50ef86460acc18050ed876a087413b5065866e4192875c3cb0e8543a6329836ca1cf19d439750e585861af278cc5471e31434e36c90d2a1bb1b4c86e4ea98d0a3aa286ed0dd1341438e345842b0c09438622f862aa1bf06dc36885d8a1bb1b3c4d850db8566217a86cc63f06ad419615d9064a1af1b74397473f8d221cfa86ac6d50e15434e19b870aa1a318cc39350cf844a0a3a866c6df0d79432e112865ca19306dc168509f8cce427a863c4ff0ad5431620085daa187072417950c186421c2a85fc35d0d79428e15b83bb214542f60ed8304a1771d74320506f8dbe41ba81ed03d06d542e6277846d20c31a2c83050b78dae3b8284ec6cd0cd2427285ac1db14cd42ce37786e5159d42c633e909b110a3cca82ec6cd20b93fb61c087d11fd942be3418f32a15b199c39350ab8a9614ca854c111083a14d2853c6ef0de22a8a852c1310235428e41a875b1faa222442d86391e6542860e485eca13f19a448f509d871e1c9a84dc5c50dde217a84cc3bb143d321e3438c86a12f119c2328a2484ef029c34382768d831b043658a8aa12b21f439350938cb6098a848c50109fe29d2847c467014e1a1c264508d856e0d42845c137023d42260cd90878f3220d23e1c7c313760de450e47c387220e044c446ab8f861aaa842c20d03e1420e35887430ca60d92840d08107220e3449e508193760e4c4874fcf82b605641b18fcea0ff04fc1a4507d829a0d4283dc2bd05dd41e670c8e1f1b4641a61ad8160a0cf1af41648f9ea0a304cc08d4fdb89fa3f6a814c1c90ce217ca80ac66f08213f8e1b9821f06a53ece349865c9f530d6c1ea4f6b84520d924f4c2bd0d7927961b5822f07b127861148f6a93a301ec7a44697827e01ca062c69713a203123ffc4710ffd27467db89f320a23ea234bc0c51f6e27cc34b85a70b5e16b44f289d113c21c7480a4697818a3edc4f9907913e21a5c7d949cb8b1215b234bc861139603143d2869713ca165c396866d13d210544eb8f298802163c76b46979fc61a2c4eb8861139613fc3dc8831105e3fdc40c8f290e0e419c30285470ab2105c81489e10d2e14c27f1cfb713e627444eb868310c2272c7f184ff10621d6c7fb88891e521c1c833854720521a5c8345079818a41467db9050a0ef13bc2ca85bca0e31e340be506188561352794c6151e52198c4f4501588ee1734281842b202a14f282dc3ef08193ede344904a9f5327c436a8fb29e9f3ea429945d79fee175a794c60d0c2a3d3c4f44f198c1a1c1a770c615129d32d607e817a929f181430486430d1a213c4a781ea93d703f41c885230e4e204c43d4981819a0a3a4a7c1a70bd922be1f5842c9157053478c48618b3641623d2c5610c321c1a39ec7db1fd9109e10781ea83bb140c21385570a79031606289ef0e7a39f40ee40c583ba1e9406241dd83ba031403789d110c216ac2d789e113e6140c2ab904b0ca2416a430c9eb13a2031445789e1083a22ac4f7886113a201ac4a780b5014e329c2288980915727ac4e888af13c2107406281dd00d6158445589f30e8e27c42cb85b90b7611747ac870e995f03f468f48ab818a15844e8806f00d617e44a780b5014e22ac65348af915e32bc4f748af818a155c0ee850300de01ac79488ab889e131a0eec9e503ba3edc06289e503ba1e96278806f00d61584263c1a10b7d07764f588ab115e27442d287a513de32d44f084c703ba27c265ac9d10f4a27bc2d28caf8e7a03142ab89d100de01ac2fc894f016a3f4c053898188a632bc37a8cb48f4b27ac4c089e10b4a1e924c0c0c50ac216940378fd313ae113c22985b90e0e160435f86d90daa411c4c089f10eb63b8443d905d87221c9a82dc53f1fb215fa432c4030fba0152263c41d0cfe1bb42e28501098e219430789e920ba20bc40c89d71fb7152c2984f878cda) (ReplayFast.packedGroup 6 0xb9416d86bca487019c034830705b20d02920c105247f3dc47bb486580820fa4432523d85b6073a91dc2e70d7948e62798a36a46f1a2c303407b80f601f432e515b88b2456a8f0c20923c148d61f485f70841025603a8485012948ce09b90f2a463031c7a4522f8066033c039485786e20ea442b44a587361292517c3ef082528ae51785910b16164c515522d886e01ac3f2840309020272125c23d0129090e12186330495489e2f08f7aa42f03a47e55213827a040a904c01f015d3fa60fb81a303793cc610d82130bd9000e3f18fbd0006107a5c8c0d91e612d8e01884431f792d26173920c966f1b7436d81ce932319d435689910e5d2cd612f826501a2027258ec31103dd2c060638077015d2bee01b803304c92bce09880e102051d8e3b181be95df17dc5bd428381960a0a542c30d219d26ce00a8057013926464c88a85028626cc1cd864d0caa195c2e585cd0b9e1ab433a872d10c2165c2d8841320962bcc53b8a7f0696016c0319209013a01dc26d842f166a2cc459d85cb16022bec25e84c115dd2c0655785a715952bce91285cb0b9e104c32686550b9a15842ac8705086213545908b3f16622cec59a8af316652bee512840114a12bce2ea84bd14c92a164d98991150a1ab438385cb0b9a16fc572cfe910912a7e3fc848c950b0e6c4c8920d0b96173c3568861082626cc912922716422cdc59f8b3115ea175437a8517150929fe0348067069529de0378071069526ce33a839b11023d644c8c6ad0cea26cc4c889a78b661cb24c8c9910cea1ab44d98a771722485c1cc839b0e5a21842cb89a694ef16d43964991a42e26cc1cc839b0c9a172c2e786ad0cea1cb4430870b0b2e104c915904b134e2bec5c383e516c6095c1298ae51692121416789930e9226424d3c1610c9a412c91585cb0b9e104c356870b11022c044d386f914ee29fc549c133034129fe57985171619220602f888094ef29fc2d38a92934f1ab438586b7021614fc29586f90b96173c2098a77153e269c9098a3296032e2c5808b1d0df2145c53f8155140948ae09c8108a4430d440bd878d0fb1485e4d985cb0b9e1ab433a872d10c216cc209870b16da48845b78a8b158e100452049b393662ca28ffc0e3020d2ac605d8fbc936748ac90b83990736172c2e885cf0d5a19d437b872d10c21c242cb841313660424083806d01c6073c2e58b2116622c442ea8a1702aa2ac24d9c5cb0b9e104c37b91fd04a62c8459891ff0baa26ca915cb3f242f483c3a2845908be01bc1cd921702122cdc57a91ff0df248544d1522988aa4842913c5cb0b9a086c313806f069548962e585d12409488e79387baa443172c2e68620a43f007404e521d8baa2cc25cac7e90f012dbe5ca86f50dee2dba5cacb750df22e5290dc355243318fc2b752178b96174410a81cea42b2cc428b8b36a42703f42008af8a423172c2e78410a41f172c2e688491e7a47f2582c2fd1609483609d8108a417172c2e6805d00b61892904c14300e6085c1098260a40f07b418d428385060ab27f4c6ad08ba3fa2773c6ad1dcd481610981cea4071b442ea82d0a403172c2e68848a3ff2ca459082cf15e947f659483e5164947ee10d8340a3f3172c2e691f780de01b4312488180d203540678880a3eb20d47ea8350a3e71b6c39a51f18d1e1d0a850c6df21413ee62298fb890430d041a582f70de6208408947678ece153a8f7c6430c960a3a8f6c43d07d2145c21185510fc6209a8f5c6711e3d3ee61078fb8a3d30fac20851e788ee136a8f2c20d03dd478e3018706a3c3069c0e551df859208cc1b244278c16109c30251dd8be6085478f51db9846390c11e8e68a3b331d46ad818f1c3d475e06488b0a3ab11c42ca857a9f3b1aec7ce51d38cb608cc11a886aa3a314042b851cf8426074a8e6c6d521e9435e1cb90d6a39704cc08e51c98856438c8e185450c163f2c107802303d5471e09a811e9f3b15fc23e8f9ca38b140c29e44d989b214d28e1c42b0a7947063388262a37f0b047bb82f2a37b0b0c1b2475f8ebe1e9a8ddc5590e1546e682d840d07d614f28dbcff710611fee3fd8840a36b08540e951b388b210528d8c67b209546be30a870ca35b1c6c8d5c2bb0d7946a60d381ea9f8313bc7e051a7878a3c5a8d2c2bd1e420bb409d81029ee70cdc7b950a18ce242828d1d1a3026e04747e58539062646828d1c0eb01da46828b5d16b0819468637f86bc822b008c00e81152281467e7bb9188a33b10c42168f672245466e07680eb0d79466603b80c71e9202748a780af232f11b43499178a32b1a3414551938046007c0648133015e078c08d5191819206828c7c51701be03fa8c6c6430ca212ca25cc60b0c4912b625c86490961126625684990cb9462e164823306d5462609c8102a30f19c42f64f5f882210343378f5ea30b00ac0618752a307192c32d84b4a2c7117c8b141b5836a101a26ec6df0be5100e28b83e90805135e26b84dca303117422d807100de0d248bfc3410db21c1a881c06d220545f6156821704321c3a8bdc6430ca212d28bcc677219510fe21f8764a2ef0aec18b51758d1a07a430344a58cea1b7439a4495892a129432e5173840200bc01e81271f7945c610d845f0e0a18aa8b7c12d01be14b4089516d89a602ca8b5c4ef085945a607786bca2cf06ac0e742e9842a008c7bb82e922cb)) (q (ReplayFast.packedGroup 6 0x73c8b285d3009e07bc0f682c70662125c8d08628892f026472981fb1c8e03b46b28b5b16ba03c47c08db1050e335a198c1f50132394c0fd8e47004607bc17b82071cd603b46b28053003a005c00780251cca039c730914124ed039e28b83e922de2e54203404f804a026472982011c72081c735915b1cbe33ec0fd8e4701da359402785f50c0639840738e6503fa14b419891ec81cf026472982011c72081c735802303ea06d40e7861501ce159419ac1411bf9039e04c8e53040e39ac1008e39004607d40e785dd22ca072c0fd8e47003a005c0078b5b16ba40e407382631bfa07de0a0922e836b026472982071cd607d416082ef0db21b7c31540e7804608940f582c70d79026619a80ed1aca07d401280991cc206d416682c103ee039c67d849705e6456c72f81fd1cca050c2a7c7050691125e0738cfb03ee06d416680991cc203b46b280250dbe49f472f81fd22e23992073c1b505822d6c5ae80e7247507f62968053009e463c28b877b1052153a0fbc099066a008c83f41d9803a3d220dac099066a07d4011802516b62d7493a81b51cd6080c0fe8e391c8e072c0e791eb03de07ac7c286711dc208941a382630cba01bc24b840c836b49d404c8e61066a03b46b2805303ea008c0128b5b16ba1fbc732852d036a174c93c81ef1c8e07dc71c915b1cbe0fa47bb8cfb0a2e101c3f287ed0efa108c0ec916ea4f30cd47708342836b03b46b281f5004600945ad8b5d039e38e40fb8e4703de17d47bb8cfb036a49fa3f7c1430e0a0d1a0dac3e900a614b421187ef0eea1f9c0da527581320cd4011907f0e020d0a83fc1f51cd607f472381ef10433e14302409983ea008c83f88211cd6080c71c80990dae1b640e7409983ea0cd401188211cd607f472381eb040638e430e8b5b16ba3ddc93a81cb039e47ac3388225089a49941318099249149d667d907f03ea0cd401188211cd607f472381eb040638e430e86f301da35940128b5b16ba0b3416d850701e236c493c8e6508a249d293cc0ed1aca014c0279279089a397c28b918f0ef620a42aa527981da35940fa802524eb492421680ab19af060c64248218c3a41fc379833501da3594029804f03ea003c011802516b62d7422987010e0a46fc7bb8e651c8e33ec0fb8e3922b6397c28b927519ae0b348c7877b105220842a8527581da007400b800f004600948a08430a37f180c0f7507f866a07d483f8dfc904303b47a88d648fc707ac7234335803a005c0078023004a2d6c5ae82c7066a38e40fb82031c8e39ac3f1860308a649dc81c86bd0e02210a3f1c3351c7207dc723830d1cba080c73582c701da3594029804f03ea03745ad8b5d1cc21f8c19d83370e021c147bb8e6519f614b4410851724ea397a3f1ce61066a38e41018e6b058e0bdc0768d6500a6013c0fa80dd003a005c0078023004a2d6c5ae91bf0286117c93885272072044c35e878122a21f8c72f83e9084617d431390cd249546fe7308e6501ba03b46b282f7009e14b4089877f0fce1dd419a8e3903ee391c1868e5d040639ac16391bf24ea397c1f49279036b014c027918f0a2e06d293ac0ed1aca00945ad8b5d08b210442ef92750d7946fe19a8e39040639ac0768d65009e00945ad8b5d059a46fc36f82e719f6463c93fce5f24fb1164208527ba2b6397a93cd20d19f549de229843096931bd42a8433596ba2d6c163833524ee1af401181f505b6073c36b82f701da359402780dd1f163994935802303ea073c2f48e5f0f0620a40768d6500a6013c5a48cfb0a2e39a4295854ea4ef39ac0fe8e47061a39740768d6524eb03c40c28db0a3d7072c8f581cea4e7059c60180cf080712a404e4335866a100a938c1430e0a49ca19acb5b16ba0ba467d82f7004a0b3416d8337066a141c8ad8e5f24e23994939c45f0ac949c60768d65009e03748c787730efa49ae0898f518a5639a2201cb5b16ba0ba467d82c703ea008c0e785e10bc61af472f85070806187609f8dfc880703b46b28053009e07d406e802506961854382861d1cca10c428b8e610a5a2082076c1f516b62d747a880ed1ca60c4472381fd03ee39ac9338e3881db03b45ad8b5d03f608041038e471c72100c7354f5183ea49ac72981351ea20d02937c48124db033c04e526b840e39ac0fa802303f6391c0f786031cc200941008e3916b62d748cd922722b6397c1f482cd0bea038467d8053009e03749358e650a2e03fc3b987ed084614a4734526b840238e41038e6b16b62d740fa81fb1c8e466c91386d90bc24382201d227233503b60708f5101d60bbc36f80ed1cd61b641668cfb03ea100c3154f5181da39ac0fa8b5b16ba3d441888e4724ce07dc71c4f51826a03b473580e101d607d45ad8b5d24ce3d42934c0cf1e9103b60768b5b16ba080c1038e3905b6394a3f4c0b11909100e029804f01ba0074035845308ba117c22c8e611cc6399472f851701fe1ddc3f484030902121404e8c02a4cf03b4011919b05b64592866c2bb219949961f5844d0819498e21d841ea4c3086c039525f8322321292ed19b0239496e228842ca4b34664642525794fe3bf292ac077018e0272929c49f01394946070811ca49f0c1c35e524d842a3d52925c21b0695484e03c8866887f038c9094041808210fa924c00f002e01ca923c00d002a01ca91fd23f020549167bb810285b7) (ReplayFast.packedGroup 6 0xb9471c85d5080e1f9c4118b48837333ec00e81b91cc6494c60181750b6a399a0dcc08f1cd60144732804b19f600f4225802d009e00740dc85131cce100c60180c31f7a209c37a8552836b35940478e6b00a23994225804b19f6013c0da844f089a398c72f85171ea206e20dfc409059a174c2ea81cf1c7106e601e802d16b62d743b380c303f906d66b281b51cd20144732804b01ba005c007852b030e06440c981131bfa36c46428e5d019222c414381b900e506d601e808f1cd60144732844b009633ec016804f002e003c3c087831f7a20a405c80731cd214ac2258dfd0aa604fc37d8e5280a337f473481bf1cc206d46b2803d011e39ac0288e63089205040258cfb005a013c5ad8b5d0a5e12f40fb84571cbe0fa420f87ed0ea646140fec0bf05d107de00b800f00e6032492f41bf836a35940a08017001e114403980c9190a064473441b599f603a46d8816b068d012e67d81251aca03a46d8804b02ce300a028c45b0669012e67d81251aca04ac729812d1cca37f402580510246023c735801d002e008c917845108ae116c7308e5f1cc606d493781bf0fda201427341bf87d248d42108e470bea2c720dcc133027e40da077c0f122d102660a1924a811f33ec0478dfd0372300c0b381751b62399c07480f101de35940df8099004a2d6c5ae85171cbe10442ef86bc8373007400b80cf013a03b473285170a26397c2548e6681db117c0fb408f9bfa33ec0fe83251aca03b471c8423180605d4733808f249206e40dfc5b31cc906e606b8e630172049401e802d009e03742238fbd0eee209c07f82cd059e394c2aa86f314fd023e67d80ed03fa0c946b28423180605d47338125007a38e4016804f01ba008c0a0813f1cca394c16780ff0eee1de43ce87cf011e06e40df913f0012174c72382671cc246fc7dc82f70de60cca133c43d0661023e027808f1f7a111c2da8e6284bb097432582668847049471c804f01ba007400b8023245e033c7a48141027e219c11b8e651ca6089416780ff0ee61ddc3be879d227e391c0f58f6505ee180c8b78e60864b005c0748db102ce37f46018133245d07f6035843708a6117422f84591cc2398c7328e5f025a02640fe8d648133117c73284591cbe114c73083e908ba398c21b806b003a14b404c87ed24c612ec25f87e883fb00b4027801d16b62d740748db102ce300c8cc809d190a120424b40ed99f600b4027801d002e2d6c5ae80ed1aca03a46d881fd1bfa04cc192842302ce05ac6018e67245e033c8cc809d094649cc2298c850902398c72f8e61092f02fc4324423804a456c72f85170a3239941a3c5b31ccd0c965ad8b5d0256499c72942e9a4b2300a0fec0ed1aca009421b83251cc207f472f84430882399473181370a764924279842c81db03b4730845303fa397c1748443088239947318dfd066b050406b924885d303b473081fd1cbe114c67d8125007a00b402780170046108c19a806701721d943b782e91bfa48bc06b80c91806398c6428095046e072c0e682c11ed90ba600e8017001e008c5ad8b5d0e0a0ba493882f720720b6c1a34335801e0cd47aa442381da39840fe8e5f08a633ec0118e650a2e18742e984970396108c729854f0bba174c28b8453024a00f4016804f01ba00740128b5b16ba1dd420487e50fce1f743be88230ec21dec8c7877f049e02748ce852702260c9c2a8477f9806098c06180bb044a398c8b68c848eeb114c01e804f003a120404e8c03090a398c27c84d31cd2321429580bb0ecd153e28b8125007a00b40278017017201543ee87750811108e2e98453024a00f4016804f002e153c02a87dd0812108c3bacdfd00ce48bc06b8c03090a398a211c00f0845125e30e85e119f603b473081fd1cbe049401e802d009e003c16682c1231e0bbc3bb84971f7918760768e6103fa397c2298cfb024a00f4085802d009e037401181cf059a0b048c787730eee1df47de854f1ed2180c81b926a8a9f003c24bc0b9084718747aa40ed99f6009419280ed1cca49ec172c52d024a00f4016804f003a008c1f485170662463c16681cf0ba6101c3f287e70fda0b943b043318a5a00f4027801d0ee61ddc3f68fbd05cb107c05c84bb014a1fa2076c32501da33ec0118b5b16ba117c0fe8e5f08460cc40e782c105ca0bbc36c862a8847005c00780b9066a01ca198c5d307d20bdc092803d021600b402780230ea601543f687dd080a1204198842303de153c81b442388be17d430a84230a4e1592198c45f05ee042c03381431ca640dc17d81ef03d639742fa82870842321425d84bf09f2398a192c43903fa397a076ccfb024a00b40768e65064a14bc734432585d2117c01e804f01ba005c00781130f023ef405c807302823bf2174c45f007a013c06e8143249249c405c852720c50b96160801d002e003c011927105ca40ea0fec02522b503b6011802524f645bc3bf8775024a039c8c785d3059a073a04cc125007a013c00e845d08b2398c72f9185245a300a027c02303ea014c0768d650132394c10082071c7239ac027845308be11647308e651cbe0ba467d81fd059a0c940e785d301cd0ba604c8e53040e39ac1008e3916b62d7417441b5897a39a2027c0991ca6081c73582011c722d6c5ae82e90132394c1038e6b040238e40fd8e4703ea008c0128b5b16ba33ec8ad8e5f036a)))) (q (q (q (ReplayFast.packedGroup 6 0x343a7dec0fd137921ce38f836d0d7a03bc0ad88729f2f0a2c7cb829283c7078c1444fb9a3ba18a478f4fb19ed201c422c8fb0909f213c0f64fb1839617b27c2c4ad096a00e47cd4f838e2a13fc42e4f8180da083408182f09eff032c1574f6da3a63e741b64f698be647740e545fd908e17f273dc2c32202140c0ad850910da078c014486f9cf6340c28b8e708c831194320883d1faa20c44374f679ac23d427b2c75b0ad93d7e83887d89eab01e404f4f51857a3d440718f211f7e0bba7a8c2bd234a0734036821302060bba7a2c7b70f953b863438297043a3b822ecc6610d921762796c2bd1f6205642818f8f0ee53bde284847b0aed3bae27b8f449dc3119c85d82769d4335848c54e9d843618aa735ca0302aa29f2731c675124d39861c18297043a40b272fd0eb0ca60cc2723c229237938e677a91751afb114c21644038d0a16bc05384030e7535d628187fe9ac3007c011815e90c71ccc32488629abf007c1138b3497ef024c1c68bf69a8719d41148fc699af169c53e4bcb856a0de483e4b95807a3baa000c03d00012e4638f903c96bb1c7c7e74b5b8e2642c25a4c04920812c762d58ef681cf10f407344b18b5a12c2584c5ad234d045603081149537086c8b14a63889e455a52dc6cf1d41200e74e880293d301bc82f4775808a1dd22a7c5990a9d092e060824a812b02fc04a48af88b2454a440c5a7214521d610a916490cb084c91e41318262494242bc6451101214e19b9176909b0e6489d47f18b22442a3f7c13522851fb62d790ae8fd31b9c42947e584162132063c0350fe1001e063800680ef01dc91847e3841246a23eec13922bd1f3e22691e88f43115c908479d8dbe40a23bfc44d115d1df60d38f828ef711347bf4617806e3cb2198c3cb23790b0616083308bcf1f643ad856e8bbf169484745379e4a1cea268c0a70d0e0f1c2d7873b110e1edc805827b0c7e13320b1c21702c512ae22e82190c55127642e87c705fd0b9e09d810905ce4912248c0d3014102be1b8877a800f01dc8a780038d2602ba000c007000600043c08112886f1b5c2f642dd8c92136a0dec5590a8506d606883328103032c458405380a635c42208d75088602020d1c0d309464562076c6430ca6097a029c0531ae610ec6ba843d010335dc2db8d4e80a7014c0408d4301da2f2c932849b02de35e2076c49f24c9037610c8b908103037465d843700a62c1c584808101da35dc2258d7d086e2c2458391e90bbe467c6a740ed81c60fac0248039027a10348f4916b020a124424e85370dbe17b435e80ed057e1df432e40dd80a603745e59265093605d46bc40ed8bfe134421740dd80a601e4069925280a749941f584371aea111c6bb84491afa45445848b0700a60b7465d4053886e47a42e981b5095612041f58d75088e35dc2248d7d22a202046af804900a6353c076884f1e62185c6b08d6d085e068c16784bb037a03743d041b59aea06d42238d770b66353a16ec13d248906d61f584371aea111c6bb84491afa4544024803916122c1c8bd9183084206d423985370d7a0b7409e8f77020a0cc615f802885bb35e43e78bca81bb2034271408187d602046ba844922b635f2040c77f17960fac0248039086e2c2458385e724ca126c6bc849123d2456c2f48d7d089635dc3ce88af1efe14dc35e81ab010200a47bb87ce81032c2458380dd18aa020432e868d1ea503765838b091afa112c6bb85370d7a06ac6bc8bcb086e028c198808501ba0b7413180d90ab6491a06ecf310422037216ec1ab03960b743e7c17519750cc619880890ca608c430391e1041243340f5479d87d635ec21b91e90bd2012401c8b09160e13442698f5f18aa06a43e78029010a1e723e7cb09160e03bc3cec18b1a85179e24e85e7081d1dfe1f58437081a456c24f8d7d089235d23bec08500511dee15a885724460b4a3bcc86b02b200a23bac1331fcd1dce38f89e88ee3118c245476f8daa21823a9c543201a14f230ec44f085d15562aa8a5b0b4a2a6a2aac5ab0b42298a148c13903410a2614886530511154630a91748a9f11c433985770d5e1cd2273c66d23e512c68d38799092f222c7994325864a12ba212c1c3035d108e80a84b4884312c425a866f23d1107e16190728807100c0cd44098192415a201c79711110d1e3588318866b033c199c0791e910cc604b822b01110c9633b8f4909590ba6357870685cb06dc71c4267883a183c43a41fd826a0c3c08d41f79f7a209c2a941bf89ae3b8c9328f670d16136a0ddc40d24ca0fb426a41b5915e0fac7af40dd8b6e3bf2047c42d246e10c2004c009037501066fe804100a301b4027c0690341012e24a809c808301040708d6501c636c40c38e688083007467d804101d236c46fe80511cca012c28b8e5f0a2649cc733404b9bfa06d402080e91b62023c73580511cca112c0258cfb005a013c06e801d00462d6c5ae832502ce05ac0358c031cce49b48cc84030902321472f803b1f7a1d843bb87e7037e03fa0dcc4d3016106d60208cfb064a01bc05c81a11bf902a622784d3085901066b2803d011e39ac0288e650896012c67d802d009e037401181b51cc214b46fe81f71cbe06e405c80cf0192035c02087531806321473187710fda1df425f80a9084a044c13485f705ee1f8a0fbc0511cca14b40478e6b0896012c67d851707d2) (ReplayFast.packedGroup 6 0x1b7c26e4e9b8b0e3a6c83a530b8f8a0bfa984c22326014c1e34990caa60b173492852c9a5921cb2981c32705a703f41bc82d2a34f0adc38a815725fa41d68d39074a6030d3c7e8cfd10e4d4b8e3f8814f25d221c285dc6c52175469615e82f301c6469288ec42907ed428688e8876929f3c7c932894e9e0f1e748c790a103923c1c010806904324b8a97fc02302b94a3607e8bbe9037466c09045fd8bfa206a90cc59107024a3283ad21906ad3eee08885a1029e3eec83a856a907b118c41e4f2fa42e151231dc63f0c763cbc42d52fd87760adc0ab8e9aa5f701e49364cef836e0e3467752f9909e0c6a813c50321c9323e2d38c8f223d15a628f90270ad14bde36e8730a5eb1d0c3288fc89dff055c2c28eff0fb23f543ad887d25e71c9c3188fc6a5e3194c13152ef81fa4bba162c6bb058a11ec2bf52ef90ee203c28f440b88160fda976c41f232e0e8a975c671039d4ba641590c6a47b032405842c5858a48f2973c32f25cb03f405752e3813a09721f6c3ed145e15fa1cdc6dd0cea0e6c397526b829a49aa970c7c125bf1e340c052dd8ca20d122bec09f1eaa01f42be52db8e823d6c82552d99fa20dfa40fc7cd103d20ce2e2867f106513764f284dca5af3a0c7e445238d52148a96ac87f0f4d4b4e01b803505e54b46323872e884f10ac3458426a59f0e5c88d86dd1ecf3cd487a8f66a1db0a5c87648518b8a1a040ed8850a59b051c71a47db87561f6a823c5a3208d46a61ba86c509fe05548d444cb88e2132a951c7171e1a4a8a821c5cb0db64392792cf2520854b2e0a68d988b33114c2a144cb8b32132c964c6af0aed4b1e0ad81591f1d4b161e58740a353161c8d45223a4462f2a89ec14d22794a9e953836ca5870d7c32e52a3a5462172960c3ab06a54afe23684b2a477115420a522d86ea161c0aa84ff0d8a0ad491d922ca4cf05346cb51a98e2e1b941d382b72352499a95ec17317a54aee3d78834866308a419846058d121812865c6751322432a95cc4570829497e92f8d64a56f1b6c33685f2a56b087c1b983ab0bcd279601c80370be513764f284dca56718348714a5b89fe296a85dc4fd217542ae27e90aaa563069c13052af88e212d2956c1190a0e03ca8bac21d052e45d2955c58d0b0a28e20bec14d02f94aa632a86bca51b0adc365928c8897112c0fb52a784520e8a952c1550add4a8e31e86a7069d4a3627e928ca54315648a4436986da0da415e83a2880b1754202529f8b0a431a7e3c5851f8d4a7636b8f688ecb11243b2529b8d5e15f294cc16717e14a5e0888d788ee310043b852958d26136a949c44303ed4a46358870ca51f060c658528d8de218ba945cf2710560ddc2c28f38a513011c024860aa50f196c13052858b0a4a0e2d29046a503252414b890e9abb13fc6ae527f8dbe1dca93dc14f02f549e601680310a4517be33785eea4eb05fc16b87bd0f1149ce4c383431a1e48ac705521f80ce487a7bbcf77020d49c623b857a8fb7055c71a87db220949be40987c0a4d70ea41118352a45b0cbc9165267874e4232931c10719f549662008acc8ff71fec92452538a36204c42a52518a061af2924c58321fd491e013840b1ed148f61638028a47747b43dd52358c7e0d52918c69308ee1972916c2b52225486e0aa8e34a3e707a418d51ed90563c9c90d51e980ee0a34186828ea3bb1a4c26a51bf80de01b431547ad9c6a43ec0bf4247848e05f43c687aca3533a6c8d3c7d50ade18ec42f51859b8647fc6874b358392463c0108b348f3f152c554400b8f3e002a85dc54b0a3d3a6e38b882f106a217c7ea863d06ad3a5622b840c9c6b160c85d4d0b9d2a342c74d4d5d88ce15ba63bce3518ee06446ae514388da450a116c22d03ca06ba2f6c037006609722f3c4ff02ae160c23285e71dfd137626e91850bd94686010802502b946561f79184a1571b8c855518f8f3a42848c2c4590819430e36f90c2a1b71b9486d517794fe3d62866c5c5219945d6049866b048d45be05385a5033536ce67e8db302ce301241ec66b107931c66ab819118e145b66368d4f032238628b5c0e903f945a60b981751c2d3a5674d85130a323a526a6cc731ab206447184d0b9a1614446864c6b9c1a35340c88c6a996f32dc6758191187d459609d915ea2c705a46ca515784520af41ca836a93c30e544f0515389fe16942338570a2a301a40338348a28713bc26d5141a3a63e741b5513f8af215ec35d865b06d539260ed8e48a2772b243078ad0a217340c6dd816718150c063e38300a1d7171437790cd83b61272839c6cf080241cc85dc4ff211d42c60a78cc4a15f440c80650a39fee1fe4829508f88ca15ba83fc07b0139099659a807904c941ce8db85daa0e30344050505f8c86194425743ed87da104a820c457082140f61c48756a0730e241c289109f6340e47004f998c2a181a4f2c1c50051107e1e4841e901b3da47d8840c8be300847cc44e593ca0d9a226c14f1b41015602a880d09c90fae2f685f1089a0fac337840ca07701ac03781a0a07333640b58d9296e72dcc49f49f59a1e370c0b38c14930f261c4e0832313e90b961c182e4a06f08340f6502981a60cca80ac1370239188e311900d81aa06827f3c1e923293f3e10c82ae96e70a5c4b94b7196e62dc43b44e9b9d36343c28b8e96930f0cbc19589869f8f13fc2b74fbf8b0e)) (q (ReplayFast.packedGroup 6 0xd8c8e950838d7e1d2c84151a9906a1e640cf50838dba2a32839c6df0f9e4ae48414fdba0e61b748ba8adc8dc71b8c7ed51758e961afa8b7c7b914b620c437a8ff710c9441e21484d4a1bf27e46ba8a08a1071abc29e50738e921afa838c68512c13fd634689709e5716947954e4b9cce325c1368e4a9f1b05848ac822904c53d0698a842b20c2449c08c8fa69e573e342c28f889d53162c1c08f409d471bac39d4c878dd23aa25b4cea31c7d1fee20087fb11c117f62fe8534915719f45208acf2566219235fc6bf0e8e41c235fc6d90d7e29a473e8b688d7f264c83886610e222da42e186d90d7e22ac5458a1b20e62ae42c2928508ce169441888350eb61e6443d8fad0e4e25bc1b780a7190e420c49d83a522ae051c0cd48ab932641c433086bf1fea22ac2c292850eb621ec1bb872691573cac36c86af0ffe2ae21dfc3bf115541ce79586af0ffd41c636e86d915b13cae36e86d915b23cac7fa505381b213e27fac6d915153cae4c9866116d21b6435f8a410b1a100479588791fee1fe473e8a6908c6123c82587410c86194c3488093074a25bc49d88ab20a60e5450d4f2b8b1a264c33086bf07161c9a76dce7d14d12dc62c688651fea1c9a5b4c6d915b51d56786875521a20d4a593c7f1029a4b6257bc58525c5264e36c86df158e1d2c4c948398d16472229bc59f0a6e20e24fdc3b522dd264e36e86df15912486037806d0f83189438747bb89aa114622884308eef0354157476b829e368a3b4c45d24c11bf615986d310b91b962ac8e7d260d133680584cc8d8b466c08d46ab8daa1cb2274d24109d106d612b81b48baf04e408040ff8eee03fa082c09f01423d54838912d003a019c0828fb08a372f940ba8cda81cb03944de42ff812619ac79540e58566263407286c505ee1bcc1a1832b21be1b9417f851b0d563e1c1b791130f761bf42eb84ff0b0e2dc22ebc36f0f821dac3b483990bae28323e0cab31aea2a823b4c92f1aea24ca37ec0fd06de49cc2c789fb147a0e643b589208d570acc1b7859722261eec55e871509fe1aac3b4922b164d146e072898d05660dbc362832b0c1a1bd428d85810b36165c07e91130f82204c28f852509fe0fe451c8edb08022aca28dd0df01ca263428d8399143d146e49f898d1f0e1bd407282ff05660dbc19586e515562b2c79b8a451aea2af438a85870a350bfe15980e506de1b1419586fd01fa0bfc88946fd931a161c2c786fd14891aae27f871501fa480c57b86aa931b1d2c56e45d79aea284a245c5470a2e122a072c5d705ee1bcc1a1832b21be1d2c51089c3070a03f4684810723fe039427245d7a1be46a44c6899309020bdc37983430656175c1588b69122245d41c491068baf46a44c990df131a0bdc379834306561b942eb838912222da6114867509024ca479a884d0e6626d40a382650b2e198c0d89073135d175e24093291d0e2da42cb8f35135e26d427f85d6a4070e1488951a985ee1bcc1a191a893270bdc379834323523c744c951a986560e1407e8d09245638128bac09f1eaa08d41b54fb3845e3eca87fc58921fd441e0498c10a1bf1d242e38a8ea18b1b3c86250cb871245d2202c44508093e0e33792469e171c74918411580b204526a1c6e92621245e2e5927e91c31b3c88348698e32432a432c6cf122d217e1cc8d4290ab06ac432483f80d218aa3b5c66521be06dc41f45c98c1e2b2a2e3c74b00150c067e8907c85ff49bc85d41539c6233ac0ba8bf280173a6c00541518b2e191c74192c88017002c18087490dca0adc38b8add148a163c2cb8f871dee104c56584010bae13f40a886dd0e5a19247e48aaa82a31bcc17b832b06863a5a005c74b23522aec8d4800b0d4a0dd443483010d8a1c5c1958a351cfa17e48258a5d12d2215433d82231b221dac86c400b86ea46a418086c50dca0adc38b832b074e4a8c51a87c70b1e0bfc2eb922311c20adc38b90d9043e024c80287d70faa3d7c3d5885f02a2054c78585c70b92002a434c74923522af22ebc6c50b86494c20086630bad0c0674d830090ab4b944b443018e960c0499587490dfb132c55e451b89fe1b142e18f8310aa1da443488130f761bf4901851a860348b43a58e9b23520c043a489c3099626ba180c74b06023a6e1a6863d85ee4b6a180c74926461b141dd82b70dca3a6c5618d75155a13f408886e5056e0cac1ba830086ab20bc41a885f1faa18f41aa532b8e922b72180d2a306014ca62c78992a64f1b7482c53258b0e2b0a703c06f1c0d0fae3f183eaa6471b744304a9f89c22a7a990c66d13c94c7e0318037006a01841a482eaa63b140c23b8f15238616c48305303812630a2911d223260541f615b83bb20f9122e24584e10b7d469e1dd91a6a637088c1a750d9a1b224c2983c5bf0a86113c54050d9873626aa7f4cf0d1f424362005c02f00163fa286cd0d90ae13a6e0aa8e9a9e4b1c649834e9b8e2e1b1427f8e9a8b474c4c2d18f2490c7165c43153199faa222c3ec875b0a02167c39d86370ae14c5e049866b0919423e0aa883d8b12423a3b5c83d0fad175e3b586f50bad4c562158544a6271a0c2d1873a908b15e42bd86af10894c4634185a90e754c0e36282b726054c3e112828ca4a7170c20092528573172415c8768a38308a48e0530d814e16bc64d48ab8b2222aa96ed2dd209541d60a78e3489bb) (ReplayFast.packedGroup 6 0x3c542d789fc848f1b5c30a83ea832f091c3a083a502a2287473e89fd0b56282486f86670a0627f40a88a1d1f6e412c96b85f90ca216044a98a03068a468405386cb028e0e2c39388710f22065c085853f0a8a155c21742479cfa1d0412383870b561ec426c92dc8f63054455444d9879a41b40ad815906c20d6c1e580c509b22144133815112e226ec05387b106460e141a18c8a90a30124281871d0d7a4c142e78f8f00ca10ba1c3c3870e811ec67db87b0870f091c2d583cb018a0f341d2874b1f6e08cc82586510c9a0e1c428835b02b241b43d88965134a29d405382670ee60e2c2c88573192d214638883450af6259455189a50b2a455c518909f125a118c4284387a09619447db8711079603141e683a50d9a0e1c19182b312de15fc1a284fb12ca2a8c85390cc92df0b341e583cd06b6056483691ff0f62259453a88ed814e23ae07e8c468f63140c7ef81fd13d2046a123c3cd12be0f2c06283a502a229ac1c5824713321b3419182b31f6e299c37781db14a240043e29112848f0e941e580c502a229ac1c583cd12be23ac8ea9157144a249484f8593012608748658297048e1e9c0c58fb70f6242d413948eb87160f2c1ad88eb0b222942475c8c302b623140ac8f8f057a099c062871d1e5a1af41558a570ae64a5a455c74b0465100e1e3840291030384852485986fa024c7af8fe28d830c147a2827a89b3140c79791c4892f11940a78f9284671b0455c8233029e1362119c49715b208cc4dc8a8b0d822ae42b8c8350f1e127226cca8b0d822ae456d85a70b0e431a24ec587070a03f493d4233846627bc15d826715161b0455c8adb11da23ac24e8a1b072e107c42c896f1482323c3748aa71ece2e4224eca8b0d822ae456d85a702ae161c1ba873d218d125e3a38ada84672a2c56d823314d21fb44418fa10d822ae413cc587208d08ce56d86c11572169c13c8aa71d3208cc50d8881092e2b3c33e8f3311063c348ba44978d822ae485c8a4124362a2a119c279154e2b6c37583c50d822ae42d3871504661a4c24b88310eb63fdc444873b0c6a19f456790b90856182c54581d509fe22ac24e8ac70e8e26e42a58ad8892f09e455386c115722b6c2d38497159e42e452087b91515125e56d867d15b60f1474c82330d261b0455c85a71e6622243cb86c115722b6c2d3819b0146450c520827588ca272a119c279154e2b6c37582f70d822ae42d3873712de1a1488f888311163e841ec823304ea076c56742798d822ae40a781110d822ae42808adb078a169c13c819f23521e6431b849684f31b0455c850115b6169c05182790ae220d43cc8b0884f309e44b7869302221b0455c850115b61bac2d384610c6e11947998a41110a13bc40c84d884f32b6c74c8685096109ce13c863904e53a66360908295b72b6c76d8f071d32286c56d8fad12de0ed43608ab90e2a029c3438a8b20961d047db864307962b3c4f785c50dde076c24e89b921ae2b64365928510621edc13d82790c660f8c795449d85661b4c191849c9e0f1b0455c84ff15153a6656d86c115720eac74c89ef225e0f3c4b78e7d1e7e29a274dc3ab1e7d3a6674d8ada92771ba498c47cd8cea0e6411491330e6908ce3608ab9084e42e45458233259a2902334c66907261c9a360c7cd0b2e2b642ca8a410cce1b0454585811276286c1c083bf0e4e25bc4388f2720fa27bc3a3873f15b524ee3e6859715b21d1c3e6859715b2165452086670d8216041c5872710ee1f2443c87ab1fee2a2c56d8fad1f6e25bc56783b5219624ec86183cb13de42cc0ed90011372099c8ab8395234a3c1c0d890c5158d1f367948ad91d321f32794ce9915b6488c77b8f8709962a2c2098ac71e522902911c5ad0b5e2a9c78a8a68a2eb0adc1de837506a13a667418ef71f9215ec5538e7d20963edc5348691159e10d420e896f14d241b42d58e98a25f1cdc8614fe98d1e137a3e6c74715b50d5e2cf850126323fa41ab88830ebb18e439d4275875e1d743e690011372278413a893aa1871d0456d5083829e2ae2839c46d252941be37485ad0e753afe3768ebe9fb71c74954857e9f571b9c39d456d8b4a15b26bec5cd0b96189a1f8c3ab17950b26305860707e235f2119c2c904660db243fc4651f25214610e829710a11a86415887f0ada15ac31b86a10e753e4e2c4856d21f63bea75fc67f1f25328e36980fd05ad264e08391ff225d1b7e2c9866720b91b761ca9157057a430c8b2906e8d7f1c74928460586ea0e2c51045fb84ce00dc01a82f087d71a2430283eb0c0d152e1cb8f3484cf45d41338fdb0dba39f45354267a2ea1afc84185fb0a9613f47ed89930dba1b7c2d582668dbf3edc56842678cfe099a36cc5a51f5517ee36e85fb22ea2aa22fdc6bf0e963f6c73e922d04d241cc84186bf0dbe1b6436e904b13e2488c5358fb70ca20ebc568913b0c42029c65185fb157641141f185a5072a3afa916cfdb0d7e1b743a585f912e1488e4f885c7143941ce35f874b1fb61b7473e8a6b1fb6488c1e783cb074a1b7455486bf1fb61b7c36e904b1f6e25c450e86512276029c6518abb1e7f169479f4ca38dbe3f6c7db86d90c4239f484189930dba1abc3ff9073068a290c83684011945488e3a08fda9dc30ed477052038a02055c2b851a9a35215c279fc15708ce3cfc3c98fa11e1a15c43548f90a393))) (q (q (ReplayFast.packedGroup 6 0x245c4c6c5cb1596173456986450d5a1c24119860f16de147c396896f8b662cfa48bc5cb0b9a47e448b804f88be1894027920e922f0b4435685cd0b960cd6385862085a3245c2e58acb0b9a2b4c4e582d1131a26f2168c9cb12de0a5419089170b962b2c35b82d1127e264456e833516fe164c2c58a450ffe2af219ac5cb1596264456e8661059a0ad43688321122e16042f48334939725bc14a8321122e0d342e58acb13960cdc4de89ef05a30ad4368821f036e40b43df82d093d72d2c2ea8b889397085c2e58acb0b9a2b4c31082330c1e147c4c882af01aa2cfa4b7c34d0b962b2c2e68ad312de27ac31082330c1e272a4f5c96f069a0cdc1ce834d13d5272e2e58acb139648944de8b4f036e27be49f89eb93220e7a4e5cb650c9a195c19b82df169e147c4c8893f16e608f48f48ae892df245c2e58acb0b9a2b4c4b7898d866e08cc30786211705245e1b98377122d25be2e58acb0cae191491289bd04be0dc47fe893e922f24fc4c88adc90a31c2c22f8f3c8e6b117c31246e78d5a1c22334c0690c4917ae2e585cf167e1c1493e92148bd33ef4547454f8ab243da2a2c9c301fa2a5228fc8ab15b913ae3148a9b08ba16fa273d2e90f0911661198749131910a622d8fe086cf4a9c1b342dd8c860b721f5c2ad04c10d1614b8896837711640dd4335a1421c9a194c4ef09ad0c9e28184ea85ab11dc7f442438d124a220eec6d520b1065e01b924c8103065c1a282430102077416a85ad15510b5616a854f053e0c9c7da8597066a1abc28484e70e6a104c33a85ad0b1e2a74496840107123aaa16ac597072e132c422835b23fe0b541938329066b16b453a432981fa163c1f543278b5a28c216ac5ad134907760408add155616ac5368a8f0b2e3ed43578861148a218c7c390f506de0e5c565893f137a06dc3ab408181022b7416a86d503b90b5647c88fd0a060b54161904306522b2c13389bd151e03f46ba8597148a3bdc7ba858f0802104c8ff8d2885ab08cc06281dd04ce03960728a8e83bb23e447e85030e3a165c7ba8fc90caa419a040cd750a061ce42d7851f0a8a23d45468a6b08ee4c7478881dd15a205640ad86e71f1e10a41ad8363010217ac20a87590ce21a4c1328b3512e206c42f489bb204e0cd407e86d3018a08cc15981db064e4c2c16a45eb9e220d6c0ad8477151a35d452188f50a0644743bc85eb23fe26ec07e8669159210041c28d168cd319c40e18d5e8bd7099c0e091a481031ce42d7854514d63c441ad815911ea140c28f815b1f1e4c7423b8a8d1aea290c49e8f55012602042f5866904ce469488e83350ef208cc0e28ac90c4244ec2008c308cd32a348ff89bb210203f45de45eba04e0f2413382a7208a420460140819aea3c441ad81dd1e2a11dc2819265082a17ac2ac85b10b66135426b8693010222c448b908124ad17ae6ba91b88853077478a8f1108ee2a346ba85030cd210a41fb84150bd627843ac91ff13761a4c07e8cdf0b6a475c26b45eb9aea290c281893d1eaa024c2f547778e9208ca334c15b1aea290c281840d0eee24f47aa8669012619e42f5c9170bd62a323bbca8d148627848ff89bb01fa348466f85b524da348c2428bbe8cd3056c0ac8a8d148623d449e8f55012630942008ac909ba17ae8ff928d137515166ba85031f6a165c5288a251eea3f242c786490e660d6c1cc89251eaa4c0a28fc8f11f6a230a275c04500921512247c8c5118600a219ac5030afe0564950902102350ca681392c71fb5090e0cb824306890a7e2d685af14ad090e3a388f911fa1c7454786cb0486051c0ac815b1f1e0e2c2c8829f137a47fc07e817b0f121e3c407887d20d61c9c36f874b127e197c3308a45046608a45658d750b2a1ffc2f58aab1dee13ec8ce851f0a5234ba14fc8fd0486056447c815b1f1e099c15e86bf151e090c2c8838b11fa056447c815b1f1e1c7455585ab14da0a7c06288ab057a099c19b90d32466158c7b9923f06b60bba14fcaab02b20bdc1d8811105560a7c194835b072a35446bf893f066a16545e683ed81262912194cd791ade353c6b683d90b6a3d6434980ab23cd0a7e1338321053e353c8c4907a853f0c8415e826706b60e546a883e52312359c17882110eed090e54786cb11f623dc47c88fd23a63e748a08f6d06de0e942c891d5148a199c1f68727018a0f6443c887710f621f43fc87ab0f7a1f243c687e1222a26f41339157127e024c77d8181030e03d407d866906420ca417881b110a209241218aab0c7e0a7c2d5848f091a0ff42754669818a19a48ea83e7052a0c0c0ea8851155616ac536914b0d26142c14681210156495481f8f59179121462818fda8cd31bc47ed850315550fb68ea8a45151e164447c88fd22820dbc7ce86cb220225cc334893f072a26f407e86df10f221ec7fb878d02f6061c0c588510a063c442bf8fdb08fa02dc3a5823325421b5c5798acb07da312c47085d510c9214647e88f922820e544de91d5148a1b7c43b880f151e03f433385911eda1b2c38e8aab09fa16ac85d89eb0a3e29b411983f90802151c294847722962b2c81186af0d6e142c28487590ce23c7c17381fd0d1649dc65f46698cd221e43d591d5219629123d8c0fd0dbe136643d878d02f50fae39c8d24868b0d140cb8387943e1d1c50e4345832e287c1a285ad14110d162cb8197143e) (ReplayFast.packedGroup 6 0x195417c8aed09b60e9c09c86b70b9a173c098853d085e01ac0d043a783222c3217cc04305f10dce1f28b60866b0dcc5b042179662085c5b685cd0ba20cd45b0821706e70f945b6433585162d643f2824485a3035c7ac42179662091409f8335042e19347ac80cf15c6059c0b98b1716f20d6c82582d08673033c7ac4217842e0c441868b0d170a064c5c540c381861d8219acb3105c704fc806428b81aa0a2c17e833885170a2c06a81d505c60cd40d08b4706421ae43568141027204cc3868af905e245341678982866b172c2e68f3d0642172c2e686ad08be0cd2145c28b0de62a6c22f86f9170d0ce65498b0c85c7215c1f08b7885171bdc5c64245970a19345c587430e72002a02dc7471591013e30782328017002c1d8805a801709141d3805b074a193432b804f048a0dcc19c89510526002c356899112320b8c03b828b15c10b8e1ed805a8517024c43089cc848b016c1d2800b009e193432b86ad0672254414582450e120b8c48b4339876a016e02789f30672016c1d3c00b0a3e172c2e686ad10a21c221b9c5cd0ba2082c0f7429181920a4219cc05b00161b9c4c691f9034247f217cc0350ba2173c03f80e300510bce1ad839e84d31984565405b80b6013c4c88269072e0bcc1e98b73054e2d7a179c2f900b609a41cb800b009e0ce4179824520a90bce027864d0cae0bca19cc99100160ce482a42f985f20d26195823285f3016c134800b16d60e5c17c426984d2172c4c8800b0ba207442638b40867326347e742698c8a1ab439683230656002c35689c10e8a41544e5870a848b17342e8820f03dd016e356864500b62ddc397800b16ce0be4191804f0016091435c865706d62d9c134864d0caa191435688a516ba0cac52089c116fe2cac176c5b30e15091635c8b670b9a1ab417682ef1e8e091217cc04f07a909a60228047074d016e02d81f3132240e20f9c38b070a270a02dc04f0b9a1ab400586b905da3d1c0f9864d0cae172c2e8826900ba016c021889b039a0a344c88f3d0dcd09a635c81f30cae09a41b582f906ee287a17cc6b90cae07cc134836b009e1734356800b05da3d1c326837512ae28844c8833905e70f54145426986ea1ae4027865704d214544ab426980161ae42fd86ad05de038c7c7807f009e17341768f470c9a195c1468339054622041488b29160a2c8a122c881074d07ce02785cd0ba209a40f9845707a62d5c0ed82f3048a2ddc1bb837315ae264449c42458b9a1744027826903e6115c1e98b5703b6002c5b58323136e0bcc11185cb158a0bf458582f90d721ab41b7931b0fae1eac1a48ad7132224e414b8665048a06c450d43498b9a013c2e8826903e6115c1e98b5703b60d2417944578b9a1744027826903e6115c1ec8b5688af115c134800b009e0f645b582fd165a2c2c099900c88af09a402784570a820f645968b5f23ae09b45754541809e09a432b86b90a1f0f641b644578b9a1744027826903e62d442e685d1009e09a40f9800b07ca2d4a1d3cb0705fa2d521a4c5cd0b962b1411182b70caa1adc3648661260216042bb804f0b9a2adc2c289dc85e728640ed895680e3172c2e786ad10c2104a005c00b2422002c02783a70d5a01bc03884570e0e0d22170c2e116650b8e2e585cd0466172456942e1964617dc59f42178b9a17448f2400b874e013c35c86b30b9617342e886ad00163d1c91282df05c6084c0e689910a3e40d42b08559151e2d2410b8b8d160614644b78b98842f1734569821715de2d5210bc38b15b9050e170920c80170e9c02786450d5a050c38383430a3e435c39089f30466287c0058a8e82870e9c0a186550d6e172c3228acb042e0bcc56e85b30b6e12bc2bb8a8f158e4aac4f542f38c8a1ab44d3421793de2cfa0a1c3a7009e1ae4356836f0a1e0bcc1a19035203a050c034821703420f8c592450f8d5a19141b7872f0a1e016c10b820d0a82195c326828d051600d41b7864d0caa195c35c86450c0a0dac0718b5d22411506356864506de1cbc02786570d72181428ac3d906c9143e02786ad06de1ae409d83410c8a1cbc32b8605234a0daa1d3c6570d7219143568ab90e5e17ac1d3916515150e9e10d86270e0a482c4c691f90fe6172c2e688491dce013c55c85eb151e2df45bc85110a2a143c5bd86ad0c8a1cbc35b86570d724594579836b0a822c1c2968aa5141a278c55686ef056e0e9c3174acf851a0f62563cacb15ba2914534c6cf14d12ae610d91f9009e0d0417085eb8c4e2a3c30685eb151326347ac44c79596131c4de49dd9512076c4ee45eb8bd62bd2553c45d1091189e2e685cb0436013c313806f06912a6e10c8d7c8673172c2e8833895170dac3024a698cc22dc2520c9c30b1626ba2b6c4670ad9286e57982f093df487459049cb8b66483a4c6c5cb0b9a19a60358668922f2dd41f28b648dcf1b9c28f48578b961744129833984220732168c64d0cae0f5c8c8828c809f013c19c89bd05a2287c322833721ae147a19cc5cb15961734166804f244a245c19c8a9b131a215c59f8b210baa2cc42b0921090af215c7ac498d859a172c565893f070606dc5a183a30c8a1ab439685b31641245e2e58acb0b9a2b4c31082330c1e147c5a78991098f06dc49f4339809e172c2e68339067640d4312806b08ba131a027c5cb0b9a1ab44c6862123f2013c38542d185a2)) (q (ReplayFast.packedGroup 6 0xd5a331c6630ee11f963658f2a8a6f1ba429b47ad8b224c921dfc6cb077d177e37885de8987099c26147738d6a058a3b4c71f1f650b2632882c88dc3198c3fd447986ea49aa169c6d305a506e606681b880c711e403146cd8792255a363c2c725591a5e133907a8c5f099c3b9460384ce46b2177c26705dd17ee13386e08bdf099c43a413d827604f438745ed84ce3d422efc5011f7514963658efe8a3b16243d644c384123e02220c7151dc10fbe13391a487d70f1c98642d3856a0b4a0bec37502f90fa636390da87a7053c4fd43a98bc60dee1f7927c86ef0dcc3018b4886e7099c913434597e238ac2428e2285e313bc7f984d7000e45ea172c7b9236e2192157c3a107460d74154c26705e10a96006876884e30fa421c8406847323bc33a8892846301ac034862884330034383902304361a5a0d4d1d524a9059622084491da1058e09e83d2815f0cdc13382c320ca0bc41ca8616815b19dc115809704c1023e18782f504ce1b12031c231015a0222030c5250d36147202fc67504ba098c0d481ce807320ac7938f38806f0034039816304321c2201ac42d011e10c42ff84da80670c643f2831a80273b1c61484851d81004636585851f123f1a007c5df1de2454a006c2af112e018c01c800d1ffe22aa006c033015e39f47db80630072099c44d8711001e0034008801304460ddc1d488ad091e239c2618d90806722e401c805f00c2099c01a80371e42068411c82af072a0a94019800f001a059211cc03904ce00d401b8f21072a0abc1a2889482cb2f8c66c8b250c5e05d43b9815f0ae63802059cc4319e609c467e406382ca23c201cc039117a02cc44a80b3047218342f782af00be018c15688a302ca00dc472834507460b9211cc0391146059411c88f1117a02cc44a90030bf622aa059c2af00be018c156816511be0e7c2f640658d9a0dec98440399302230c11c83eb112a017c157806307d60aa40328981090213e4057800d0166004c01c821d1f6e10bc1b9883311f20a5c73c84c51ce923e60198037176231ec11e8c88906719ac23188a302ca120c47888e70e221b341c788330e4d0fae057904b0c860faa259c65b096502be05788f8930302bc73e88f8919f0f2c7fc43eb855e017c019803700c6194c1f546c38e5a19d41ce46418c8e1cb2317c03500663c22313c6d121910dce1b98c9f194212f464e4165815e23e40b2862f001e004c031806502a23edc312854f0a1a415436a871920961d04321864d0e5e493c35e82d9203d05960b2862f11c905960b28239855e225a0b2c165015e2b6a0b2c2af00be018c15686c302ca0a5c11c460f8e2a190211cc037112a0e6c7bc88a311724b9c46741658472166c0b288cf080222f20b2c2390b2e18bc01a8033001e003401c8c0719fe183c313839702ca059c6da460f8072018403180650696183c3158e72847318bc11c460f806e00e437b8e550baa38da11cc0af00c6019431588f90472183c7db88e6847300d40198c0f1a0e05d474040af8eee26343bb89a7130218bc157805f006a00e4031889711ca0ab411c86d1112a233c8e6840101fa22e467f83e5015d269e3a48233134e260444a839b1145269e11c898d93021dbc45e4239855e08dc15289810472233a4c0c74711e125462438e6e922f1b5439745ef806e00e42f748df855e017c019803700c619dc11483ea8e1b0acc48b45fb91ca22f436b8037007219bc2f945e7845e0f247f342af8e1a1d1c47889510ede18bc4678951006a003c006803911ca22f420082af112a26042fd839b0cea228c35580fd0b2e237c0b28155199d0abe46788bd00be018c11b82af047318bc4728401006600e479b858f0712024c3ab88a3183630b460383970b2e0f7411c88b90bce237a4c1c66b1f8525464a88232930322e42fd889492df00f48314957a2020b0c7d781e910d925463a4870c922f170c7ee48c1836e2fda452c3b11e2d08fe11f8e3c9137197c33089e511c922066738bef02ce367a42bc18b0306356a428cc75030e314a313c627263d1fce8fa856a8fbf33a494c8da08faf19dc13047a19fe238ca386c5f911f11bbe6cf8517198917ee1cc85fa8dcf0ad4369858d0cce1b9a35fc26705761afa373c37b1fa20d42359d28b1dfe21c4868462f8db64c82313c26705764b4a2fdc2250cea2bea2f5c78d093917261f387df220910162d685af118100262ea800908091506107845322c1147e015803b156114561dc83ab12ad131e1878f5b20960f5222bce7d1f6e10ca1e9d13904ce49121d3c7190e3e0e7a1b9c3731da612fc7674373898a1304766428b88ba0a2a106c57f0b3907be3a38749137d04c637582b706ad038632686570b9a174410681ed03de3d7418680d9130101c637b823280b703841b987a10c9a195435b85cb0b9e01c4825800b026240d420987cf0ffe14f426a805a86e748a4070405b8b96173402d874715322e4c5cd86f5009e2b5219ac6f504650be606b81a08517172c2e686ad0b6e1884424870a848b05047a54217826643ca0fecaf5167205d456f41318b96173c93e40e181c22e2410b8af9026200740718b1702de05c45718b790286026c19a4131842e2be48c48b3081c3085c57c8b310272091409880e1023607f418a8b6d16b20a2c1b9413182622c5c5c58187161904c659885b30b6a2e2c10b8af90c9a) (ReplayFast.packedGroup 6 0xcdc46640958daa1c64002870b027e412c32692450c861cbc7db80e10e821c1c0a88095034241a4334924311aa174c45a82f7014606440c1842919a6379c0738dee8387300467c81671b5d025604a88cb0daa16cc45b40958daa1904067806900d6000436a86f30e6e1c8438c8e7d02a216cc82587411f6e1c2c46a80e10c9a023c927854320b61d34446876d012a130452b85a114b902566c2809517a1000600080058b66232a000c0010daa1c1c002861501c31b5438384530e16086c90087191cfa1d0422b808f1501001636a870708a61c2c7db8848800322ec36a88b325a21b54385870704361c6416f9225000221540e786bd004e008c00282f50e8100160a881bd0a19000646e83990daa1c2c09f870704360b7c1a0873f05ee489438c80e111b60b8c37985d30c2a178c0e181ed02a216d40b087411eb2131c05c80c911c600146988d3519ee34046268d2d1982110c29584c503f204a40004005800a32a477481911b150016096851708863fbc41188270fce101c13880051ca239d40fc8b6291c7377c6c18183193d237636a870b05be04fc383821b11521d0246dc72d1f0e1cc433a82df236922ee06788ba91670b8c45948d58daa1c2c383813f23f64b44466c39725b5232e36a864091771b5445bcf590e150b8e36a82e30e1522d68ca86bc91671b543858707043604fc82587410c86194c397826111520cdc86b8f5a91530d041e5839c899b076c2d5841d0999228e2ac85be91431b4c87e489f91461f4a434c3991e3904c60ab81308f9704fc06b82a48ad714042d0856a8d8308942e586710cb91a1e3468868899b029c34383050d821f2c31f84cc913b04b40978cda9127036422e84f8911f466c8e548538d1a3e620d5c5cb0be64a7401181ab228d21065e58f0f20dd207e7228e8f059e349240ac5971089204e27e86f121512046710848917d904de23281368ffb37546eb848517b51fde0b38cde8fd71fac61e8bc302d62f7a3f5c7eb1be205d466947eb82ce05bc69d47af882e42da3d4c047041e01ca09bc15506f23d9409b47a782e633aa120c4f309e201ca11fc6cf0da626d211dd1db047e08ec1208c0c847f08fc5fd475d97d2383c0b98cde8eaf3ab468f85171d6d185e12085d51269087e1be821e8b33166438341eba41207aa07cc0f91d3d183e049890a843f087c335860e839b214c30b8522816f0afc0e640b5816e02d400f806903d51b8613383370e111b3636592f2869f0ad41b8834e8d470cac40f46a1804e008c28645db8b0e169c1dc849d029e1a843c245a380ce0d02291c2bb066e0aa2274c17317c90a4e346822f079207a488086cd1f2e01fc14944299942060c6f14425842a086c154424f81560a8c9874227844e109203dc0d3049e012e03d804a86a70a5c4ad43518b4e15aa17fc5cb0dae1af2172c2e51e32296a16bc6150dae1c2209bc155026d08d60aa8fe2826f22243ec83510d5204da09dc67d1f5504de3f983530d461d7208cd0e31f4a083c0f3842b0d164a244d3853d262a046409b88b90852137a09ac66f0e3e19743e982351f0600a2030c06102760e2c2c5802b005a233436588150269092606984f8847301e40ae417f84260d0209dc0610716018409d8591119904ee03088cd005600b409d817f25be21ea0bfc6cb0e4e199c45d413b805600b409d817f028e475446e413b8d961e24407927909f61ffc46e406191de08cc03082490472224c36a872f06de1aac2cb8581005600bc016839b239a04ec44f88b50da60ad497082d682770dbc45b802b005a055409d84e902fd092603086d5005600bc016888f0cea0e6c8e686ab0e5e227445985810b2e0dbc15a88cb02aa04ec93a4061919a01843b788bb005600bc018866b05fe160c37092490fee1ff440787af026a1b4c291836f0492087c45b83971141148e79a88e285ff1b5401782ff1e6a1cc42cb903d11b50bfe017836f0b461d5c17f8f8711c50bfe1b7802f006200b42c08597116a0bfc1cb880f0f7a227c369852305ad168e1b7866b046e00ac017834d043e09243d487a70fd63c9c470900511c63e1c2cb839d21a622a2290c3b30b45018646685590a8e00bc018802d00c21b3c33285db1082204c29084fd11a9018647185470ede00c40168f870b02165c03088110ff200ac01888bb11ba19ac87f469d8b5a04447a785ad1e651a6e1c0926a89d31e2427f880f24f104ee34e869b005600b40aa817f23da1e1209ac4ff24f1038609d84e8811f04d4047400d801a0382214c00d085126fe0068f6c936f00348e449a7801a3d024c6c00d22810b1600682c49303003473d4957801a3baa439c00d10e51dd60068774858300341604779801a1de24a8c00d2471037600680dc91f300347ce48f1801a2e42473c00d16b90fd600683f491cb003478d48df801a28da461c00d1fd522f60068ef8917300347d348ad801a3e7a451c00d1f3521ae006886a805300340144073801a01ca44dc71f0e3a058244bc6850a6d225644a88971cee121473848978912254244acc0b1812120c603447f80b20682115c263045608a40ae4087810e11fa43acebf1f2a350a40dc1f1210a083c38746d18b861b44159885c8d6b1adc35a86af1035207e40f830290cb1a4434481ec90672cdc39747fb82aa3aa23b8c3c321790026101800880cb0ad403243578dd2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a920f0c1e10c36181a2e3ca290b8e2722352cae30e151a7e37684fd16bd0d56352869f0d4e0d542b74b5f8e2e0ad4369914496bb3d8c2194acd8dae2b325acceb11d5e14ac6b94b57a1a6058c8324b55a3fe32ba5a9c52b0a52361a5a8c2c306cd0c7e81b831e830312140c04357856a0d5a1aac71706a92d3e36189ca96971bd437b8e8c968f042c29a4b438dae46ba405cda502d233b202ac0bf00a9184e19182b3075e43aa224c4490c26202c2764b41a23e4b548654b3d876e225a3fbcd990fee2fa215fc39f07420afc0e082a8966b336c5f281671b291e9e70c87a717e52cc65988e9107ca39b2599cdbd181a059c6824b3187ba0f6c72c4b2f981a05d473f4b2d8d5e1c223a6c74d1cb92ca66e48d1502ce3062592cebd0dee3a1a25fc4bf1e092c8e38e86490ca211c483f4b019602387a590c52b0a523552189c3131b32064c69f42db8bf245f205bc0b705b6074a0fcc02d00562ef20e5c213039506ae0fc81aa8e9b2da471f874d18312c5e22a905a961b326c6ee81831b012c2e38586b1063504a6094812d025e32e2054c1b9004202a2464ce69193209b472648a7914e04444644b078e021af2189c187031a3542075c0eb06260482582c70f0e161b5c8d94b0397ce05bc6cb49d181a612444e884949603368c0c28d5a8bbb2c0458141c58bba071497c46c18d261b0241fc0d322b101ae035883e960742640624b01878a031257dc26723550a36325828c95f31b548724ae3867e2b8a177c37505dd12262448e028ecb34946ed816718511a766758bf302ce368a137cc371a6a059c6f5426b8d3a1d94135826f17451d963b28baa8d3b1a740b38af904d609bc62e4af998c209b46d4469d8d3a33d41368c48888b363c9478df08873016c2228439171d25ee195832f12f52bd6021804909ad15a627f856895df0ee470f4aed8bf22582575d0191c052ba607e8cea8d671b2c2c283ab0d651486375852095c70cf40394235875608d2570c01f25fd2b6e820905e8197010c0654285850a09fc305427d84fa0a1432e4ad9831631ba56bcf5707390b1623e82c4930722e48ee4839967a2c4c0c68b2e877b163c4c142ad823220e2105c20b055904c61de8130811f0c3c047446f870a445a04cc7050131102e237840a930315648e2448b8a26122a275c21b09d517261e4898086e30dc42e447bb8f760582527c0730582109228ac3b50a29274e6978de502ce30ca408c9ef09822b123ddc71f217d1d961368bfc810749c4041857a899b1d942c8858b149d121e2438eed187a121476b44899c1a0f7c70c4077a29e2c0492a807708da3c921a2c5cf0b9a195432687ba85470a8c1a24487890e30bc2418c36890f121c2448ed28547133440842a19c62368c0b78bf282ef0a8c150807282e32b5c0bb8ce902e233120bbcad702ee274a56bccdd02ee385a56ace311b4605ac6754ac786c20f523efc7df158e2f4c0ba8cc4958f05bc0b58bb8816f02dc0e94ac5989e2ed40b38c64946f05ac51b4ab9803e06b44334ab79b4235640c38e30942305340a78a10898b131476e46179d02185c6054ab1a29e0012530c3a1073e096c154476594aa161c53043e18eca0f82552c5f91ea5232e71988cb19d9116e22d90528d871b0c1cf4a9b87a21d02428c161000903060608850951716cc2db917a8023119400843e187c23bf2520c51919d913162628caa8c2f399c71d86171ce11336243848317d512d635691f90e110f0e1e184cc82ef05dc0b58d96895b12b43398f87096a11bc2084a3782ea05dc5ec4a1b8cee098a483c375070a0e244834a0d8daa439a1f0c3e11bf5272e36a873081a3272c70b403781a200da065c0cb006d27ee30d807286d30da41d049ef9a6630d40b38de88393072429149eb82ba03c478949e59bfa2f8c0b98cd893bb3bdc2f844b38c9612ca211c4ad004211cc211491d851e47bc259417982e205e45e940db8f520a1c06d42ef87160e2448e42eb8c8a195425740b785de02dc17549d382d23682156c27f0559093639f920681cf096412640e181c2039c95e8cc4939b19c47dc49cb97e205b46d048cd9c02233466c49c1864a02724d3c6492125242e32192f091c7238c4858bb902f233a2485c17722d22fc2471cbe722d2337246ecced17ea059c6d248db8646274a46ac677096923360ba8be2919705d45fa48bb8c924a1a459c66d1ed100c6016803100562f022e8d1eb22ce174221dc8b909a9059621d81648863136c26b8475086117462e886bc915314048d3488d8e7e39f489448578c064b6a428cc6901762f8a411cc691a960644701476587c63bf23a6c23d1269030605e80c117411a76135826f18811906042828c8a1b1b5c78f44c78266050429f442997de05b46cf408f811e1c7c38d83d4880f081c3b242e38dd21a720fcc0271ed1039e0b4816d177103868048cdc812b0f946ca4005800a215c428400598b634fc0c88da280031b544308e7d0bf21d0489486d50e320014385813f2096193492287070436023c321872f1f6e03840a888bb012a000483481a103f219a492183410ba622d417b92c5080e0b8c5d68b9d173e2ebc0738bb285c71214171440793f2256c5128e9b14690b8e6318167189509c65d28c4302ce317a04ac005012907e619b8f3a812b1b543858707043604fc04a823720961d04321872f1152) (ReplayFast.packedGroup 6 0x25d43cfc56d210e0f4a3cdd255013e0284002801d00ce047239ac8810df22cd2384caad0b422b0a373c76b15851b360a78d968d7328dc5a58eca8d6f2e3c5c88eb88d5b0bdc08882ab1ab51a9e55e814f1625195e55689f70cab04446ad464d871645b2058caf30212041c8ff8067003a142c8a580b1000919166388e2c8c2f2374440455d8aba1e9a2fec477252916661cf82f3069a16622e7c1fb0d3917362d68081134a2aa453a8a3107821b9a2e5d1c70fde2d422e4c79f04650c4e1898b0085cf0024173455d832a15722ccc0811c3d15765ce8c6c899b13342ae818d032a316a2aec4cd1b46062463a44cd9c3e2b646cc41fba4aa1334002403f85ba1572018c0311c2238546fc803f03f64a4a162c2c50afd164e358870a8abb2e2c35344cd823e487c090443994d22b2a1fcc74715190e4e0a18a4486ef3bcc5ae434595ea260a0b6c55d02d9078634681e084ff097430b40db84fe036a175c5930f610b8637685fc854b114c1bb42198d5e08620fec50b0b9107d62c286cc82ff16ac409416d8df61662005c3c110810026326904b001600243bb41438e8e290a065c2150e69016e25180d313660a92004c05b07f2195435b86b90c8a1ab400481f502fe10fc5798fdb019616cc25b86ab14562e5c58781871631032e35681f502fe10fc57985610ac600240b6814323fa032c00241f58012016c1fc86550d6e19140fa8577096e07f417085590b6e1aac1a28a2b15ce10245cb821716222bc2170c00903ea07f435685b90517035c45b41f5954e05fe0bf86ad0e162a24383417f8b7e172c2e686ad0e0e2b94385400980b60fe432a828b0ac60024081801d15be05fc06785b7138105fe56f8b3b099a2ce2006d2550009002656f828b05d62b545cd8991046e17342e7855908a201e432a86b70aee15842b186f300b6193432b86ad209616f400580d3107e4044240895703ea483c3848439167e003457188e5042605fc1798b2b0012212c170839280131e6c3f3800896572d3439c8b4485d7195435b8adf0aee0a2c2ac805b07f2191406785b70d560bac4e09255145600745788b97202a2c460c88b0e95ab2ce456a84cd8caa1adc2bb805b07f21934322904b0d56002c51585af1f82133256fc28b154f1564326904b001616c41a285b3053e2cea145caa700f2016c1fc86550d5a2b7c58880cf13820a2c3834b118b762b7e3568adf019e22da56fcaa7034616fa553c6ad0e160ce435686b90d6e3f6c2df8aa701a6128c2ce876f13220282553c5cb0b9a1ab438385c1154e1c2a0b6cb2b15be05b45884afda2ca1c2a573c6550d6e15fc5158b1915ce059c57e4ba1802e01640814b9d987e05cc5d04a679872299c6f64b9b80b60fe47aa902905d52e66485825d134e1d640e7497b92f6381218fc31f06311d7e4e483db0ebe3f1428d499b8942124c4cd4b9387ae0f7480b4b91971e1be47454b8f8dee1bd47424b8da5361cb251bc6f50df23a4a0b7ca37177a05bc6654b8b8b9a1c7423b9122885310a470a4b83846628a65c186f914512e262a186fb0a7e01242cc821892fb1ddc5b94825888e20944be48dd8dea237202fcf3500bd2ae655c81ec970f0e740b84b859cb61bd472b4b839a1a1bd468940e5846603944f949a3934638125bfc39d10c52df61ad839c96df156486a45538df2154a591c3e51ccd05e68f78178960715648124a298dee34e20d6c1ad2561034651480d083b30424083806703b127d66848c1102ea3a1a025c0d3009523c629f86fb0d7623c24bdc97b17c9268e8b18cda89d313a4702497b82da3652095c12b12f5266e38f92c292f7049c65d48db8caa2c8a37dc6af0a7d13166108b6f1ba10cae69e8eef0a2e3b62191c3230656268a0b5c9f5098a05bc0b58bba898b2f5c0ba8cc882f308945be826081a303440bc8b02897b12f426244c1933625ec46d402f805a00bc66a44bd897a1304652444b8df6112a0b4c1691c252df6867877d0511227644e8b7c923b463448e4b7d9c1204ac67349fb852e24c2286c6150a19219e01e803b18a9186630c89fa903b373c60f81671a3500fe01f803b18f905fe40e817f10cd13a62748cda96f7373468c816718392ae60d38ab896ef26445bb46958bfe1a520b4cd9d02d23392405c80b1c351d9e2238766822b04240839139022925f6223855286570cac4be4b799cfa26625bbc2290cea242c4d3865c96eb3adc2968d7a96e3374c68f81671845266e4bd899a96df059c68e45a380d2168a4ecccfb1806059c6d8413982724902191c323065e2762533c1671a6d1fd63fa83bc8c230acc84d8a6687271754308437d86fa0e4c1c8891096db14a42978d7696d70fcc21a44b58212483425a8f76965f2cbc6824b6994ba16a454b482d8a0220b25b2ce0b16ca36525b3cd951c1605ac66d451b8a36382a5b2c16f17c91fde48b87768d4b1a943fb435386a6247a5b0c29712591d7e46683dd13910876335821d0ebd2d3e5ea8db5090a36da514d1ff11c527263ef835b202d26b633585c5043a1a043af497f939225fc19589ac8e1b1bc4386443b848210ea0d5c6d70355279e07e8d2693930cbc4e4435586aa3d321bec9c3071a250a1aad2bb2195087e232821f06fa0d524e4c9ad0646279a3afc75f21951a6636a8b4e86ab1a641aa46a7a4ee135a352c7390d39186e1cf860784ce)) (q (ReplayFast.packedGroup 6 0x1c7427884f308ee23942c9870f20460bfc0a2914b028e068c87991f70d1617343d383a301ce2baa031c5bf001202a40718abb0b2a018c1dc902f03f60abc0588e1f05020f52157c33f055d07ee38e830103f62b5434e43018346457c70f8fa90f4d0abe817870f11262baa031c5bf09e613c400480a901c62aec2ca860701620abc0fd806307aa1a92157c3b90162051c0d185cd0f4e0bcc70f4281a05e173c0d187a706b6387c67583c513b603f44c24227908631da071c45901520024561859514962a542df80e30a062604950844f24ca2bcc08e86bf138615141c28cdd19c20e7c2008acd144d047628182271c0e13e4124905300d20472113cf11263a086a071c0a900122b0c2ca8a4b152a16fc55680e321a6270c0588545070a33ac6738cdd0b5614a41cf83a314e6338c279847724ca3dbc670875924b1038e0548aad00122b0c2ca85bf01c629cc70385ab023e195a071c0a913ee0ec42df84f109e6089c30283d51442038c965422781520024561847713ee0ec455681110b2a292c54a85bf00c6068c15586ad1aa22f146ab83d901262c843b4894324ca19c492c8d5281a746844a040c18c8a1be463540a98012034c0544031862e0304179825d09d24204018421b81d23f6476289e881531d1c054859d0a061c742df84e10b02291454786670d9611644c092a107164994393887910f61fe43c6821b1c0e29b42318663091a2b2c04986d7127e3fec385879d161e47ea10dc4591302113c28184f32296181c0a38cb4823b1c7408d8fd90d8a008c070857f04ce1b5c0e788bb074502a600480a901a716543a38abc81531d1c22c85bf0152381c004821b21a60e2c2ce8109050203368698e07019a13e422e870f0e0e1abc113857f0b961fbc26788db0ab9033638e90d301b203340698005099a038408e8b11061e0e8c011801d0e1e17bc45d886a85031c748698575001e43cc8b682af073e0e8c17980d922fa039c161828110d90abe8b6882307ba166210dcabd043613e422e91810e1d089e2bf84cf0009086e703811f0b02036406680d3000a2a3c2b986cb071645b47d4821b0c5e2aac18083a10b5605e428a8e1e8437208c2d183e518d502a622c85bf09e613c405488e507161c2c38786d70c1a2a3c21c8a44828b0c6c0a287a8815316fc27884f30b3a02a430283d501c6452c35a831281c7068c15591a1043601fc0ae80e3044e0e7c3ae88dd0f4d089e571870f028a293a10dc61b22d902a62df859d055e018e27984f1128223e44c689bf229607ec1ec86af0a161ad4811869300c6181c3838029000a20dc1d1821b044e02a425c42af8b7e13c42798a8f0d960e2c2ce84770b02051c15582af11621da432f872710f61e343038cb4855f13c42798607016217a465b4131866a31da007c0cd20ad00262df89e513aa13bc25180090ace05840a7800f0262169c34e8b1f15e60b9c81284588263159c53985a50dcd003e2b381610e1204c422c40098b7e275427a84f709de2794251849b0ace13842c082af08ce003c2d384590946434c47281150e1e1c2c004869c801f2a54539814f0b4a4a0c0078e2d1c4a20d44bc85170f1e107c1b7927a88cf119c2d384590c0e045434e87a706b629541e28e1e88cf159c4fb8a9514e6053c1d885a51b4638b47128e1f08b2145c83483630c0e264c67542af88b2159c2c084e10a422b7454c84a321a62394385870f07f213fc5248831106a402c3c7899d08ce1a0c26480a300122cac00240098586128c2508d6123fe17bc3d382af06b600241af83171efa0982290c9b307f213fc29049b38ace26ca384c7090dcd2cae2d38af30d39266e6f786f91b890026004899a809700240254b198012401a09cc00902712c4e0048b56816f002405b4b0780122c1a4e8c00913a12bee0048afa95f3002457c427d801209f23ddc0090f752c46004925c81cf002407348578012215a44fc009113d22d600488b4811f0024047488f8012223a03dc00900f504d600481348ed300243b44b0f801245723b9c0090ee51afe00486be82c700240b146c580121b12580c0091f452bc60048f7695cf00248134873801221ca572c009232d2b7e0048f0a8c5f002431740ef801203ba56cc009249d2b56004923e957f00248cd4aa780124662544c009233d29ee00491788c0700243014a6f8012468a24cc0090931289e00490e4892b002424a47d380121f4a500c0091ec11976004865c8d7b002435e45218a4227c24d9c709136527963a385bf13aa13d427b84ef08b216044f28607022a17a453685a519d527962b385550c0e0e2c4d2c9a5106a1e3c4f249d58ace1672180c9d5144e28043338381060129a60a7879e8a4314845354a55930a176c4ed499d94aa12744ce4a49829e0d4215ec2bd09ca3a842f64a37829e3fb24f2c5e924f51b362d089a4826304c486987c3073e1b324e0c0090e3e4bb24d2c14f134926ce55689f7029e15ac84388a4934b4a7c2b58a7a82632aa450e81310189264633e8ad093070eec90c4975a08a279210fc155043d2506010802708f621aa2aec39f0ab923760c98d4e8abb15743ae4841820e04240128840916f2af42d08aaa910303a48e2811c909711dc8ee484180de1032354c6a905c11ec63d88abe8f373d543cd46ef8dde366a409c5a7029e41e23f3c9411df629223d8c14f14de) (ReplayFast.packedGroup 6 0x114416982af09aa135c7ea800710fa1d741d0839f231e0b6415e872685b3199c3308a3a85a70a7c53685ab15550af636586c915050abe062907d01010a061338b111ee5036e06d831a815f0b0c1338337015e2c4418d426596220012118d0f90f75089e2aa8b690b4e155210dc3ab07622712108c5a10b4a273a0fdc8b9220e00a20f2c50703ca0d120d5cec91d86145c69341a38dae1854338894e80cb25844d080651405065e2d085a5149905167ab8a80823b1a2c83091c30856449428388b881d727ec4b440a98e3219b40d540398eee2a3a018c009006202a401c85970b36160408e83ab01d5047601c8597141d00e62cb8161028a166c2c0814f1b3e065c4fc811d06ea00e43c2849d24f6145c6cd898f0b36499439483ab029e1c642c0839b0346247c7f187d90eb615ac2df8b170c0614f42e38a3283471c1c38582d91169065e0a7859b1cfa288c2d28da2828b11942cb81610b02053c6cf81971c6a20c441a87f90f1e3f5424e8145034626220a2c14f1c6a20d47ea878f10621fe46cf8581028a11941cd891b03470dd493d92c10c66122a0cbc14f0b0205140cb8a031cfa26841f887d90eb615b452841978736249a054c009015200c209ec46f0f8a43ba054c5970b3602c402d813d14fa4b142c08931135628d407e80b100b602a4898878b0f121eac3de90cb08de3eb44a6413d8b2e166c058805b0b02053c09e8197028a263c24e87890f0a1ef4415846f25064b1473e89c6832f02c402d8197121212743c487bd08de4b144894197829e02c402d8e35106a1e3c24e890e827b053c2cb859b0162160409e8a2d028b1194049866b1df61e2c54f85be827b053c73e8fad12461e7c48041318f7a0b4a08fc2b501fa0eac91040dd8be235844064031801200c406e411d86ea499a073c5a70ed5037606e85970b3616040b083b901ce03ae53e8a35141e0dd40a6885901b24362073c3b90e32053c6cf8d990eee0f5436a90d3096a1c2c38390b115b213ec8ca8a491b3620d428b8fd51406038e1f889a081bb165c2cd8a450b022af40a78a8f1c6a20d43c78efb093a24fc1cd89bc81b30ad407e9220810f0eac42c4031801200c42cd8597016229140438a3481630e6406e40878b2e038c2cb805b0b4e1fdc325899301b1016e1cb8ea1016100c600480870b2e166c07383990e520e5c39589ab14fa24c402d80fd012616fc2cd803101d6008c0838bb881d73da44208bb881cf3a8479a80dd0162016a054c38507122432043c087001202a4004859701c70dbc1dc8812815302a43bb40dd9d4219d4114884d04ca20cc03482111f1902c679a80b081533cd42cb91cd0152245c32589930b4e03662cd85bf00621e9a043c0090b2e2af42cd85970b0216fc0188a8f09c211940a78e35106220d43fc878f010e0e5c1cc80e6810f053c71a88350f1e20c406e84651d423cd424e80d9029e38d441a878f1e6a127441887f908ca1f9c04385ed01c60ef44da40dd89c22a3c8e68465029e38d441888350ff21e3c06e839701cf4c5c071c49d122103768e68f35015244d206cc67504520e6c85189b4816317b488d40a9a1a60af2043cf3508521bd437c8da512f6117474e40638b4e45ba02dca7d221a2aba018c1a3109a1242007c5750be2021a004c5bf001200c40318595001e02a47db92dd0b2a1c6c703805b25b61cfc8258f530ca215fc3578b110161016e38d904b15aa4b6c32890d30afe0e7c357902301c2016c38340a99f5a4b147a992dd1c0e047c002400f80c6165401885bf00123edc0d1857301b2034c30e80a9001d03065ac8b6d16e9003e7038881001e3edc05840a9801e412c3a080c11c0e215c321865305e6220405440d981b24b140078fb71c0e3f64058c645016213e422e813081b30d3438d87411c0e18bc1798ad5019b02043d340c181b20b6a058c231026102a68b68263120d018e01880090b7e02a4060871b0b02018c2ce849309462a940588005019a2bcc34880e114f60e82066c4cd000a1ec41e88af3061e1cd2058cfb71f5a00143d88af30c2e13ac39a40639f6e16042f88161001e3eb496287b1019a01bc217806305561d0483480b0819b3f6400786450f621bd4031845d18ed03062ce85bf0012412c32986430bf21d0405480311f6e1c6c27b84f509460b6c30380c1019a41a434e8a6b0b4a2aea066c26312e902a605488aa81633edc5408fd31e06440c1f040a98b7e00247db871b0e82412c05481611eb6434c1cf859d09ea128c06080e0815316fc01880090bf23d4c3a08fb70e364b1440d859d093613dc27a84a30c0e030405486e504362f8434e80b1156a03140ed89688163053c2d286ef14a102a605880a8818312d408486d700da189409e40a981520012058c6b5238e047c075870f05fe47da054d06905561932031c64501821bd411340319cfa002622c80e3015200242df80630162434c08a8abb0b2a26042278031049203342d78a6a819b1a743d382f315dd00c695081170b2a260493285bf089e434c08a85270de613cc78884d3048223940d185930e1e187c44e8541032e037401840b180c602a400485bf157616544c092a1089e2bcc08e4063815200240718abb00c616fc2ca80e7205e434c058871d1c0e03340d18573001e43cc3d3864507f20e7c1ae82ff19d648ec28b8e2481cf16fc86980b10b2a))) (q (q (ReplayFast.packedGroup 6 0xc9e001889e826b000c09a421980060862192c003137d0b5600189b6853f000c4c64243800613720fec00303f9090600189568233000c439410380061de202ec003245d0166001895080af000c47c40498006239a023c00307e9011600188de8087000c4614029800622f200dc0031171006600188ac802f000c43540158052000e00b80190092016402b8015000602742378ba10036068421d401b80322bd40218045000a16d4938401780320124021804500b2015c00b801500360b54233401b80920114023854311ae012400a801900ae000c57a8047008a16b445f88d30b1e006c2da8b531dbe14bc6c6401b808e012402180451642191200cc05900ae005c00a8043008a017404e80190232040c002401980920114023854311ae16ac00d8019002a005c247405d80ae01640228043002a005c2338595008e016402b81a10b75011e02b8049002a1174001824108ba11bc5d0847100b2015c0248047002a010c022805d0ffe16546ba86bb0aca101412186090e0a185418d837b064a16dc6a68cb71ab6389428c88a68487117423782410b2a35d402e80590aca1dbc02488fd11ae234414f88c511d223d420e85911dc9090623780490086090c16a832711d2412c348824088df016402b8017002a010c022846782be06840024103820610ea22ec119002a015c04e845c8483235c44c8241118911760228043000a404400b801502ba0d345d080810875101620288c70b562362228c47709bd10ee00b801502ba010c02287a706b64762156cfa123a109060538049008641320ddc3370635046602b847e80e70464871845f1f4a083c34592890ab23fcc2ad90e1048201cc26a84d70376192405582ad0fc61abc2f94119a1c63e94107868b2512449c08c85070ab610ea132d0e31f4a083c132811704820472224cb6112c90b0613382c10d79047e224839f0b021f0c08f85f925ba1d0473e811520da051c1d284511316281c4ff88ed12a911464dd80d91519047e22485810f8611444d48a0b14f2053408f44519f6e1f0c3a085f9143a26ec5688a8d074a25c42e2869e889328747db92d70f862aa44dd8ad10b8a1bb482587410ca21a441d2857712e22a3427d8b5e88733a0c2bd44298d0a41ba15fc1570a020adc1dd82bf0e4a1fca185c30b0a7d101e1ba814d20fa3d0c45243d3874a21621decabf20a10e260fe8af8843f162410f40118cce00421c1c0e920a10d163858c8d0ea50cfe0b091a100ca496a07fc0df22e60b3c07f43298b1a42b2180c3010ab20aba180c55904c90bbe1ec8b3085b71a7483487a685b33d1c0d3882085af39f452842bf8de222a215ecabf1f950abe01885ba85434084588428187323c740584265808a40aa090cabf024109361c18e610f7e189a103c0310b81071640b853482d337fc1ed83dd1bf5059653f83e516cd054e1a480c482031ddc52240e183a2007c04f40db854204040a940bf92e21d1c4b940af829a053c5094065a3ce135c345845080070ca40018ff280c3001c4554037834622da003c0070062036c0e280370ab2158c2c0871f02c601849628747157a2aac1c585a11349018638f8337015d00de0188007006e0cdc89c8721073e1c0c0e2816101b6158c2ac858104ca0bbc38d8e7d16222ac4070403780621c842d885590ac2158c00380db038a16740b0824d22720e7c37985810f8609941778e7d08ae01843a083a509021bcc2c089a301c205a48a784a918da00ec05f80371016059410384ed08922024330840719ba03ec03240378dfe00dc1f0424d849a1c6c1eb8838849b058c12642658e6e0b6c15e41c581b6001c01885630ab2151c2c0859504ca4b14140833703890a062c085470e3a058c05792c5038b1d1c15740af8586099c37080af0a462c4416b81c484cb001c01885630e3a058c06d85590e420a0419b839f04ca1d1c17742818ac61c740b185590e421d1c126839f05de099673e904b0ca21f0c132923305b1099638e80e10afe453c3578264849b099c15d86e105022c4c588842507ae0afc7db824c81b7001c01885630ac215642d8833f01b60f2420f910121e60c0411840db8e7e058406d833722721d1c1a240db82c21cfc3a380db22720d1655e85e92161036e39f872102c21a9c0b180da867f001c018873f0ac615842ac85b10a8e160438e859502c60cfc3a38345066e0aba1a2c73f0e42036c157ca8f1556291415789bc867f0f240fe9101144e43cc180c703221d036e13382bb0dc20a045898b1114c2036a177ca1f0a2a2a3c4b98381077e088c3338525148a165455e42db8a2a0b6c2b38a09034628da16dc59f029e14dc44b862d0c6e1fec4a942bd941e2a5c4b483810dd216b49358f0f223d0abe27e86cb25de1b7a003c031000e156484580c50ab2151c2c082af1cfa17e415e82db152e259452b83d3210e4a0a16dc1111ab60b4e2d085ab14b90abe3a382ae800f001c018834d0102165438f855921160b4c73e87410bf2058c2e7838b06b60b66836916c85a703141a680810e8e195455542bd94fa177c53a42af9556177c55e41a38b4e16b454b40078062001c39085591f6e422c2c083d50bba0e2c169831302c2387c2ca82af03463f5415e82d92129001e96d80310ab2001a169c3a105de383a003c3d5211616c439085810bba0e2c189843f02c215d48d08e1f0b2a) (ReplayFast.packedGroup 6 0xb6451a8fc9039a28c216cc3ad04ce1cb432492f7072e129416c8fc91262020c42c858f14f90b661d6873725ee0e5c99384a5059a3e1c16c90d9126a3bdc20989270b1e10043bb82c71d810b6697b8397094a3e1c1d6814d039a21642c78a74839b1cdc38c85ad080e1ddc06281cd058f1c641ea83d705760cdc37090d302c61d14537842523e61892162c307160e492a154cabb0b2229f20e6d0d302c60732093c50907ed048e09f8122823f054408f40ff824e03fa152c3f9151d017e1cd805e852327244714103805a2b1200cc0190205082610482d884971c6c1de411d80e60472108c71f16ed080635d82c4837316c41c7416f858e008c074831e82cf09743a6413587220baa03dc07b13a1048e0a08920822715cc87c40df82de1312061c4b9099205cc6158bab03222f3201ec1e1080a0114387402d805a00f455380770e3e1c6c38e80bb815e1d1c508403d805a2c6c553402d805a00f45798ab68107053c0a68a0e809b1c74544403d852200b63f587df005a02ec0c38cc302ce2f3a016c7df0192068409187df0266351c6688bdd005a037c06181130f0620a40a08a67027e05ac0b984c5009a020c01e40c38fbe0504533813307e6351a041c06d040a08046dd80c31b4d01360268552807b048c3ef81331a8e33445ee802d01be044c3c08083007a0504533813f02d601b40b984c5005625bc2258b63088e10f46f9900f1bd2274c53184cf09a606e43bd87cf24ca1b0c7a9801f003a1a3409a40838fbe04fc0b58cd117ba05cc262806d0106369c06181eb87ca442a041c7df0266351c0a08a67027e33445ee802d019206c415486bb057637c429580830a7e277c10885a71cfa278a061c2531efd02ee0648a92805b022c07a80c3158a02ec01640c381ea022c0b387df01920bdc02881a11eb204cc0b58d4705fa0bec6d58765050e07aa016c2f702ce2c6c07a808b0fbe2b140168a670b6e1fac0c88811032a351c3b2808f225614ec15e816b0ab2135c13384c0805b03d4045816705ee2b1403a803b0fbe114c266802d054a351a016c0f501161f7c028903b025a059c0168133011e046c3ba900d02d600944f7910b040a112c06187671be61db428b900f081a456c240824b1b4d13361d8876488a7149c17b81112256351a1f9c52b1be10a960c88df080d33d640648069027e45dc1a086ab0d32190c33a90332501083e09c917683db1dfc7718c8d115e478c91b408f811e01a47ac401b834e083c0f686bb039e478422982a507e610bc283801b0d81030e096802d088e030a264cd27197a064462444b99d4e35bc0c88c90896b2c3425a818b030e315a25acc61032235121e1c3c3022216ac20e86a8894716e42dd82f99c0e0be224bc50b002911ce3478b00871f16d401840f381e600521becea1039d0de689c922b0b7d0ad654789bd056a11ca020c38f08d61dbc1bc89bd151e03f41be82a716e60e8c020926288e7159c3d68add0cc2125a1c7c459056b0de44de82b5151e159c4b9849d0f161eac730893f0502287a1bcc38f06f2128c25c841f073244048ff85d308e618842b389bd151e11ac2c380fd1ac212740e88789101e166c25a8cf10baa34f2251c46b0ede0de2239c46b06f219cc1c7846d045e1c64346865d08e6128c3b784b986f20d0c4c389bd151e11ac2c380fd029e166c8c244a38d1a08bc1e481e91f2d0e3e15a8a1e86f30ad450f89bd151e0de4330814f0b0a03f482e839109b10de61bc89bd151e29cc1c79101028e159c3d685711ab90e3e4fb8a8f0ace1eb49419119105d0de656e8379137a2a3c27f85d3047e11ac38a8585094606dc1c7909d10ee21c441584b9099227b485c86cd13c513263de82b3194512e688889f289471614236865f0e3e2b9427f85d3047e1c5448c905d10ee1c34888892f217224e21bcc9c108d50ad654789bd02ae0ad41bc84a30f0a1272251c82b1e4e48d4251446b951e291420089bd08d620bc40784b488d741d4522446988d211ac3a744b589fe161c45044a389fe161c9524497a0ba17ac43d44418b42480a1aac073238509369678197832e2a3c3bb8197151e335c53e91cd124e1dbc24b8a2c832f29f41268fad239a1dbc73e847f145a065c493896121220d52126ca7d0946093436d83990e2a21845168465124e3eb44b08fb7135a2a1a126c399046626845418927065e170c332844113ae0acc1268aec88831cfc73e896108822942251ce5f06860c8c7d68281134225841538927052e0e14729446d88da1da2031c2330946018c4d5898f121e26c427f8465029e1fd441e406381fa018c49a8aaf0b4e0e3468f406381fa33bc4988063123d128e49389a11506335c1c681b71c8512865578a35126223044d5449ba27248ac01844938a7e1aec18d4491829e162c2b5410382b6040a19dc33b061205dc144448f82c616ea127c693049d123609f8f59201a0324542930e8917006c79240338d6247cc019447fa096190c2ac800100621aaa237c14d010d0996215807304ca150a160c0d3085d01ce21580728007000c16042078006081a1c4c00307110abe00182ae83f7000c0fd40d38006034a08ec0030239001e00180068063000c018406180060182004c00300110b1600182c488cf000c4a0445d8006181a21dc0030f951016001861887eb000c4784177800605da1bdc0031f09)) (q (ReplayFast.packedGroup 6 0x16f2012d08923a1001601981551f0e1c6402180050fbe0b9c0b18109020e2d9403791bf004a10440388e331c4e144471740058086055443481d90ce61ccc002802101363d240b28fb0800b010c0aa886903b21c6455386730e5a1ac40198f8700960db4034865100fa127c0488fb1012a001404686210d1225f204ad1010d1a0d0c3108b6700e20232048c27d054d0016038800516cd02367198a411c4d01f67c38adb0b8101a6434871913a216f2025c6731f0e1c64329865b13a212bc82085c0808719cc399886902aa0d6c02181b5066629fc0b4404382aa47fc43481550ce61d7c3994033805e28b42658155005e28b43398733032e0e740aa802f145a077453e8197029e0584339872d0d623e1c0198051207645dc915804b0646010c1f280390c5639f439f8dbf2252294437b8c5f014e258a025d03b00a205ac1228dc10c560cd46e34043a01a0354099834704160c6a019c155032e29f40a78161005e28b40ee87190066010c17380948087065c53e814f02c21c643ef8aa707ca0f746ca8d99000b0d0c1878004806705540178a2d03ba29f40cb814f02c219cc39687330e32364c12b87df1e020b9c08481071b2a440c0118033064500be0aa8f870e32120400986750e661aac0488043154e095c12d802f00964bec067903b22ee09140d0809d082a04cc03e8b8d14fa16240a78c651b76369c6f08cd11b8637b46a380bd088603fa025c5bd005e004c33a8733008609442408719107e012c3288b8d14fa1624226402f802619d4399804304b6095c38c8aa7012208dc2408f870b1e01a46748c731c0200bc6fb80fb01fa00ec05e81ff011a388c91d92b90b81023620083fd0ec501a62c780130cea1ccc021825701221aac24081551f0e40ec8bb8245082a342c1f2886e8087055400986750e660e6404f8ae102c20244355872d1f0e0544021808d119a2e4c112806904c1023624080130cea3e1c3998399013e4684209808d0545010e00986750e5a1abc3998399013e05847da848115c2014481d8b3705f216e42bb80431175027e7c38155002619d435580910fbe45dc0b584812076105402887330732028404f80d1201d027e7c380130cea1aac3998399012205543ef8051207645dc0b580a1013e03462c4884514f9027e7c380130cea1aac3998399012205543ef8051207645dc0b580a10206027c533812f0df2110c4dc8fef140a0cb4413814d0a3e2f72050c481082a163c633900f013e299c28b86f919a2053450b409f890210543ef85b700860f9444a409182aa1c64915848e811b004c33a873309020e640b0872d0d5e3ed422d84a280d317bc90288cb00e2146a015c15501a205547aa81d902e1004e009802b00d216ec009858f0b1229f40a8808d0daa00e2046c0130b1e1624015809300d229f439686491f920554398839d2272023414887df24662f140c98bf2811b12042c4858f14fa3d544224069812616242c78a7d108a163c2c48a7d02a201a40aa8b7d20763e1c2408415225a188c0468c25180a120c1f28c2705a2304a046c3dd07b622541688c0080d3272c01c402b802616242c78a7d02a2024473186aa802712040aa8f8700d2022c04989350056004c81d922b082a319c4934013805601a4009808c812324a43a4892a8027022c049809106ba0d6c2408f872076105438c8623013e1b5435e80a1112a0f7400940a181ae16dc10c409f82aa022c049809106b612047c3903b082a01440e985d7126a45dc315809f0c1e065c40f8151077224aa04fc4011d2e01c476c409189023e1c0aa903b082a01440e98935139645dc311862b04fe218c12684011d2e0f7c755408d82aa2dfc0b0402b80d2024c015808d011605547c391ff052202441da83b10772240448a873f1255024649a84810802388c1ed92b92366105470590f714ed02360aa806901160232015c06901160554015808d805a1f7c78090128057055434c8f8700d2024c49a808b0902468457081d11bee104c1518e230f420ffc20083fb095638040ff8093011a0244015860f23fe22440d98ce901ee03e2034c48102aa01a41a6809f17e23d540ec8b86813f05541a6912d16fe0d340b0808317b901a624081551f0e1c6416c82eb01c201a45f88aa71eaa028404f810500ce00746d08c73202606240a7811b1c3a0f2407542fd829e24c2034c1551f0e44b43118051181601a417e8931029e0e141ee8bdd184241a461442fd836e0bf2034cc0b00d20f9460a42fd87ca0a5c1ee8c1512d630a409f83c906810386070912d00a2074c5fc40e197e203846fb42eb890202041758bf11eaa027c03e857a85d744b461e42d982aa3e1c48d8989142a3cdc5014155a5ee1294993839702aa246c4fc809305b2020c507816105d50b6697b839702aa129448d932713f2024c7c38a151dee104c50184010b1e388c8968c2c839b169c43f4155839a0b641d6831f02aa1cdc2b392f7072e4c9c2528f8702c20bf43bb82c7145a161c6ed431f85b20eb439b81cd02aa159c97b8397264e12947c3891f0b1205846ed8307858e1dda16cc2670e5a190c25282d9209624fa17ec15501260bae2c48bdd0142033c6d0408782aa29142c48086839b129416681cd05d60bee49f815121b10bae0e682d984ce1cb49938647148a2a3c2c7846e839b099c396864925ee0e5c99384a51f0e) (ReplayFast.packedGroup 6 0x1f41ad8741013a0d741af834d0bae40340d080d7019240ec02e80130746009c08c87030dae073c13087d723de105404c402780d24034028834b013a40ec02e81a10192035c2eb807d06b6004c3a0834d004e02442d98595081a078c04cc2a5017e02041da81aa8123175c03e80132076009c1d1807d06b61d041ae834d0b72156404c870310da06b40d380810cee0244243839280271b548e6876f0b2e0e2457386ab00260b741a98a31144a16ac597407d82c203b41cf4069813a4034028834b207601740d080c901ae01f4034816115c2051c076809f1216123482583d6813f0e9419081cb013e1cfc08282a5070e3f8c59387d5026226ea076c5970d31027e48383a507ae047c04f890f1236249c2c880d8813f08ec040837f1faa21f43f889a112c20a5c1b84069813a4034028834b207601740d080c901ae01f4186808f074a175c44d8147083e0f2c03482c509f600d404f80ed1e6a02fc08280fb1191041649f8747127903b60e98105127e24143a380ed12790416082896b129202fc67788c10ede03f45164105847603ee14b925e81db1dbc4e591350b2e23242d384a0813f420404f89171e6a1dbc4e586430c92074c2c0859709b6128484b856f106a1e642d3823b033624140538924816f300c0ba8cfa80d3032406b807d06c60f2c20f834d061a023c2eb80b900a240ec07680fb1436420405f80690ab21c0c4648081012901a605f82a503f2226c38382e90dae02dc082859508e21084725859100d2411467d41058be210448c6914311921bec11340fb8796107c1a680c901da03ec01a908081f70a9405f83930b1e392c2ce8081119103b657c89cb0a9e044a03ec5d7207603b403e91df1c8e46f40e5864b0ca610dc3a180f9082a245c8408167077244d207cd1830966033e2ca85f1082101f681d85d701da014457091a10e8201f436a86d70f86073c208825d02ce14541dc891d226901f63a085d701da226c02880ef019e0574483903b0e0e3fec2d982171396108c15283930b1e01f2076c0990b721c0444d874101da05842b98b07161e030c18482890a2903b644d80ef237a289c2b99154819f0974723822b15c24baa066c96514ae0fac555409f937a0e341c8893f00be2b7204ec0510681025e0b0840900fe27aa03dc5dd165101e6114807906d60b2c35d86b1053e455c8c58035019e3d6402881a12076050403d870b013a19dc04b83270952097c00a91eb01f6102c2ff89cc813b01e403d884d053e167203dc22900f20dac01a80cf034205040288f590d62455c8c587cd00f6073c076870b2096116203dc22900f20dac35880350e3e455c06781a102821f3435d82c30596414429f903b00a22a9c7ac829f231619c412f85b900f61c2c04e809709de127c00a8fb923d6102c34686890d2902762518e7d013901e601a809f20760334067871f04524bec0d0814101f21a242398331067201441b09213069a01e43ff82190c52040e1198081100501e606781a102821f7434b871f00f2057c07d80f101de0bfc2f0804301fe08cc35b83e3170903fe26085a512fd0336114803525f6027c06781a1028221a419c87dd00a22a4c1b080cd0636107c34b92131ef62ae45a18458819b1c7c114803525f6033c0d0814101f2484c3be80cc81f3125424c85b8819b00d497d809f10d20ce43ee869707b219dc23680cf0342050481d8a930452484c38f8aa71eae1164581870f0432048c2f187ff044e0a943ab81f30e8e43c204fc035226e3dac03c92fb0d760b2c3ff815e813b167451580370889010e4018232806b00d4021829f013a16cc21f834d019902768e089a7042208a450d809d006a010c1a68577145e1dcc47185b7072602042434043806a02741148a1b0422470407c80430b6e16cc0704043813e00d42b180f9045209748e082111436027402180ff0b7a01640e380da81ff08a450d82110b3903e604e809f006a03de2ac803681a316cc00340438086031e2ac82268087151c06385b10b66010c5468a431592296c55d40c7818e0344070c3932572121a068c5b70911031e38f88550e060dac35e855921f100d606889a712160abc07c82292382097442a836506d63d6406484db2076031c0a3916b074a027c04e81b11436084438f80ff1ef6481407d930f004e4a84207803501ee02fc1528a2501c203040f98429110e3fdc4708a6481ff16e4485825d22d6215413381c1066e0f6498791e523c608240de8113160d03e604f80ff01f20f8207fc25d23be27847b58b99042a4a4207dc05106f903e61d280d1013e0274114825d0362286c10889a7121647041a6870f0b26408c2dc860d06d6051c3178b052456167479180f909b6028c04080fb151a26ec1c2875681f703ec3a38aca81f7176441d8791033503e612e8f7b2456242c91e930f01ee26645358a25026a294207bc2a501ee02fc05385af137a07cc47540f78eae02fc0f980a7028632b45db8485194103864ca813514b1034604f80d10e1e0b4415740d184ba269c04f82af087606e438590230bde15dc75040bd974e31140b98c8a8143020401b409f813a084422c409d9216412a04dc2cf047a243a04ac16121f2289a048d18711762354207408d88d628f203ecea51af2063c64b40698a2635dc64a8e411d5e3ae47598125040612fa025ce95081a11542dc404380c2)))) (q (q (q (ReplayFast.packedGroup 6 0xe0c27283d500f501363798b0310ce07dc7f280c103da1d5c2958cbb0a2e35c2025ce6507ca3a1201ad081006a1f0a020c1a101ae00642dc80130032408c387900d207601440d0805d002a010486a870b0dae0bbc1cf83a3045203240bc82f30cd23d5c1b987d711760832020c0190026010402590d50026006400a81a101ae032481d805100ba40341cf834d01420e7c1d182290e1e164c8dd90250ea60d1436b83830a8216748c68acf06cd012e0208597073e0d340404041809a006600a81a101ae032481d805100ba004c80685b30ab2042400c804107aa0d3402582f301421faa025c3d5006a4204024c9f516460f9405b40418032156484580411662030c1dc8195032607cc62a4041803215641cf8b31069a028200cc5590b661dbc4e586990d5600bc8e686430c960b745188a2500320d6c14785ab06a62cba00cc0690fd500560d080d7019240ec028805d0026403400a87190daa1dbc5b781390e16223c2d989cb0d3200bc88783c9239a0d4c1ad80691665005608481a1019240ec028805d0026403400a889b0082012c2d9859d0b261c3c8118b050aea0bfc3348019110203a42ff8541062e0bcc024815d0c820f5a024c049006a19e200cc70f0b262c2c18c91f30a82079c1eb81270031012e009900d034240ec028805d002a010406b80c9009a15644ee804b00ea01942168393054a121c2c784bd008d01d604a86d7006e0382026c1a101ae16e2020c0d7019240ec03a804d0082450a03ac89b0dae19bc07782ed255e35841bd404d81ae032402680d7019240ec04f80f900823f34819866902c22cb43ff404d80a240ec02684710b2a23541d1908103a602f46238ba9190a026c63c404d81f235840e787d7074642040548c98808345ec067918c802b068406b80c92076014402e8013201a005403e85b30e1e1c2c36b859d0cd201048c684b322863f3404f80a918a101063878345115e06fc77a8227013e314200dc16b145607aa00ac01b004e3dd4161829f07461c74233857b0af2192423e86af0a16223c00a81ad0635006e38e80d7019216cc2ca820120462c142bf82ff013201d41a69101053e0e8c45d8f7b011d004e806903b00a206841a5809d00ba032406b8013009a16cc9068041003647542338815081a024404cc27116660e4c0c58b4e8123475481d8467081a20542d9804100ea0d348808325061a023e0408c51012209ba03ac39f0f8620745b882a50102053466585171b95010681d873f0e8243a48258e7d00023edc04786430ca60e7c3e18a810866098c4ec80c10891006e2d980d7019202e481d80750d8e0104059801b01761c6436a876f0a9e026445a80b10a2a36ca05dc39f0f8602ec6d8401b8172032406b804100ea149c2d986f3003612042cd839f0f862dec40e80bb104a04b4665401b8b3a16cc06480d700ea02cc05c80410d8e40ec38c86d50a9e026445a80b1003502ce35d830a80371b5438c86bd003609ac4a98515029a37546668dd90ffa145c516401b8a9e1b5438c8311037a15048f1801b256d02c636a828903d2078c1888a810cd2122c45940998daa032481d808f061a0f5c04c872f073a093c0a240998c860a32020c09900ea16cc38f91010586010436a876f239a153c12688b501622dcc2d380ea816309c40c58cc71b72145c6da404180ea0b0c38f80990b6640ec1b3859d011e0fd429f83a306b2141433b8041257e02a602385a50b5e2af204cc0750b661bcc81d8b3318a209bc04c9101058602a41b380bf011e0c341368dad0306358a054c2c30e3e160436a876f239a2be42a7824d116a03ac1a984fb100220bc40780a9185e2f0c28b8c3a8153121404988a1121d0266293808319a637bc5ef812d104a120424291b91bc501d62d9903b006e2ccc628826f0132020c6698b1f1bde2f7c0b9844700ea374c1cf839d0daa1dbc11b8707111e201c6a484851bc6416c93281bf116a2b646f3833b0a5a033204cc5810e3e44041618099013e1b543b791cd0e0e22d412680eb06a602a41728a6514d225aa04fc0bf014e011a04cc2c322021c7c26b82dd0132194c345836d16923b8c18686d5257e024204cc2dd0586440438f914309b610c432d847506d60db4020830d0a1a48dc3808091239a09345b980eb08920d4c37482e5191e25aa048c393017e09b45ff84851c9d013600981a101ae032481d805100ba02741a58091041e3dc408a804d0e321c7c32786590e360e9c3e184db044e2e02048c7eb00d2009c1a680810fd601a401390e900fb1fac07b85b880d3000440a86ab0b720b740634027873e1f0c06f401380a20d2c03480130122068406b903b00ba403403e802681231564381823080fb17c403e835d06be226c81d80418b721034208859b094e1b5c17f83a304c20ea43834027802635840348051069601f41ad835f0bae40340d080d7013a032481d805d004e16cc020859b123a46341d183270cee1f5c0b7850d039d011e535874714d901062c0835b0e8235841af836f1136051c2ce86d501622be412688b30e561c1c27d80470cba19a4345868d0c02010404880990f0a20ac71a835112b902660bd80fd11fe3bec4a24091920625644a38f3712cd0106020809101d602cc07e83eb132d02461e385a7035501065b980b301fa26d402089ae804f16e42ac87030129004e028834b00d2) (ReplayFast.packedGroup 6 0x1a1c05582c880fb00ac1cd80350071008601581b914fa01f4058802b037201f40aa8a7d010600160108004810700bc51a407d82aa00ac01a807d00731ddc026402b807200d42658087011e165c0aa80b300d6165c0aa802b073a00cc07e802f123e28ec1dc8749036e0a441198cd5010615f2059c0350996165c81d805102aa48ac20a801c812704fc385401d82aa00cc009801b02824354315801c811f132c2cb8155005e263a043c5970cea1aac3bb4039899600e2041d1cf236a2cb201cc597005e291201ac083007200d433690d71f0e165c2cd8a1f010e2af2041cf87006a0e6c01c866d21ae165c2cd81610106023c2d9912d0eee434c1ea85dd17b6377404985a71469023e7c381b9006a19b486b859702c2023c4518776811f020c01b8da2807300d41cd8f870b2e24c401a839b127e00e427f8f35006a19b486b839b06de3e1c2cd891f12361cf48474039806a0e6c493866d006a435c501866d1f0e166c516859714fa1b6c10f8039151e19f48388a870c2a15444a7407180262dba020c5b300261c2a01ac071006a0102032c69d0b660192020cf3506de3e1c2cb859b0b0201044c789891356268439e921a80830ee40208a0f011e29f2020c5db0b4e28b409b8a02806b3cd41cc8f870b2e01c42cd8041006a1dda020c90f131e26ac0a781cc806b3cd41cc8f870b2e093424d859b0db619b4029804101fa068c66982fd029e28d4049803519d501c679a836f1f0e165c2cd89bd151e02cc1cc8071127d02ce7c385970b36291455e87db143d01c65228abd0bd2024c0a7851c8043006c0a0922b0026014481d80b105023e1c315801d082200842f8926902d61ddc0a992c5009900766858071003902c636a81550162004c00d81410e1502c60aa86d50e3e2bc4017876f0162161c51a40b182aa00bc3b78ce901fa263a054cce915e647fc55b409f957628744b88e9b14d501d603a80c4813b0f040ab8356812f13bc6ba859524e241dc04b82f1067e16e204dc6bf002900b6836802c8133162c0a78f890ad5025681d80510c5101d62d086f10e220afc391807481230f448f8404b802a1afc962811e803b0cac00e8ed50a3234e200ec5130129005600a81b9002a35d47ba92d7012220fc8a485b7087e00741d2829107a900767ba8091229200542db8557254235d478a845b09f245440b440158a061c7402592a111460e0c099905108ce007400180148097012c048881525ba1162025c5030e3a012c04d8fb5229611dc73e83d507b22b1c16a815902b61a4c2fe884b0ed207ec14381af0132081c58c85e50bf5026604c804a8137012c04d8099813a02647d4886308b102768a485b325ad026e062804b0a0616f42cb845925ba4b6c1e6862f20da0d0c1a48c6a81333dd42d991488097012c1dc8741076227ca025c0990a06012c2d9853e8097026478a8f7525ea10243ee84c90096055422c40998b7a1d042cb8458812b144469540918706485c157408f86ea0d344d5808301b101f60aa869880f71b5438c82bd0d8a04cc1574075856e0eec280863b0882140497e407385be42140d7406d829e162c6d0406ba272126c91585ba80d314e457d40658026266a031c0a713f9017e0a680d880bb09947d2842b00e6109c26b85432326081a024c77315f900d600d912d0069010e0fe8a2680832dbc2ac8f870372152c1038013827e004a01ac133008204cc09f806d00862f245cf8bd1031a2f3414180348087061c0c2813f182e2edc615806d05060f9460640418306062c5e8403587ca2f1a00dc013201a40ec02881a100ba032400a801b0212009c02185b30b36165c0248035008218a402f877701c9017e0f485e715ad01063bb8040809b2af415a8aca8093017c79a81d300c644d2021c0d7207612b40178100806b005400d900d002640ec0d0805100ba032406b8109004e16cc2cd85970e521cac02687770b021c64021803520d20584029885f226900d6028903b006a18a4020c2330bd228a201ac98700820f9401a8271023a062c0c8888f1a81010e021806b0092014e834816110be0372026c04d20d205846b085f110be2034035804304661ae439c8b73032a320a026c1c3009a1ddc5b98399015d0136664804b8eee17a2024c3e516650106020832f12ee29a45604041929629a44d74035806a29c4197899e806b1d244dc8a5f0bb6294a013c01508b2006e01381090035009e028903b002a3edc3148013004e042401a4027802a40ec0288fb70c52004c021823300820d340818109004d01061cf87c30d6d00d60218151004f007c01180fd1705008e53e85a505ad007e4d585a516f1006e028903b0342035c00a805d002616cc119801b02a212b40178a2d131e28d407e832f1f7d006e81d900d002a01447db862900ba16cc11980130aca1d042fc92d71cfa412c545801f1456006c1cf82f3119e05ac07f87ea803700d45924015834240ec028805d0026403400a8001021200642d9904b0e822a2c00d82f3006a012200dc4390035007e7db886503e2007c01192c502ba009a00cc70b0e1e1b5c7db8668802b042400c80150342035c06480b92076014402e8013201a010402590d50069012e2c98065009a012c02980bd1d1206446b64053840a321473481911ac9013609581291d09012e2c9806503f2012c026844700a63ad40c88c9280cb)) (q (ReplayFast.packedGroup 6 0x1d2c003903b1f6e1d0400c8e7d0bf2115c894806e800f1d040368007046501b62c5806d20d2385a02dc0930c5e016a039c057126101be4828925126e413c49640578bf201bc54d806f0bf21d0473e80151f6e031c00bd04b0ca2190c3a082d51f6e39f41a691d5053e119c02b857f0af6016c357850b00c216cc028903b225244b40448017048601cc312870b0205031e153834d07160d6c155906d22da0144482808103e22322037d2c50bf20e2c73e874b120a246c4928233227a02f42d5892c801b01bc033800c817b1d042ac80bc818709b462c403182462124028917e804f009c894803081830ebc72440bf952e25a452e80551569017602e808c817b0064157405d818a01f4041805500d5007e00f805c80ab076c34083c2807700ec02a409f80ee0adc04540038e3a125c00140018002027a023c001008d02ee00082a8817300044c840b780021722059c00106d102c60008ff4815f00048224095800223ba049c0010741023e00089ba811b0004554408b800227c2043c0011591020e0008a6a80fb00044b8407b80022b7203bc001143901c60008aba80d700045684065800223ca02dc0010745014e0008a42809f000449e404180022a3201ec001073d00e612a827c806b00042ce4019806a3edc73e85f900820f4401c90d32076014401e8a8105ea0062020c0351f6e39f4962903b007a2a040338fd720a100e601a8fb71cfa17e401c91c520760b0201cc001007208ca01ed03b15262a0201cc74b013d00d60a08f4b000216cc96b85591cfa17e4894904b151622ac4b88001151a290c5358abb0b061b62019c001054900be3ec88710eb607d2013cf5322521702011c0010209007e1aa8fa508560792004c09b0a060074000873700123c540dc88a308b1002600080090e6e011a00ec4c70035002625d85af003a0054281853f022e14f404d8d750e6e0084000802711460024227824901b500762d7809b002a04546ba85030ab21d1c00e801e8043000422c401f8002026c0f7401d80020ee43a48a471522163c07e8d3b19d6349c2d99177003600740998492803b0c5429f400d8abe1172002c3ed127d000600e81510e6e001400082cd07364c8c17d8a3500b63edc5078ab50e2e171473e904b14ba19ec3488463043a25a2000c005003a05444d5800d14fa03f47c38aaf000208cc1978fb700d62ad4310804f1a26004c676400d800208cc002801d02a226ac1c2849b14fa3edc07e800d002616cc04a8a28801b00740a88fb7156a126c4d58233065e00c466e8cdb0e561ca42758f8b19da3cc40278aae8003001400e815113561dbc0008e7d08fe28d452e8a97005e16ac24d8ae914f9001600f801d02a21c6400286d50ede000423f8021037200c482587412036058c3218b1105b6245c118800c804300143b7802f004628b2002c033000a007c00e8151049a28b45018e6b04ea008441a89271faa0e6c0714033800a008c00f801d02a200cc1cd805b029e00740a881611f6e368c2d980951bde0cd46fa40338466001401180330b0e007c00e81510936263c3dc814f10fe20d4487878f050205844c48065011605f2019c01d0b0e007c0a882cd01fa126c0a78aff09fe1c548638cd3105e05841f492c50189008e2c3801f02aa00bc4c7814f09ce1272002c01f003a05442cd80330b0e053c00281611be100162cd8033264600740a88004803f00740a8802326463c742cd806b00661d042c39069003e03f40a78cd0804700e41cd8035004600742d2814f0b0e39f43a08a25124a0f4c4fe4039806a008c00e815100d6058400f814f01fa00e411990b1065e004c664403981fa007400090b0806b00740a88281006a1b6c02d866d1e6a014c0358fad054e008c00f86d301fa00f401c8352807b053c6634035803a0544140805b004613fc38a803521ba00e600e81510502016c00f92c5018a13fc7db8715029e169471a882f1cfa184201ac01d1f5a4b147db8151018a437400f895b0c2628fa011c01d02a2008a010c01d2362087a00ec035004200f400e8567007100f63b78021003a00d401e808d145a176c4c7403d803a1dbc01080350e321b54578802f008206e401e84650b12081c2a380710ace0ee401b8e1f01ce41a416d8a0d1ea901c615a8a8f136a2a8407e823f0b4215a201ec0711145008600e8567259e008450f801d0ace0e6c0aa92cf004202bc2c083ab00ee216401e892a80ef4c8c0108a44807b4ad449f402b82ae3772010c01d0ace4b3c01a856702c2053c2d383b9060e377200ec02b003a1d2455e401d803a00ac3bb8ac0803b00f400e802b02aa016c01085b321a60f540b086d5012601ec0d080c9043612d200ec02100a240ec3b786d5006a48ac20a80410039008638c86d50042081c2ac8563162200f4015803500ee016c1638161062501de015803d0042081c2ac85bd14fa1dbc01a849b0f3601dc01b82db15dd01de55989af14723cdc499403d804200ac38c839b0cea0a040b0807d0daa1aac020901b114600f41eb8b11062500f603e86750d5600d4015802107361b543b780410062158495c88a320360a0438c822502ee00f4150808310a201dc13040838daa1c6482a8213240a1a842e8403d80fa19d43558035005600841cd86d5008200c42b0901b02ee089445182810e3245c4150885100ee09847bd80cb007a) (ReplayFast.packedGroup 6 0x2d52001c06500160114045805d0056013c8d08ae10e3a099c15d8afb0006021403f80490dc2434c2128059007d01960278161005501760058e7d0041013e022808b009e0f2c010802b008a022c027835b0e3e2c4c02e8071008200ac027835b069a020404791ff070a32ba027c02b00ba01c4032807d076a0d34040804501160b0c005808d23e221b403d81d50dd21ed402789e100d90196015805d00e2011404581fd07920d34040871f00162bec8f8804123fe023c03d80fd0772349a02ec00b008a022c02e910900f501762b38057077200ac0a380450116023459e853700fa0a4c05c400b811a020c02e807b0b521ba4005802b028e011404583b90806350c03e888911160a4c1e4841f0f2e1f84035836f0336066443a80a30216075418e828906420a541f3405d80160114962808a801701dc041802b008a022c04685ab0756226c8d0803b00fa027c71c805d00d601ec376867f1a8621d4005888503aa023c40c80b10eed00ae022808b011a00ac03d92c50e8201dc1e78e7d00fa020c029c5ab00770dd489e40359cfa01ea015c08d0b5a022404686e9008a022c0159271229616040dc859509f6014c01a807d2202212c2fe807724ca06a40a68de317be12146f540358082447c5a088851106013c4078f0d0f0e11e403b829f22ae0dbc047837901fa22840c08d34805701c40158089011a1ba4022808b029e021c01d84171dea02ac03e81d5223e00d4416403b829e024c015808d0a021ba4298854700ca220c7d091d108ca00ec01ac46500a6118431f80890d16023401a814f12761cdc03783d700e61f4c057406f808a022c88081e900ee2c5411a8ae5009d019604686e9008a022c88f874900fa08cc88090d300ee0274047403b8126023428086e90a6214d4086810f0bea00d40a7893b011212ec022808b012a014c2778deb09c6202440287a3007601948e8875b1112447c39d807d03be18e488081a510b601da032c09500ca18fc23481d7034a01f442d806e8077111c374803b016a00943cc8637209102d601d819a810f01c4046803500d604ec4418fa10a02021a055c68b0c15024e01a808d0dd20114045881710323e84442911f0e7601f431b910123a2055c03b402b806a024c0158076812700d4022808b058644041b68229054e02bc73640898112020a01ac737008a00d2044c045011602341dc8089012601f405581d503d221d403540ab811201dc341808d0156002c04740ab811a1a0c2d486e907721cec4418fa1011201dc44288191e1a024c03e809f01561104038871d0e6e0114045802101630aec57d833709f62d1c18d40ab808a022c046863f069e023c15d804109fa1b8c29a8233021606ea04fc0450116023420b841d1dea01aa049c0770d0602342d486e907721cec4418f0d08f10226341808d0b521ba41dc873b11121e5c44387b7008a022c04a82c3220201f405390ed009e455c047819b033a052c085804101fa02240ea831b241a004c6754089814e1a0c2d486e907721cec44387b709a209ec13984190836088414d8299172901b604785ad008247fc4f3405d808a1cfc045404585ee011402e807a808b023437882f70b5a0f14022807d223e220c786806d00ee027c0a68f9080db02342d686f1008a01f488f88831f42221440c83c50e6e044417b804109fa14d4049806d010f01c402b8a4880db01b41ec8d80808b0224046804500e2053c05a4045845e021c1338777078a02342d680b10276350c035808303c21e945c580ab008a1172055c0ab09e60b72058c08d008213f41e285ad02221bc4442888910321e5c29a819d082e028c049869308a1024e3bb8737011a020c049841d00d5022604685ad0111021e3bb808d011e010415983c50b5a1c4c08886f109fa1b4c5ad80b700d601f4058808703aa0c143e387c90dfa221431a8ea2810f1bc4429860b010e105c36881c4816f0acc2d6871302221bc417b911f110a1f2440c870d0ee214d404387af00d502d62d68b0909621e4c31b82ac8127020c03d87ed110a2064020808d0222020c2d586f105ee13f405a8535082e42dc30580870b861b3c04940b5811a020c2d5804109fa031408886f103aa02ec03580b5010e030c03d83c50fda1a0c44282e30f92151c05b830306422d0a061c0b5010e02340628111008213f404185ab03aa02ec03583b1018608cc7d682468187075408886f10d4642aa05ac0c50762023402080830d9e170c062811109fa16ac0ea80bb00d6024c37880b5060a1f1c42e8713209601ea05dc41d0cfe0b8205ac0c50566023c05d807b1f5a099c38f8121011a020c2d580c5022201f405a80a718b102ee06282b3011e099c0ea808d0106010427e81110de21fb4341888505c61f242a380b721820c0a049c5ab09fa031408886f10ca61a3434480b100f6447c1e380a70e26220c444885d0f2e0ac40cf81470a1d017673e904b1f6e1a4402e4089880e01da039c07d190e0232034cf7321a601a41504035875a022c01a806fa20201da036c2ab0d6a452a02dc0c31ac5015e05d85870b16010201ac07b076e01f2011c0c91711003e36b82670d621abc15785b901aa48ac8be805b007a00d4117825304b22b7c0d0813302461a341168a0108fa11ec00780f280331b5c13382af0246014481d83410f81001e00380570045001e01180730716))) (q (q (ReplayFast.packedGroup 5 0x14cc4558547055e009c40d8019049642bc02d8d6a801b00042c2800b0d96003c0068a091f5a39f44b28a6914ad00360a7800107161d041d285a10922026441a86310f32009445280c51cfa4b1439f806312a5001600580011556001455e800d137a127487d8490801b001455e800b155600dc006400f87161aca006c00107161614365814f15ee02643e880070c6609a496086dd143d0016000800d001e1644005834d01420e2c00880610b66165481d8a45065221ec3c68013000e44b40028efb226230ec0a3851708ce103461740138e3a0e544f0915700f215d41f78039215d0046006800f00020e2c2c8800b069a028400883951d75004600680010b22002c1a680a10022004c5b982a71cfd004e007826700860032008c001001a003c00387f110e21e4443b88190b22099c005834d01421c7455584fd11ee23ec3658711018a0ec43788111057222940ce85330a6a051c0a581490a92153420b8029227e49c40598a6d07b205fc052841b15a61d443b08121050a0a746b4400f800222ac4de80fd00020e442c8800b001a0d340508aab027a0314161801103720184068922b0b2a004c3858d111a3e003c1f28d04802302a491580130036343c033813307ca0c6418d820b1a0500360058aab0002287c4c180c5070216441d58b2700be001c4de80210576099c38e80690dc22bec19b90d307ae29bc18d850b08be058c8f984c303921892005c00100120e2c001800b013635d44de8a45065221c4793800d07e2287a006c50301360d3404085e9022a0074675400b8016002401580208017000c0048abd00020e2c06283b10016287c0ab908d251600ba005c0090002000c55e838b001629140a7801080171c7c00480210ab2000c55e80010716002c133800d0c5e1c2c7fd86c50a0a0cf412082070a8605b4011900d0062007c30a804704d21f92018c2670e16081c0628ad3006210bc83986dd07b225cc40d8b730181002e026866f0dae40c438591fb027e0aba004c0bd04661d2c00040038e8e00060058009000639f4000400380060082000c73f258a0002001c00b000600ae2ac90d3007a0aba005c00b006a000c015803d8ab200740099022801700d4001802b017a01ec04583b30ab2002c133800d1ff60a2c306803d0106007c035813b110e211c3f484171fa500f6001802b017a01ec04583b30dd60024038931311063e84004807104f2010201ac003060200ae010800900e239f42fc808300fa015c534400b801201c400585a50105002e00480711cfa169c03d4009801601ec00480028017012c001c003001602342d680348007013c03b837500560104001808f007a) (ReplayFast.packedGroup 4 0x140194009801a001c17b8014800f00140038009006500360028a7c800f00144eb8003151e4b14003400b8d122a1a003c00514062a3c53a8e7d0e7e29440298960800b001c0018004800f00340058001000e2a5c2c88fb71546003c1a692c51f5a39f404080c512ca295c0ed80a700220184028912903e23202008c02d1961003e0058007001a2a5c7db8aa3000216443a083a50d9628241c08b27029a1d5449687b30bf2259411183bf0cbe199c3308a31153a165423891d50ffe025c016837715c203c43578a57109e057411c80a704ee31fc25b8ca5052a17dc05685e31965001e2fc800f001a39f4003896914ba0b4c01d8a0e800f0004007874100220e2c73e8591074a002c0698fb7086a001c4a9895f12da05342d5841d00be3b946f389490ae6180a003c0010e820e2c73e8591074a004c4fe8b270d3605341df805f000e1f6433089990f1a29940bd88ab01ea0722009c5ab014e00ec2d58fb714321074714888d194d00460078001018a260c4a980911f6e27f402a8a18801f003496280c51cfa3eb427e800b027a003c7db80be801f4b1406281111cfa3eb41a6871b01023edc007895f129225b4133862f083a04845b58d88801f0d3404092c5018a04443788e7d1f5a000400788a5163a051c4cc9157002d003e7db87951032)) (q (ReplayFast.packedGroup 2 0x24002800300e9002600680010e9608cc05e800b1cfa002400392c5018a053c4529087092100160028a028017001453a4009800e16842d28a56800700140018a8f000e1cfc73e89611d362942003c009000e00140078a75000a00cc0028e7d1f5a412c528800b12c1003e003863d0019002e02a800a801b) (ReplayFast.packedGroup 0 0x68001000e1d2c11980bd0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27695 : (runProg 6 (evenMask 217) (s27695,get4 s27695 0) p27695).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h32 h56 h64 h78 h79 h96 h106 h111 h112 h120 h123
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u16 := (R u32 (R u15 (R u14 Z761 14) 15) 32)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s27695 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3684,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z984 4),Z5541,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1729,Z6818,Z1729,Z1729⟩,⟨Z2646,(R Z7430 u16 16),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z213 65),Z3881,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1162,(R Z5766 u106 106),Z1162,Z1162⟩,⟨Z1924,(R Z6968 u111 111),Z1924,Z1924⟩,⟨(R u53 Z2819 53),Z7683,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z487 u78 78),(R Z5063 u106 106),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1364,(R Z6158 u111 111),Z1364,Z1364⟩,⟨(R u57 Z2095 57),Z7112,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3093⟩,⟨⟨(R (R u14 Z678 14) u16 16),(R (R Z5323 u56 56) u120 120),(R (R u14 Z678 14) u16 16),(R (R u14 Z678 14) u16 16)⟩,⟨(R u14 Z1510 14),(R Z6560 u111 111),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2348,(R Z7262 u111 111),Z2348,Z2348⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3725,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1036 53),Z5586,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1788,Z6844,Z1788,Z1788⟩,⟨(R Z2713 u120 120),(R Z7462 u16 16),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4297 u56 56) u120 120),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1209,Z5806,Z1209,Z1209⟩,⟨Z1964,(R Z7013 u111 111),Z1964,Z1964⟩,⟨(R u57 Z2921 57),(R Z7730 u111 111),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z545 u79 79),Z5137,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1394,(R Z6294 u16 16),Z1394,Z1394⟩,⟨Z2160,Z7137,Z2160,Z2160⟩,Z3158⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z5378 u56 56) u106 106) u120 120),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z6716 u16 16),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u15 Z2414 15),(R Z7303 u16 16),(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3496⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3782,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1093,(R (R Z5702 u56 56) u120 120),Z1093,Z1093⟩,⟨(R u4 Z1831 4),Z6888,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2736 53),Z7526,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4520,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1271 121),Z5836,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1986,Z7047,Z1986,Z1986⟩,⟨(R u57 Z2947 57),Z7772,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z590 68),Z5191,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1441 u96 96),Z6358,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R Z2239 u123 123),Z7176,(R Z2239 u123 123),(R Z2239 u123 123)⟩,(R (R (R Z3260 u111 111) u123 123) u128 128)⟩,⟨⟨Z895,Z5416,Z895,Z895⟩,⟨(R u15 Z1569 15),Z6740,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R (R u112 Z2506 112) u128 128),Z7348,(R (R u112 Z2506 112) u128 128),(R (R u112 Z2506 112) u128 128)⟩,Z3569⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3839,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1125,Z5730,Z1125,Z1125⟩,⟨Z1871,Z6923,Z1871,Z1871⟩,⟨(R u53 Z2758 53),Z7645,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4635 u56 56) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1326,Z5986,Z1326,Z1326⟩,⟨Z2030,(R Z7074 u16 16),Z2030,Z2030⟩,⟨(R Z2998 u106 106),(R Z7824 u111 111),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R (R Z5273 u56 56) u106 106) u120 120),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1485,Z6462,Z1485,Z1485⟩,⟨(R u112 Z2285 112),Z7217,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3351⟩,⟨⟨Z950,(R (R Z5477 u56 56) u120 120),Z950,Z950⟩,⟨(R u64 (R u32 Z1619 32) 64),(R Z6780 u16 16),(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨Z2601,Z7373,Z2601,Z2601⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3691,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z999 68),(R (R Z5555 u56 56) u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1738,Z6823,Z1738,Z1738⟩,⟨(R Z2663 u123 123),(R Z7439 u16 16),(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨Z225,Z3885,Z225,Z225⟩,⟨Z1176,(R Z5782 u106 106),Z1176,Z1176⟩,⟨Z1942,Z6976,Z1942,Z1942⟩,⟨(R u117 Z2843 117),(R Z7694 u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z5076,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1369,Z6196,Z1369,Z1369⟩,⟨(R u121 Z2126 121),Z7118,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R Z3100 u123 123) u128 128)⟩,⟨⟨(R u15 Z719 15),(R (R Z5336 u56 56) u120 120),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u32 (R u14 Z1514 14) 32),Z6614,(R u32 (R u14 Z1514 14) 32),(R u32 (R u14 Z1514 14) 32)⟩,⟨(R u14 Z2357 14),(R Z7275 u111 111),(R u14 Z2357 14),(R u14 Z2357 14)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3732,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1058 117),(R Z5663 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1802,Z6852,Z1802,Z1802⟩,⟨(R Z2717 u120 120),(R (R Z7471 u16 16) u111 111),(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨Z304,Z4337,Z304,Z304⟩,⟨(R Z1231 u120 120),(R (R Z5812 u56 56) u120 120),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z1968,Z7022,Z1968,Z1968⟩,⟨(R u57 Z2928 57),Z7739,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z5154 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1399 32),(R Z6306 u16 16),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2194,Z7148,Z2194,Z2194⟩,Z3203⟩,⟨⟨(R u65 Z843 65),Z5388,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 Z1555 32),Z6721,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2418,Z7323,Z2418,Z2418⟩,Z3530⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3791,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1101,Z5706,Z1101,Z1101⟩,⟨(R u4 Z1837 4),Z6892,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2740 117),Z7569,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4556 u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1279 121),(R (R Z5858 u56 56) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2001,Z7057,Z2001,Z2001⟩,⟨(R u57 Z2951 57),(R Z7788 u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u15 (R u14 Z600 14) 15),(R (R Z5204 u56 56) u120 120),(R u15 (R u14 Z600 14) 15),(R u15 (R u14 Z600 14) 15)⟩,⟨(R Z1445 u96 96),Z6382,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2244,(R Z7185 u111 111),Z2244,Z2244⟩,(R u64 (R u32 Z3271 32) 64)⟩,⟨⟨Z908,Z5445,Z908,Z908⟩,⟨Z1590,Z6753,Z1590,Z1590⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7353,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3575⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3859,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1129,(R (R Z5747 u56 56) u120 120),Z1129,Z1129⟩,⟨(R u53 Z1888 53),(R Z6934 u16 16),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2762 53),(R Z7649 u111 111),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4696 u56 56) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1334,Z6022,Z1334,Z1334⟩,⟨(R (R Z2054 u48 48) u56 56),(R Z7078 u16 16),(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u57 Z3011 57),(R Z7834 u111 111),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u14 Z658 14),(R (R Z5288 u56 56) u120 120),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1497,Z6495,Z1497,Z1497⟩,⟨Z2316,Z7234,Z2316,Z2316⟩,Z3357⟩,⟨⟨Z961,(R (R Z5495 u56 56) u120 120),Z961,Z961⟩,⟨(R u1 Z1663 1),(R Z6784 u16 16),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2606,Z7384,Z2606,Z2606⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3712,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1008 68),Z5564,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1762 u106 106),Z6829,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2690,(R Z7445 u16 16),Z2690,Z2690⟩⟩,⟨⟨(R u14 Z243 14),(R Z4151 u106 106),(R u14 Z243 14),(R u14 Z243 14)⟩,⟨Z1180,(R Z5786 u106 106),Z1180,Z1180⟩,⟨Z1951,Z6992,Z1951,Z1951⟩,⟨(R u117 Z2847 117),(R Z7702 u111 111),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u15 Z512 15),Z5087,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1375,(R Z6234 u16 16),Z1375,Z1375⟩,⟨Z2147,(R Z7125 u111 111),Z2147,Z2147⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u15 Z723 15),Z5360,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u14 Z1519 14),Z6654,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u14 Z2367 14),(R Z7294 u16 16),(R u14 Z2367 14),(R u14 Z2367 14)⟩,Z3460⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3738,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1065 117),(R (R Z5676 u56 56) u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1815,Z6861,Z1815,Z1815⟩,⟨(R u53 Z2724 53),(R (R Z7483 u16 16) u111 111),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z329 u79 79),(R (R Z4356 u56 56) u120 120),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1235,Z5825,Z1235,Z1235⟩,⟨Z1972,(R Z7031 u111 111),Z1972,Z1972⟩,⟨(R u121 Z2934 121),(R Z7751 u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z5168 u56 56) u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1409,(R Z6318 u16 16),Z1409,Z1409⟩,⟨Z2210,Z7158,Z2210,Z2210⟩,(R Z3207 u128 128)⟩,⟨⟨Z864,(R (R Z5404 u56 56) u120 120),Z864,Z864⟩,⟨(R u32 (R u15 Z1559 15) 32),Z6725,(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨(R u112 Z2491 112),Z7333,(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3536⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3803,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1110,(R (R (R Z5713 u56 56) u106 106) u120 120),Z1110,Z1110⟩,⟨(R u68 Z1853 68),(R Z6898 u111 111),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2744 117),Z7612,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4576 u56 56) u106 106) u120 120),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1310,(R (R Z5864 u56 56) u120 120),Z1310,Z1310⟩,⟨Z2009,Z7064,Z2009,Z2009⟩,⟨(R u57 Z2955 57),Z7801,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u14 Z605 14),Z5221,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1470,Z6402,Z1470,Z1470⟩,⟨Z2266,(R Z7193 u16 16),Z2266,Z2266⟩,Z3319⟩,⟨⟨Z915,(R (R Z5460 u56 56) u120 120),Z915,Z915⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z6761 u111 111),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7358,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3873,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1146,Z5751,Z1146,Z1146⟩,⟨(R u117 Z1905 117),(R Z6941 u16 16),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2786 117),Z7663,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4714 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1338,Z6086,Z1338,Z1338⟩,⟨(R u112 Z2061 112),Z7091,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 Z3015 57),(R Z7846 u111 111),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u14 Z662 14),(R (R Z5308 u56 56) u120 120),(R u14 Z662 14),(R u14 Z662 14)⟩,⟨(R u32 Z1501 32),Z6517,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2321,Z7249,Z2321,Z2321⟩,Z3385⟩,⟨⟨Z968,(R (R Z5504 u56 56) u120 120),Z968,Z968⟩,⟨(R u65 Z1698 65),(R Z6789 u16 16),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2610,(R Z7392 u111 111),Z2610,Z2610⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3719,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1015 68),(R (R Z5577 u56 56) u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1770,Z6839,Z1770,Z1770⟩,⟨Z2700,(R (R Z7450 u16 16) u111 111),Z2700,Z2700⟩⟩,⟨⟨Z270,(R (R Z4240 u56 56) u120 120),Z270,Z270⟩,⟨(R u32 Z1187 32),Z5794,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z1959,(R Z6998 u111 111),Z1959,Z1959⟩,⟨(R u57 Z2916 57),(R Z7715 u111 111),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z535,Z5101,Z535,Z535⟩,⟨(R Z1390 u123 123),Z6278,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2154,Z7131,Z2154,Z2154⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R (R u15 Z728 15) u16 16),(R (R Z5369 u56 56) u120 120),(R (R u15 Z728 15) u16 16),(R (R u15 Z728 15) u16 16)⟩,⟨Z1535,Z6694,Z1535,Z1535⟩,⟨Z2382,(R Z7298 u16 16),Z2382,Z2382⟩,Z3467⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3763,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1077,Z5686,Z1077,Z1077⟩,⟨(R u4 Z1822 4),Z6874,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2729 53),Z7502,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z334,(R (R Z4406 u56 56) u120 120),Z334,Z334⟩,⟨(R u57 Z1250 57),(R (R Z5832 u56 56) u120 120),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z1976,Z7042,Z1976,Z1976⟩,⟨(R u121 Z2943 121),Z7761,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z583 68),Z5186,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1429,(R Z6334 u16 16),Z1429,Z1429⟩,⟨Z2219,Z7165,Z2219,Z2219⟩,(R u64 Z3221 64)⟩,⟨⟨Z885,(R (R Z5412 u56 56) u120 120),Z885,Z885⟩,⟨(R u32 (R u15 Z1563 15) 32),(R Z6733 u16 16),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R (R u112 (R Z2501 u111 111) 112) u128 128),Z7338,(R (R u112 (R Z2501 u111 111) 112) u128 128),(R (R u112 (R Z2501 u111 111) 112) u128 128)⟩,Z3543⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3830,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1117,Z5723,Z1117,Z1117⟩,⟨(R u68 Z1860 68),(R Z6914 u111 111),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2749 117),(R Z7640 u111 111),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4620,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1315,(R (R Z5869 u56 56) u120 120),Z1315,Z1315⟩,⟨Z2026,(R Z7070 u16 16),Z2026,Z2026⟩,⟨(R u121 Z2976 121),Z7813,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z644,Z5250,Z644,Z644⟩,⟨Z1475,Z6418,Z1475,Z1475⟩,⟨(R u112 Z2274 112),(R Z7198 u16 16),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3335⟩,⟨⟨Z926,(R Z5470 u106 106),Z926,Z926⟩,⟨(R (R Z1604 u79 79) u96 96),Z6769,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2582,Z7365,Z2582,Z2582⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3877,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1154,(R Z5759 u106 106),Z1154,Z1154⟩,⟨(R u117 Z1913 117),Z6949,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R Z2805 u120 120),(R Z7675 u111 111),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u14 Z452 14),(R (R Z4718 u56 56) u120 120),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1343,Z6138,Z1343,Z1343⟩,⟨(R Z2079 u120 120),Z7107,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u64 Z3071 64)⟩,⟨⟨(R u14 Z672 14),Z5312,(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R u14 Z1506 14),Z6538,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R Z2344 u111 111),Z7253,(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3418⟩,⟨⟨(R u4 Z976 4),(R (R Z5528 u56 56) u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1712,Z6802,Z1712,Z1712⟩,⟨Z2634,(R Z7413 u16 16),Z2634,Z2634⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3686,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z986 4),(R (R (R Z5547 u56 56) u106 106) u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1734,Z6819,Z1734,Z1734⟩,⟨Z2649,(R (R Z7431 u16 16) u111 111),Z2649,Z2649⟩⟩,⟨⟨(R u65 Z214 65),Z3882,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1163,(R (R (R Z5775 u56 56) u106 106) u120 120),Z1163,Z1163⟩,⟨Z1935,Z6971,Z1935,Z1935⟩,⟨(R u53 Z2820 53),(R Z7685 u111 111),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z5065,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1366,Z6162,Z1366,Z1366⟩,⟨(R u121 Z2121 121),Z7114,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3094⟩,⟨⟨(R u15 Z716 15),Z5324,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u32 Z1511 32),Z6562,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2353,Z7266,Z2353,Z2353⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3726,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1038 53),(R Z5653 u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1789,(R Z6845 u111 111),Z1789,Z1789⟩,⟨(R Z2714 u120 120),(R Z7464 u16 16),(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨Z281,(R (R Z4298 u56 56) u120 120),Z281,Z281⟩,⟨Z1211,(R (R Z5807 u56 56) u120 120),Z1211,Z1211⟩,⟨Z1965,Z7014,Z1965,Z1965⟩,⟨(R u57 Z2922 57),Z7733,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z546,(R Z5138 u106 106),Z546,Z546⟩,⟨(R u32 Z1395 32),(R Z6298 u16 16),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2161,Z7139,Z2161,Z2161⟩,(R u64 Z3170 64)⟩,⟨⟨(R u1 Z814 1),(R Z5379 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1552 u78 78) u96 96),Z6718,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2415,(R (R Z7304 u16 16) u111 111),Z2415,Z2415⟩,Z3501⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3786,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1097,(R (R Z5703 u56 56) u120 120),Z1097,Z1097⟩,⟨(R u4 Z1833 4),Z6889,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2737 117),(R Z7528 u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4538 u56 56) u120 120),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1274 121),Z5837,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1990,Z7049,Z1990,Z1990⟩,⟨(R u57 Z2948 57),(R Z7773 u111 111),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z592 68),Z5192,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1442 u96 96),Z6362,(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨(R (R Z2240 u111 111) u123 123),Z7178,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,(R (R Z3263 u111 111) u123 123)⟩,⟨⟨Z897,Z5417,Z897,Z897⟩,⟨(R u15 Z1570 15),(R Z6745 u111 111),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7349,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3570⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3840,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1126,Z5731,Z1126,Z1126⟩,⟨(R u53 Z1874 53),Z6924,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2759 53),Z7646,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4677 u56 56) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1328,Z5998,Z1328,Z1328⟩,⟨(R (R Z2051 u48 48) u56 56),(R Z7075 u16 16),(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,⟨(R u57 Z3002 57),Z7825,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z5274 u106 106),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1487,Z6474,Z1487,Z1487⟩,⟨(R u112 Z2287 112),(R Z7224 u111 111),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3352⟩,⟨⟨Z954,Z5480,Z954,Z954⟩,⟨(R u64 (R u32 Z1621 32) 64),(R Z6781 u16 16),(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨Z2602,(R Z7374 u111 111),Z2602,Z2602⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3694,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1002 68),Z5557,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1744,Z6825,Z1744,Z1744⟩,⟨(R Z2665 u123 123),(R Z7440 u16 16),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z228,Z3886,Z228,Z228⟩,⟨Z1177,(R (R (R Z5783 u56 56) u106 106) u120 120),Z1177,Z1177⟩,⟨Z1945,Z6982,Z1945,Z1945⟩,⟨(R u117 Z2844 117),Z7695,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z493,(R Z5078 u106 106),Z493,Z493⟩,⟨Z1370,Z6198,Z1370,Z1370⟩,⟨(R u121 Z2128 121),Z7120,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z3101 u123 123) u128 128)⟩,⟨⟨(R u15 Z720 15),Z5338,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u32 (R u14 Z1516 14) 32),(R Z6618 u111 111),(R u32 (R u14 Z1516 14) 32),(R u32 (R u14 Z1516 14) 32)⟩,⟨(R u14 Z2358 14),Z7278,(R u14 Z2358 14),(R u14 Z2358 14)⟩,Z3455⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3733,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1059 117),(R Z5664 u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1808,(R Z6853 u111 111),Z1808,Z1808⟩,⟨(R Z2718 u120 120),(R Z7475 u16 16),(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨Z317,(R (R Z4353 u56 56) u120 120),Z317,Z317⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5813 u56 56) u120 120),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z1969,Z7023,Z1969,Z1969⟩,⟨(R u57 Z2929 57),Z7744,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z5156 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1401 32),(R Z6310 u16 16),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2196,Z7150,Z2196,Z2196⟩,Z3204⟩,⟨⟨(R u65 Z845 65),(R (R Z5393 u56 56) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 (R u15 Z1556 15) 32),Z6722,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R u15 Z2419 15),Z7328,(R u15 Z2419 15),(R u15 Z2419 15)⟩,Z3531⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3794,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1102,Z5707,Z1102,Z1102⟩,⟨(R u4 Z1838 4),Z6893,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2741 117),Z7593,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4557 u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1280 121),(R (R Z5859 u56 56) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2002,Z7058,Z2002,Z2002⟩,⟨(R u57 Z2952 57),Z7789,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u15 (R u14 Z601 14) 15),Z5207,(R u15 (R u14 Z601 14) 15),(R u15 (R u14 Z601 14) 15)⟩,⟨(R Z1446 u96 96),Z6386,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2245,(R Z7190 u16 16),Z2245,Z2245⟩,(R u64 (R u32 Z3277 32) 64)⟩,⟨⟨Z911,(R (R Z5450 u56 56) u120 120),Z911,Z911⟩,⟨Z1592,Z6754,Z1592,Z1592⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7354,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3577⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3861,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1134,(R (R Z5748 u56 56) u120 120),Z1134,Z1134⟩,⟨(R u53 Z1891 53),(R Z6935 u16 16),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2763 53),Z7650,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4710 u56 56) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1335,Z6066,Z1335,Z1335⟩,⟨(R (R Z2055 u48 48) u56 56),(R (R Z7079 u16 16) u111 111),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u57 Z3012 57),Z7835,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u14 Z659 14),(R (R Z5299 u56 56) u120 120),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1498,Z6498,Z1498,Z1498⟩,⟨Z2318,(R Z7235 u111 111),Z2318,Z2318⟩,Z3359⟩,⟨⟨Z964,(R (R Z5499 u56 56) u120 120),Z964,Z964⟩,⟨(R u65 Z1689 65),(R Z6785 u16 16),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2607,(R Z7385 u111 111),Z2607,Z2607⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3713,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1010 68),Z5565,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1763 u106 106),Z6830,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2692 u56 56),(R Z7447 u16 16),(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u14 Z248 14),(R (R Z4173 u56 56) u120 120),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1181,(R Z5787 u106 106),Z1181,Z1181⟩,⟨Z1952,Z6995,Z1952,Z1952⟩,⟨(R u117 Z2848 117),Z7703,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z517,Z5090,Z517,Z517⟩,⟨Z1379,(R Z6236 u16 16),Z1379,Z1379⟩,⟨Z2149,Z7126,Z2149,Z2149⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u15 Z724 15),Z5362,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u14 Z1520 14),(R Z6678 u111 111),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u14 Z2368 14),(R Z7295 u16 16),(R u14 Z2368 14),(R u14 Z2368 14)⟩,Z3462⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3739,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1067 117),Z5677,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1816,Z6865,Z1816,Z1816⟩,⟨(R u53 Z2725 53),(R Z7484 u16 16),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z330,(R Z4381 u106 106),Z330,Z330⟩,⟨(R u57 Z1239 57),Z5827,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1973,Z7032,Z1973,Z1973⟩,⟨(R u121 Z2939 121),Z7754,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z577 68),Z5171,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1418,(R Z6322 u16 16),Z1418,Z1418⟩,⟨Z2212,Z7159,Z2212,Z2212⟩,(R Z3208 u128 128)⟩,⟨⟨Z873,Z5405,Z873,Z873⟩,⟨(R u32 Z1560 32),Z6726,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u112 Z2493 112),Z7334,(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3538⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3806,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1113,(R Z5714 u106 106),Z1113,Z1113⟩,⟨(R u68 Z1854 68),(R Z6902 u16 16),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2745 117),Z7633,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4588 u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1311,(R (R Z5865 u56 56) u120 120),Z1311,Z1311⟩,⟨Z2010,(R Z7065 u111 111),Z2010,Z2010⟩,⟨(R u57 Z2956 57),(R Z7805 u111 111),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u14 Z607 14),(R (R Z5231 u56 56) u120 120),(R u14 Z607 14),(R u14 Z607 14)⟩,⟨Z1471,Z6406,Z1471,Z1471⟩,⟨(R Z2267 u48 48),(R Z7194 u16 16),(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3325⟩,⟨⟨Z916,Z5461,Z916,Z916⟩,⟨(R Z1601 u96 96),(R Z6764 u16 16),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2560,(R Z7359 u111 111),Z2560,Z2560⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3874,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1150,Z5752,Z1150,Z1150⟩,⟨(R u117 Z1907 117),(R Z6942 u16 16),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2787 117),Z7665,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z436,(R (R Z4715 u56 56) u120 120),Z436,Z436⟩,⟨Z1339,Z6102,Z1339,Z1339⟩,⟨(R u112 Z2065 112),Z7095,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3052⟩,⟨⟨(R u14 Z669 14),(R (R Z5309 u56 56) u120 120),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u32 Z1502 32),Z6519,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2328,Z7250,Z2328,Z2328⟩,Z3412⟩,⟨⟨Z969,(R (R Z5505 u56 56) u120 120),Z969,Z969⟩,⟨(R u65 Z1700 65),(R (R Z6790 u16 16) u111 111),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2611,Z7393,Z2611,Z2611⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3721,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1016 68),(R (R Z5581 u56 56) u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1776,Z6840,Z1776,Z1776⟩,⟨Z2701,(R Z7451 u16 16),Z2701,Z2701⟩⟩,⟨⟨(R Z275 u78 78),Z4252,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u32 Z1190 32),Z5795,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z1961,(R Z7006 u111 111),Z1961,Z1961⟩,⟨(R u57 Z2917 57),Z7723,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z5111 u56 56) u120 120),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R Z1391 u123 123),Z6280,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2157,Z7132,Z2157,Z2157⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R (R u15 Z729 15) u16 16),Z5370,(R (R u15 Z729 15) u16 16),(R (R u15 Z729 15) u16 16)⟩,⟨Z1544,(R Z6702 u111 111),Z1544,Z1544⟩,⟨(R u112 Z2388 112),(R Z7299 u16 16),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3489⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3775,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1087,(R (R Z5694 u56 56) u120 120),Z1087,Z1087⟩,⟨(R u4 Z1825 4),(R Z6875 u111 111),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2731 53),Z7508,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4497 u56 56) u120 120),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1265 121),(R (R Z5833 u56 56) u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1977,Z7043,Z1977,Z1977⟩,⟨(R u121 Z2944 121),(R Z7763 u111 111),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z5187 u56 56) u120 120),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1430,(R (R Z6338 u16 16) u111 111),Z1430,Z1430⟩,⟨Z2224,(R Z7167 u111 111),Z2224,Z2224⟩,Z3237⟩,⟨⟨Z887,(R (R Z5413 u56 56) u120 120),Z887,Z887⟩,⟨(R u15 Z1565 15),Z6737,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R (R u112 (R Z2503 u111 111) 112) u128 128),Z7339,(R (R u112 (R Z2503 u111 111) 112) u128 128),(R (R u112 (R Z2503 u111 111) 112) u128 128)⟩,Z3563⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3833,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1119,Z5724,Z1119,Z1119⟩,⟨(R u68 Z1862 68),(R Z6917 u16 16),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2751 117),Z7641,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z384,Z4625,Z384,Z384⟩,⟨Z1316,(R (R Z5870 u56 56) u120 120),Z1316,Z1316⟩,⟨(R Z2027 u111 111),(R Z7071 u16 16),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 Z2977 121),(R Z7815 u111 111),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z645,(R (R Z5254 u56 56) u120 120),Z645,Z645⟩,⟨Z1476,Z6454,Z1476,Z1476⟩,⟨(R u112 Z2275 112),(R (R Z7199 u16 16) u111 111),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3337⟩,⟨⟨Z935,(R Z5471 u106 106),Z935,Z935⟩,⟨(R u64 (R u32 Z1613 32) 64),Z6770,(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨Z2585,Z7366,Z2585,Z2585⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3878,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1155,(R Z5760 u106 106),Z1155,Z1155⟩,⟨(R u117 Z1914 117),Z6953,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2806,Z7678,Z2806,Z2806⟩⟩,⟨⟨(R u14 Z453 14),(R (R Z4719 u56 56) u120 120),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1347,Z6150,Z1347,Z1347⟩,⟨Z2083,Z7108,Z2083,Z2083⟩,Z3072⟩,⟨⟨(R (R u14 Z675 14) u16 16),Z5316,(R (R u14 Z675 14) u16 16),(R (R u14 Z675 14) u16 16)⟩,⟨Z1507,Z6542,Z1507,Z1507⟩,⟨(R Z2345 u111 111),(R Z7254 u111 111),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3420⟩,⟨⟨(R u4 Z978 4),Z5531,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1718,(R Z6803 u111 111),Z1718,Z1718⟩,⟨Z2635,(R Z7423 u16 16),Z2635,Z2635⟩,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3689,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z987 4),(R Z5548 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1735,Z6820,Z1735,Z1735⟩,⟨(R Z2660 u123 123),(R Z7434 u16 16),(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u65 Z218 65),Z3883,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1164,(R Z5776 u106 106),Z1164,Z1164⟩,⟨Z1937,Z6972,Z1937,Z1937⟩,⟨(R u53 Z2821 53),Z7692,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z5069 u56 56) u120 120),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1367,(R Z6174 u16 16),Z1367,Z1367⟩,⟨(R u121 Z2123 121),(R Z7115 u111 111),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3098⟩,⟨⟨(R u15 Z717 15),Z5325,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u32 (R u14 Z1512 14) 32),Z6570,(R u32 (R u14 Z1512 14) 32),(R u32 (R u14 Z1512 14) 32)⟩,⟨Z2354,(R Z7269 u111 111),Z2354,Z2354⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3727,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1053 117),(R (R Z5659 u56 56) u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1790,Z6848,Z1790,Z1790⟩,⟨(R Z2715 u120 120),(R (R Z7465 u16 16) u111 111),(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u15 Z290 15),Z4310,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R Z1229 u96 96),Z5810,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z1966,Z7018,Z1966,Z1966⟩,⟨(R u57 Z2926 57),Z7737,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z5144 u56 56) u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1396,(R Z6302 u16 16),Z1396,Z1396⟩,⟨Z2162,Z7141,Z2162,Z2162⟩,(R u64 Z3171 64)⟩,⟨⟨(R u1 Z825 1),(R (R Z5386 u56 56) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1553,Z6719,Z1553,Z1553⟩,⟨(R u15 Z2416 15),(R Z7305 u16 16),(R u15 Z2416 15),(R u15 Z2416 15)⟩,Z3505⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3787,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1098,(R (R Z5704 u56 56) u120 120),Z1098,Z1098⟩,⟨(R u4 Z1834 4),Z6890,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2738 117),Z7535,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4540 u56 56) u120 120),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1276 121),Z5856,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1995,(R Z7053 u16 16),Z1995,Z1995⟩,⟨(R u57 Z2949 57),(R Z7779 u111 111),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z595,Z5196,Z595,Z595⟩,⟨(R Z1443 u96 96),Z6366,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R (R Z2241 u111 111) u123 123),Z7179,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,(R u64 Z3265 64)⟩,⟨⟨Z899,Z5423,Z899,Z899⟩,⟨(R u15 Z1572 15),(R Z6749 u16 16),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7350 u111 111),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3572⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3841,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1127,(R (R Z5739 u56 56) u120 120),Z1127,Z1127⟩,⟨(R u53 Z1879 53),Z6928,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2760 53),Z7647,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4678 u56 56) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1329,Z6010,Z1329,Z1329⟩,⟨(R Z2052 u48 48),(R Z7076 u16 16),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z3003 57),(R Z7827 u111 111),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z5281 u56 56) u120 120),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1495,Z6486,Z1495,Z1495⟩,⟨(R Z2292 u106 106),Z7228,(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3353⟩,⟨⟨Z956,(R (R Z5484 u56 56) u120 120),Z956,Z956⟩,⟨(R u64 (R u32 Z1624 32) 64),(R Z6782 u16 16),(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨Z2604,Z7379,Z2604,Z2604⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3696,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1004 68),Z5558,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1760 u106 106),(R Z6826 u111 111),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2666,(R (R Z7441 u16 16) u111 111),Z2666,Z2666⟩⟩,⟨⟨(R u14 Z237 14),Z3888,(R u14 Z237 14),(R u14 Z237 14)⟩,⟨Z1178,(R (R (R Z5784 u56 56) u106 106) u120 120),Z1178,Z1178⟩,⟨Z1948,Z6985,Z1948,Z1948⟩,⟨(R u117 Z2845 117),Z7700,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u15 Z500 15),Z5080,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1372,Z6202,Z1372,Z1372⟩,⟨(R Z2131 u106 106),Z7123,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R Z3102 u123 123)⟩,⟨⟨(R u15 Z721 15),Z5339,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u14 Z1517 14),Z6622,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2365,Z7283,Z2365,Z2365⟩,Z3456⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3735,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1062 117),(R (R (R Z5668 u56 56) u106 106) u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1813,Z6859,Z1813,Z1813⟩,⟨(R u53 Z2721 53),(R (R Z7480 u16 16) u111 111),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z323,(R (R Z4354 u56 56) u120 120),Z323,Z323⟩,⟨(R (R Z1233 u96 96) u120 120),Z5816,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z1970,(R Z7024 u111 111),Z1970,Z1970⟩,⟨(R u121 Z2932 121),(R Z7745 u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z5161 u56 56) u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1405 32),(R Z6314 u16 16),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2198,Z7152,Z2198,Z2198⟩,(R Z3205 u128 128)⟩,⟨⟨(R u65 Z849 65),Z5394,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 Z1557 32),Z6723,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u15 Z2420 15),(R Z7329 u111 111),(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3533⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3799,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1104,(R Z5708 u106 106),Z1104,Z1104⟩,⟨(R u68 Z1848 68),Z6895,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2742 117),(R Z7594 u111 111),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4573 u56 56) u106 106) u120 120),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1288,Z5862,Z1288,Z1288⟩,⟨Z2003,Z7059,Z2003,Z2003⟩,⟨(R u57 Z2953 57),Z7797,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),Z5214,(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨Z1447,(R Z6390 u111 111),Z1447,Z1447⟩,⟨Z2246,(R Z7191 u16 16),Z2246,Z2246⟩,(R u64 (R (R Z3285 u48 48) u56 56) 64)⟩,⟨⟨Z913,Z5453,Z913,Z913⟩,⟨Z1594,Z6755,Z1594,Z1594⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7356,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3579⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3866,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1135,(R (R Z5749 u56 56) u120 120),Z1135,Z1135⟩,⟨(R u117 Z1900 117),(R Z6936 u16 16),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2784 117),(R Z7657 u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4712 u56 56) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1336,Z6070,Z1336,Z1336⟩,⟨(R (R Z2056 u48 48) u56 56),(R Z7080 u16 16),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u57 Z3013 57),(R Z7837 u111 111),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u14 Z660 14),(R (R Z5303 u56 56) u120 120),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1499,Z6502,Z1499,Z1499⟩,⟨Z2319,Z7238,Z2319,Z2319⟩,Z3373⟩,⟨⟨Z966,Z5502,Z966,Z966⟩,⟨(R u65 Z1692 65),(R Z6787 u16 16),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2608,Z7388,Z2608,Z2608⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3715,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1012 68),(R (R Z5573 u56 56) u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1764 u106 106),Z6835,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2694,(R Z7448 u16 16),Z2694,Z2694⟩⟩,⟨⟨Z251,(R (R Z4174 u56 56) u120 120),Z251,Z251⟩,⟨Z1182,(R Z5788 u106 106),Z1182,Z1182⟩,⟨Z1954,Z6996,Z1954,Z1954⟩,⟨(R Z2857 u120 120),Z7707,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z523,(R Z5092 u106 106),Z523,Z523⟩,⟨Z1384,Z6244,Z1384,Z1384⟩,⟨Z2150,Z7128,Z2150,Z2150⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u15 Z725 15),Z5364,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1531,Z6682,Z1531,Z1531⟩,⟨(R u112 Z2376 112),(R Z7296 u16 16),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3463⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3741,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1069 117),(R (R Z5683 u56 56) u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1817,Z6870,Z1817,Z1817⟩,⟨(R u53 Z2726 53),(R (R Z7486 u16 16) u111 111),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z332 u79 79),Z4389,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u57 Z1242 57),(R (R Z5828 u56 56) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1974,(R Z7034 u111 111),Z1974,Z1974⟩,⟨(R u121 Z2940 121),(R Z7756 u111 111),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z5179 u56 56) u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1423,(R Z6326 u16 16),Z1423,Z1423⟩,⟨Z2215,(R Z7160 u111 111),Z2215,Z2215⟩,Z3209⟩,⟨⟨Z879,Z5407,Z879,Z879⟩,⟨(R u32 (R u15 Z1561 15) 32),Z6727,(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨(R u112 Z2495 112),Z7335,(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3539⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3809,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1115,(R Z5715 u106 106),Z1115,Z1115⟩,⟨(R u68 Z1857 68),Z6907,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2747 117),Z7635,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4605 u56 56) u120 120),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1312,Z5866,Z1312,Z1312⟩,⟨(R Z2024 u111 111),(R Z7068 u16 16),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2973 121),Z7810,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u14 Z609 14),Z5233,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1472,Z6410,Z1472,Z1472⟩,⟨(R Z2268 u48 48),(R Z7195 u16 16),(R Z2268 u48 48),(R Z2268 u48 48)⟩,Z3331⟩,⟨⟨Z917,Z5463,Z917,Z917⟩,⟨(R (R Z1602 u79 79) u96 96),Z6767,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2576,Z7362,Z2576,Z2576⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3875,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1151,(R (R (R Z5757 u56 56) u106 106) u120 120),Z1151,Z1151⟩,⟨(R u117 Z1909 117),(R (R Z6943 u16 16) u111 111),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2788 117),Z7667,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z440,(R (R Z4716 u56 56) u120 120),Z440,Z440⟩,⟨Z1340,(R Z6110 u16 16),Z1340,Z1340⟩,⟨(R u112 Z2067 112),Z7098,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u64 Z3069 64)⟩,⟨⟨(R u14 Z670 14),Z5310,(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R u32 (R u14 Z1503 14) 32),Z6526,(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩,⟨Z2330,Z7251,Z2330,Z2330⟩,Z3413⟩,⟨⟨Z970,Z5507,Z970,Z970⟩,⟨(R u65 Z1703 65),(R Z6791 u16 16),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,(R Z7395 u111 111),Z2613,Z2613⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3722,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u53 Z1027 53),(R (R Z5582 u56 56) u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1782,Z6842,Z1782,Z1782⟩,⟨Z2706,(R Z7457 u16 16),Z2706,Z2706⟩⟩,⟨⟨(R Z276 u78 78),(R Z4273 u106 106),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u32 Z1193 32),(R (R Z5803 u56 56) u120 120),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z1962,Z7009,Z1962,Z1962⟩,⟨(R u57 Z2918 57),(R Z7724 u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z541 u79 79),Z5113,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1392 u123 123),(R Z6282 u111 111),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2158,Z7133,Z2158,Z2158⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R (R u15 Z730 15) u16 16),Z5371,(R (R u15 Z730 15) u16 16),(R (R u15 Z730 15) u16 16)⟩,⟨(R (R Z1547 u78 78) u96 96),Z6713,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z7301 u16 16),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,Z3493⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3778,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1088,Z5697,Z1088,Z1088⟩,⟨(R u4 Z1827 4),(R Z6878 u111 111),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2732 53),(R Z7509 u111 111),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4498 u56 56) u120 120),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1268 121),(R (R Z5834 u56 56) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1982,Z7044,Z1982,Z1982⟩,⟨(R (R u121 Z2945 121) u123 123),Z7764,(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z5188 u56 56) u120 120),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1435,(R (R Z6340 u16 16) u111 111),Z1435,Z1435⟩,⟨(R (R Z2236 u111 111) u123 123),Z7168,(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,(R (R (R Z3258 u111 111) u123 123) u128 128)⟩,⟨⟨Z888,(R (R Z5414 u56 56) u120 120),Z888,Z888⟩,⟨Z1566,Z6738,Z1566,Z1566⟩,⟨(R (R u112 (R Z2504 u111 111) 112) u128 128),(R Z7340 u111 111),(R (R u112 (R Z2504 u111 111) 112) u128 128),(R (R u112 (R Z2504 u111 111) 112) u128 128)⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3835,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1123,(R (R Z5728 u56 56) u120 120),Z1123,Z1123⟩,⟨(R u68 Z1863 68),Z6919,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2752 117),Z7643,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z387,(R (R Z4633 u56 56) u120 120),Z387,Z387⟩,⟨Z1322,(R (R Z5871 u56 56) u120 120),Z1322,Z1322⟩,⟨(R Z2028 u111 111),(R Z7072 u16 16),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u121 Z2979 121),Z7819,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z5257,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1479,Z6456,Z1479,Z1479⟩,⟨Z2276,(R Z7200 u16 16),Z2276,Z2276⟩,Z3339⟩,⟨⟨Z938,(R Z5472 u106 106),Z938,Z938⟩,⟨(R u64 (R u32 Z1615 32) 64),Z6775,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨Z2599,(R Z7367 u111 111),Z2599,Z2599⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3879,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1157,(R (R (R Z5764 u56 56) u106 106) u120 120),Z1157,Z1157⟩,⟨(R u117 Z1917 117),Z6961,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2817 53),Z7680,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u14 Z459 14),(R (R Z4720 u56 56) u120 120),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1349,Z6154,Z1349,Z1349⟩,⟨(R u57 Z2086 57),Z7109,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3076⟩,⟨⟨(R (R u14 Z676 14) u16 16),(R Z5317 u106 106),(R (R u14 Z676 14) u16 16),(R (R u14 Z676 14) u16 16)⟩,⟨(R u14 Z1508 14),Z6550,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2346,Z7255,Z2346,Z2346⟩,Z3422⟩,⟨⟨(R u4 Z980 4),(R (R Z5538 u56 56) u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1723,Z6809,Z1723,Z1723⟩,⟨Z2639,(R Z7424 u16 16),Z2639,Z2639⟩,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3690,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z990 4),(R Z5549 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1736,Z6821,Z1736,Z1736⟩,⟨(R Z2661 u123 123),(R Z7435 u16 16),(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u65 Z219 65),Z3884,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1172,(R (R (R Z5779 u56 56) u106 106) u120 120),Z1172,Z1172⟩,⟨Z1939,Z6975,Z1939,Z1939⟩,⟨(R u53 Z2822 53),Z7693,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z5074,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1368,Z6194,Z1368,Z1368⟩,⟨(R u121 Z2125 121),Z7116,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R Z3099 u123 123) u128 128)⟩,⟨⟨(R u15 Z718 15),Z5326,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u32 Z1513 32),Z6610,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u14 Z2355 14),Z7274,(R u14 Z2355 14),(R u14 Z2355 14)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3729,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1056 117),Z5662,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1796,Z6850,Z1796,Z1796⟩,⟨Z2716,(R Z7466 u16 16),Z2716,Z2716⟩⟩,⟨⟨(R u15 Z301 15),(R Z4332 u106 106),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z5811 u56 56) u120 120),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z1967,(R Z7019 u111 111),Z1967,Z1967⟩,⟨(R u57 Z2927 57),(R Z7738 u111 111),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z5153 u56 56) u106 106) u120 120),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1398,(R Z6305 u16 16),Z1398,Z1398⟩,⟨Z2189,(R Z7142 u111 111),Z2189,Z2189⟩,Z3183⟩,⟨⟨(R u65 Z840 65),Z5387,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1554 32),Z6720,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u15 Z2417 15),Z7316,(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3527⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3789,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1100,Z5705,Z1100,Z1100⟩,⟨(R u4 Z1836 4),Z6891,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2739 117),Z7568,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4552,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1277 121),(R (R Z5857 u56 56) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1998,Z7056,Z1998,Z1998⟩,⟨(R u57 Z2950 57),Z7783,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z599,Z5200,Z599,Z599⟩,⟨Z1444,Z6370,Z1444,Z1444⟩,⟨Z2242,Z7184,Z2242,Z2242⟩,(R u64 (R u32 Z3268 32) 64)⟩,⟨⟨Z901,Z5443,Z901,Z901⟩,⟨(R u15 Z1573 15),Z6752,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7351,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3574⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3854,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1128,(R (R Z5743 u56 56) u120 120),Z1128,Z1128⟩,⟨(R u53 Z1885 53),(R Z6929 u111 111),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2761 53),Z7648,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4694 u56 56) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1330,Z6014,Z1330,Z1330⟩,⟨(R Z2053 u56 56),(R Z7077 u16 16),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3010 57),(R Z7830 u111 111),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u14 Z657 14),Z5286,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1496,Z6494,Z1496,Z1496⟩,⟨Z2295,Z7229,Z2295,Z2295⟩,Z3355⟩,⟨⟨Z958,Z5485,Z958,Z958⟩,⟨(R u32 (R Z1627 u16 16) 32),(R Z6783 u16 16),(R u32 (R Z1627 u16 16) 32),(R u32 (R Z1627 u16 16) 32)⟩,⟨Z2605,(R Z7380 u111 111),Z2605,Z2605⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3710,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1006 68),(R (R Z5562 u56 56) u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1761,Z6827,Z1761,Z1761⟩,⟨Z2668,(R Z7444 u16 16),Z2668,Z2668⟩⟩,⟨⟨(R u14 Z242 14),(R Z4149 u106 106),(R u14 Z242 14),(R u14 Z242 14)⟩,⟨Z1179,(R (R (R Z5785 u56 56) u106 106) u120 120),Z1179,Z1179⟩,⟨Z1949,(R Z6989 u111 111),Z1949,Z1949⟩,⟨(R u117 Z2846 117),Z7701,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u15 Z506 15),(R (R Z5084 u56 56) u120 120),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1373,Z6218,Z1373,Z1373⟩,⟨Z2138,Z7124,Z2138,Z2138⟩,(R (R Z3103 u123 123) u128 128)⟩,⟨⟨(R u15 Z722 15),(R (R Z5359 u56 56) u120 120),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1518,Z6646,Z1518,Z1518⟩,⟨(R u14 Z2366 14),(R Z7287 u111 111),(R u14 Z2366 14),(R u14 Z2366 14)⟩,Z3458⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3737,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1064 117),(R Z5670 u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1814,(R Z6860 u111 111),Z1814,Z1814⟩,⟨(R u53 Z2722 53),(R Z7481 u16 16),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4355 u56 56) u120 120),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z5824 u56 56) u120 120),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z1971,(R Z7028 u111 111),Z1971,Z1971⟩,⟨(R u121 Z2933 121),Z7749,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z566 4),Z5164,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1407 32),(R Z6316 u16 16),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2207,Z7154,Z2207,Z2207⟩,(R Z3206 u128 128)⟩,⟨⟨Z859,Z5396,Z859,Z859⟩,⟨(R u32 Z1558 32),Z6724,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u15 Z2421 15),Z7332,(R u15 Z2421 15),(R u15 Z2421 15)⟩,Z3534⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3801,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1108,(R Z5709 u106 106),Z1108,Z1108⟩,⟨(R u68 Z1851 68),Z6897,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2743 117),(R Z7609 u111 111),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4574 u56 56) u106 106) u120 120),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1302,(R (R Z5863 u56 56) u120 120),Z1302,Z1302⟩,⟨Z2007,Z7060,Z2007,Z2007⟩,⟨(R u57 Z2954 57),(R Z7800 u111 111),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u15 (R u14 Z603 14) 15),(R (R Z5218 u56 56) u120 120),(R u15 (R u14 Z603 14) 15),(R u15 (R u14 Z603 14) 15)⟩,⟨Z1469,Z6394,Z1469,Z1469⟩,⟨(R Z2264 u48 48),(R Z7192 u16 16),(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3317⟩,⟨⟨Z914,Z5455,Z914,Z914⟩,⟨Z1597,Z6760,Z1597,Z1597⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7357,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3586⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3868,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1137,Z5750,Z1137,Z1137⟩,⟨(R u117 Z1903 117),(R Z6937 u16 16),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2785 117),Z7661,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4713 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1337,Z6074,Z1337,Z1337⟩,⟨(R u112 Z2058 112),Z7085,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 Z3014 57),Z7844,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u14 Z661 14),(R (R Z5307 u56 56) u120 120),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1500,Z6514,Z1500,Z1500⟩,⟨Z2320,Z7248,Z2320,Z2320⟩,Z3375⟩,⟨⟨Z967,(R (R Z5503 u56 56) u120 120),Z967,Z967⟩,⟨(R u65 Z1694 65),(R Z6788 u16 16),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2609,(R Z7389 u111 111),Z2609,Z2609⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3718,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1013 68),Z5574,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1765,(R Z6836 u111 111),Z1765,Z1765⟩,⟨Z2696,(R Z7449 u16 16),Z2696,Z2696⟩⟩,⟨⟨Z264,(R (R Z4238 u56 56) u120 120),Z264,Z264⟩,⟨(R u32 Z1184 32),(R (R Z5792 u56 56) u120 120),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z1957,Z6997,Z1957,Z1957⟩,⟨(R u57 Z2914 57),Z7708,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z529,(R (R Z5098 u56 56) u120 120),Z529,Z529⟩,⟨(R Z1389 u123 123),Z6262,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2151,Z7129,Z2151,Z2151⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R (R u15 Z726 15) u16 16),Z5365,(R (R u15 Z726 15) u16 16),(R (R u15 Z726 15) u16 16)⟩,⟨Z1533,(R Z6690 u111 111),Z1533,Z1533⟩,⟨(R u112 Z2377 112),(R Z7297 u16 16),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3465⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3756,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1076,Z5685,Z1076,Z1076⟩,⟨Z1818,(R Z6871 u111 111),Z1818,Z1818⟩,⟨(R u53 Z2728 53),Z7501,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z333 u79 79),(R (R Z4405 u56 56) u120 120),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u57 Z1248 57),Z5831,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1975,(R Z7038 u16 16),Z1975,Z1975⟩,⟨(R u121 Z2942 121),(R Z7760 u111 111),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z5183 u56 56) u120 120),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1424,(R Z6330 u16 16),Z1424,Z1424⟩,⟨Z2217,Z7163,Z2217,Z2217⟩,Z3211⟩,⟨⟨Z882,Z5411,Z882,Z882⟩,⟨(R u32 Z1562 32),(R Z6728 u111 111),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u112 Z2498 112),Z7337,(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3540⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3823,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1116,(R (R Z5721 u56 56) u120 120),Z1116,Z1116⟩,⟨(R u68 Z1859 68),Z6908,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2748 117),Z7638,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4608 u56 56) u120 120),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1313,Z5868,Z1313,Z1313⟩,⟨(R Z2025 u111 111),(R Z7069 u16 16),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 Z2974 121),(R Z7812 u111 111),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u15 Z615 15),Z5234,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1473,Z6414,Z1473,Z1473⟩,⟨(R u112 Z2273 112),(R Z7197 u16 16),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3333⟩,⟨⟨Z918,(R (R (R Z5469 u56 56) u106 106) u120 120),Z918,Z918⟩,⟨(R (R Z1603 u79 79) u96 96),Z6768,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2581,Z7364,Z2581,Z2581⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3876,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1153,(R Z5758 u106 106),Z1153,Z1153⟩,⟨(R u117 Z1911 117),(R Z6944 u16 16),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2789 117),Z7674,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u14 Z446 14),(R (R Z4717 u56 56) u120 120),(R u14 Z446 14),(R u14 Z446 14)⟩,⟨Z1341,Z6125,Z1341,Z1341⟩,⟨(R u112 Z2071 112),Z7101,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u64 Z3070 64)⟩,⟨⟨(R u14 Z671 14),Z5311,(R u14 Z671 14),(R u14 Z671 14)⟩,⟨(R u32 Z1504 32),Z6534,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2342 u111 111),Z7252,(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3417⟩,⟨⟨(R u4 Z973 4),Z5508,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1706,Z6796,Z1706,Z1706⟩,⟨Z2623,(R Z7407 u16 16),Z2623,Z2623⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3724,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1032 53),(R (R Z5583 u56 56) u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1787,Z6843,Z1787,Z1787⟩,⟨Z2707,(R (R Z7458 u16 16) u111 111),Z2707,Z2707⟩⟩,⟨⟨(R Z279 u78 78),Z4281,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u32 Z1196 32),Z5804,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z1963,Z7010,Z1963,Z1963⟩,⟨(R u57 Z2920 57),Z7725,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z5134 u56 56) u120 120),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R Z1393 u123 123),(R Z6284 u111 111),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2159,(R Z7134 u111 111),Z2159,Z2159⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u15 Z731 15),Z5372,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1549 u78 78) u96 96),Z6714,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2413,(R Z7302 u16 16),Z2413,Z2413⟩,Z3495⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3780,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1090,(R (R Z5698 u56 56) u120 120),Z1090,Z1090⟩,⟨(R u4 Z1828 4),(R Z6886 u16 16),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2735 53),Z7522,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4512,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1270 121),Z5835,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1984,Z7046,Z1984,Z1984⟩,⟨Z2946,(R Z7766 u111 111),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z5189 u56 56) u120 120),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1436,(R Z6342 u16 16),Z1436,Z1436⟩,⟨(R (R Z2238 u111 111) u123 123),(R Z7173 u16 16),(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z890,Z5415,Z890,Z890⟩,⟨(R u15 Z1567 15),Z6739,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R (R u112 (R Z2505 u111 111) 112) u128 128),Z7341,(R (R u112 (R Z2505 u111 111) 112) u128 128),(R (R u112 (R Z2505 u111 111) 112) u128 128)⟩,Z3568⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3837,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1124,Z5729,Z1124,Z1124⟩,⟨(R u68 Z1864 68),Z6920,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2753,Z7644,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4634 u56 56) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1325,(R Z5970 u16 16),Z1325,Z1325⟩,⟨(R Z2029 u111 111),(R Z7073 u16 16),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2981 121),Z7823,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z5264 u56 56) u120 120),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1481,Z6458,Z1481,Z1481⟩,⟨Z2278,Z7205,Z2278,Z2278⟩,Z3341⟩,⟨⟨Z943,Z5473,Z943,Z943⟩,⟨(R u32 Z1617 32),(R Z6776 u111 111),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2600,Z7371,Z2600,Z2600⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3880,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1160,(R Z5765 u106 106),Z1160,Z1160⟩,⟨Z1919,Z6967,Z1919,Z1919⟩,⟨(R u53 Z2818 53),(R Z7682 u111 111),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z464,Z5057,Z464,Z464⟩,⟨Z1363,(R Z6157 u111 111),Z1363,Z1363⟩,⟨(R u57 Z2089 57),Z7110,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3092⟩,⟨⟨(R u14 Z677 14),Z5319,(R u14 Z677 14),(R u14 Z677 14)⟩,⟨Z1509,Z6554,Z1509,Z1509⟩,⟨(R Z2347 u111 111),Z7261,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3424⟩,⟨⟨(R u4 Z982 4),Z5540,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1724,(R Z6815 u111 111),Z1724,Z1724⟩,⟨Z2645,(R Z7425 u16 16),Z2645,Z2645⟩,Z3683⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27695 ok27695)
