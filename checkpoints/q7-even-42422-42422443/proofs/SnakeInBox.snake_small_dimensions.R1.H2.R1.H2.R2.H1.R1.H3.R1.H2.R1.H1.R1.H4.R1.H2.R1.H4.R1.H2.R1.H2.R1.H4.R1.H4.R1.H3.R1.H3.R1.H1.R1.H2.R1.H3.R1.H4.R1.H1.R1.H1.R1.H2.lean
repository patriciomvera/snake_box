import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s28443 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 95666437472284) (lf 7674692299359418548256) (lf 90117)) (node (lf 1035923583015338118) (lf 125351037141020) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638012103) (lf 102262635135034) (lf 15638012103) (lf 15638012103)) (node (lf 8523735087) (lf 124809335210040) (lf 8523735087) (lf 8523735087))) (node (node (lf 1138699) (lf 95665967710213) (lf 8191201146618365050936) (lf 1138699)) (node (lf 34637904994347) (lf 918828890305691692) (lf 34637904994347) (lf 34637904994347)) (node (lf 14027432081) (lf 125351037239380) (lf 14027432081) (lf 14027432081)) (node (lf 66528306077753) (lf 7010429357724455305228) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161191059) (lf 112159112527948) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424645268) (lf 95663954755630) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103972048137830297584074776) (lf 124803965206540) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3424547) (lf 990888684574605326) (lf 3424547) (lf 3424547))) (node (node (lf 10478020867438799912972) (lf 981879282806915100) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 12819325103) (lf 8486529193584326639668) (lf 12819325103) (lf 12819325103)) (node (lf 108203214782563847118798918) (lf 124807857881114) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424599) (lf 999920073622405142) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1335435) (lf 119852807454727) (lf 999920074293493792) (lf 1335435)) (node (lf 11879653541) (lf 119855089664028) (lf 11879653541) (lf 11879653541)) (node (lf 1794251) (lf 1026922976333529146) (lf 1794251) (lf 1794251)) (node (lf 974947) (lf 1130525564877914172) (lf 974947) (lf 974947))) (node (node (lf 81000834017453136398098436) (lf 98964368424965) (lf 8191291220809935880252) (lf 81000834017453136398098436)) (node (lf 855780697969082510) (lf 1026915279752134700) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 12544308436063486623764) (lf 981902374833176662) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 14020088513050675347516) (lf 1044912086343434252) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 98966046916740) (lf 1035945570965700694) (lf 98966046916740) (lf 98966046916740)) (node (lf 66524279119913) (lf 981880384332185646) (lf 66524279119913) (lf 66524279119913)) (node (lf 1126021967399051474) (lf 1022407284896333838) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3211569) (lf 6789122476433113088020) (lf 3211569) (lf 3211569))) (node (node (lf 122058542596238) (lf 1035923578652311580) (lf 122058542596238) (lf 122058542596238)) (node (lf 855787295642878112) (lf 112156629106742) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 66527500754985) (lf 1022424878290599968) (lf 66527500754985) (lf 66527500754985)) (node (lf 3514795) (lf 972874282441244698) (lf 3514795) (lf 3514795)))) (node (node (node (lf 319495) (lf 783720902088310828) (lf 990888686185218086) (lf 319495)) (node (lf 11745452195) (lf 783720896786710572) (lf 11745452195) (lf 11745452195)) (node (lf 121510062301325) (lf 112156629172300) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056419) (lf 1044959921273897028) (lf 2056419) (lf 2056419))) (node (node (lf 11745222795) (lf 9060483126) (lf 999920076709412932) (lf 11745222795)) (node (lf 3691421747) (lf 8043591159733843034158) (lf 3691421747) (lf 3691421747)) (node (lf 122610110882003) (lf 119854821277786) (lf 122610110882003) (lf 122610110882003)) (node (lf 3211529) (lf 990893082486964236) (lf 3211529) (lf 3211529))) (node (node (lf 3825410069) (lf 9060712544) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124557991190806554) (lf 837768490630168628) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14967070935) (lf 1022425976996937748) (lf 14967070935) (lf 14967070935)) (node (lf 3440955) (lf 7969822183543728963604) (lf 3440955) (lf 3440955))) (node (node (lf 11476983971) (lf 102258474139676) (lf 11476983971) (lf 11476983971)) (node (lf 97926681115941660810297348) (lf 117656066375734) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 909411) (lf 1022431475628900388) (lf 909411) (lf 909411)) (node (lf 3457387) (lf 999903577189629978) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1106053) (lf 95661135872007) (lf 6936804530807277813808) (lf 1106053)) (node (lf 95119232770189) (lf 94563637575724) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966907023) (lf 1035940072937799756) (lf 14966907023) (lf 14966907023)) (node (lf 7852564533) (lf 1130525566756962392) (lf 7852564533) (lf 7852564533))) (node (node (lf 14026940559) (lf 102261024309253) (lf 14026940559) (lf 14026940559)) (node (lf 31339638464533) (lf 7896044228741662457902) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076770979996205891734) (lf 8322482272) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3162391) (lf 8191029986742780477454) (lf 3162391) (lf 3162391))) (node (node (lf 50031738724379) (lf 126452897923174) (lf 50031738724379) (lf 50031738724379)) (node (lf 68723570745373) (lf 98964100251700) (lf 68723570745373) (lf 68723570745373)) (node (lf 1892579) (lf 1130517865746268182) (lf 1892579) (lf 1892579)) (node (lf 3342663) (lf 828744798566563862) (lf 3342663) (lf 3342663))) (node (node (lf 6641602578041397330052) (lf 1026922976333217820) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15503909063) (lf 125352782102582) (lf 15503909063) (lf 15503909063)) (node (lf 1126029664382959786) (lf 1022420481317765168) (lf 1126029664382959786) (lf 1126029664382959786)) (node (lf 3391869) (lf 6789149504627947126816) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 155659) (lf 98959536390151) (lf 8560136014899087638560) (lf 155659)) (node (lf 3825541159) (lf 8456405020) (lf 3825541159) (lf 3825541159)) (node (lf 14564335817) (lf 963872581281824826) (lf 14564335817) (lf 14564335817)) (node (lf 1941713) (lf 1022421581634715708) (lf 1941713) (lf 1941713))) (node (node (lf 1812062219) (lf 98964972421172) (lf 990899682509619256) (lf 1812062219)) (node (lf 61027123601455) (lf 94566456393772) (lf 61027123601455) (lf 61027123601455)) (node (lf 6107619411) (lf 8456503380) (lf 6107619411) (lf 6107619411)) (node (lf 13872496543863466033208) (lf 675616911664529420) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1220629) (lf 6443139077) (lf 1220629) (lf 1220629)) (node (lf 34638441930775) (lf 95665833803822) (lf 34638441930775) (lf 34638441930775)) (node (lf 119311374549144) (lf 1022413881831981068) (lf 119311374549144) (lf 119311374549144)) (node (lf 3309861) (lf 990896381156114446) (lf 3309861) (lf 3309861))) (node (node (lf 12819112079) (lf 94566053412892) (lf 12819112079) (lf 12819112079)) (node (lf 1564857) (lf 98964503199796) (lf 1564857) (lf 1564857)) (node (lf 135805324288167) (lf 124809065988122) (lf 135805324288167) (lf 135805324288167)) (node (lf 3359067) (lf 936836688792256538) (lf 3359067) (lf 3359067)))) (node (node (node (lf 7158066364012550996100) (lf 125353386082332) (lf 8191147092427720228900) (lf 7158066364012550996100)) (node (lf 15637815465) (lf 8053850140) (lf 15637815465) (lf 15637815465)) (node (lf 1679437) (lf 102263037886522) (lf 1679437) (lf 1679437)) (node (lf 811059) (lf 972881979761164350) (lf 811059) (lf 811059))) (node (node (lf 774698310208405636) (lf 98964973010996) (lf 1044956072446328892) (lf 774698310208405636)) (node (lf 26941189365777) (lf 8486529189186280128556) (lf 26941189365777) (lf 26941189365777)) (node (lf 1761367) (lf 117656066457686) (lf 1761367) (lf 1761367)) (node (lf 14093884496544902529086) (lf 7969714092754625363980) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10256777027746147745798) (lf 117656804884566) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 11511308765289616048152) (lf 1035923578652721198) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 14832845004) (lf 1022420479036063758) (lf 14832845004) (lf 14832845004)) (node (lf 3391797) (lf 990879888884105236) (lf 3391797) (lf 3391797))) (node (node (lf 1297054836503805968) (lf 98959670804508) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 13356277955) (lf 119852807913526) (lf 13356277955) (lf 13356277955)) (node (lf 13282196222757367775272) (lf 1022435873407041568) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3457381) (lf 855785088431357978) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1368199) (lf 918828890909671468) (lf 7010591501604692099110) (lf 1368199)) (node (lf 12550758539) (lf 8412499018511429255212) (lf 12550758539) (lf 12550758539)) (node (lf 8707854109071898132676) (lf 112158642438220) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1859763) (lf 1022439174492110918) (lf 1859763) (lf 1859763))) (node (node (lf 2214731791) (lf 126452763508790) (lf 1044956073788506192) (lf 2214731791)) (node (lf 3959873587) (lf 810743598760230958) (lf 3959873587) (lf 3959873587)) (node (lf 122610110881943) (lf 1035947769116541018) (lf 122610110881943) (lf 122610110881943)) (node (lf 3326217) (lf 8191201122429109239820) (lf 3326217) (lf 3326217))) (node (node (lf 5973155865) (lf 125352647884805) (lf 5973155865) (lf 5973155865)) (node (lf 1126003273486450858) (lf 98964502659124) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 53332690018337) (lf 124809334915092) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195197) (lf 7674692292762348781588) (lf 3195197) (lf 3195197))) (node (node (lf 1351717) (lf 119852807667740) (lf 1351717) (lf 1351717)) (node (lf 1026930679425286276) (lf 1035947767908483126) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 811051) (lf 1022413883576811558) (lf 811051) (lf 811051)) (node (lf 3391859) (lf 999907975236206618) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1646727) (lf 837765197262700590) (lf 8191201142220318539824) (lf 1646727)) (node (lf 103915728511117) (lf 1026915279751790636) (lf 103915728511117) (lf 103915728511117)) (node (lf 122059750949006) (lf 981902372551442516) (lf 122059750949006) (lf 122059750949006)) (node (lf 8523817079) (lf 127558584336488) (lf 8523817079) (lf 8523817079))) (node (node (lf 11879587985) (lf 1026922976333217799) (lf 11879587985) (lf 11879587985)) (node (lf 93091568025196665124454420) (lf 8486340039101441851438) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 53332287348821) (lf 1035953267077333092) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293463) (lf 972855590743392270) (lf 3293463) (lf 3293463))) (node (node (lf 10404368996933625331722) (lf 9060712568) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 103916399665325) (lf 963869282746941492) (lf 103916399665325) (lf 103916399665325)) (node (lf 59930430971941) (lf 1022439171270885398) (lf 59930430971941) (lf 59930430971941)) (node (lf 3178833) (lf 990879889018322966) (lf 3178833) (lf 3178833))) (node (node (lf 1368103) (lf 112155823800348) (lf 1368103) (lf 1368103)) (node (lf 5436416071) (lf 8456699958) (lf 5436416071) (lf 5436416071)) (node (lf 7315693613) (lf 1022435874480783408) (lf 7315693613) (lf 7315693613)) (node (lf 3506557) (lf 8560036935707285307424) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 77978150488493595035746308) (lf 102258473926661) (lf 8191210140623480274976) (lf 77978150488493595035746308)) (node (lf 7046766629) (lf 1035945568885194780) (lf 7046766629) (lf 7046766629)) (node (lf 6107537483) (lf 963872583160873018) (lf 6107537483) (lf 6107537483)) (node (lf 1908913) (lf 1022431477239513148) (lf 1908913) (lf 1908913))) (node (node (lf 13624254603) (lf 963869285229969460) (lf 8191327247407931654200) (lf 13624254603)) (node (lf 97318524510375) (lf 963864886311043116) (lf 97318524510375) (lf 97318524510375)) (node (lf 14430134467) (lf 126451891093588) (lf 14430134467) (lf 14430134467)) (node (lf 1007707) (lf 720652908340920332) (lf 1007707) (lf 1007707))) (node (node (lf 46731190542357) (lf 8053751815) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104730989123407855654) (lf 8412679163596036030510) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52232909840411) (lf 1022425976460066828) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375405) (lf 990910674807488526) (lf 3375405) (lf 3375405))) (node (node (lf 14966513807) (lf 95661135872028) (lf 14966513807) (lf 14966513807)) (node (lf 1548473) (lf 981886979388424246) (lf 1548473) (lf 1548473)) (node (lf 1044962122311188646) (lf 127558583386138) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3490139) (lf 1044923081459761178) (lf 3490139) (lf 3490139)))) (node (node (node (lf 303109) (lf 9060679708) (lf 990893084097576996) (lf 303109)) (node (lf 3154485291) (lf 125352379449372) (lf 3154485291) (lf 3154485291)) (node (lf 12249124497688531386380) (lf 1026922978078392378) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2056437) (lf 124809335259198) (lf 2056437) (lf 2056437))) (node (node (lf 1171471) (lf 102258474139655) (lf 7969930293024530235454) (lf 1171471)) (node (lf 1369121227708629008) (lf 1035922480617537580) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 52232775720983) (lf 1026938371106963542) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162371) (lf 6493992581253686394892) (lf 3162371) (lf 3162371))) (node (node (lf 14429642899) (lf 1035947767908483079) (lf 14429642899) (lf 14429642899)) (node (lf 1531963) (lf 8486529190285791756334) (lf 1531963) (lf 1531963)) (node (lf 1810636) (lf 1022399588717477908) (lf 1810636) (lf 1810636)) (node (lf 3522871) (lf 990882087907393556) (lf 3522871) (lf 3522871))) (node (node (lf 10625756950164750401552) (lf 963869282075574300) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 8338874188302428700867) (lf 8053751862) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15638257833) (lf 1044959918857977888) (lf 15638257833) (lf 15638257833)) (node (lf 3424615) (lf 855787287454646298) (lf 3424615) (lf 3424615)))) (node (node (node (lf 204805) (lf 1026915281966759980) (lf 7010609516003201613862) (lf 204805)) (node (lf 26941055082509) (lf 7896017206044386557996) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898083468) (lf 963882478765523020) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389599349) (lf 138003474939984) (lf 8389599349) (lf 8389599349))) (node (node (lf 3288473613) (lf 8926511158) (lf 3288473613) (lf 3288473613)) (node (lf 12148170899) (lf 981880382318624814) (lf 12148170899) (lf 12148170899)) (node (lf 122609976631447) (lf 119855224127578) (lf 122609976631447) (lf 122609976631447)) (node (lf 3244303) (lf 990906276626694156) (lf 3244303) (lf 3244303))) (node (node (lf 14563877015) (lf 125353252077668) (lf 14563877015) (lf 14563877015)) (node (lf 33539064504349) (lf 8486340042399976734772) (lf 33539064504349) (lf 33539064504349)) (node (lf 1585320401457315872) (lf 1022405086409916438) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3547567) (lf 990896381558767636) (lf 3547567) (lf 3547567))) (node (node (lf 88253503491431971867082756) (lf 8053506076) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12027736542807803314182) (lf 125351037239350) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 2056429) (lf 1022425978204897318) (lf 2056429) (lf 2056429)) (node (lf 3252619) (lf 999917870841004058) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1646725) (lf 981880385338818606) (lf 990906279042613296) (lf 1646725)) (node (lf 130304812884109) (lf 7896044227642150830124) (lf 130304812884109) (lf 130304812884109)) (node (lf 12396644407632368042000) (lf 117655797940308) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8523800679) (lf 6051171644292049518604) (lf 8523800679) (lf 8523800679))) (node (node (lf 1812111379) (lf 102262903357445) (lf 1812111379) (lf 1812111379)) (node (lf 103916265447573) (lf 7896125293534955274286) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526426882121) (lf 126452159676518) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244315) (lf 6789122473134578204686) (lf 3244315) (lf 3244315))) (node (node (lf 33537319477275) (lf 8926511228) (lf 33537319477275) (lf 33537319477275)) (node (lf 34638576148527) (lf 981883681256456244) (lf 34638576148527) (lf 34638576148527)) (node (lf 107598678076771388835266596) (lf 124805575901210) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162451) (lf 8191147084731138834454) (lf 3162451) (lf 3162451))) (node (node (lf 88859811084653856798556166) (lf 1026932871938015260) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973286981) (lf 918836586618650682) (lf 5973286981) (lf 5973286981)) (node (lf 1941733) (lf 1044959919931719728) (lf 1941733) (lf 1941733)) (node (lf 3408255) (lf 990888685782564896) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1597573) (lf 112155286536199) (lf 8191246169420499304480) (lf 1597573)) (node (lf 11342766245) (lf 119853210615836) (lf 11342766245) (lf 11342766245)) (node (lf 13758980291) (lf 8486484160886587736122) (lf 13758980291) (lf 13758980291)) (node (lf 974965) (lf 1130522266342981692) (lf 974965) (lf 974965))) (node (node (lf 1155085) (lf 98964972765236) (lf 8191210156016643063868) (lf 1155085)) (node (lf 96218744414351) (lf 8412697176895033917484) (lf 96218744414351) (lf 96218744414351)) (node (lf 48933972369477) (lf 8456699988) (lf 48933972369477) (lf 48933972369477)) (node (lf 1711436586065756268) (lf 936825693675929612) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 83418980840616371656237060) (lf 8456404999) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 31339772813337) (lf 963865986225324078) (lf 31339772813337) (lf 31339772813337)) (node (lf 12765696389844702937114) (lf 124809334849548) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3522861) (lf 936830091722440724) (lf 3522861) (lf 3522861))) (node (node (lf 122056529330318) (lf 963865983540641820) (lf 122056529330318) (lf 122056529330318)) (node (lf 12416589985) (lf 102262634922038) (lf 12416589985) (lf 12416589985)) (node (lf 66527500755045) (lf 1130500274231050272) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375457) (lf 855775192826560538) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1351813) (lf 9060712476) (lf 8191201135623248773156) (lf 1351813)) (node (lf 11745468587) (lf 126452293746716) (lf 11745468587) (lf 11745468587)) (node (lf 114912724082829) (lf 102262903865402) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056439) (lf 1044959920871243838) (lf 2056439) (lf 2056439))) (node (node (lf 11745239183) (lf 119855693643830) (lf 8191327250706466537534) (lf 11745239183)) (node (lf 1450157) (lf 94566456721452) (lf 1450157) (lf 1450157)) (node (lf 103367511432038939215151126) (lf 117656066654294) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3514795) (lf 7010555458514021908492) (lf 3514795) (lf 3514795))) (node (node (lf 2214797335) (lf 119855223881733) (lf 2214797335) (lf 2214797335)) (node (lf 94905178124558541550665770) (lf 1035923580263383086) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825498701911) (lf 1022408384810631188) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277113) (lf 6936768486617095995412) (lf 3277113) (lf 3277113))) (node (node (lf 87650737709102135901454371) (lf 1035926877187244060) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 55531042054213) (lf 117654187327542) (lf 55531042054213) (lf 55531042054213)) (node (lf 909421) (lf 1022420480512458788) (lf 909421) (lf 909421)) (node (lf 3309929) (lf 999902477677985818) (lf 3309929) (lf 3309929)))) (node (node (node (lf 335897) (lf 94566926483500) (lf 8191210143922015158310) (lf 335897)) (node (lf 90673421184014633310388236) (lf 810742498980167724) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14966988943) (lf 112158239883340) (lf 14966988943) (lf 14966988943)) (node (lf 8389566565) (lf 120960775381080) (lf 8389566565) (lf 8389566565))) (node (node (lf 5436219409) (lf 102263507550266) (lf 5436219409) (lf 5436219409)) (node (lf 33538930286643) (lf 95665833558062) (lf 33538930286643) (lf 33538930286643)) (node (lf 135804116066455) (lf 125352782102624) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195157) (lf 675618011176157198) (lf 3195157) (lf 3195157))) (node (node (lf 14563942553) (lf 126452159528967) (lf 14563942553) (lf 14563942553)) (node (lf 68723570860061) (lf 8043699249423435006004) (lf 68723570860061) (lf 68723570860061)) (node (lf 843875) (lf 1022420479572934678) (lf 843875) (lf 843875)) (node (lf 3293509) (lf 8191291198819703324692) (lf 3293509) (lf 3293509))) (node (node (lf 125906229436579) (lf 102260219002908) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023060679) (lf 8456503350) (lf 127008023060679) (lf 127008023060679)) (node (lf 1859755) (lf 124809335062566) (lf 1859755) (lf 1859755)) (node (lf 3449251) (lf 6493992592248802672672) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1384601) (lf 95665833492485) (lf 999920075367235632) (lf 1384601)) (node (lf 8707709976289488486540) (lf 8486340038001930223660) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1712333) (lf 1035947767908483156) (lf 1712333) (lf 1712333)) (node (lf 7986798647) (lf 666609712409772044) (lf 7986798647) (lf 7986798647))) (node (node (lf 3422773267) (lf 102263037575175) (lf 3422773267) (lf 3422773267)) (node (lf 9002857885867424759972) (lf 918829989817319470) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526963769417) (lf 124805710831654) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211553) (lf 6936714440123032567822) (lf 3211553) (lf 3211553))) (node (node (lf 18143888187405) (lf 837764092583575580) (lf 18143888187405) (lf 18143888187405)) (node (lf 1432179320012849198) (lf 1026919677798645812) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 8707908163813707907236) (lf 138001057775642) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3473749) (lf 8191237156723686408214) (lf 3473749) (lf 3473749))) (node (node (lf 783718705347707014) (lf 112158642372636) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7047159881) (lf 981886979388637242) (lf 7047159881) (lf 7047159881)) (node (lf 15906676909) (lf 1022425979412856888) (lf 15906676909) (lf 15906676909)) (node (lf 3539327) (lf 7674674284960909033504) (lf 3539327) (lf 3539327)))))) (node (node (node (node (node (lf 90119) (lf 95666571690012) (lf 7969840204539308245024) (lf 90119)) (node (lf 1384489) (lf 126450682986524) (lf 1384489) (lf 1384489)) (node (lf 14027399365) (lf 102262903570490) (lf 14027399365) (lf 14027399365)) (node (lf 1941737) (lf 138003474743352) (lf 1941737) (lf 1941737))) (node (node (lf 1006739467) (lf 95666438127662) (lf 7969849224932702535736) (lf 1006739467)) (node (lf 34637904994343) (lf 918828890439909420) (lf 34637904994343) (lf 34637904994343)) (node (lf 1728595) (lf 126450683084884) (lf 1728595) (lf 1728595)) (node (lf 66527500640313) (lf 7674512144379207122956) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12013723795) (lf 112158508154887) (lf 12013723795) (lf 12013723795)) (node (lf 34638441930803) (lf 1026916379263664174) (lf 34638441930803) (lf 34638441930803)) (node (lf 14564376776) (lf 1022405085738827788) (lf 14564376776) (lf 14564376776)) (node (lf 3178789) (lf 8191147080333092323342) (lf 3178789) (lf 3178789))) (node (node (lf 10805764239) (lf 94564442800156) (lf 10805764239) (lf 10805764239)) (node (lf 12819341489) (lf 1026919679543509044) (lf 12819341489) (lf 12819341489)) (node (lf 108203214782563847118798886) (lf 124808529051674) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178841) (lf 8560289131788860375062) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1597579) (lf 119855827861532) (lf 1044956070567280672) (lf 1597579)) (node (lf 12416524453) (lf 119855223881756) (lf 12416524453) (lf 12416524453)) (node (lf 1663115) (lf 1035930175722487866) (lf 1663115) (lf 1663115)) (node (lf 974931) (lf 1044959920737026108) (lf 974931) (lf 974931))) (node (node (lf 95117487743115) (lf 98964972994612) (lf 990910677894496316) (lf 95117487743115)) (node (lf 855780697969049742) (lf 94566053838892) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 102762974708232082422267924) (lf 981902374967394390) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1711436585663037500) (lf 6789122472035066576908) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 98966248267908) (lf 1035945571099918422) (lf 98966248267908) (lf 98966248267908)) (node (lf 66524279119897) (lf 981880384600621102) (lf 66524279119897) (lf 66524279119897)) (node (lf 1126021967399051466) (lf 1022408384407977998) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3244337) (lf 6936696429023057936404) (lf 3244337) (lf 3244337))) (node (node (lf 1318945) (lf 95665565057052) (lf 1318945) (lf 1318945)) (node (lf 4765294659) (lf 112158508154934) (lf 4765294659) (lf 4765294659)) (node (lf 66527500738633) (lf 1022425977802244128) (lf 66527500738633) (lf 66527500738633)) (node (lf 3375461) (lf 120958090608666) (lf 3375461) (lf 3375461)))) (node (node (node (lf 581639) (lf 810742499852582956) (lf 8191147093527231856678) (lf 581639)) (node (lf 12550791339) (lf 6862972516317008347180) (lf 12550791339) (lf 12550791339)) (node (lf 130306155323533) (lf 1026932871938080844) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056403) (lf 1022431477910601798) (lf 2056403) (lf 2056403))) (node (node (lf 1433743) (lf 125351036895237) (lf 999920076843630662) (lf 1433743)) (node (lf 3959857203) (lf 810743596881182766) (lf 3959857203) (lf 3959857203)) (node (lf 119311441748167) (lf 119855089713242) (lf 119311441748167) (lf 119311441748167)) (node (lf 3227913) (lf 7674692288364302270476) (lf 3227913) (lf 3227913))) (node (node (lf 5972893717) (lf 8456503301) (lf 5972893717) (lf 5972893717)) (node (lf 9224227824150620029098) (lf 98962489393204) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827035) (lf 1022431474555158548) (lf 1827035) (lf 1827035)) (node (lf 3473723) (lf 990893083023835156) (lf 3473723) (lf 3473723))) (node (node (lf 12013854883) (lf 112155286749212) (lf 12013854883) (lf 12013854883)) (node (lf 125907840311491) (lf 117656200593462) (lf 125907840311491) (lf 125907840311491)) (node (lf 909387) (lf 1022435873675477028) (lf 909387) (lf 909387)) (node (lf 3285391) (lf 972885277557686298) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1187975) (lf 837765192095219717) (lf 8560118009296671146032) (lf 1187975)) (node (lf 103915460059277) (lf 963864884029079596) (lf 103915460059277) (lf 103915460059277)) (node (lf 122059750981830) (lf 112158508515404) (lf 122059750981830) (lf 122059750981830)) (node (lf 7852433461) (lf 1044959922616074328) (lf 7852433461) (lf 7852433461))) (node (node (lf 10805715085) (lf 102261024309255) (lf 10805715085) (lf 10805715085)) (node (lf 33538661720085) (lf 8043618181331607306286) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798002144061472918) (lf 8456700000) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3211543) (lf 747675606019424270) (lf 3211543) (lf 3211543))) (node (node (lf 50031738707987) (lf 8322482181) (lf 50031738707987) (lf 50031738707987)) (node (lf 11658617006051033448476) (lf 98964368687156) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1859779) (lf 1022435872735952918) (lf 1859779) (lf 1859779)) (node (lf 3375437) (lf 855766396733440022) (lf 3375437) (lf 3375437))) (node (node (lf 8412490009117514285188) (lf 102262634922012) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486466154191170060422) (lf 126451891093558) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941613) (lf 1022425978875985968) (lf 1941613) (lf 1941613)) (node (lf 3416479) (lf 7969741125347505913888) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 286731) (lf 98965106622492) (lf 7674701306558673305632) (lf 286731)) (node (lf 7046766631) (lf 981902372551442460) (lf 7046766631) (lf 7046766631)) (node (lf 15638077641) (lf 8412679170193105797178) (lf 15638077641) (lf 15638077641)) (node (lf 1941681) (lf 1130507972691607612) (lf 1941681) (lf 1941681))) (node (node (lf 5033287691) (lf 837768495663366196) (lf 7969930289725995352120) (lf 5033287691)) (node (lf 34637770711055) (lf 8043744281021662281772) (lf 34637770711055) (lf 34637770711055)) (node (lf 6107586627) (lf 125352379449428) (lf 6107586627) (lf 6107586627)) (node (lf 13872496542763149099064) (lf 6493929530858903093260) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 29139004465171) (lf 6443139079) (lf 29139004465171) (lf 29139004465171)) (node (lf 31339772698647) (lf 95665968021550) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564262040) (lf 1022418279878557708) (lf 14564262040) (lf 14564262040)) (node (lf 3162407) (lf 8191210130727875624974) (lf 3162407) (lf 3162407))) (node (node (lf 14966595727) (lf 94566321848348) (lf 14966595727) (lf 14966595727)) (node (lf 1564849) (lf 98964503232564) (lf 1564849) (lf 1564849)) (node (lf 128108608413863) (lf 15235514394) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391835) (lf 972865486348091418) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1089541) (lf 126452897726492) (lf 8560081973902582349860) (lf 1089541)) (node (lf 15637881001) (lf 8322285596) (lf 15637881001) (lf 15637881001)) (node (lf 42336231399437) (lf 8486529196882861523002) (lf 42336231399437) (lf 42336231399437)) (node (lf 679987) (lf 1022435875420307518) (lf 679987) (lf 679987))) (node (node (lf 918813498284261508) (lf 98964502642695) (lf 990899682912272446) (lf 918813498284261508)) (node (lf 11215841098488869093392) (lf 1026915281094344748) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232775721043) (lf 117656200675414) (lf 52232775721043) (lf 52232775721043)) (node (lf 14093884496544902398014) (lf 990879888347234316) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 84023517546404981246148614) (lf 117656200593415) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416622761) (lf 95665565466670) (lf 12416622761) (lf 12416622761)) (node (lf 1810650) (lf 1022425976594284558) (lf 1810650) (lf 1810650)) (node (lf 3424565) (lf 8191075026037589147668) (lf 3424565) (lf 3424565))) (node (node (lf 10625756950164750401552) (lf 837768490630152220) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 13624713411) (lf 6443139126) (lf 13624713411) (lf 13624713411)) (node (lf 13282196222757233557544) (lf 124809335013408) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3506533) (lf 972878680487821338) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1630343) (lf 918828887084204039) (lf 990893084231794726) (lf 1630343)) (node (lf 6862972516324592599178) (lf 783720901484331052) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8117504253868195217548) (lf 8043744298613848326220) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1728691) (lf 1044959921408114758) (lf 1728691) (lf 1728691))) (node (node (lf 3288473615) (lf 8926462006) (lf 999920078051590232) (lf 3288473615)) (node (lf 3691405347) (lf 810743598894448686) (lf 3691405347) (lf 3691405347)) (node (lf 135804250415303) (lf 1035947769384976474) (lf 135804250415303) (lf 135804250415303)) (node (lf 3195149) (lf 990896381021896716) (lf 3195149) (lf 3195149))) (node (node (lf 10268893333) (lf 125353252061284) (lf 10268893333) (lf 10268893333)) (node (lf 1126004372998078634) (lf 7896044232040197341236) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332689952801) (lf 138003474448404) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309885) (lf 990895282047123476) (lf 3309885) (lf 3309885))) (node (node (lf 29140078370853) (lf 6442893340) (lf 29140078370853) (lf 29140078370853)) (node (lf 1026932878448541828) (lf 119854821228598) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 614443) (lf 1022418281623388198) (lf 614443) (lf 614443)) (node (lf 3424627) (lf 972891874627551258) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1187973) (lf 95666437783598) (lf 990896383437815856) (lf 1187973)) (node (lf 130304007577741) (lf 94566053494828) (lf 130304007577741) (lf 130304007577741)) (node (lf 122059348295822) (lf 117654187327572) (lf 122059348295822) (lf 122059348295822)) (node (lf 8121147495) (lf 1044959923018727518) (lf 8121147495) (lf 8121147495))) (node (node (lf 14027202705) (lf 1035930175722176517) (lf 14027202705) (lf 14027202705)) (node (lf 103915996995733) (lf 837765196256067630) (lf 103915996995733) (lf 103915996995733)) (node (lf 66526426882133) (lf 125352648048740) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326231) (lf 120955808727054) (lf 3326231) (lf 3326231))) (node (node (lf 10404369013426299748362) (lf 8456699909) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 12685058221) (lf 963869284357554228) (lf 12685058221) (lf 12685058221)) (node (lf 57731139018789) (lf 1130525562327777302) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244369) (lf 8191093041535610290198) (lf 3244369) (lf 3244369))) (node (node (lf 30239724199971) (lf 963882476215304220) (lf 30239724199971) (lf 30239724199971)) (node (lf 5973286983) (lf 8456732726) (lf 5973286983) (lf 5973286983)) (node (lf 8389501005) (lf 124809335144496) (lf 8389501005) (lf 8389501005)) (node (lf 3539325) (lf 6789194540624220913696) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1138821) (lf 102263507337244) (lf 7305793446681575456800) (lf 1138821)) (node (lf 3825606697) (lf 117655797940252) (lf 3825606697) (lf 3825606697)) (node (lf 6107521091) (lf 963872583295090746) (lf 6107521091) (lf 6107521091)) (node (lf 15638077617) (lf 1130517868296405052) (lf 15638077617) (lf 15638077617))) (node (node (lf 11476787339) (lf 981883680853491717) (lf 999920075904106552) (lf 11476787339)) (node (lf 105015240155303) (lf 963864886579478572) (lf 105015240155303) (lf 105015240155303)) (node (lf 14430134419) (lf 126452159529044) (lf 14430134419) (lf 14430134419)) (node (lf 1007675) (lf 792710503452590092) (lf 1007675) (lf 1007675))) (node (node (lf 46732801187861) (lf 8926494804) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407855638) (lf 8486466139891008454702) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 50033349713947) (lf 1022431474018287628) (lf 50033349713947) (lf 50033349713947)) (node (lf 3440941) (lf 999920073085534222) (lf 3440941) (lf 3440941))) (node (node (lf 14966841495) (lf 837765192095219740) (lf 14966841495) (lf 14966841495)) (node (lf 12685025441) (lf 102261024309302) (lf 12685025441) (lf 12685025441)) (node (lf 9076843046387410583718) (lf 1022407286104293408) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3539291) (lf 972867685371379738) (lf 3539291) (lf 3539291)))) (node (node (node (lf 565253) (lf 8321728517) (lf 8560118002699601379364) (lf 565253)) (node (lf 3959791659) (lf 125352647884828) (lf 3959791659) (lf 3959791659)) (node (lf 12249124496039062568972) (lf 1035930176930496570) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2007267) (lf 138003474792510) (lf 2007267) (lf 2007267))) (node (node (lf 1215980696489771014) (lf 112159112134710) (lf 990906279982137406) (lf 1215980696489771014)) (node (lf 11879702701) (lf 1035922480751755308) (lf 11879702701) (lf 11879702701)) (node (lf 48934106488855) (lf 1026938371241181270) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260675) (lf 6936714439023520940044) (lf 3260675) (lf 3260675))) (node (node (lf 963853893275631750) (lf 119855693889626) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638710399003) (lf 1026916380874407982) (lf 34638710399003) (lf 34638710399003)) (node (lf 1826911) (lf 124804502077460) (lf 1826911) (lf 1826911)) (node (lf 3178809) (lf 7010510426915794632724) (lf 3178809) (lf 3178809))) (node (node (lf 1319065) (lf 981883680853491740) (lf 1319065) (lf 1319065)) (node (lf 1613893) (lf 8322187318) (lf 1613893) (lf 1613893)) (node (lf 15638241481) (lf 1022408385884373028) (lf 15638241481) (lf 15638241481)) (node (lf 3457383) (lf 936852081955274778) (lf 3457383) (lf 3457383)))) (node (node (node (lf 204817) (lf 1026915279751708679) (lf 990895283255083046) (lf 204817)) (node (lf 33538393350157) (lf 8043591158634331406380) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027415695) (lf 963882478899740748) (lf 14027415695) (lf 14027415695)) (node (lf 8121131109) (lf 1022439175163199568) (lf 8121131109) (lf 8121131109))) (node (node (lf 5435957261) (lf 8456159239) (lf 5435957261) (lf 5435957261)) (node (lf 12550824099) (lf 95663954509870) (lf 12550824099) (lf 12550824099)) (node (lf 135804653068487) (lf 119855224160346) (lf 135804653068487) (lf 135804653068487)) (node (lf 3293455) (lf 990910674673270796) (lf 3293455) (lf 3293455))) (node (node (lf 10805780629) (lf 125352782102535) (lf 10805780629) (lf 10805780629)) (node (lf 68723570860085) (lf 837768494790950964) (lf 68723570860085) (lf 68723570860085)) (node (lf 1585320401457250336) (lf 1022408384944848918) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3178821) (lf 8191210134026410508308) (lf 3178821) (lf 3178821))) (node (node (lf 88255274378863047984037892) (lf 8321941532) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821732469624815622) (lf 126450683084854) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941707) (lf 1022431475763118118) (lf 1941707) (lf 1941707)) (node (lf 3375481) (lf 1044953867785797658) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1253521) (lf 1026916381478387758) (lf 8191291214212866113584) (lf 1253521)) (node (lf 6936768500368374268044) (lf 8043618180232095678508) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1513254010118275088) (lf 117656066375764) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 8523800663) (lf 6493893502061884063756) (lf 8523800663) (lf 8523800663))) (node (node (lf 3422724115) (lf 102263507877946) (lf 3422724115) (lf 3422724115)) (node (lf 101716973625493) (lf 8043699246124900122670) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526963769429) (lf 126452293894246) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277083) (lf 7674566188674247294990) (lf 3277083) (lf 3277083))) (node (node (lf 15944730714125) (lf 783720896249823260) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823216705591) (lf 981883682867068980) (lf 69823216705591) (lf 69823216705591)) (node (lf 128108474179749) (lf 124805710135322) (lf 128108474179749) (lf 128108474179749)) (node (lf 3375445) (lf 990893083158052886) (lf 3375445) (lf 3375445))) (node (node (lf 88859811120682653817520134) (lf 1035940071326973980) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047028805) (lf 918836586887086138) (lf 7047028805) (lf 7047028805)) (node (lf 1941709) (lf 1022420481854636088) (lf 1941709) (lf 1941709)) (node (lf 3441023) (lf 8191147090228696973344) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1138823) (lf 112159246352412) (lf 8560181050895361425440) (lf 1138823)) (node (lf 11879653543) (lf 1026940568519524380) (lf 11879653543) (lf 11879653543)) (node (lf 14698520779) (lf 981886981401952314) (lf 14698520779) (lf 14698520779)) (node (lf 958563) (lf 120958896332860) (lf 958563) (lf 958563))) (node (node (lf 42334217805837) (lf 98965106982964) (lf 990899682778054716) (lf 42334217805837)) (node (lf 105015105872015) (lf 981879284820557868) (lf 105015105872015) (lf 105015105872015)) (node (lf 48933972369429) (lf 8456732756) (lf 48933972369429) (lf 48933972369429)) (node (lf 14020088513050675347516) (lf 972854491231764492) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 99516071190675) (lf 117656804655190) (lf 99516071190675) (lf 99516071190675)) (node (lf 66524279136309) (lf 981880382721572910) (lf 66524279136309) (lf 66524279136309)) (node (lf 12765696388194831515674) (lf 1022439170599796748) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3457327) (lf 120956211380244) (lf 3457327) (lf 3457327))) (node (node (lf 122058542678166) (lf 981880382318559260) (lf 122058542678166) (lf 122058542678166)) (node (lf 1515697) (lf 102262903357494) (lf 1515697) (lf 1515697)) (node (lf 57731273498697) (lf 1022418281220735008) (lf 57731273498697) (lf 57731273498697)) (node (lf 3408225) (lf 120957419438106) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1613957) (lf 8926511132) (lf 8191210142822503530532) (lf 1613957)) (node (lf 11611234467) (lf 8322482204) (lf 11611234467) (lf 11611234467)) (node (lf 121509793849485) (lf 102263038083130) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023651) (lf 1022425980218163268) (lf 2023651) (lf 2023651))) (node (node (lf 1187983) (lf 6442893317) (lf 999920076306759742) (lf 1187983)) (node (lf 11879686289) (lf 810743594062610478) (lf 11879686289) (lf 11879686289)) (node (lf 103367511405016791359471638) (lf 117656200872022) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3547567) (lf 990888684440387596) (lf 3547567) (lf 3547567))) (node (node (lf 3825410071) (lf 119855223881735) (lf 3825410071) (lf 3825410071)) (node (lf 94905178124558541550665754) (lf 95665834098734) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825364451415) (lf 1022418280415428628) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309881) (lf 990888684977258516) (lf 3309881) (lf 3309881))) (node (node (lf 11208532131) (lf 98964099989532) (lf 11208532131) (lf 11208532131)) (node (lf 55531042086981) (lf 1026938369496236086) (lf 55531042086981) (lf 55531042086981)) (node (lf 893027) (lf 1022421580024102948) (lf 893027) (lf 893027)) (node (lf 3342697) (lf 1044938474622779418) (lf 3342697) (lf 3342697)))) (node (node (node (lf 598041) (lf 94566926499884) (lf 8191246172719034187814) (lf 598041)) (node (lf 90673421238059478307651596) (lf 810742499248603180) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14966939847) (lf 112158508318796) (lf 14966939847) (lf 14966939847)) (node (lf 8389566549) (lf 124809335472216) (lf 8389566549) (lf 8389566549))) (node (node (lf 9731956877) (lf 963872583764852794) (lf 9731956877) (lf 9731956877)) (node (lf 31339638579237) (lf 95665967775790) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076798002144061571270) (lf 126451891093600) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3227925) (lf 5903633721598635327502) (lf 3227925) (lf 3227925))) (node (node (lf 14564139161) (lf 126452293746693) (lf 14564139161) (lf 14564139161)) (node (lf 33538661785629) (lf 918833286473154612) (lf 33538661785629) (lf 33538661785629)) (node (lf 811075) (lf 1130506870629826582) (lf 811075) (lf 811075)) (node (lf 3342661) (lf 990910675210141716) (lf 3342661) (lf 3342661))) (node (node (lf 99517413531813) (lf 963872580610506780) (lf 99517413531813) (lf 99517413531813)) (node (lf 14430036163) (lf 1035953265466703926) (lf 14430036163) (lf 14430036163)) (node (lf 2056395) (lf 1022439172344627238) (lf 2056395) (lf 2056395)) (node (lf 3187075) (lf 7010501426313609642016) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1646745) (lf 95666438111278) (lf 1044956071641022512) (lf 1646745)) (node (lf 8707709974640019669132) (lf 837764097012875308) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712329) (lf 119854821228628) (lf 1712329) (lf 1712329)) (node (lf 7986667575) (lf 5903624713299868942348) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570256915) (lf 112159112200268) (lf 5570256915) (lf 5570256915)) (node (lf 9002857885867424759956) (lf 918829989951537198) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526963769369) (lf 1022395190134030348) (lf 66526963769369) (lf 66526963769369)) (node (lf 3244321) (lf 990883187016384526) (lf 3244321) (lf 3244321))) (node (node (lf 33537319477269) (lf 918828887084204060) (lf 33537319477269) (lf 33537319477269)) (node (lf 12819325103) (lf 98964100350004) (lf 12819325103) (lf 12819325103)) (node (lf 9003074083391570215076) (lf 124807186710554) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3490133) (lf 8191246163922941165590) (lf 3490133) (lf 3490133))) (node (node (lf 8486285992611741450374) (lf 117653516222492) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490512069) (lf 102261024522298) (lf 13490512069) (lf 13490512069)) (node (lf 15906480301) (lf 1022431476971077688) (lf 15906480301) (lf 15906480301)) (node (lf 8926494727) (lf 7969822190140798730272) (lf 8926494727) (lf 8926494727)))))) (node (node (node (node (node (lf 155655) (lf 98959536390149) (lf 990895282852429856) (lf 155655)) (node (lf 2751782949) (lf 8053751836) (lf 2751782949) (lf 2751782949)) (node (lf 14564270277) (lf 102263037788218) (lf 14564270277) (lf 14564270277)) (node (lf 15906709713) (lf 1130525564609478712) (lf 15906709713) (lf 15906709713))) (node (node (lf 1812045835) (lf 95665967710215) (lf 990896383974686776) (lf 1812045835)) (node (lf 26941189316623) (lf 1026915279752036396) (lf 26941189316623) (lf 26941189316623)) (node (lf 5839167571) (lf 8053850196) (lf 5839167571) (lf 5839167571)) (node (lf 13872496543863466164312) (lf 990873291277369356) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14161207443) (lf 112159112544332) (lf 14161207443) (lf 14161207443)) (node (lf 31339772796951) (lf 1035923578652622894) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311374549144) (lf 1022407284762116108) (lf 119311374549144) (lf 119311374549144)) (node (lf 3195173) (lf 7010609502809062080526) (lf 3195173) (lf 3195173))) (node (node (lf 12819112087) (lf 1026915279751708700) (lf 12819112087) (lf 12819112087)) (node (lf 1564861) (lf 1035926878798266420) (lf 1564861) (lf 1564861)) (node (lf 108203214755541699262988326) (lf 138002668584986) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3211609) (lf 828750296124751898) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1597587) (lf 9060483100) (lf 6789194542823244169252) (lf 1597587)) (node (lf 15637749925) (lf 125351037239324) (lf 15637749925) (lf 15637749925)) (node (lf 14698504387) (lf 102262635233338) (lf 14698504387) (lf 14698504387)) (node (lf 974899) (lf 1022431477373730878) (lf 974899) (lf 974899))) (node (node (lf 112711552835723) (lf 98964368424967) (lf 8191327249606954909756) (lf 112711552835723)) (node (lf 855780147877691534) (lf 94566322274348) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12544308434414017740820) (lf 1026938369496318038) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 69826438225983) (lf 6936696424625011425292) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1237015) (lf 117655797940229) (lf 1237015) (lf 1237015)) (node (lf 11511025036863824265240) (lf 981880384734838830) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1126020867820241098) (lf 1022413881966198798) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3309873) (lf 7674566191972782178324) (lf 3309873) (lf 3309873))) (node (node (lf 53328528777241) (lf 95665833492508) (lf 53328528777241) (lf 53328528777241)) (node (lf 5570601027) (lf 112158642372662) (lf 5570601027) (lf 5570601027)) (node (lf 66527500738601) (lf 1022431475360464928) (lf 66527500738601) (lf 66527500738601)) (node (lf 3391845) (lf 999895880608120858) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1171591) (lf 94566925910060) (lf 8560081975002093977638) (lf 1171591)) (node (lf 11745452171) (lf 7895990184446622285868) (lf 11745452171) (lf 11745452171)) (node (lf 121509793800333) (lf 1035940071327039564) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056371) (lf 1022435875957178438) (lf 2056371) (lf 2056371))) (node (node (lf 1187857) (lf 125353251864630) (lf 990910679236673616) (lf 1187857)) (node (lf 3557187619) (lf 8412526041208705155118) (lf 3557187619) (lf 3557187619)) (node (lf 122610110881991) (lf 119855223930970) (lf 122610110881991) (lf 122610110881991)) (node (lf 3260681) (lf 7969840193544191967244) (lf 3260681) (lf 3260681))) (node (node (lf 3825475609) (lf 8456503303) (lf 3825475609) (lf 3825475609)) (node (lf 1126004373065261234) (lf 98964100005940) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1827031) (lf 1022435872601735188) (lf 1827031) (lf 1827031)) (node (lf 3506491) (lf 7010609506107596963860) (lf 3506491) (lf 3506491))) (node (node (lf 12013887651) (lf 5637586972) (lf 12013887651) (lf 12013887651)) (node (lf 918844288368394372) (lf 119853210615862) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 909355) (lf 124809335046180) (lf 909355) (lf 909355)) (node (lf 3482023) (lf 120959432949786) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1253511) (lf 837765197128482862) (lf 7010609521500759752752) (lf 1253511)) (node (lf 103915728511141) (lf 981879282806997036) (lf 103915728511141) (lf 103915728511141)) (node (lf 114362766901390) (lf 112158642733132) (lf 114362766901390) (lf 114362766901390)) (node (lf 16443547829) (lf 124809469722718) (lf 16443547829) (lf 16443547829))) (node (node (lf 11879456909) (lf 1026922976333217797) (lf 11879456909) (lf 11879456909)) (node (lf 93091568025198314593337380) (lf 837765194645454894) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798001593970114710) (lf 8456732768) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227927) (lf 792711602964217870) (lf 3227927) (lf 3227927))) (node (node (lf 50031738707979) (lf 8926494840) (lf 50031738707979) (lf 50031738707979)) (node (lf 12685107381) (lf 98964502904884) (lf 12685107381) (lf 12685107381)) (node (lf 1859747) (lf 124809334931478) (lf 1859747) (lf 1859747)) (node (lf 3457357) (lf 120956345597974) (lf 3457357) (lf 3457357))) (node (node (lf 8412526037914533249156) (lf 102262903357468) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1646665) (lf 126452293746742) (lf 1646665) (lf 1646665)) (node (lf 8389501029) (lf 1022431476434206768) (lf 8389501029) (lf 8389501029)) (node (lf 3441021) (lf 990883188224344096) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 286739) (lf 8925921308) (lf 7969849211738563002400) (lf 286739)) (node (lf 3288670245) (lf 117654187327516) (lf 3288670245) (lf 3288670245)) (node (lf 15638143177) (lf 8486466146488078221370) (lf 15638143177) (lf 15638143177)) (node (lf 15906513073) (lf 1022424880169648188) (lf 15906513073) (lf 15906513073))) (node (node (lf 9597722763) (lf 918833288956182580) (lf 8191291218610912624696) (lf 9597722763)) (node (lf 91277957943850287122169894) (lf 963864884700430380) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 102157552558725185994768402) (lf 125352647884884) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1024123) (lf 990874390789013516) (lf 1024123) (lf 1024123))) (node (node (lf 46731190509587) (lf 125353251864660) (lf 46731190509587) (lf 46731190509587)) (node (lf 34638307680295) (lf 8043744282121173909550) (lf 34638307680295) (lf 34638307680295)) (node (lf 1794139) (lf 1022420478901846028) (lf 1794139) (lf 1794139)) (node (lf 3227943) (lf 990900779202691086) (lf 3227943) (lf 3227943))) (node (node (lf 14966841505) (lf 94566456066076) (lf 14966841505) (lf 14966841505)) (node (lf 1564833) (lf 102260219002934) (lf 1564833) (lf 1564833)) (node (lf 1108013067185963206) (lf 16846127130) (lf 1108013067185963206) (lf 1108013067185963206)) (node (lf 3440987) (lf 120957016735770) (lf 3440987) (lf 3440987)))) (node (node (node (lf 106501) (lf 8926461980) (lf 6936804524210208047140) (lf 106501)) (node (lf 8560118009301034123428) (lf 8456503324) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 44535388872717) (lf 1026922977675739194) (lf 44535388872717) (lf 44535388872717)) (node (lf 111830139851395718072385586) (lf 1130522266477199422) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 918828891447050372) (lf 102258474139653) (lf 990900782423916606) (lf 918828891447050372)) (node (lf 1369121227842879504) (lf 1026915281362780204) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 52232775721031) (lf 8486529212276024311894) (lf 52232775721031) (lf 52232775721031)) (node (lf 14093884496544365527102) (lf 8191075021639542636556) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10256777044238889312262) (lf 119853210615813) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12416622745) (lf 95665833902126) (lf 12416622745) (lf 12416622745)) (node (lf 14832845004) (lf 1022431474152505358) (lf 14832845004) (lf 14832845004)) (node (lf 3424567) (lf 6493992585651732906004) (lf 3424567) (lf 3424567))) (node (node (lf 1297089471455658008) (lf 918833285130780700) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 14161584323) (lf 125351037141046) (lf 14161584323) (lf 14161584323)) (node (lf 15638257893) (lf 138003474546720) (lf 15638257893) (lf 15638257893)) (node (lf 3359079) (lf 120958627545114) (lf 3359079) (lf 3359079)))) (node (node (node (lf 139271) (lf 94566926155820) (lf 8191183122324250886182) (lf 139271)) (node (lf 1417261) (lf 783720901618548780) (lf 1417261) (lf 1417261)) (node (lf 8707800064226900869260) (lf 963882476886474828) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9224480056518695862450) (lf 1022435876628267088) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5435957263) (lf 8926494774) (lf 1044956074325377112) (lf 5435957263)) (node (lf 12550840499) (lf 95663149203502) (lf 12550840499) (lf 12550840499)) (node (lf 119311441649815) (lf 1035947769519194202) (lf 119311441649815) (lf 119311441649815)) (node (lf 3244301) (lf 8191210129628363997196) (lf 3244301) (lf 3244301))) (node (node (lf 10805780631) (lf 125352647884807) (lf 10805780631) (lf 10805780631)) (node (lf 1548349) (lf 8043618184630142189620) (lf 1548349) (lf 1548349)) (node (lf 53332287299617) (lf 1044959918052671508) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162431) (lf 8191201126827155750932) (lf 3162431) (lf 3162431))) (node (node (lf 55528894308389) (lf 125351036895260) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630279) (lf 119855089664054) (lf 1630279) (lf 1630279)) (node (lf 109412288176133264657432618) (lf 1022420480646676518) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3506547) (lf 120960238354458) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1253509) (lf 981880382318559237) (lf 8191210149419573297200) (lf 1253509)) (node (lf 103915460010125) (lf 94566321930284) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712209) (lf 1026938369496236116) (lf 1712209) (lf 1712209)) (node (lf 8121147479) (lf 5534662810227242549260) (lf 8121147479) (lf 8121147479))) (node (node (lf 1204243) (lf 1035930175722176519) (lf 1204243) (lf 1204243)) (node (lf 99517816152213) (lf 837765196524503086) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287348809) (lf 125352782266468) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162395) (lf 999877188910268430) (lf 3162395) (lf 3162395))) (node (node (lf 18143888236565) (lf 8926511224) (lf 18143888236565) (lf 18143888236565)) (node (lf 103916332548268) (lf 963869284625989684) (lf 103916332548268) (lf 103916332548268)) (node (lf 107598678076773038304280644) (lf 1044959918186889238) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260753) (lf 990883187553255446) (lf 3260753) (lf 3260753))) (node (node (lf 56628540203047) (lf 981896874993221660) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047028807) (lf 8043699252721969889338) (lf 7047028807) (lf 7047028807)) (node (lf 8389500973) (lf 138003474677808) (lf 8389500973) (lf 8389500973)) (node (lf 3359103) (lf 7674638256163890004000) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1204357) (lf 102258473926663) (lf 8560172043696106668064) (lf 1204357)) (node (lf 7046832169) (lf 117656066375708) (lf 7046832169) (lf 7046832169)) (node (lf 6107521035) (lf 981886979791339578) (lf 6107521035) (lf 6107521035)) (node (lf 1712305) (lf 972880880249536572) (lf 1712305) (lf 1712305))) (node (node (lf 13624270987) (lf 981883683739484212) (lf 7969849227131725791292) (lf 13624270987)) (node (lf 97318524477583) (lf 963864886713696300) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698569923) (lf 126452293746772) (lf 14698569923) (lf 14698569923)) (node (lf 2056411) (lf 828739301008424972) (lf 2056411) (lf 2056411))) (node (node (lf 83417800140907063963435012) (lf 8456404997) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93696104730988573316399126) (lf 963865985822670894) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12765696389844703002698) (lf 1022435872064864268) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3457325) (lf 720657306387431444) (lf 3457325) (lf 3457325))) (node (node (lf 14966841487) (lf 918829986595848220) (lf 14966841487) (lf 14966841487)) (node (lf 1548465) (lf 1026922976333217846) (lf 1548465) (lf 1548465)) (node (lf 1108012517094375590) (lf 1022408385615937568) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3162463) (lf 120957285203994) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1155205) (lf 8926494748) (lf 7010609514903689986084) (lf 1155205)) (node (lf 3959808043) (lf 125352782102556) (lf 3959808043) (lf 3959808043)) (node (lf 12249124497688531337228) (lf 1035930177198932026) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2007251) (lf 999903577525436478) (lf 2007251) (lf 2007251))) (node (node (lf 9961448974183116652550) (lf 8926167094) (lf 8191291221909447508030) (lf 9961448974183116652550)) (node (lf 11879702701) (lf 94566322470956) (lf 11879702701) (lf 11879702701)) (node (lf 52232641372183) (lf 1035945570361720918) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326211) (lf 7010501415318493364236) (lf 3326211) (lf 3326211))) (node (node (lf 1253401) (lf 119855089664005) (lf 1253401) (lf 1253401)) (node (lf 33539064487963) (lf 1026916381008625710) (lf 33539064487963) (lf 33539064487963)) (node (lf 53332690034775) (lf 1022405086275698708) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211577) (lf 8191102047635353419796) (lf 3211577) (lf 3211577))) (node (node (lf 1319057) (lf 98962489376796) (lf 1319057) (lf 1319057)) (node (lf 55530505150531) (lf 8456405046) (lf 55530505150531) (lf 55530505150531)) (node (lf 15638241449) (lf 1022413883442593828) (lf 15638241449) (lf 15638241449)) (node (lf 3539303) (lf 972880879511109658) (lf 3539303) (lf 3539303)))) (node (node (node (lf 335889) (lf 1026915282100977708) (lf 8191201136722760400934) (lf 335889)) (node (lf 33538124849165) (lf 810742497369554988) (lf 33538124849165) (lf 33538124849165)) (node (lf 14966988999) (lf 981896875395989580) (lf 14966988999) (lf 14966988999)) (node (lf 8121131093) (lf 1130525566220091472) (lf 8121131093) (lf 8121131093))) (node (node (lf 3288604689) (lf 9060728886) (lf 3288604689) (lf 3288604689)) (node (lf 12550824083) (lf 1026916379263418414) (lf 12550824083) (lf 12550824083)) (node (lf 122609976533143) (lf 125352379449440) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326223) (lf 999920072951316492) (lf 3326223) (lf 3326223))) (node (node (lf 12416393365) (lf 125353386295396) (lf 12416393365) (lf 12416393365)) (node (lf 33539064438813) (lf 837768495059386420) (lf 33539064438813) (lf 33539064438813)) (node (lf 1585320401054597152) (lf 1022413882503069718) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3195205) (lf 8191246162823429537812) (lf 3195205) (lf 3195205))) (node (node (lf 88255274414891845003001860) (lf 8456159260) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14430052551) (lf 8053850166) (lf 14430052551) (lf 14430052551)) (node (lf 1941675) (lf 1130517866820010022) (lf 1941675) (lf 1941675)) (node (lf 3408249) (lf 122060555403290) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1384593) (lf 1026916381612605486) (lf 990910677089189936) (lf 1384593)) (node (lf 8707709976289488486564) (lf 837764095133827116) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1513262256791027728) (lf 117656200593492) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 8523800631) (lf 6936615359831718608908) (lf 8523800631) (lf 8523800631))) (node (node (lf 1812127763) (lf 102262903357447) (lf 1812127763) (lf 1812127763)) (node (lf 103915996881045) (lf 918829987938271278) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526426865737) (lf 126452293927014) (lf 66526426865737) (lf 66526426865737)) (node (lf 3522845) (lf 990879888481452046) (lf 3522845) (lf 3522845))) (node (node (lf 33537051025429) (lf 810742494416699420) (lf 33537051025429) (lf 33537051025429)) (node (lf 69823216705583) (lf 981883683135504436) (lf 69823216705583) (lf 69823216705583)) (node (lf 9003074085041039229124) (lf 124806381305882) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3391829) (lf 990895282181341206) (lf 3391829) (lf 3391829))) (node (node (lf 96218610196643) (lf 112158239719452) (lf 96218610196643) (lf 96218610196643)) (node (lf 5973352521) (lf 918836587021303866) (lf 5973352521) (lf 5973352521)) (node (lf 1941677) (lf 1130506872911527992) (lf 1941677) (lf 1941677)) (node (lf 3473791) (lf 8560081971703559094304) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1204359) (lf 117653515763717) (lf 990906277968871456) (lf 1204359)) (node (lf 12416524455) (lf 1035947767908483100) (lf 12416524455) (lf 12416524455)) (node (lf 13758980235) (lf 981886981670387770) (lf 13758980235) (lf 13758980235)) (node (lf 958547) (lf 124809335242812) (lf 958547) (lf 958547))) (node (node (lf 80999653353768227677749252) (lf 1026919680013271092) (lf 7969930291925018607676) (lf 80999653353768227677749252)) (node (lf 855780697969082534) (lf 981879285088993324) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 48933972254741) (lf 8486484176279750525014) (lf 48933972254741) (lf 48933972254741)) (node (lf 1711436586065756220) (lf 120955674509324) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 83572884127876) (lf 1026938369496236039) (lf 83572884127876) (lf 83572884127876)) (node (lf 66524279136297) (lf 8412697177994545545262) (lf 66524279136297) (lf 66524279136297)) (node (lf 104576584825607806998102042) (lf 1044959917515800588) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3522863) (lf 999880487445151764) (lf 3522863) (lf 3522863))) (node (node (lf 122058542678158) (lf 95663954444316) (lf 122058542678158) (lf 122058542678158)) (node (lf 1515681) (lf 102263037575222) (lf 1515681) (lf 1515681)) (node (lf 57731273498665) (lf 1022420480244023328) (lf 57731273498665) (lf 57731273498665)) (node (lf 3440993) (lf 999890383049900058) (lf 3440993) (lf 3440993)))) (node (node (node (lf 122887) (lf 8455946247) (lf 999920074561929252) (lf 122887)) (node (lf 12550774955) (lf 8456699932) (lf 12550774955) (lf 12550774955)) (node (lf 121510062301381) (lf 102263038115898) (lf 121510062301381) (lf 121510062301381)) (node (lf 2023635) (lf 1022431477776384068) (lf 2023635) (lf 2023635))) (node (node (lf 11745222795) (lf 8926265398) (lf 8560289153779092930622) (lf 11745222795)) (node (lf 1450129) (lf 6862999539014284247086) (lf 1450129) (lf 1450129)) (node (lf 103367511432038939215052822) (lf 117656200904790) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3383707) (lf 8191147079233580695564) (lf 3383707) (lf 3383707))) (node (node (lf 5972893719) (lf 8926462048) (lf 5972893719) (lf 5972893719)) (node (lf 94905178124558541550600218) (lf 95665968316462) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1576329145255452758) (lf 1022420479438716948) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 3359035) (lf 7010591491709087449108) (lf 3359035) (lf 3359035))) (node (node (lf 11476967587) (lf 98964368424988) (lf 11476967587) (lf 11476967587)) (node (lf 97926090784102505085681668) (lf 1035945568885194806) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 893003) (lf 1022424878559035428) (lf 893003) (lf 893003)) (node (lf 3359083) (lf 972881979022753818) (lf 3359083) (lf 3359083)))) (node (node (node (lf 598057) (lf 810743599364210734) (lf 8191327237512327004198) (lf 598057)) (node (lf 90673421238057828838834188) (lf 810742499382820908) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13624729743) (lf 112158642536524) (lf 13624729743) (lf 13624729743)) (node (lf 8389566517) (lf 138003475005528) (lf 8389566517) (lf 8389566517))) (node (node (lf 10805715087) (lf 963872580610506759) (lf 10805715087) (lf 10805715087)) (node (lf 33538930286629) (lf 7527109347266800336942) (lf 33538930286629) (lf 33538930286629)) (node (lf 8191327264458147414166) (lf 126452159529056) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3277077) (lf 7305586271203111387150) (lf 3277077) (lf 3277077))) (node (node (lf 32437539397651) (lf 126452763705446) (lf 32437539397651) (lf 32437539397651)) (node (lf 68723570810925) (lf 918833288486420532) (lf 68723570810925) (lf 68723570810925)) (node (lf 811043) (lf 1022425977131155478) (lf 811043) (lf 811043)) (node (lf 3162439) (lf 8191327227616722354196) (lf 3162439) (lf 3162439))) (node (node (lf 125906229469349) (lf 981886979388424220) (lf 125906229469349) (lf 125906229469349)) (node (lf 15503777987) (lf 125352379449398) (lf 15503777987) (lf 15503777987)) (node (lf 2056363) (lf 1044959919260631078) (lf 2056363) (lf 2056363)) (node (lf 3219847) (lf 990882088712699936) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1646761) (lf 95665833492487) (lf 7010609525898806263864) (lf 1646761)) (node (lf 8707709976289488437388) (lf 837764097147093036) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1712273) (lf 119855089664084) (lf 1712273) (lf 1712273)) (node (lf 16577781975) (lf 6124985642184786214924) (lf 16577781975) (lf 16577781975))) (node (node (lf 10134659219) (lf 1026932871938015239) (lf 10134659219) (lf 10134659219)) (node (lf 9002839869819446395028) (lf 963865983540953134) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103971162662587912732344344) (lf 1022398488668962828) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3277089) (lf 8191102044336818536462) (lf 3277089) (lf 3277089))) (node (node (lf 33537319477261) (lf 94563637493788) (lf 33537319477261) (lf 33537319477261)) (node (lf 1564859) (lf 98964368785460) (lf 1564859) (lf 1564859)) (node (lf 1892455) (lf 138001326243866) (lf 1892455) (lf 1892455)) (node (lf 3359063) (lf 8191291199919214952470) (lf 3359063) (lf 3359063))) (node (node (lf 1035920284480454790) (lf 119852807913500) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14027399367) (lf 1026922976333430842) (lf 14027399367) (lf 14027399367)) (node (lf 8523735143) (lf 1130517868027969592) (lf 8523735143) (lf 8523735143)) (node (lf 94566925828124) (lf 990893083829141536) (lf 94566925828124) (lf 94566925828124)))))) (node (node (node (node (node (lf 548871) (lf 98964972404764) (lf 8191201133424225517600) (lf 548871)) (node (lf 3288670247) (lf 8322187292) (lf 3288670247) (lf 3288670247)) (node (lf 15638012101) (lf 8043744288718243676218) (lf 15638012101) (lf 15638012101)) (node (lf 15906709681) (lf 1044959920468590648) (lf 15906709681) (lf 15906709681))) (node (node (lf 2885787659) (lf 95666572345390) (lf 8191210153817619808312) (lf 2885787659)) (node (lf 34637904994319) (lf 94566322176044) (lf 34637904994319) (lf 34637904994319)) (node (lf 6107603027) (lf 8322285652) (lf 6107603027) (lf 6107603027)) (node (lf 13872496543863466164280) (lf 8191020978444014092300) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 945853788350218387) (lf 112159246762060) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 34638441930791) (lf 95665565368366) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564376728) (lf 1022408384273760268) (lf 14564376728) (lf 14564376728)) (node (lf 3260709) (lf 990895281644470286) (lf 3260709) (lf 3260709))) (node (node (lf 14966595735) (lf 1035922479140667420) (lf 14966595735) (lf 14966595735)) (node (lf 12819308721) (lf 98964368982068) (lf 12819308721) (lf 12819308721)) (node (lf 108203214782563297027211302) (lf 118753900298266) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3277145) (lf 846764694902669338) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1597603) (lf 125351036682247) (lf 6936768495413189017636) (lf 1597603)) (node (lf 12416589993) (lf 126450683084828) (lf 12416589993) (lf 12416589993)) (node (lf 14698504331) (lf 102262903668794) (lf 14698504331) (lf 14698504331)) (node (lf 811091) (lf 1130517868430622782) (lf 811091) (lf 811091))) (node (node (lf 112711552868493) (lf 98964502642693) (lf 999920076172542012) (lf 112711552868493)) (node (lf 1450033) (lf 94566456492076) (lf 1450033) (lf 1450033)) (node (lf 12544308436063486509076) (lf 1035945568885276758) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 14093884496544902529118) (lf 7674566187574735667212) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10256632912558071889926) (lf 117656804851798) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 11511308765289750265880) (lf 1026916379263762478) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1126021967331868874) (lf 1022418280012775438) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3375413) (lf 7969714097152671875092) (lf 3375413) (lf 3375413))) (node (node (lf 53328528777233) (lf 95665967710236) (lf 53328528777233) (lf 53328528777233)) (node (lf 5033746499) (lf 117653516222518) (lf 5033746499) (lf 5033746499)) (node (lf 13282128667113555558440) (lf 972865487086747680) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3424613) (lf 846777889042399258) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1237127) (lf 837764097616855084) (lf 6936804525309719674918) (lf 1237127)) (node (lf 12550758563) (lf 8043564137036567134252) (lf 12550758563) (lf 12550758563)) (node (lf 130306960629901) (lf 112158239785036) (lf 130306960629901) (lf 130306960629901)) (node (lf 1859795) (lf 124809335324742) (lf 1859795) (lf 1859795))) (node (node (lf 1140973581) (lf 125351036895239) (lf 999920077514719312) (lf 1140973581)) (node (lf 3557187603) (lf 810743598491795502) (lf 3557187603) (lf 3557187603)) (node (lf 135804653084887) (lf 1026940570130219098) (lf 135804653084887) (lf 135804653084887)) (node (lf 3293449) (lf 990895281510252556) (lf 3293449) (lf 3293449))) (node (node (lf 5972959257) (lf 125353252028516) (lf 5972959257) (lf 5972959257)) (node (lf 1126004373065261226) (lf 98964368441396) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 53332690018385) (lf 120956211978260) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522875) (lf 7231970434992514236436) (lf 3522875) (lf 3522875))) (node (node (lf 8338730055520019054755) (lf 117653515976732) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412634141899923931268) (lf 1026940568519524406) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 811083) (lf 1044959919126413348) (lf 811083) (lf 811083)) (node (lf 3359091) (lf 120959567183898) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1384583) (lf 837765192095219719) (lf 990895283926171696) (lf 1384583)) (node (lf 97318390243469) (lf 94564442882092) (lf 97318390243469) (lf 97318390243469)) (node (lf 122059750981774) (lf 112158642765900) (lf 122059750981774) (lf 122059750981774)) (node (lf 16443539636) (lf 138003609256030) (lf 16443539636) (lf 16443539636))) (node (node (lf 14026940557) (lf 1026922978548154426) (lf 14026940557) (lf 14026940557)) (node (lf 93091568025198314593337364) (lf 8412553062806469427246) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1777753) (lf 1035953266943115364) (lf 1777753) (lf 1777753)) (node (lf 3277079) (lf 855761998686928910) (lf 3277079) (lf 3277079))) (node (node (lf 10404224881745549475850) (lf 8322482183) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 12685107373) (lf 8043744285419708792884) (lf 12685107373) (lf 12685107373)) (node (lf 1876069) (lf 138003474464790) (lf 1876069) (lf 1876069)) (node (lf 3490125) (lf 7969714098252183502870) (lf 3490125) (lf 3490125))) (node (node (lf 8412526040113556504708) (lf 102263037575196) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4899528773) (lf 8322482230) (lf 4899528773) (lf 4899528773)) (node (lf 7315693645) (lf 972874283179769904) (lf 7315693645) (lf 7315693645)) (node (lf 3473789) (lf 8191102054232423186464) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 548899) (lf 9060139036) (lf 990896382364074016) (lf 548899)) (node (lf 3825541157) (lf 1026938369496236060) (lf 3825541157) (lf 3825541157)) (node (lf 1663051) (lf 963872582892437562) (lf 1663051) (lf 1663051)) (node (lf 1908945) (lf 1022425979681292348) (lf 1908945) (lf 1908945))) (node (node (lf 11476770955) (lf 98964972666932) (lf 990910677626060856) (lf 11476770955)) (node (lf 91277957943849737030778894) (lf 8412679162496524402732) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14698602707) (lf 125352782102612) (lf 14698602707) (lf 14698602707)) (node (lf 1040507) (lf 8191029985643268849676) (lf 1040507) (lf 1040507))) (node (node (lf 46732801122323) (lf 8926462036) (lf 46732801122323) (lf 46732801122323)) (node (lf 34638307581975) (lf 963865984212058158) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909905947) (lf 1022421578413490188) (lf 52232909905947) (lf 52232909905947)) (node (lf 3309863) (lf 990906276760911886) (lf 3309863) (lf 3309863))) (node (node (lf 12819030159) (lf 810743593928343580) (lf 12819030159) (lf 12819030159)) (node (lf 12685090977) (lf 963872580610506806) (lf 12685090977) (lf 12685090977)) (node (lf 1108013067185963174) (lf 138003608223770) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3473755) (lf 999887084514967578) (lf 3473755) (lf 3473755)))) (node (node (node (lf 172037) (lf 8053293063) (lf 7010591500505180471332) (lf 172037)) (node (lf 1400875) (lf 1035953265466703900) (lf 1400875) (lf 1400875)) (node (lf 12249124497688531386436) (lf 1026922977944174650) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2023669) (lf 120959030550590) (lf 2023669) (lf 2023669))) (node (node (lf 918828891648401540) (lf 102263507337270) (lf 8191246185913173721150) (lf 918828891648401540)) (node (lf 1369121227842846736) (lf 1026915281496997932) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 65427317923927) (lf 1026938370838528086) (lf 65427317923927) (lf 65427317923927)) (node (lf 115457101795695841518534718) (lf 8560009903114404757516) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14429659287) (lf 119853210615815) (lf 14429659287) (lf 14429659287)) (node (lf 101716906541208) (lf 95665968119854) (lf 101716906541208) (lf 101716906541208)) (node (lf 14832845004) (lf 124809334865934) (lf 14832845004) (lf 14832845004)) (node (lf 3473719) (lf 7010501419716539875348) (lf 3473719) (lf 3473719))) (node (node (lf 1297089471455625232) (lf 98961684070428) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 13624729795) (lf 126450682986550) (lf 13624729795) (lf 13624729795)) (node (lf 15638257865) (lf 1022439171941974048) (lf 15638257865) (lf 15638257865)) (node (lf 3408231) (lf 999900278654697498) (lf 3408231) (lf 3408231)))) (node (node (node (lf 204807) (lf 94567060471852) (lf 8560118003799113007142) (lf 204807)) (node (lf 33538393350181) (lf 6862999537914772619308) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707854109071898132620) (lf 963882478497087564) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007157) (lf 124809335406672) (lf 2007157) (lf 2007157))) (node (node (lf 2214731789) (lf 8456159237) (lf 1044957174105440350) (lf 2214731789)) (node (lf 12148170915) (lf 963865983540707374) (lf 12148170915) (lf 12148170915)) (node (lf 135804250415255) (lf 119855089909850) (lf 135804250415255) (lf 135804250415255)) (node (lf 3162383) (lf 8191246158425383026700) (lf 3162383) (lf 3162383))) (node (node (lf 12416393367) (lf 125352782102533) (lf 12416393367) (lf 12416393367)) (node (lf 33539064504365) (lf 837768493180338228) (lf 33539064504365) (lf 33539064504365)) (node (lf 1585320401457315920) (lf 137998775828502) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3350935) (lf 7969849205141493235732) (lf 3350935) (lf 3350935))) (node (node (lf 55528894341157) (lf 126450682740764) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027664485213765386246) (lf 119855223881782) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1941731) (lf 1022421580158320678) (lf 1941731) (lf 1941731)) (node (lf 3539315) (lf 120960775290906) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1384581) (lf 981880382318559239) (lf 7969930285327948841008) (lf 1384581)) (node (lf 130303739076749) (lf 94566456148012) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750395921) (lf 1035945568885194836) (lf 53331750395921) (lf 53331750395921)) (node (lf 8121147447) (lf 639588114645499916) (lf 8121147447) (lf 8121147447))) (node (node (lf 1543675923) (lf 102263507845178) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447589) (lf 837765196658720814) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526963769431) (lf 125352782299236) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195163) (lf 6493974567954688507918) (lf 3195163) (lf 3195163))) (node (node (lf 18143888236557) (lf 8456699911) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564735) (lf 963869284760207412) (lf 1564735) (lf 1564735)) (node (lf 107598678076773038304280612) (lf 124805307432986) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3342673) (lf 8191102048734865047574) (lf 3342673) (lf 3342673))) (node (node (lf 88858040197222780681601030) (lf 112156629106716) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436416069) (lf 918836585008037946) (lf 5436416069) (lf 5436416069)) (node (lf 7315497005) (lf 1130525564072607792) (lf 7315497005) (lf 7315497005)) (node (lf 3383707) (lf 7969786161343779700768) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335429) (lf 102263641554972) (lf 990900780410650656) (lf 1335429)) (node (lf 7046897705) (lf 117656200593436) (lf 7046897705) (lf 7046897705)) (node (lf 1679563) (lf 8412697184591615311930) (lf 1679563) (lf 1679563)) (node (lf 129757943038128) (lf 1022435875286089788) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 909820592747806859) (lf 981883680853491719) (lf 990896384243122236) (lf 909820592747806859)) (node (lf 105015240155279) (lf 981879283209945132) (lf 105015240155279) (lf 105015240155279)) (node (lf 14698569875) (lf 8322482260) (lf 14698569875) (lf 14698569875)) (node (lf 2056379) (lf 846753699786342412) (lf 2056379) (lf 2056379))) (node (node (lf 83418980732527781374738436) (lf 8926511188) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1515577) (lf 963865986091106350) (lf 1515577) (lf 1515577)) (node (lf 12765696389844703002650) (lf 120955675107340) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3506477) (lf 846758097832853524) (lf 3506477) (lf 3506477))) (node (node (lf 104464343285902) (lf 95663149137948) (lf 104464343285902) (lf 104464343285902)) (node (lf 1548449) (lf 1035930175722176566) (lf 1548449) (lf 1548449)) (node (lf 1908841) (lf 1022413883174158368) (lf 1908841) (lf 1908841)) (node (lf 3318163) (lf 999889283538255898) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1220741) (lf 8321728519) (lf 990895283120865316) (lf 1220741)) (node (lf 3959775267) (lf 126452159528988) (lf 3959775267) (lf 3959775267)) (node (lf 114912724082885) (lf 1035930177333149754) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007219) (lf 1130525565012131902) (lf 2007219) (lf 2007219))) (node (node (lf 1215997189231337478) (lf 117656670355510) (lf 990910678028714046) (lf 1215997189231337478)) (node (lf 1450159) (lf 94566456688684) (lf 1450159) (lf 1450159)) (node (lf 103367511432038939215151174) (lf 1035945570495938646) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3416479) (lf 8191093036038052151308) (lf 3416479) (lf 3416479))) (node (node (lf 1677910037) (lf 119855089664007) (lf 1677910037) (lf 1677910037)) (node (lf 34638576115739) (lf 1035923580129165358) (lf 34638576115739) (lf 34638576115739)) (node (lf 69825498701915) (lf 1022407285298987028) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227961) (lf 6789194534027151147028) (lf 3227961) (lf 3227961))) (node (node (lf 2617548835) (lf 1026919677798285340) (lf 2617548835) (lf 2617548835)) (node (lf 55530505183301) (lf 981902372551442486) (lf 55530505183301) (lf 55530505183301)) (node (lf 1049465172316979368) (lf 1022418281489170468) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3178857) (lf 120958896013338) (lf 3178857) (lf 3178857)))) (node (node (node (lf 598033) (lf 94566926450732) (lf 990896382766727206) (lf 598033)) (node (lf 90673421238059478307651620) (lf 8412526040109193527340) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027382927) (lf 981896877275037772) (lf 14027382927) (lf 14027382927)) (node (lf 8121131061) (lf 1044959922079203408) (lf 8121131061) (lf 8121131061))) (node (node (lf 5436088337) (lf 918836587491065914) (lf 5436088337) (lf 5436088337)) (node (lf 1482805) (lf 95665565122606) (lf 1482805) (lf 1482805)) (node (lf 135804653068439) (lf 125352647884896) (lf 135804653068439) (lf 135804653068439)) (node (lf 3178773) (lf 990873291411587086) (lf 3178773) (lf 3178773))) (node (node (lf 14563877013) (lf 126452763689062) (lf 14563877013) (lf 14563877013)) (node (lf 68723570860077) (lf 837768495193604148) (lf 68723570860077) (lf 68723570860077)) (node (lf 827491) (lf 1022418280549646358) (lf 827491) (lf 827491)) (node (lf 3260741) (lf 990906277163565076) (lf 3260741) (lf 3260741))) (node (node (lf 99517413499043) (lf 918836583665713180) (lf 99517413499043) (lf 99517413499043)) (node (lf 15503794375) (lf 8322285622) (lf 15503794375) (lf 15503794375)) (node (lf 1859787) (lf 1022435873809694758) (lf 1859787) (lf 1859787)) (node (lf 3424633) (lf 127558113624090) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1646737) (lf 95666438078510) (lf 8191327243009885143088) (lf 1646737)) (node (lf 8707655931444491223180) (lf 8412553061706957799468) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027432137) (lf 119853210615892) (lf 14027432137) (lf 14027432137)) (node (lf 7986798679) (lf 990869992742436876) (lf 7986798679) (lf 7986798679))) (node (node (lf 5570224147) (lf 102263507894330) (lf 5570224147) (lf 5570224147)) (node (lf 6936804533563976614036) (lf 8412634127599762243630) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66526426865689) (lf 8456732792) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178785) (lf 8560009904213916385294) (lf 3178785) (lf 3178785))) (node (node (lf 33537051025421) (lf 94561624227868) (lf 33537051025421) (lf 33537051025421)) (node (lf 69823216672815) (lf 981883683269722164) (lf 69823216672815) (lf 69823216672815)) (node (lf 9003074085041039229092) (lf 124806918242330) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3424597) (lf 990896381692985366) (lf 3424597) (lf 3424597))) (node (node (lf 127005338427555) (lf 112158508154908) (lf 127005338427555) (lf 127005338427555)) (node (lf 7047094345) (lf 963872580610719802) (lf 7047094345) (lf 7047094345)) (node (lf 15906676941) (lf 882806688678707256) (lf 15906676941) (lf 15906676941)) (node (lf 3506559) (lf 6936804522011184791584) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1204363) (lf 117656804573212) (lf 990910676015448096) (lf 1204363)) (node (lf 15637749927) (lf 119854821228572) (lf 15637749927) (lf 15637749927)) (node (lf 1663171) (lf 981886981804605498) (lf 1663171) (lf 1663171)) (node (lf 958515) (lf 138003474776124) (lf 958515) (lf 958515))) (node (node (lf 81000833945388945089052676) (lf 1035926879268028468) (lf 990906279847919676) (lf 81000833945388945089052676)) (node (lf 792729753094504590) (lf 981879285223211052) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 12544308436063486623812) (lf 981902374564741206) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1711436586065690684) (lf 999876089398640652) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 810731505810817156) (lf 1026938371845161046) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 66524279136281) (lf 8486484154289517969454) (lf 66524279136281) (lf 66524279136281)) (node (lf 9224371956933029675210) (lf 1022405085873045518) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178801) (lf 6125039689778361270292) (lf 3178801) (lf 3178801))) (node (node (lf 999903581619536014) (lf 1026916379263352860) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 1450145) (lf 981896874993221686) (lf 1450145) (lf 1450145)) (node (lf 66527500755017) (lf 1022421579755667488) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490145) (lf 855780690384781338) (lf 3490145) (lf 3490145)))) (node (node (node (lf 188423) (lf 9060728860) (lf 6789194543922755797030) (lf 188423)) (node (lf 11611234443) (lf 8456732700) (lf 11611234443) (lf 11611234443)) (node (lf 114912724033677) (lf 963882476215369804) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023603) (lf 124809335308356) (lf 2023603) (lf 2023603))) (node (node (lf 1171595) (lf 6442893319) (lf 990910678431367236) (lf 1171595)) (node (lf 1466419) (lf 7896017207143898185774) (lf 1466419) (lf 1466419)) (node (lf 103367511432038389123694614) (lf 1026940568519573594) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3178761) (lf 6936804511016068513804) (lf 3178761) (lf 3178761))) (node (node (lf 2214797333) (lf 9060679776) (lf 2214797333) (lf 2214797333)) (node (lf 94905178115550791936065562) (lf 95665968349230) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14967070935) (lf 1022421578950361108) (lf 14967070935) (lf 14967070935)) (node (lf 3391803) (lf 7231952420594004721684) (lf 3391803) (lf 3391803))) (node (node (lf 12013838499) (lf 98964502642716) (lf 12013838499) (lf 12013838499)) (node (lf 97926681079912863791333380) (lf 117655797940278) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 892971) (lf 1022425978070679588) (lf 892971) (lf 892971)) (node (lf 3391851) (lf 120959030247450) (lf 3391851) (lf 3391851)))) (node (node (node (lf 79791760605869320014184452) (lf 95666437537838) (lf 999920074696146982) (lf 79791760605869320014184452)) (node (lf 97318390292621) (lf 837764092583657516) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966939791) (lf 1035940072803582028) (lf 14966939791) (lf 14966939791)) (node (lf 7852564565) (lf 1022439175700070488) (lf 7852564565) (lf 7852564565))) (node (node (lf 11879456911) (lf 981886982274367546) (lf 11879456911) (lf 11879456911)) (node (lf 33538930286613) (lf 837765193840148526) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798002144061571222) (lf 126452293746784) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293461) (lf 990874390923231246) (lf 3293461) (lf 3293461))) (node (node (lf 32437539397643) (lf 126452293746695) (lf 32437539397643) (lf 32437539397643)) (node (lf 68723570810909) (lf 963869282075836468) (lf 68723570810909) (lf 68723570810909)) (node (lf 1876195) (lf 1022431474689376278) (lf 1876195) (lf 1876195)) (node (lf 3260743) (lf 999920073488187412) (lf 3260743) (lf 3260743))) (node (node (lf 125906229502117) (lf 102261024309276) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023044291) (lf 125352647884854) (lf 127008023044291) (lf 127008023044291)) (node (lf 1663147) (lf 1022418282294476848) (lf 1663147) (lf 1663147)) (node (lf 3375485) (lf 8191093047033168429088) (lf 3375485) (lf 3375485)))) (node (node (node (lf 7379454317793767374980) (lf 95666572329006) (lf 990895284463042616) (lf 7379454317793767374980)) (node (lf 1433647) (lf 918828888426643500) (lf 1433647) (lf 1433647)) (node (lf 14027432137) (lf 119855223881812) (lf 14027432137) (lf 14027432137)) (node (lf 66528440295513) (lf 6936642381429482881036) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12013707411) (lf 112158508154885) (lf 12013707411) (lf 12013707411)) (node (lf 9002857884217955877012) (lf 981880382318870574) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103972048106303450790821912) (lf 1022399588180606988) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3326241) (lf 7674638246268285353998) (lf 3326241) (lf 3326241))) (node (node (lf 33537050976269) (lf 963864884028997660) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564847) (lf 98964503003188) (lf 1564847) (lf 1564847)) (node (lf 57731273252903) (lf 124807320944666) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408215) (lf 990910675344359446) (lf 3408215) (lf 3408215))) (node (node (lf 1035923583082487942) (lf 6443139100) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14564270279) (lf 1035930175722389562) (lf 14564270279) (lf 14564270279)) (node (lf 7449927727) (lf 1022435875017654328) (lf 7449927727) (lf 7449927727)) (node (lf 94560953008135) (lf 8191183119025716002848) (lf 94560953008135) (lf 94560953008135)))))))
set_option maxRecDepth 524288 in
private def p28443 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32d259bc6010bfa2cda8f6c16d02f23a728f5c41708cd1a8634686a0a3d30dd41b888d0a3cf21144208371108d47962ac85ff0cf247928f0c235232b0dd48f047e1a32a1f828f2c1ed0b05469601a8039069a478c8d2888b06ba211a8f1c2b904f947863008f878d1a3e1a8efc6590bca1a6e346869aa3bb0ae411e82768e2b1f1438a51db82e635ba8ecc6ed02cd1a76346869ca1cb08d487251d783d20a9c1464eb5806e00d401c8eb4a277122429d85169f0f1a6c354d13b0d513a9629d86a69d2f1cf475281731f0d1cf60b681791d2d1a86350873c8987130c3264fdb8d2608d41b883389d6b3cbc7ed81791d69475601a8039056a08e413b51d3839e36e28dfc2051bb9028602f91bf01411ea63e287a88d9f14dc28340b3807a1f6c36780b2a3a300f405951cf8bfa16028e6c475035e1db43e186fc8d871f44361805e8dff1dbc0d5874f0dfd472e23a895592aa017a8e4c6590bca155c17e82fb03920d342b7869b238f1e9c3ec87e4a38b053c03f4293852607ea8e1c7830dc31f6c37047c98fc61f2431646d98fba1b628e0ca5d06a629f28dfc6cb0d8146f637d81b0a3771c943cb86d2a37303bc09451b78e6e1c8a8dac53b195146ce1bb8aeca34f2e6c8d38bea8e5b1f6439647cb8fb21f2c31647298fc61ca28d8c6f7235f1f6c36751ad8f661d0a8d5c37117d51b2e3ee86ca81d30564074807ea3530dcc8d3c37515b146961ab8353108535f60b08d7c8603017c180878692ab1b0c3e8876a92a325444aa807ea347038403f51a182b601fa8cfc2b505411a6686c865b0b7a1a628cec7470ea21e4a8cdc69306e645e211bc233046e07423c0c7d90f0103ae075807ea2831d443a347b38f8a1eca3f6c69306e64502354c7ed0e7a1a3c35486250671466688587dea32f122429a8514a32b1f8c3cd51938ce217f435351578bae191c292479f8f3e455a8c8c361212d463e23c8464a31b101c03f518b8d2e0df41a350d58d2e434c1a490d505a60b548af46ed8fb61bb28c4c6fd230f0c0402f50d38d2e177c123824921a51cde3e887368e771e5c39d5185891212e28c1c58b0b6d1f0635e86a68b9b1f042e651818bea457621085e0a2871a5c32582d305aa4574293478b8d2e1484325834a8d6f1adc3f046bd8d221fb43f886bd0d6e1f7c3c591430b7a1a7a8a6c691082217ac8a6517f8d2e090c1bd8346a2fb090c2f0517b8186119a3c4c7ef0f11455e34885190a2e170c8ab46ad8d1e1ab28bcc6750d551e7e34687ed0fe21af435b87df0f1645e235cc6b90f3d1b1602f86c5065145e628c85170b7a187434c516989d212e2283c5ed22d21a9a281c50300f6141a8a9c69722a5138e34b915089bb138c31e84dca2ef1804347867506ee1aa28bac423083e00a28b9c68f0d3245c638e916f8d1e19c42fe86a88b0f15642c3516d8ac20f8433e8594a2d7105c8a746a38bd6196c35151698e3a1a7a8b3c21f043215da8b2c5610aca07ea3dfc7bf0d4d1ef635e87bd0b99458e2e687df0fde1ef23c8c6b90f2145863f1878aa2bf109c8aec4250051456e20e841900514416882878aa2b31ec43f951578c461a9a8aac5630aca00a28a9c37d0695454624785410a4d1d963e28764a29f17ec89a514d8fe21adc3c587ed0d7a1f7c34c861d0a29452e34786a88387070c10051498186090c1c082a0a28f090c15051458162119238ed13b0fd91aee35d871c8f631f643d851438d22145430e869ca2830b2419c513f8d1a1a62353c68f0d4d44f63c4913b8fde1f7a38dc7c50e350c9e193805f0d8b1ce4180c7c30d890bde01c821903760792134c2f70c6e0c02054c03504d202a20d6c13f01e204540d686d90fba1be2080c48f0a4103fe08080ff0c990016001800502cd131e166834289831304263864ca03706ec0f150158436086413a5013a026406c1f39014a0270fb41f99012a2730704125445b88b644dc1f184550752112289bc3fb07fa112289ac697047a1782899c4170bc144c6024821d00fd44be1098324a25b1a5489080ab225708e42fd912988361782893c04b080201fa892c26d2241448e89080ab0bf609d2890c03501511c163ee8704a23b012488e511f843201240dd81fca2370a4c88d511d83fa005c03f511b8092086c0ff475d8fb61d72350c6bd0fbe1a8288cc68d0e7a1d1435e86b90fbe1e4428b85190c3a16f435051178cb61a3c3398485222b445435087df0d7a1cf43e383390b9218b288ac5bb0b7e18b419c87cb0fb21d02889c37d21f9444607e8120a21f01cc282510d890a13a425b510b8fde1cf2884c68f059219d41a090eb0d51441e87a854ea20b1adc3f8510381860682880c6950a86148a868d0d10a4d43fe1ed8028a1fb1a5c11e8367068d43ee06182a08e7f1a3c39f87450d6e1ae43f887910d4e170c28c50e78bde439a871c5570cc217a487150f9859a0bfa87bc4e90a9d15d62af8574a1eb435c3cc50f3878600a2878c695091e14fc210851ea1df1a54247853f0842149a876c65d0bda0d7434d50eb8fe243a63f1873ea1cf026c12e50e585860ce2871c1cf0ae1438634787890f161af435b87df0fe21a642dc86a6a1bf1a3c30082310d521efe2e687f10fc61efa86ec6510bd61a6a86dc2c9067d436634884870a29435e3f787ec868b1a5c1a250d58a4a192c1a450d38a4a434624a84970051) (q (ReplayFast.packedGroup 6 0x4ac689f871d0d5544661ac8161223147e68fc8348a55f19f432652ad882e494a955c6650ae94aa62e38514a54f023401452a58bda44fa951c4ef0d114a2e1bd928aa543194489f52318cba48c294fc4eb09714a7632e929ba1c21e7a94cc2cd06914a5e332929583be15da949d15923c94a462ac86790f954a3e1668344a51b09241a3528b8486131a944c35f250f197434e52858f2e1a22941c5bb227d4a0636387dea31346240d4527f8d861b4293ec07d00f2142a25ec3cd097945a62429168a4f7194490252798bbe09e288cd119067507fe10e81fea4ef44f428c5275864a46dc1585273859a0bea938c6d90d7d49be0ef85f90af549b632d9205227a1fba935c5bd227d49a6161833ea4cf121424f52658ce613a435590f50aa1498e11e83428fc31f842a8526187ee085c4aac95508e5497e3348651248549762f28659227d496e11e84c6a4b3023c890525783ae09d292ac4872491494e1f08462a4a3493c2a844c786ca131a1d6c3ad078948861bd9220a487438428a85bd0b86490a924c65b0d32438428a87f12491493e3cd87990d6e435c926d13f0b721a9a925d0d70a2a49262e186a68ef30eec2f3876d8cbe121424f87790ee61ea43b6856d096e491e2cb83cd0b1949163c88516a4871a9c920c7f1247f1adc89f523d8bca44fa91dc71d0d3548e63bd87e8a39347243f45237843e07e291ad1610a2948ce1e68462a4630d7c34d522f8cb64812916c3bd0e9e017a915c68524531df43e9477f89d2196c24284b7227e1adc3bf5179877645e2913c6b70fa9489632985990d0d488e15082a3048207f2910c2430685485690a8518a43f035490ec6c124371c9415752198b3244262f39108a2f345e43f7521783be0be290ad13d0d35484e2f6869aa423085c10487ce8d33458435b8698825704ac907c6e10d69483620887aca41715b4904c49f240f1dec3d552058bd644fa901d13d0d3947ce32891b98bd646e48f1d13d227d4776279854ea39f131428451c98d72153a8dcc489232f104428a45818b2e0f342c05179893e1ddc3c6513b8caa44b62798684a2471b0439282b0a22b17ac8b95109877615b2872c4ef0d09436e11a8340a1b30ea41f150d189d61a123f7c41121b1028601680a08fc71a348e445078d1a141a3eec68d22291b3e34686ce8d331a3434c41ad82da06b23edc69521a11f6601a912c8faf00d4891445b8096116a3e8c37322111f3e2ac91f28e7b05ec39e47cd8d2643923e3c03f23711f162ac91ce8f8717d48f147bb8bea4772149c04905251ee6347913a846f00c411b47ad8d22465a3d3c68f22f1048e01a81228b0b15642c2433d8d260cf22b6c5570ad9045601781148b0315642c041d38062074a0eac03103a9074601881d0877f00cc1df43bd80660ef21e0c03307810276016809c813f00b404f412b807e04aa094c03f025104b601f812c824f00fc09340b5807a02d205bc03d016d07c602081f083e701040f941ef808207ba08cc02f0231045e01781168f4b1a4c86d43d180860f421e9c04307a50f3e02183ce8d571a3c35545838ab2160a3bac7e30ee91e863f187a48d8f1fbc363477d8fde1eb23b6c7ef0ef91ace3e186b28eaf1f0c3ab47078f861c1a3afc7c30ed91d463e1875e8e1b1f4438646e58fa21b9236dc7d10db51cc63a887308e331d4438c46f58ea21bd23bdc7a10ef51d9e3d087668b9b1f142e641b98fb206e23cbc7d90fad1cae3ec872a8eef1f643bb475b8fb21e9a3a7c74f0eb51e563a787ba8edf1d3c3b747618e9e1d823b8c7970f711d2e3cb874a8e4b1e5c392470f8f2e1c3a384c7970e111d563ee87548e931f743a446ef8fba1bba246c7db09191ac63ed86b08e9b1f6c3ca470b8fb61d32380c7db0e1518b63e7862c8d931f3431646c78f8e18b2246c771091906e638081b880bf1b2402f46c18d8e017a35fc6c100bd1ad635f805e80231ad400846b38d660042900c3bb0bce197c219809904f607242b847478e8e1d443fc86ae86731a4c19c43418d260d0219dc69306750cfe349833e8d3f1a3434f50dd8d1a4372357c68f0d5d146634885188a3b1a4428e45158d22145228bc6910a2d146e348851a8adf155c2b745718aae15c28f5c47923d5467e11c919e838701240e140a981ca02a28b3c55f22cd454634a915082031a5408044c78d2e131a80dc219203507e602481f883f701240fd41fd809207f2100c04904010f8e02583e283ff01240ff41e38072078a291c6950a45148634a852086971a5c1a545278d2a149a28fc6950a3d149634a8524815b00d405640ab806a02aa0e3c565038d0ec62b183b0824300dc090411d806e04722cac5610b29444601b91108267011c09940af806a02ba08fc037023d47fe01b81228aef157c2bb45938ac2164a2c8c5610b21163e2b0858e8b1b15842c641e1807207820f2c03903c9079e01c81e6878f00ec1e343c580760f121e5c03b07950f2601d83c886871a5c1a143478d2e0d1a1a4c697069143b634690ec8af3157c2bc457b8abe15ea8f7c68d23dd47562fa91d4a2af1a548ab516580924592358c6b10021025604a85e0a3fb017c08a86d90d8147ee326810723e947e62ec8249048e19348fbc491092600a28fac5d90bae025c8aa51f38bfa160a8f8c04500920a7a8f7c6910d26307212bc5e9039e095a65ac6710ce6) (ReplayFast.packedGroup 6 0x4eea9eece010d06396a9edc01f015536862b58da0a7b304e409453d7808600fc6ae53d581aa448a637ca030b322802636c55f0ac231bc2cc8c6ca7a718ec32384e108aa137a9e8c5610aca07f29e7cdab279b393c2a68e5aa797172c28d53c98abe159411281e4a417179c1dd920aa78f368424e8da8a78b14d424485169017157c2b183c88ee31dc436044c58ac2158c26283e2900f201c405807ea78710f420183c6a7830c2c6a853bf9b8e35341708e06a77b05548ff53b7a76e26ba9cec6c327394eee11181e4a7731fcc8b753b79b36364c1708d349c93392472f84b31ad1042e08582c705cd4ed62928cc0a52b199494a53b38a7614dc60453b1980e14e460a51838802460a180c30109f94ebe2ea82a0a75b1d443c353ab85ee4e342fcc5f90ae94bbe0a892eea307087c8c153a987520f229d3c42108cd4e7637d81aea73708740fe538f81fa052c099538d837607829c2c0e522414c76244931ca703079417b82250b1d4dfe169824706854d9e2ca92370b19462e2bd82250ae9450e2fb83c30af543d62fd827aa0d33b2481c825120d1268630a83a0931f13cc3348803a1ea1542400c047008a06823bfc80310024e6c4d08999134e1dfc29d899b06fa25ce24b937e8eff26844cc8673134a1a349b38997090a1dfc1a6836706ca25cc4c785ed25c24e7c3f285c122851dfe4d089990ce626944cb92551336200440190d51342266433989a526ce493c4cb925513364e6c4ce853121ee106c236918b0d4e16e43bf8462a31726943f886b723154dc69b88348a6ff4dc41a544978c96125a9b8c5df048e09243ed529787764dc24d0c99d1342265a896c41708f2494a4d0d12d131e269c9c689a513424d4c2dc89910cea1a9c3f9879726fe268a4d0c9a7271a4d9c3f287df0f2e435c8c989a1134619a42798685247b165c966512d9346269c9c689a526ce19a489686b724f626542f9923d0b2e4a5c3f98797271d4a5e4d3938d225a1adc33489a526ce493291ed12d0d6e265c9b39353247a17b44cf929712e544b633493670faa1fc48c989a1259a265c2cb912ca6ff4d9c87689730bea19a491e899f270a4dfc9c0539ba73615144cc518ba3164e729d2c67327471224921518ba31608f44b9835d131e4e861be928ea73f48ec353539da586265a9cdc53326ce269c33985431336122492189a48eff0f343bf53998cda13bc9cbd13f26db489c3425143a6da1f2a3bec77d0fbd125e29384272285125624a84970696091c1248028a72b0f8433e84da9d4b19cc75251bd8d8646f29c9c63526454e4627185df06954e3e9bf8684a71b14e44cc853721de266a899c56122654e2e3cb8684a71345043fc914aa70f106c8a85385857208f41b382751322077c4c7831b13454e0e1b582f8a7034d9c344537f89e6265a9bec0d10556027436587208e531ca43ea537ba296171419c53798e561e5c3e582e709361a229bbc683093d4dd63ea8686a6e71ea43c753718ada10bc9b7c7670f554db61608990a6d71e443f4869ea6d308cc19c5367932e19544d153658c7e0be29b1c1df0bf209d23d0c7a10fa94d8686b914aa6bf444c524535d84fa09e40eb823f00514d6e1ac869ea6b319741a9869aa1eb43d435352958bf24a529abcadf26ab0dcc56653538cb644fa9a8d1e503da1ed43988314a69f03fc9a3534d819206a2081c133020a040c3264451882e4aea225c4510ba6112a223c4470876178237fc0d70dfe11c29a5c2d3048e0d229a4c115064a1cec36f534782a604729a2c76b08e14d0e0a7821d065d4d063708126a67f03c40b68116a67b10342db857b0be216da99dc6650af51bae3b086ea9ef7010c01f8f7a90c32214433837310c14ce603c8508a66f049c00681eea57717ec95d533582b21422999c3ed0d854cc62e985df04e9110e21c84430bc14cbe1078031007e04ec8c346dba3a21b6c368532d837e0792995c21903f14ca608a800901394bbe266813283e70c2c0db81f28de3045497781288c5303d40b481290dca1bc2310c6210c524c9e8a59325a1d60ce2991c4210a86149a983d1f7260e136c87fc13121fd4c8611081e4a31b00ec8c6531f8a76497a98ec66d09de14d425b509da14a42742a59002a63716e48a553198d8e1f4a98bc0cb01923fb298ac08923a13bbe06b80cd1ddd4c4e1fa8e568b571b043b885aaa62312242428c7ea61f3fc4986d0750a9a41c25b2cb6526172e243318c9896cb195432b8b64a613489c34e5307a3ee137a982c67122de45643e250d987f64362981c23b0bc14c063cb87f2a5ff06dc0e8426784ce078a97ec6ad21ea154a25fc3cd097d4bee1b092f98bda1a7a97bc15723fd4bd611e8346a5e713a4089848509414bc607180aea5df1b6437152ed876200a2975c6010d5d4ba639582e6a5cf044c17352e58ca21a72971c36125c3196c90952df8bce4ad296ec41108654b6e08984a489ff461c27f52d98cd21aaa27fc78709fd4b5e31185c30a294b563fb87e90d5a1aac2dc8619227d4b4e0e483b30af54b4633492b0a59f01cc08e52cd8cfa0f842c652cb839e19842b752c985821f2a963c5cb06814926243866924914b161a987cca4c70d9c93152c38cb61a72960c66b0f954afe11c8278a57b08e415052bb8472178295cc1cf05c94ade2438516a56b0eec2b852b3a2ea178290bc665242d))) (q (q (ReplayFast.packedGroup 6 0x19de33b87caa9d3156433594c0a9cf165c94a41c7859e071aa72c4eb0941538e349878d0f261f2c8a085c906814de632a9378838f08ec0e354e1807200d413943c5a6760f142bb529f8cda4a7a1e2c4070789537e20b844ea9bb174c30b51298be644a2964c66f2591536ea278578a9b3026c2f7825a86d308f416683690691535e12183469e773cec7d181731d75533632f83bb299a535624394d0a9a73eb47fe816f1d815346208851aa99f46bca4a54cda6e615c2072c0e5015d0eae1d583ca83b3076401441e1a31607841e254cb87560f12a64c66d09d61a22a63cff11e7605b47d143df80960f7c0145089a11e3d0c24e9088a98b121c28d478b84f2510c95e45238f16177c29154c38c9614922c4d38d0b1215da0f0d18b00fa101c0f08576a9831a4424387c8a31715ec8c581e0a97f17cc20b91eb08c650cc9d4844c8703090c1c0834aa97b105c2f991eb2866113a91acea5091214ec91a87f08e5f07b4188828d0e361cba8ebc61723ae163a9b2c62f26c9495e11d9256a97717148a554b98bca19642b754b78836148a8afc64b05a2457c293514f8836453a93bc41124ee49720e3c1d7038d52d61ac835712f952ce2fa823d04e952c62cc91e485ef08e415a85f5053a0bdc13a54af847252b62fa85e0a91717d42109134a42b104490a523ba476452a9b4c2c3069e4da2a14c31b0cde1a1a983c545260d47e634b91f8a45b0f9c916534982824d22932c53924c94e2633a9388a1eb199487a53b387f2522a933c65b24cd4ec609c9428a73f19a49cf5351a7664ec29a6c14526994cf6115933c8cf319e49a846218b8218828bcc65f22f106b601781aca94f0b24a5343d187e60f42a16c13d285948963359224837315740dc44cf82a2133aa38c41d28e152ae2108524a5ff081497f42678442099a98bc0cd262d3bbe06c8eeea42319c490847cf8ce21f3a3e3c1370f8d1f1633887c48527086c149412382a6048a9f0c0cb055e4f8438f49938efe264aa19c08d28654ea61fd93a8a9531014405526f8cca49ba80dc03920350a9606182a4a7130dcc9c487eca94f08cc1b98338a9030b44a4050f583be49bc22290f4a57f0ad495f54a5a2821fac34e54a382c21462a50d44f0b19527e8ce833ea93b1464a4dd1050d5d52662dc85bf264d525e206850aa343089c8d044cf899e04caa4ac3f501b21ad29d6c0e7015d0f3e2568547079e4eb427e43cf895a0f3aa49c67d0b25524601f813d0d85523e0f092ab03c552362a284dc812b091404a548b842e52260a486c2a90f17d430b5485823a47fc00f944103b64482a41c5df08d5518e0ab9463023952061678028a65706ec995547f882e17cc2f0547d8bd61044217547ba4620b0494046ed8dda1122a3cc35713bd51de15b82a0a8eb0d4419d5473873e185a24ac64b09294e7e328939ea8e3029411f8096a8df08d43e846ed8bf64484225416982d21bb436b546da30e1e1c280546b878a513c1d58462a8d317c42bb5467871a0682a32c2610bc151261d19448a8c7007400a8157081201faa30c3ff00fd517e0b7802d01ae517609c943aa7f7010c8de427d81ce4fea139c2730baa09f23a8c6e70ea20f3a37cc179036306c499486f8a8b7007c890545982e6512a1e4c4070791515e20083e28bf307842fc81e4a8ab111405553dfa7be06a2a29c0e32241514608a86d92829513e1d483fb078951362028504a897021404f544987d20f3aa23c22b00fd511639d86e8a887023406d80aaa667010c9995441802a007403f543f81fe0472994c6cb265150f603980770a1550ee01f9188a45b010c1d1922ca87308ac2db533f827e4cfaa1bc08f012217829c6c2192719045e0178116a86b27844db835314650f461d1857f07a150ce06d912088a7114c2f054318ca21a6aa17c45d0bc150b625981289c830824720542b8d821cec1925429841e0c24192510f80ee443a0eac205036e07529cec0d5273939e604480b48e7b1cf473c81711cfd504ea09817d02e23402a13c4b31ad95096689854d1a29508e715854d1c4939ae73185491cd550866c4854d1b05507e2a68dfea83b50046db8df305c634ea696c0c91a59506e69a81431b51506616f81410229505e09b93f981de049a720c307064938f671e8e4107de395a8dfd3f9237e371a006c00d03a135160a3813f1a89045e8c386dd022d505637c81a8a82735ec0b78d0ca68b1b0c9a25411807200d413d540fa30e1a0c39c8328a81b37cc0b88d76a817021404e4d819c1e05c46c053218abe1594990540982ae142aa03c0d9019634b2a02c55f0ac631c2a01c14b01fa0472a00d4011a7a0b7469b540185be0b846dc53ffa246010c6d153fd9c22153470b53fb888202aa9fcc211041636ca6dec033006236f271ec3f707e638f29fbd3f702f605c469953f79a7a05b46bd411982321afa9fac0cf01ae344a994c6d92651046636c8118a7e727cc2cc89f098e311141e54c6d98da31c29f6d3ed1a1a05e469e53ed82f64fb2031c01b00c602aa179c2f327754fc672b854d1cc54fbe80a81fca7db05f467e53eba7d637c41038ddca7d708541058dc8898b0ffc2624e53a7d639342a48e52a7d715342a58e5ea7d335142a68d42a7cf35042598d30a7cb054c8ff4c45988e31142cc8c42a7c704a48e184fca7c346bc05a53dfa6821bda9ddc55f0aca) (ReplayFast.packedGroup 6 0x442cacb95888fb343bc3ec88e3945a32ac1ac87dc8fb30b24ad4866f21de140c2b086950caa238c29890b726c61f64275860127962c3a471c2c92b5219bc87785610caa4d8c3ec954f0b821804acf8485161d1f668a587d90fe216fc91f48e18a6644b23ecd14b27121fc41a983590d6e26d44c195232aa104464ef8b9308a21954ad884512b56140c4ef8c0909d642dc298841b085238ac2428b930cde238c47086950caa30a4ad185f30bc21f943ef87770f2e435c23c84a1093e5324868914b216204441d983f3063a18044aa844d15ca031404787d8ab572e4c4ef84510caa56acad8cc23184e30a48b791730fea1fc42f585e50bda1ecc35b8bef184229d4944855f2a9e2d3ca738ae4ab57277c61495a30fbe435c3d3853321e244b429855a3984e4b8c944953914ea548c5a755078196448aa50c6552b454d8e2818655151a56ac9b153cb884252ba9b1caa7151a1214acf51ef84724d8a312c5030ab238a42758ca688a347bc32a852b1c5e114431284872a0e19bc3e587410f1a4f2c7188c272b3e30a2718c1611c614f2e515959f145938c69e583408c4b11442958cc3182a28645e295a906b22a5c84b836b07222dc418d908488a314ac7188e330caa1894ad7950705920b0461389df169e4924614955908a22fbc2f5920529d645cc1dd8c23184219f433285f12941114629984512979541e5eb89cb2a0e2e4aad7cc1505922f128acd19b22b21fcc2e087caab5b3394299853b225a32a2ad5c4eb1c5156a6119835725c2466419c54fda2de452c5e98601259a0f84569860f29f9569e09095a585aa0d12a73d4e723c9568e24284eb1c521f2a90cc65524311e2e895878a892f150424b9390ab3f1a343e487cb0fe21f9498d46778f2e19dc18194c8a20b1ee48828ea4a2b31a4435387f322b21fc2a96c533297f11e4a5f53198caa121498c552b890a54b2a85c7970eee1954253950b0d09369e1cb8da68e331b1c3b987d32a551bd623c9521275211220e5c3bb217d060604d86f50e32060487394d903964e72251c4eb090a19543bb87972b3e128aad0c2c30cd24c9e1ba8601046a4c9aacfd50b21a156763af8738ab371f2c3c68514ab3347ac29843bf8d621d4c1df5597aa0a0cd4806839721295656300939eab2717c42ba55918a66149aac7c7e50eee128298dd31b227d13de32a84f706461a22ac6c7df21ae442c9bd558ba27e1a742f68a5506be260aac4d14b0b8a0cf2ac3c5990f9d56162fa8278ab07166496545878bfa161aaacd559185156061ab82330bda4652a83c3592a0d55fe0b08a2ca4d7458435b926b298955f62f692b0aaf708d419f557986b21a72923c66d09d612143c08797096e491c86855778caa1214275866d1c2a1f2a970c35725c152961a994a4aae31f9492e4b5b8c66157c80d82f89137226c5ad8b7d16fe125c2f59570aa631f943bb87e70f5219545dc953117a212149bb55758806185a38bc77b0e2d44062109100a5a329fc5528aa70bd64b42a98c65517ae2ee4a989204aae700ec01b908883b30f140ec55718a664ac2ab7c53121e154662a0848f0d2a54648a8556da8061382ab5c039006e0bfaab4c3e10cfa4d9aab3d4ff0fc947e633e91f8aacb16b496654a18b5a52842ba556381860a8aa83c69d2a0e1f7aab0c3bb29d5557e11c85f50f170ad43c551598f96458495444518a66105c23c912d08a2118c6118ae5079a45bc2fe81ed22b1557623c8616aa9b1a3caa6555b818647aaaacd3512491555e300914aaaab1804596552188f25484a6f5553a6c21f7aaa8ca2b24ba2892aa7c6952255067e061819ea2b345642c3554b8e82552aaa6c6210c5a1f2c8a0954b8fe64deaaa4d16f29d21fc2310c5c90c41551ea6087f0a94b52943e65249982a309c9248c28aa8b101428555438be600ec01a953aaa832df49648bd6aa7f4de43f254bd88f252f2a9ec5ad0c2d537e2f9847929bd54ee23c8417089954e6613925d1841483e90781289d2305fc74843df87be4d9a98cc66d26324342359c6b302510f1601d80390af507660ec83c4aa670ecca995179890e45e2a72c48529c94a7e242929eaa6f06ec13b55358b2e4342a99c777093d54c63f2879729914dde88483bb26ed54be0f4858ea5831564960552d89d654ae8689529aa16127aa93c7770cb61a342ab910907761f2c33f849eaa4b165c30b55238b5a4a52a90d43308c9547ea1b80aca9d71f7c3c494d5090e1f943bb87e70eca53ac96e551da89e15d2a8dcec704a240daa8cd15f2a2f175c32647dd8592196c3ee515f859e457a28dc1610a355456a40864c8cef196c34684850ced1f7624287dcaa2712bc3e5551187ee1b0aa87c1731d55543608988a8aa17165ca84c3b30ae91f7633d87dcaa0f442c3c4848702c253e2a82c16d0941540e024804b0b2953fe33794feaa03104421854ff85824de2a7ec0c308d153ee0dd81faa40f00cc0168434a36346c40d54b5181e204523b4cc2b252a2d423a6c02f0066129229ec53d0e9a1da233bc5590ced03fe07f81208dcf10848bd4571a40e15c2359c6b30dcd4dbe9b792dc8d93127c3bd86c88787009c1e1918aa1a3195486854f98a36172c19e54c98caa5322a74c65529d153de0b094d4a1a319b486854f5a93e5352a79c16d1f5953c63a094ef8a36171c3e554ed84721e2aa75c1730949)) (q (ReplayFast.packedGroup 6 0x1fac3d487770f2e128425284f709ce13d416d8bd30ab217f496082bf058a0b1c9318a670bda560c2288ad3046217340c0841508260efa228c2b722910b6e3cb92cd0cfa0f840ee85950b2e1374995868728063cc46a382db0f950f1607f88c1117a044432a92491686272c1af81130d3a1f943bb830d092e2ee2186c65529c90c0e2e38789298903fe07f84870d22143433781110caa0f1467284510a5628b465f925b06ca2a9c9bf836125c6425c70d87e50f960c0c186907f20a60cac0fc44958aae4a0492e4451878a04449458cbe878b03fc24386910a1a19bc08886550cce0f142288529092a43f4ac587e50fbe1cac86b8ca715861dfc269c31b05820d7c97344958cde2cb41bb8ca71c5e55043f944518cde03fc33383c508a2125492a85330a1a14ac08890fd29791146286852b090e1a4433781110caa114444d8377194e38bc3f987f125921adc5934495878a199c07f84870d2219bc32a8b7d165a0c6c1608377194e55243f98cdd0e5a1e5c3e585ad2b5a0c44a648e3503d232a42c784d3292511465be8b2d19ae0b0465385572a8d0f1615b914902210f0e1ed83b083c3044c44c923081ff044432a80ff03c2330c662852b14320f0c5bc8b7087874a2c92d836516362a5c1bb919083c307841cb85f102224c8c31a83c5092a011c022819683c3157c088948b022219dc33381e126fe32fc2f883c30a6211441a285230a661892228c5f10f1618bc2c484508f1716b42f893671bce163a1e1c11103c24a349bf868f0be219bc32a841b068a18dc15f864b05aa0f141e185270f1600a42998b291282213c1bb957c8f1717c42d6878b0c5e16241e283c30b22012c014478baa06163c99581f90af201bc87941e1a6fe17c42af8697048645f4910878b2256109431b81e088a317c42d684509bcf4caca6d4cbf8caa33945168b7f16f30c6c160928902260d7c44cd2e90fc919deab781110836138a07fc66f0222195465f8de70a0603fc33b8ce519b232ac516868d0aae179424284eb227e51ec3f28b7f0f2e1f2c92d836529920c0c5538361212919de333868f0cde044432a889b06ee329c33b87f30fe21adcaa88b7919521214aa04667a492044207fcde702220adc895853104864a2c33391f10a061a5c8f7839122ae0d2c31f82d505a6530c07f8427084a0eac014908906362262895c5f3083644aa8f7d17f022132fe33781111986331465f8a190aae49743f287df23de435c5b88ca725162c6a6f3c1110caa379c6728cd9145a155c2f2913f0fca47bc5bf924986ca4a3a8f7c68d06360d7ca7f4de7aade1a3c33781110caa17cc20d8de7069a0d94895889b194e1fcc3f886b70d3a335c5be8557063653fa895c697048645f4324834a9bcf106c2f9868f0cde044432a8de72256226c1bb8ca70fea1fcc3f887b30e5a1e5c35b955116f2335c5be94b106360b04a148cdd0622165c33e952e96f34a24593d25d16f1226e3bf8b2d164e2b0c44d855706360d7cab3512b8d2e4884324917c9bcf4a3c088489b965a497459346258c6e0f1415f811121fa140c33786550d1e226c18d8b2906ee329c3128de696532c3c59484850ab21c6244dcac306ee226a6f3d2d10fe653fca50835d1951329e1bb95568e3313ac32a8718994b0acc8f74a2786a218824a2c48f255d10d623684348c430c6c1b982c90cd21a4caa5862129fd250e1aa94a691c70acca7646778a06155c71484eb19491146a8e859083bb15140618450822304440ee867689731f943ef87cb0f124aa219bc66f09d6532418484b883bb0774349865511c62f5c5e28bd9090e0dd492f8ad30a6614ec4a18bb901861f943ef84510f122f4c9608337298a53542078ba108f245ea471c1dd0caa19bc1b98ce5198a238c24382c90d261f943ef87cb0f12171cabf94c48fb354143d241dda1de19543ec8bd717b20dd456989430842150c37380c308d62ee43f2879721a2165c15b84791742467c15093af054654c4a2782410af24e340ee948e928755e44e547d9a1de140c1b98ce519560dcc1b88b2f056e19543ec88e3aaf228b23ecc4eb090a0dcc4a2894306e20b2433786930caa1f9c3f287150f021e5c3e594c921a2155c2e485bb1bce0c2418f831d0636165c66c84bb16fe4a542f883ed0cca2a9c90e857706ae03440e4825c8d4b11e43734677972619bc61381110caa30a41bb8ae50d4a556460487d9240a2fbc4718c230cee17f43f986a70a66556a471c655184e30a408886a52ab230243ec920517de1a545c9837715ca15848958a7525c6277a3ecc4eb090a2e4c1bb8ae50cde1f943c0879729920c2425d84210a86030c1e6846a8d4b2e4c0888c2906ee2b94613865521de305492485330d4a030c2288c230ab21a3415b91eb05422fbc11784110bd6458c902445187c2520ca3b4101a70e14c4080412f825e525a088c11108a21f64349865522e219bc16490ef0a06238c6728ca926c63372471c8e3059219bc3498655144e0d643ee949922e6329a513c503141a289c9b1d4a1277145c65eb89cb17b22f4c8b89578a47f447c13a511786b25634abc47d98ac21a4c34a86550fb22f5c5158ce50cde0b24715850319521214a50954d0fe60d54210914b154a52bcaaa4e2baade14fc89647d98caa43bc28187d913962ee45ec83592af21214275866d222e1f943ef877721ae) (ReplayFast.packedGroup 6 0x19445f783730cde0b244d68e311366106c71ac2c509061492718c8c106a60d645d089ae9c5f1f543e986b721ae4c6a70dc46d0a9d379e23f807e9a8f14dc9584cdd827a4f8a66cc041007e0c5266bc16128e9058e28687f30f2e1cb43f883730cde0b2427a8161128a05940b18a07106e20cc18d94c12992156c0f54cbf950e250c5034cab8b2e521a28ed2c70a392de62ab85e716f11a869589205058a143c3ef90d722161a825f7c0ff190e2fbc4ff4c21991a28045f7c35911812f4e1ab88c0974319bc32a8b2696f31a4c30082350b9925062a293948d67195ca1441f18fe243a44a187f30f2e1cb439583730cde0b2418d865706a22504173831106264c9c0f882e483d719bc18883130d1207ac09e86b28e8708cc4a183550bde026c9c487430b861d9438a843325a6439a3a0d3032ad115be2f3823312860d5404d874127121d0c8a085c30eca1fe42188547233515760b085370e7e15ba0efd0f503be0efc11f914307361572593c2c90d2614dc243915892830dcc33782c90636195c1a886890f2e552a3a0c6530cde08cc4a1835501364e243a187410b861d9438a87970866439c2b586848f8f120c991456f868217142e5949c89ef194c2f3856e83e313bc0f886e90f8d042e593834d06e60b2433789412a961e5c396872b11824c9c27b8a8706d62d0c4d28ac90636195ca1482e702160b9418983110d12082c09b84ef03e21ba40944b4381860dfc8cf41f1836e07c2593c34d1282230433782c9264e08cca539389228217f43fc919b0a7214dc5938ca1164607746654b2789ee25041a688c104664e242fe94a722821fe48cd8539164d2ca651b81dd14292c9e6498e2b18e5289e11c82b505391d168a087f90e8a1e44244853b0d5e170c28e494596ea05844de494189ee0d3464388c18cde194420a48bf8a6e465a45ec0c3053d07c6387870903e248940e941dd86fe077245dc16129a1226e0b094ee909f0f8427244f7858e19bc32a84f3069a0dcc164954b0f2e1a142cb954d090a121c241889b09ee0dac310853129562a746508233259a4e242fe8cca8c4317cc23c83950c2d13de163866f0caa13cc1a683730592552c3cb86850b2e553424284870c42226c27b8b7516da0adc427948708f255ba44dc66f0829213e198836c8a471954164852289ef19bc16493270c422b2220ac2c906e6526434d841509ed1f7675f8ff702de3e9a3c5d443053d1bd62428cb08d9319f41ec84da8d4352ec1a046778b5e19f41ec858c8ccf2a744a18a208c4b1e5c3bb8943142a20d441c8a332992199418b915f05f6042418645c78aae0eec364459394b60d444c5458986e6250c9b489bc8abb520490b44f58c0251ba165c55d05961b1a251c593079a12ea19ac5f70cca128a07fc0ff070a0cd2251c6552a550cd61638bd701fe0dbc32a8bd90cd213d45e2848724be128c299853b17720df4a7e8b930fe21adc93583350d3913d61638bd90cd203fc1c58bd706de16241bd8ad30c02452c3f886b713964b8c944925d14ce2d0c27a8bd08b130b1c5ec866917ae03fc1b78655172643bc2818bb9090a13ac2c48ba10bd64814a9882c522e61f942f882c317a61ddc5a185ad093e1994a844589977212145c98695071a2f5c1b789cb22e20d64abc856120061f943ef91290eee442c1179505067907662f8866503b113dea4c923a8947121c16244158fbe171488587ec878b105c37a42c781fe0df432a80ff06de19bc1e282c7185228b466286930592121c0b094e329e238c21e2c2c701fe13dc5168ce506f62cbc20a86950cde0e141c48cbf0be21994166927305f2485c084932b154e4b8c1b087e70fca1ecc251950b19560f1466f81ed23ca1a0c82344d38caa134a27bc2c701fe0dbc6148a2d19ca0d643ee90ef1955105632a80ff058e0dbc1be837f185228b45978cd919ca0b241ac82350bca0b6a1e2c56112890efe0ef926f088a09ca163c0ff06fa0b1c33780ff077e309c5158cc305920dfc59682350c02329c99387d10fe605d48778777061a32a21dfc3c50cde03fc1b78655082a1f7c86b910b194e0dfc57283bf13391056902869d13de0d645f743c581fe0df41e282c7890e1434347866f01fe195420a8c2705920b1c8da9158882b121c1b782c505920dfc20a8588878b03fc1be83c489eb077ca5944138fe21adc92e43c589ee104c33783c5182a330cad784f4878b17cc337841b0b8e309c5968a2b078a335c16482350c02329c9938b7d0fa21fcc332915102ea128c65445c781fe19bc1b786550b120b2488b82c901fe0dbcad4866f130626745128ca7264e1fcc1a98797136a454494a9535141916264ef8ae51842329c3fa87f10f661adc94495a3254a2d3c61194e714e913de33780ff0caa104c27b45238636044c1a882e689ef0dbc20a84830c564c8c60a8cc309eb2c6c50c8359264d10563478415194e2b94596899d05920d64aa644158ace155c3f987f10f961adc164953888270dfc07f43c5984e289c51543bf85920d649bd42db8d420ce2163c2c90d2619bc07f836f0caa339466184872a9233741bf8b2d194e1fcc3e585572aca335a162d59f0b761704aa9913e83031cac17241118cca1c6207fc0ff17ae1a3407f88bb117e044432a8bd90cd20f145e2848724aa14cc29d8bb924922d0c4e5852b06be044c94487e70fca)))) (q (q (q (ReplayFast.packedGroup 6 0x8cc2f687a502da05bc253825b07e64872291c6550cde0c6c29187290d110c0e32a80fb0cde0b2434984870ade12541818a350be20b1c37a86650aba1564ab28a388adf15bc16346f589e6195433789bf06361a243ea94c129d2155c51c956514691bc61b88aca8607058424386932af21f943ef83030f951a96913913a8d4349743be94b08ccf48a489d455d89e6121c32a94c10ab9164e337831b06a64c24344456f81f615bc2ab855919de559467a456f8cde195424384f301f60b2434994c10d8e1f542c9913b19ea166467785f10add1896344831b1715164e33787d3247a44ea2c4c2c91fb515be243865501f619bc164869329821b1c3ea87730d0a1a2424f859706360ecc9558b8a8abb1b1c3ea87730a3b54a489d44f581de1bc2245c23506710eb633e884e866b165c236948686270ea41e341eba1d2458428e410b89de31ca07dc3730cde2fbc162810b01f6466c8b786a10a6e14e466581dd194103ee5f782c502161fc407d90e90cce2e8465f41638186065a085c0fb058a2fbc1b9866f02c6042c8a5919b194e266c59b85330a7226945258b33162e15bc8968af8821719bc16486930fe627c416280fb02c61fc487487f30f2e1ddc5f7810b0cde07c465f865509e61a2418d899503d643bc2a1862483d72ab419a81ea83e314c4880416381f60b145f7837302c6466c8b785330a7207c42b38b29062615bca5f8c5f03ba3142189cab103ba2a4a0f8c163233614cc35282c501f60dcc0b1916f17de466c29c81f1165214c487894ab18a232c431a85f10e8507c65568ab12aca2a4a0b1c69305921fcc0b185570cde1f1a0b1c1630fe243a407d82c50cde2fbc3f98797227632fa0b1c597056e058c0b2c5f32ab9058e0b182b70b2e1fc487487f30eee03ec1628bef06e619bc16483410fda32fc32a84f30626250c2c48a3313ee19942f8857503e20ecc0b2849e862713cc4c58aad0b2605d42f886652a1507c615b87f121d21fcc07d82c517de0dcc33782c90d26120c247850303e2195427987cb06fe38a20f8cc8d091617c4aba83ac82cb0b241b987f121d2165c33787f30e5a33643fb86b90f2e1fd43b280fb058a2fbc349861d062605940f885b9240e10c421783b307e6122c27986890aaa0c7c18e80cf2311122e6468a870be24da42ba866516c50c4e23686170be2323487786f483e3189c3fb86b90fea05942e685ef150e12140f5d0ef1525059620785270a66153c27984ef21de31ca0b1c69501f60b141178233155a157c2f8915c81f70b145f783730cde0b24349816316861d0435089ad03e21fd43f985570ca61ecc3cb87cb2962120c07d868509ce13bc0b2855d199625046504165890628dc4a08a1481f70b24337837317de0b145a18741135a058c0f886a10fea1ecca5886930ca6155c3f987cb057203ec2ae8313199503ee164866f06e62fbc162874102c607c415c8b430d421fcc3968cd9135a1a4c32985570f9613d407d87f70d721e5c4198a210a6e05942458489128a07aa189c9350b2e16942d183130a7223023a0cb43058a2fbc1b9866f0d2a27ac8a5919b194e2cdc29c84210ac22c5c2fa874093d71fcc33782c90d2627ac4f8c5570f8f194c3e387ca93d71fcc3bb8b4302c60b145f7866f059230845198b3326461954279932709ea120c0ba84a08627165ca43846d0cde1fcc3968cd90fee1ae44a285530a9e0c4c0d281a709de03dc90749458b2e1a0c70d948683e3331c2ae8a3282c70b145f783730cde0b245a1899b0fe61e5c0f889ad09ea058c4a292950b2e44ec63e855d140d058e162866f05924c9c16b865706a2058c51049ad934a157459141f19686266c3f987970fea1ecc1628bef0cde07c44ca92950b2e44ec58491e50b5a324a4cac2c517de19bc1648ac9137a2d8c300932709ea05c44ca898e93370b145f783730cde452c8cd8ca7166e14e42d692cd162d07c632b831b058a2fbc1b9866f05921fcc3968797062250a4344820b09de07c48778a14932f1a548ae49958a7243bc5b648c1a59a3282350d19b194e14dc59142c586e619bc164865111822f4c1ac86a1132a2604162899b12f50b165e988c106b219441b9866f0592106c16294b5090a45444bf49958d4223045f78ba1296923862d68575087a185a350c8c106a60d64328810b06e619bc16488e10d4226b44cb85b90bd627ac8a59295194a1fd42cb85ad132a1ecc4f949eb8bd617944f849ad935a266e2f589978842266a350c6a10216265c4f582b9077d27ae16483730cde1944162848311c2106c4cd85270bca23041ac8a01090a1504507499b858a120cac892b0932f238420d82c906e619bc32882c511820d4c1ac89af090a45444d848e18a561a8646083590ca22fbc1b9866f059223842f586a1240a445495882c50fbe14cc29c848321ae329c2908a1d141607744cd48e191820d6432883730cde0b24470899713d20b1424290f113d5265e470841b0ca20dcc33782c91c69238671888c106b219445f7810b06e619bc1648ebf058a38bc4cb89fd09e612143428a0b0b2e4a5450d85e50b324ac44708a1c932f23041ac865117de042c1b9866f0a6e2e846a3919b0bca1fd450087b3252a32942cb85ad132e47945014ebf86e627b429b8d47233617943fa89f10f664a5465285970b5a26544f9d1e513e538c6460835306b2) (ReplayFast.packedGroup 6 0x1684332857d0c5e0b144fe854f248e051406b83f70b4e1e5402f8e2b1239129e4a48a2f01fe18043348ab122961fc435b93530bc616fc961864f254a1fdc35c87f30eee1fd438d84f31c5e1a2489d82170b2e168416b862f094e04448eb858f08da07a42aa828d028a035493a44a78c9e2c2410b859705ae18bc8eb858f08da07a42aa828d051e051406a82b1007a1c84891874907e60d8c0bd84a6956328bc1ba83770cca18dc53c8b94940f2ac450349418836149a097d2cd128204bc1d64a2f8cca280c1be8a2e950f535489e922e945f199450188e98c6e28da472c6070bc121d61e6878109751aa6300823506ea0d6435487a08b4321d44a4866515f228bc57c88751292199432780ff09e6168450189490bfe19ac3328b9506ea452c3f886b70f4227322d0c5ff0cd604440f68a0311ca23a4543837722ee38bc2d0859f22e61fd434485bf0bda1c6c18f828f2a0e0a32584c02f0066129a57cc3650c6e0df41a24ae987b61392517cce9185619a4300837522961fc435b87a1145d2ac60888bc6941f15442a7814501ae50aa36bd1d90dad281e9458c1690eb03fc3328a0716622cd4332866b129226b458e887510e6193c31b8ad502222b9c1b28a0f0a664dc2507d1930fe21adc952935e933f2b9c3d0899e940f283c5034a878cd648ac3e74a0f8c9e2524279866b0cca283c2fe82c50d4e493c2a787f30fe211b43cb86b7227644fc2cb85e314670adc30b4a0fa516280a162c533129219944d685392516283c1628a32941f305c5078c0a94672f1c5dd8a0fa1e2030cacc4a078cca2f6c088894da5161da24a4c66519de19945078b330c0233ac3348c8d01fe13cc4a4894d05ae193c31b8a33140e1a9c3f987f70f2e1ae489d86890a9e085c0a280d707ee461c39c8325022230bc53cc37d146f0d941a24a33931e281e29c85371962331c21084e3140d28769d78616941f19946758c8d17be04449458c2e8f7314eca4d87b8940f2f7c0888c2e94072f840888c308ee330746018c2f22f22fca2d4c7710b5128063f793730b8d27f632d84f30cd249424f9c2b92b09266e90e8213042a1a1a476c5eb0c4618648f19196917f453496a86ab0f22188c45f48eb8816511a3b4cc2313d630343b484ef18651da661a8c23186e27ac60686730a7223b4475899b0a9e154423680d713e61f4c3ef925d1866194495286850d121a7453c859707ee085c0a2876906be46224f9cc23186e27ac60686730a721e2486b86a70b8618043d68ae90aea30624cdc99b249d27c6339924293d727ac8778c18932f09044cb49eb97fe308c61b8b970cea30d44d6c53724a926962958448900719a429b88029337194461949958a8a030c15b837f05420a8c0d081c1048a43fca41494581861192386c62f0c62163c89982918436070414881f88dcb1b943869336928709949c640df880a00ec02280df234123862c983bb26dd230620b847908910f3e1f583ce830343b41ae81cf03021f92419d4b9238e497207bc0f725811e2e11c82b50f1609e23ecc4110b991ede3248b5a8f43196cabc47938cbe4ad238cc69522511c5e29b93a48dcf05c49a646258be254f22e4c36b1949171e32f92de8b0f19c42c345bb8be654ea2c9c65f221115d62a186e68ab717a49654469a24e01fc02284688a47165c2cc858d19e90c0e3c687930f9645042e4833e859711e423142c7869e2ae20efc36b03bd057e0e0820082230c0c32a80fb0cde044424184850efa285c0af957906b21f943ef87e90f2e442c35c858916320adc16384f32276165c165831d8a6252aa165c5f30836185c23695910a9d057e08884850c49044632a80fb0cde0b2434981110f8e148c24a85930b761f943ef87770f2e1f2c948910b05961d34250849f0d121a142e4855b07660fcc18e85970b4e1edc2e385f10aea19944df88ab02bd171e51a895302bf0d64086833f02be1ac22ddd2052af227e2291c7c70222195407d866f05921a4c3128a3f18ce16ec29185c70b9215645c58cef19ea19942f885ad252a15dc2ba8ab903920ecc1aa90e70e2e127a312c30301f632f22ddc0fb0caa19bc34984eb0592044463385c719de17c43e487190faa199431241118606195407d866f05921a4c2f987c70fb204442c985030b7655e41ac87e50fbe55dc3bb87cb221617243d08da68b77195424a89bf146a199438c85590b7628e49a985ad0fca54cc2ba41118fb21f1c2f9830301f619bc1648a3f0a462e2c16385030222155c2ac8e5919de33d433285ad11c24a541ca8ab906aa3852088ca3f0be6195434987cb0d8e4c643c687730b2e127c1d9883319a61a5420d8479089a213c67a8599022233ba427c5610c2e50dc15c9384906714d40b092b68fb31f1c2f983030caa03ec33782c90d26285c2918b6f0a0632f424a957906b232cc3f286650f964a4472c8e15196e0e5447047c789e603fa3d0c3590fb11df6243848519451a96352925c8e87076c13a47418b5a15e2394c59924321e8489d46a58b321a9237ac0c308d50c0e87783028adf0d64abc855da3321622181c0fb0606288c32a866f058e13cc2918b7719a60d64abc87e70fca1f7c3f487150eee1e5c88586b922761a242c48597062e0c7c18e8b25056e15742a885550a6611b430b85d322f515761ac8589164a0dfc49c893b0346069c1d0836b153e)) (q (ReplayFast.packedGroup 6 0xeac33482c50cca0b5c32786350c5e1f1c39485e50b521e343f292b1249e1ddc3cb8b090d121db4281831d0cd203fc2d487e50f2e44ec2cb8781135a1f1c2948337248e163462593a903950cde334913b135a32744988485066e1c823b6c3ab0cd203fc16287290b521f7c86b86a70c021e344d6876d134a2f2458f919b12991db631a85a68e530eac07f87c70cd20b1431a862f134a1dc42f383bb22f21ca4665876d0b4e32823b8c9a507561f1c332863714f2259c3b849a58c6a0c724cac4112469259e07d8ba28f27051c06b91cc8f1b104c8c9474997224a2c56845cd87b6118a21cc0fb13a510d6601843381f62eca1d5c433075610d421c82c524ba1f7c3c485cd0f1a435c3a489670a721e4c64f496788660b1421a83ab0872173492e87df0f121e3486b919b17951e360b0878c8e9310cc21a83ab087217341ac863512ce14e43cf874892cf43bc3278433058a179421a84390b9a0d648f086350f3e2c522e6caf90b9a0eac31a8433086a30045cc8675135a1e7c60d4793886a18d42a2812f15aa45bc66444398c6e0eac21a84390702278c3278635140a1e4c50f879f81860c742a191ea8f27281c4e8478d8a6e1e7a3a4c433058a0eac21a91df0fbe435c31a919b0f1917363a48c00887310cc16284350872477c3ef90d70f1d10e621985cd140a10e43a483ab058a179421a93530fbe435c31a878d22ee268a3c6cad70c020dd4356916f0a6614e45f1812f177d1d2621982c50bca10d49a987df21ae1e4c57544398b9a278c2198357058a179450293530fce1d943d4834d0c6618c415b89890bea52bc11c840f266209e490081c913ea52e421c8caa8b9b28142198435058a17949a987df21ae4a2c3c6877e8b5317949a944358866326416285e526a610d463285f30b520ecc9c98479082e26922d4c7e50eee1f9c3d4843518ca0eac2198c99058a1794327856d0b9a165c65d863717d217cc2198c99270e334424384790e9230ec51b838b0c2d10d664c82c5077610a41d584330c9e16a49178cd10fca1ddc2e6956f19750eae67184330c9e0eac5518bd50cea10d49458c2512930d5c20a4435929226521d5c3ab0c6618c4a3f8435086608f4612891d86b228a221ac433058a17941d5836b057217cc327843504f208bc11e8239184a4654595443588660eac642836b086a18cc318826128fd10d615c85f304ea52cc11c8c2514521aa459543ab858a10cc2f2864f190a31641dd896707560ae4517891d0d36165c3f387a90eca171c0e487c3013210d4a434a2f929210cc5148359184a4a2c4cacb2b12d345dc5ea43ab92ce2a8c64282c518b20eec21985e50cca193c31a8a290a620d84971909b29d60eac9da4967990a0b1462c83bb08661794327863512ce28a4a75831d1981259e1a6869a92c72b5c1b98aea92931fc435b894908651e4e8bb8b988f1f268c3c6d17713a116a692e87e50eee1f9c3b28487077649b4a3e8547093d12de121947e886733dc2d48b3b08660ddc5f344338f1a30e43328369086654b43c68c3906d210cc33294bf0f1a30e464b85a9167618049c98ccf0c6618c4219947f048e092420b848712ca25a432786370c6a15146708cb909d219cc35787f30eee1e042e684a122d212dc1d98109024a0f3408392ec8b9b12142e64433858a318c64b879312ce258c327863519c20c7466785370865129624383bb09491e365f385a91676325c162864f0f1e1e3465c478f859219d42d48b3b0c021a3c64b82c50aae193c31a84850f961fcc357853b2646333a3c6d177059219d42ab87f50fe253046679151081e106c5bc8c628b9b13a424f45a9a51630e42d48be7059219d41628c970d1e155c32785cd22de33c43d38ce10a6e14e46678e2b197117364b289690fe61f2c2428995197116a69458a2f187110ce20884870bce0eec347855714021fbc8bc878f0f1a1ea43b285cd0eee164c219842f0bfa129410883f701a6050c2d447938f262ad41198b1d18711e4e1b58b2716760ad431886330bea325c3c98ccf0b7e08bc162827504f2072404c8b0316530eec9b785c6964f08d41b48c38960751fc63147938f2630e45818ab5163b08c49458b3a96071e4c61c863329151e4e2e285bf192e0b143198631046a08cc59d8ab52a9e52bc15a8c6317ce19d41b98b03266207243c993610f452c0e119836b15692bde209914a95ab0dcc5e54ab186e62f52542d177177d29262748cb8945f0dcc5f34a078cea2c9a4cfc36b04e5252692e82c4923b164c8e3869a8f2b03c409f94508e930b1492e87e50d1a193c31a82c9092a4a4433d8cf31976169e2a2812e8b430f749b342c58cca0b145ee82c50cca2be461682c91292193c676867506e6445c51844a78cea1052162c949058a19946478bad094e2c0c8bb87f10d6e03ec5fe864f0c664814621916b254a2a12253c2c50cca2eb41628665191e03ec9458bfc858b129c5178669129203fc4d686650c9e18cc2d0922f254a0b1458e8af71492453c4cf42c5929228bc07f85a126a616e42f18669058a19a4279864f0d4e493c2a787f308da1e5c89d8597146516862538a2f0cd2252407f89ad0cca16845038b1c8b4316842d34721842e13cc2a783f7141d169e25386650c6e2b540888a7915cd16863278a2f0cd2252407f84f30fca1e5c344913b042e1ddc58487e90d72) (ReplayFast.packedGroup 6 0x3254644858d079a49743f28781263a4b3463a425987560b140e585e50b32165c007864f0f8e121c9a987e70fca1c543bb849f076615ac2f986330c6211e4a3f85bb0c2e08bc04c825f054e1c3412c8ab2861b0b141d58599001e2f94332862f0b2e16349d4863107710a4620d86350a4e0b140e585e5075616640078291192a337c9a987e90d721f1c25b85330a9e035c29982c5039617941d58599001e0a4464a93530fca1e043bb84b712b6257c2d285a30c6e28e40d286b5270e1b8453c8cb70ed219b48b4830d02224fe225bc2c5075616640078291192a106c0e585e50c6a149c2998cdf0f8e1f849a944a3991231d427791c924b90c7660981111785072e1d5800f193603fc332862f058a148c9d485970b3233d40e5831d19a5125661e811117d50c7631a863107720c720e5c62f001e326c1d582c50c624b3465e8535039601441dcc5f308f2213c2dd41cb89d619b43bc410d84fe0eac16281cb24ba1f943cb90d12992165c1dc83ab058a0b5c31784b702190ee61d582c524ba1f943cb90d10b2e003c4f383650d1a12141d5866d09d60b1416b864f0c5e497424a87e50eee1e043cb830d21a2532408480f30b4a0c5c1349349060a4cac251410d890a19b4275925d0fce1f943d487770f021e5c18690d129920504086859707721ccc2c686e1079a049c25d44b78d1a12141d5866d09d60b14327862f24ba12542c687e5060a21d20e5c2c5001e0eac317811103962f3c25b87d50d6e1e844ea44b787564344148c5970521072e92e87e5248e14d407f4051801e31241d5805117ea04445d2405180a2003c633405186fa003c0e5863724b62a0c02889f90a5e0d841b2909683970dbc4744051920e2414394834a801f12dc1d580fb039618d4028800f01fe0c743cf8539270e2f0456786a9138d12de27d863503960b1425b925d0fca1e5c31b8a7900a20eac334913b0d4a0c742cb8769052311e414844fb80a203fc1d544b7839618d431b8a79063a072c028800f07564e1c07f85391821112e3f387e50f661e5cac3830724490cde275870a839701441d582c5039603ec2258337096e13ec568866901fe1a940ee8bc889f712dc1d5844b039603ec02886a913910cde1d5844b039603ec028800f0a660b1419b80c323d613ec275853b173e1c2e1dd922f2472499a27dc00f0756072c07d805101fe14dc5db4337866e0eac028800f0a7203fa21ad3410e6644ba19bc3ab0896072c028800f058a0cdc1ba843516190cde19b8b0d0d52282a19bc33724ba170c30087df0f1253140b089988897003c22583ab086a0142225c3ab0ee2072e0e5844b096e30749458b22896f014400784350755112e028800f075610d457c800f0c6a112c3b485a726a1112e1629571058a0eac0e585e50c9e1ec43cb9587244a1d241839172886b14dc07f43b983a20c921bcd1c7245d0cde3348af683972be4028800f07560b1431a80ff26a214dc60e85a703950c7e86b9176839719a42f293530fbe1a9486b91771791014600783ab058a18d402885370a724e4c63e8c690b4e31e45d480fb17f24a2c3508afe80a310d40e583ab0c6e1c841d58669058a18dc300841322ee452c1ba805083970eac945805b97f603ec5d5400f875619a41dc82c524ba1f7c86b86a70b86072c18f800f0c9e1794958837701f6016c8c9836f21c218dc31a8337146e1da45fc85a70f5a2fda19bc6370c6a29e43cf8ade801f0ee4162800f24b9016e3198631160212dc5fd400f875619a41dc87df21ae1a9c30085c50d561fa435c87e50f2e1f9c38a87a9063e072c21482c505ae193c31a805b0952003c580879f066d003e00792a280b7464c18f8635175e169c5d3405194f22e32007c1d1001e016c027805109f6283a0e8c5a5041e52e2007c5e5064a1ccc39a87390e761c2c38287550ebe0de42258685297215b427c8031077a001c00786c103a20d5c3c6855301aa033c12d478d81b2034c12d444b8b461a0c2a7855101ae11ca18fc3ab07720b142f281cb085219a416b864f063e03fc3e3935313fa1f94927854f0f2e035c3448685028a168c2d283252b3a11ca18fc44b075603ec1dc8669058a17940e584290c9e18dc07f87c726a627f43f292b1249e153c3bb87810f2e035c584913b0d12168c2d2831f06124a7c4aa8a7911b9112e1d580fb077219a492a864f058a1e342f281cb085218dc07f87c726a627f43f292b1249e153c3bb879706de0ddc06b8b0922761a242d185a5063e255422593911c5627aa225c93103ba21ba1dcc3b9086b0eac31b84348773072c1d586650c6618c41dc939328fe112c4a6cc1d0ee303ec5e6444b8be608f429583c4852317cc319862f0b1e1c6414886168773121c28681cb08520eac33482c50c9e18c42f980ff0f8e14ac3b687730f321f4c3a684a1093e47742a8847922760ecc1dc80d7027e112c2cb85990b4a213c4ac89548edb1e2492547298a62434a390ca7915be03ec56641cb875619a416286370c6a072c390843524ba1f7c86b91930d4e1804394928b0b4e2ffc07d8bae8e53169c582472183960eac31b8721086b29e421a472183960eac33482c50c9e17944d2925d25621f943ef836f0f2e435c3538601066e1c8457e928b17ee03ec5d347218cd2493c38b84ef15fe153c34282b7018611b42cb8a1c866f31dc9d18c6a8397))) (q (q (ReplayFast.packedGroup 6 0x7b444346f1a78e34d2205c91d1b61101e3788b5687cb2fac5a48353173907462b08565045607f42cb85d90c92157c2db840b080e0f94206839107360e741c48343053a28bc3d2891903a228dc50781c9106633b45018c8e945f157c2b2824d09f628bc514891883a3157c2b08cef19ea2fac67b8b3f03a2326a517ca2f14f328a455c8a37931a0d6453e4a29945230f41b089e6945f36f46ce8e171c2236e46e6814701ae010410291ca94530d5c1aa8a3e92d325a40bc816f1a65287611483b69257157c2b0892b155d23762af856511b9281e50391c0941f17642e782b904e9281e1ae835716ad101e2af85610456101a4fecd0d1c1a10b47084407880e16da4f8d227244927ae6818d9704a2364a4d2c21f03f5267e6b88d7504a234024cccd931b360b746ce4969a3b634d24b3c40d076d24f62e785d904ea24f46f849599bbe36dc1288d0a927f083c1098db4927b18cc32482f91c0e371c71182dd049e297221fc0390bb2173c13c81db01ce01fa1e3c43f078d24c61ae91d292572adc2cc8ab2923b36846c94919a7fa367248ac2e11b85241e1b581e2920b0b0c36348e981fa47d2132c55f0aca099446ec22103c522666e2856b1c7d21d66df8e4b0ad638ea427c2df05c240da3d2c7a505a5201ea86883a8817102c1db47ed97122e0c2cc8b848fc328f451a859914711ec65c58a3f0226326a3d2c0ff19111e8620491a28f3f03fc169478d906a0d6c451477986ba0d844034759880e51aa3aac8990d351d4e244931e8e9b464c3b44749a2c21adc8cb861d24091d1e03480650a111d160258045082e463a39cc4210a86118a394cf611f0a06147d44721859a29e2385c04700961392384c54720151abe05580af0bea50da352c54503351a2e02594608ccf105c21f83a908c9199610993d48c9f180427b46318bda0d8434d462f86be1f0230fc65d237107ae29d84890e8a07ac1a087f10b8a1aba169c2d319c1169e1fe83e2884f003c34a85d7084e5452293c6952a2e149a2b6c423017e11aa297c35102c249a2291c5570bca458c8ef43b98fbe1a7a1dbc5610abe16da169ca29076e17b455183b905a6309467186a919090ede1698c25123a0eda18fc31f0fbd12ee91791c70b8d0ede67182d3184a2ac467182d3184a0edc2e28bd50fda45043f5869e876f338c25d87df21ae0edc8a544f79f0e13dc30f932489ef452c30c8f86897728a4169935b184911be33a937a88631c543f3869e85a712ec9d082d306fa2dec25d917f16562f5466d81ed269608042378431154613dc828451f801e4cac0fc821d05f113ee11281e285a70df41698cd509764d2c237843115460d1431f82cd27022dec0e7903509ef0d6c51442d3897645fc218893f127a0df41a282cd26960d141a386370c7e0b542ea824923164d9c1d48028848f0b4c123834a89770d945bd8ce108622a8c87687df21ae12ec595896919c512ee1ca9148896f50dc05444a3839e36ea237cce308de2f52246c4890a7627c2237c37708a22caa174c66302260ba2218cce114522f54671836916f60d7c32e869d0fbe435c8bb83b996862caa1dbc67517a90eae315862306ea1d1c86d42cb85961a6a1d2c7c719c613a465d430d801e00e401b82fc8597466419f42c58a9642c211bc4170595074633785990cce52c20aecbc102223042086c35905b501468cc91de801f04340078bb5058a003c0868c9b0bca014432783ab061a28241db91df0fce1ea42b694b90fbe442c3f287970d1a155c16b866f0d0e1a140e883f107722c2c9458c0519120b2418e87cb074a0ef43ac87530e1208dc3d2815d02c212321dcc2c5001e043464d805114120edc8ef87df2216162457c8c04876f0d341ac8361180a2a2415c94b306f30724419430d801e043464d80510756193c31a8c89240a1f943cb831d18ea169c64a866b001e043432783ab00a2322464d92050fca1e5c18e8c75061a0b1423785e50fce1ea42b68635085255bc63f85450a520edc48c89150c5e1a1434384e70a8e05242a681d10d6a46bc93b93151e26137c0c19020863b19b4872430d87560b14327800f021a326c90287e70eca10a42f28635061a54042188c7f081e14c4878851f0a66128a186c05108520c34298831d0c221854864431da0e2183c83d430d81320eac02882c50c9e003c0868c9b240a1f9c3d484f703920a9c128899f15110a462fa92be84b319ac35241cb837a092a086c2c500a204342f283ab26a61f9c3d494b90392193c3e387e50f2e1a2c18b87770d0a188c250810904d219bc8688593001e19941b2836b174a0c742a294be821b003c5f5800f075618dc0888a79187903e61bc859280a30b14086864f0756003c0e582590522014492e87df0f120b5c07c84110b2e4b3463a87ad191103e62d285a30b2e121c91783370fca1ddc3a680f9259a24aa148c5a50b32168c16b8c6112be256c64a80f98776121c2f2922f150e1f9c3f295610f521d943bb952728fa4b74252849f01f2034c0a191fc84b3043416281cb07561664007825918c2333464a87c70e1655bc65b4259801e096463f810d13490966086805107560b141dd87c70cca18bc2cb858d275214c485f92cd0a0504361d5830d05220b140e585990b2e003c12c8c7f199a044460f928b164a04349668ca284b30b140e583ab0b32165c007862f04b2) (ReplayFast.packedGroup 6 0x192417e85610aca160c1008309060e500c6a9422d8bb204341b784c70b0608b40e8810d063215842b2820106f2157c6e58ad515fd08b631981d10c920be41b582fd0ac215942c18201061a0c6408685cf06120c1c6a98db3008e052c1ca822d0c2e1edc68393ad01ce379a3dbc1d1021a0c641bc8dc904a224aa2c1c319021a0dbc0e885d90c9215842b2863304fe160c14e82a103fa447c251820305f20bf41b59433072e1f843db8df08fc30c6408681d10abe15843f0892b13d6267c0b78d0b0612500c67f47b78682364468e8db1010a09440b7937c8b0704341b781d105660e542c145859c0e4efc1848a868a2329f42af8c3103a215940f3851116ad160e2ec86490c661edc17c88dd05390de670383071bb90d066db8dc7060e128c6d9431997d60c641ca8341173a0ae453788dd06ae157c5f081d10c9218cc17c88e886330de42b08be5119e234c2af8be103a215945f5865917d216643358e071be2160c0f48201223e09fc18c834d072e477c6d887e70fca051406a87b30f2e266c2c283eb0d09160e1bc8df1021a0dbc2ec829d1bba0a0c56d437997d6165c1bc855f17c21964086836f0bb2128c14e8adb0ac22f942ff8597069a0e5c8ef87e70fca1ecc3cb860f17b22fa433586850b060a0c6f2854d1b2d1ed6a118d9e86f30de418c410d8abe04345f08beb0cb215845f28be90b3219ac3da86110c1e2f641bc8319069a0e141cb91df1b3e38943f2854d27150c662af8be103a2176432485cf0c660c62474d1d316910de62af837917c11ed62b0810d17ca157c5f0859917d638e41c283790f690c6613a82f914de24c45a4410d86320e5408648bd8ac2159410d81fc8b3f167c6cd47af8c920e02086c10d0bb20dfc87d410d821a0c643d7836b15960b044d3836715de2cfc2af8b350bca19641a686470d361f7c8858cd726462c923d7c8bd063204342af87af1596148c1c28dba8f5f04345268b3f0abe2cd42f2865906320d343d748bd821a293459f855f166a179432c8319069a15940f387af86ca2bbc164823305b5148e59a81cf1499128e2b08565043e07f218cc10d0a461ebc70485d90c920d240e88df3094618ec32385d90c92158431988bd1ab20c6418682f905f6447c07e8185031e064c8aa8d7b0a4e367469488e901020514064829f016a2bbc59291af02c2254e37b81a886330c641bf8aca91d319242af85650c660c3417c82fb04ce23a245ec31903a237cc324855f0ac21594319803f061604ec6e681fd04020a6c88d911f0406087c6948de105f2388c06588a71706166c90e43198ac2159418c8dcd06fe080218cc1d11be60c6416b855f0aca0c2c6ac8953117a01e40a581e52801254e16b81d11be6157c2b085650ac603f4a0093c903ca388c03e857f1c1e04c41f148bd830a063c6bd8d9d1a52032473c91af0dee06a408f93f68947011c02484a28f5f1ebc0868649117a48844a7c93d17162d5c1ac89be927b24f41af8351187924f651f835313cd22f659f8acb06be269a3f6c649058e4884526877f06b62b2a163ca07187a0b1c5c547b583a238e41c5893c8f5f0434350c5610c66074432482f9223e1a8446e87b50fda0d543d78a4c8fdb19242ec87ed06922bba3f6c63303a2192417c88dd0ac2447c3d747b58d4218cc0e8864905f223742b0911f134e1ebe2ec88bc8d43158431981d10c920be488f85d905720d2445e85a3967e2bbc1ac89a68b3f4f046ca45238ac233d40868b390a460dfc70445238ac21924910859f0ed114460e78db689171444291410d821a15842b2827f0402157c24581ed1b9e0df46188c3d0d4230ea245c10d0ac21da41be848a894735641858dcc891715842af8ce90bb219242b284c724c62e1455981e709450d062ec864907160e541a1410d8916043411a82c90ac2159413f820103a217fc0f691e51b96373c3d787b507160e341c290e90d7637246ca8dcd06820a3c06a86e70167022405986f689170b242b0855f19d233d42d180510915168e2b0859f86b228e2086c5610aca09fc10081d10abe04346e58dcf042e0e2c1c683851b9236546e680d5028a168c2cf896b19da25bc67b859b0fd9167e2cc859f129e254c3f68cee8b47157c2b0895b12be33a46798cf50b461fb61ab9122821b08d4164827f0abe15840f68a8919d233d432985e5021a1f820e8c55f0ac2280c1c4839115622bdc5678b0106e238246e781d1065a05549dd87ed1a7e0b8c6dd4b0195620e6c2ec8a0307120a742af856115ff2ce459a8af98b322cf2567cab10c920e442ec83890686157c2b08c310ed210fe2cc8c3a83a32bdc32483910bb20e241a1839b14060a742b08acf15aa38241c4856107361764501829d0c920e441a18acf15ee07b4566888703a2173c30b8cf506ae0d4c5598b85141e11ec21f4af79562157c2b08be117ca16645f44ad586e22b32567cab1073617645018389053a157c2b08b39166a16645444acd8ed207b45774ab18c920e442ec838906860e6c501829d03a237747118df11c720a0c57783331b212a8e514898c892b125464d4a8999e62fa40f68b3c950f44446b64a2f945e368a541ca8307f20fdc7264a83a626398a51bc55f0ac64f0a517cd950afe36c2501c5610aca4e6a4b0cdc3093a34da15dc5cf0bb2504403f82bb290e10fc13a48d5a8820472443c8d512c2)) (q (ReplayFast.packedGroup 6 0x342a1e3c217042237ec1798dc08153037c2c283c70152035c72741f38572185a054c58501520f1c727895f12d610a406f8d4503e62a0c9e686fe92bf02a406f88cf9b1605b46a441ab80961192054c95f23fe02a406f82f10356089e6c581711c3906ae2e780a905e616141e381f31506037c9e68617161206ac0a38e5a8357173c2c283c70c2e0bcc06f81ab044e46fc467944308521bfc72748cf9a42233c6914227844e4f42584c2270ac215946c88d891ae2051c10888cf03fa35ca467c031008246f23dbc0470f6d02a658481f30b0a0f1c324855f0b9e1594319861704ce0be4054801f119d2c268ff895f92be1612582c0d5019e3422581c04300823742580ca871c8d2bfe0a38af9828a37fa0d5c0df016606aa4add1b11cf11c3e06b8d2c8d83320c2cc8c808a4b175c0ca84628687398ca138e4a81bf161406f81f30e1e1b04a5483970c76175c32385610a4a06240c1818b09be4364256839d0c9217641a1895b1426327c60781611b15256e9ee8e68926336246c886831aed23a64e380fb13b51b0606f81f30d82161246ec5d90abe173c2b281e715aa09e2387c1f301be256c2c28d2f0d8328dc4cd431981ea33720f9c8e90b09037e2c2895b1a3e158c2af83c912620de46d2855f0ac6037c0698d0318e236aa06fc319087e037c6ca80411b6236941fb8d93042200c446e86c10e1e0e6c6cd8d951b6208442af93a9280628bc0f98d5091bb52a46d4813d2806354206fcdb11b4a0fdc69a88dd1a06034c1bc8af90282050c6cd80df1b512be618c8d93087e36540208db1042200c42af85630d7e1b2c6b79459156310a41e548dd9562510a18ccdb10632366c10b89311b4a0fdc2af85650ac652a46d4814906f2099c13288dd1a06367412683cb275235bc06984291b4605dc02180a086f3173c30b43199b6224c46d2855f0aca088c9dd82f303c60b5c1778d35295236a40a18dab06321114a214319805e367412683f70bb2173c681827901a605fc994831906f2365257bc2f527912b562b28563008a023401486470c92060c0834acf935203ec4d54acd902e20c407d880e95970dcc0404ab381064f82558c4451b552a261f59488950f396c2598d6492d7157c2b183ca92b716144ad896a940f281c0ba81731a19281e67e81771a79267e2af93a89337173ca39496b8162175c4b5846512df100c405496b8bb2175c04b803b0c7615842b2804b21b252a4983495b816216142eb8561078e256c86c854508cd257e03d880a92b7175c2c29145078f157c2b18403078d25661ba8080895b39244ac84ad096235724acce45096a358a498ca371b5524ae2eb846491d3157c2b183c8919f202c03d811c910f07f46ec48858c76191c023804b09c1169e02292a68b0b16142a185a691030a1c9f047ed888214c23f1c1570fc31024284416b8dde05aa3dbc0fd22a91b962af856127e51a86199830f1381169e2958e3e8b4711049d6459b81c6448400f93468b0b144471f45838ac2158c2d3452388125022288c63b0c8e192431985270a55131e365940a891713f43e38500887f086c1bcc29522c90d062af856509f60dac9e443198082082c35f42c7816e1b9436842898c9218cc13282fb26410a061369432845b023405442058192035469241d183a20dfc3d7836d1c1107462ec88bd06de43ea086c16d2311020614081d1021a020414484a30f5e0812040c28104fe08b4040834d0fd904360e8822d01020c64086836f0bb21924183834b0a210746140822d01020c64086836f03a2176419882c7068207a4183829d072a37ca1a0c081045a0cc40e8810d06320b1c14488bd050217641b782a106da0dbc1d08df303060c246ac4289850204341b785d9087e0a72140c5650102157c11681e7063204342b08201051236cc140833106e2148c20342898aca02042af822d03ce0c6408681d1060e36dc1448561063204341b785d90c920d2c56a42818ac2159410080810abe08b40f38319021a0dbc2ec86491b660d2c2038341039e29f2116c081063204341b781d10c9215842b2926316860804203837915de2b346e583091aa60a041168db305ba10fe1ca8dcc86f3043418c8b4306e20de4040836f0c92498c2038b3f06a6157c1a091df0fca1e5c3598b3c86f32d0c2b08b390abe043418c836f0c92498c57c834198620dc459a4205821a0dbc0408205063207442af856116ae1da4618843f0b090a262918aca840b17642b0911f26420a72040c5610aca160c10081d1063204341b785d90abe131c040820506120c1c6a9822d1b920a0459c8881166a221459f82890b0615842b282010bb204341b784c70632081418383091aa6020411682810d423732144c2130c9218cc17a83971a721f8c6ca81410b36487a140cdc919f20c64086836f03a218ec32386490abe18cc1b8828105120a1c61e8c311a4606440c18d730a4e376c1d08c1f069a122a116c2b911b908162c1855f0ac21764086836f098e0c642b2820103a2372c56a8b351672081457c8378840b15842c18565040207446e585d9021a0dbc263831915aa02042af84fb06d6168c6f940818ac2160c2b2820103a21edc6e588870c920c3431982fd021a0c641878d5701fa455404082f90bb20dbc263836b15aa29341168597068208141ca8ddf12b24f84a198d268f6f074408683190c66) (ReplayFast.packedGroup 6 0x3440638d2508ae02a40ac84090c76191c22c84e50a0902f61cf80a980a6034406380551a3e365c22c845700aa184c21f8a2f1b62368c0228d510812031404f83b30c76191c2af85611b5e139425a8cad124224748d082210512055c3d0405380a6344402a8d03015233ec06580bc8153015468184570229014e67f80a919fa03bc02984b5013e0e8c0d5405380aa340c68d8053031633ea029c0a919fe03b402a8d030196342467e8053072634046868a0709ea0b5c17193211a0903b60668d1300aa340c25484b31a2a05643f040a999fe02a425484b31a2a03b467d80cd0fc6344a076c0551a0603b408acd1301b202f61cf8d088153027c1d18cff1a02015e07a81aa80ab015c04f80cf019202a402a93f519f6184c21f8d1d1a0e115c68883a30afe02f467f8d0101ea03b41e986eb27b103b622b8d11096a116468d40bd80aa033c05480c919f610fc68393f50c26347422b8d110afe176432485611a0202f468683490ed20ccc08a40bd81da00dc3db8055019e02a40648cfb087e341c9fa86131a3a115c688857f013e0994682856b07061764324855f0ac2343c1a58769017a256459840ed819e015405480c919f610fc68393f50c26347422b8d110afe027c2ec86490abe158407682651a0a15ac0c78d0f06961da45658bda802300443b083d081db340467e816d0bb219246868349017e03b208ac18f1a1d03b621f8d070c2634740228561031e343c19988130ed245542bf81310b06344202ac0a901ae014c04f83b30abe15842b28633006a099c0f5870f045a3704022808d087e38448aa8dd301da01542b58e571b0607543db818f022a350c71286df05c61cec0d68e41032237ec99e8e5283ab035c0f58d5f0152027c2b2855f04ce370402a856b1cae1c3c21f8dd3008a00d40469155045a384406286470bb219246c18349020e05c40ea86a11c49075611480350c76191c2b085630a4a0654a2b912702ae137a08ace11006a045202ac0d70aca02a42af826703d63704387843f1ba6011401a808d22aa03b41168e1100a6075471280550e061c1c36e81d31abe04563db93f71a860b8c08a41d380a60c3c9a04055836e01540e9824d27090756054838703d6035c054870f087e374c1168e110aca157c1338dc100a6015432485610c6637ec17c82dd170207543828735064a39040f68e25052e2b120d5c05300ae06aa0f5c615015106c633a82c903d506ae3a881288153035406b8205160a3794046827d1bd502862eb81aa813f1614a5485850abe158c1e4809f014202a4731820b1406375a054c0a1013e11c405440df8abe15949f58267237d02a605081b104160f2c04f8585015228dc06f83c71ba6153417743c79406027a177c05900aa080c2af8565140634e468391bf2776078c16b824d0df106c61e580a100b20154101809f0b0a02a451b80df0abe15949f88d4d078e4eec0f182d705de0934711817b0d9a06c468e46cd813e0284238c3c70abe15941338a0327d50f2e050809f05e60f1e50191be814316142af93a9013e0c5c05086d9078e345406f8585015228dc72680d71506113c1e584291b12517c37f8d630d9a1b0ca018d44879725ac2c243c78b0a02a451b80df078e037c238854d013e16140548a3715062c242278147062e157c2b18c710796360c36c8d1308521afc36586fe88e316142af8563156202a42c28a371506027c584844f01be051c18b8585146e157c2b183cb088a4fd436c86bf00be1b2c3b784711a26360c37fc16f28951b660178031005a1bfc67e444f94062c0a08bc16d022d0f1e062870f27ea0234a2a40a18b0a5014054409f8b0a02a42af85630142027c1e38c711a39045e0788116878f161405480a1013e037c57f8a371506157c2b183cb275210a42228d111a2a344c68580430d06153406b83c7280633f40179344878f34440218d150c76191c2708cff09662494a3640a18bb2157c2e785610aca080c0508215042e08441058ddf1b6e372c0f1826527dd028610185610aca381c10481fd1bb9027e05080df15fe16140548a371506027c1e380df019e00b42c2855f27524fec72543c781be05bc6c8409f81be027c1e3816f1aed0f1e2c280a9146e027c05080df019e00b457f8a83133e4fec6fc409f8142037c067802d15fe16140548a371506157c2b1809f078e0f2c9d484291c8a4ccc6c486cd02de113a1e3c0df019e00b42c2855f078e05bc9d48a370abe158c1e584291b064d1402193d7280635021e3c683078e037a04fc0a101be033c0168aff0b0a02a451b8a8302f2267c04f8683078f20bc8de409f813e3912050c0df15fe16140548a371506157c9f883c727d225bc6ff809f2752391204fc21701be05e4067802d0b0a010c99986cd005a1afc36c855f0aca158c40583cb00fa10a404f80a10012093408a81e3122925be06f8585015228dc9f883c727d22bfc2a68dfb042e25ba584c99f0b0925be06f81790b0a02a451b80cf284225bc4cf8e4292df0214016855f0ac64ccc3668ab1013d0f1e06f80cf005a2bfc2c280a9146e157c2b183cb275210a4a10808502de027c36683c7266639142a68e42878f0f1c10b941e815316144b780a883df085410682131b8e0bcc703400b801607ba4afc22b2319113e04f80851b1102a62c2855f0ac6173c05485d7089e0f2a37fcd0505e6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bc038812f0ef204bc945831303a60d8420a822d01f6204a097c22d0d1e0c4c20a866903d2155c07d865123be1f9c3f287a9093213d43e58483090a121c0e8928b11b6237c01a803b0b7614fc46b812f24321da20e8c313082a1944116866903d2155c34791df0fca126427a87cb090e12140e984d301f6093400b806f1116224414b824306f60adc14e81fd03a21c64446923d01f113d620a831703d20c4c11691df0fca1ddc3f387a90d1e19a40e9855709a6194401a803b0c560afc18685bb26ee223224cc41503d20c4c11691df0fca1e5c347866903a6155c26986510d0e489434494c90b2e12643e582bf09ea0c3444f92cd112113d6036806f065e126e00783912ad5126601b803b0936126479f83911e8d134e876835d06360b04a9f41e983a608b418984150ca219a4347806d007601bc27a87e50f2e141419781e9121a231444e831b06ba0b9c34441e9807200ec0f484d285cf1cac18d82c126f20b9c24e8df683d313d43f2879706261054328822d0cd2165c34381e90a4e0c6c2d688c88a4f14140f485ad113d141620a803900764a2c28285258be24cea282c90d118a044447344f58626074c2f692a1082907a618981d30bda105432892410626074c2f684150ca244fc116841522de0dbc035806f00da01c42be911d03d213d448688c5056e044414e824311cd13d601c803b0b2e134e2f8857883d31f9c3d981e883a7105411684d3109a074c46c80fb1169134e189841509ea4a2c0e988430ffa4a243f2872b09a6211227ac4f523aa211a27ac22d082a03ec8ea8844882b10548ea8856882b0c4c465841506c220b220ac22d0cea0c4c487865b082a114447743138626550c480431392262594214806d00de0c4c945832f052601b4038850b0a6255ca172c8f301f62332152c31b05820b92095c03f025507a6116919322de1f143e7853306de0f340f482a488e311b42ba418185820c6c0c0443f8be215ea1fdc25320510f467938ea902e63e2a0e9c36703a50f2e2f5921487933ca4a878f8c845b08b410243c79cfe3c8c0b78f16872705147a042a58186520c1524313919a044447942ef8bca17b442842b38ca24e6214bc8b9112a0c6c4994293919a228c18d8964845b23444b68917251622a418d82c106f6195412188a9100e0d1c1a6836712e2216c2f68754840b234448b896d022223da0f5c5570f7a1c4412b41d58cbe482a0e9c2b329c1057e0af85f302be3dec2f881d3040a3df40208f6f03d6057c2f8901b1ed60754747842d109623f4128856b1ee2181c7c1420580823dbc0f5815f0be2406c7b581d51d1e3dec1fe860d0c0a0c4c7b88f831ef209442b5885283d717d40af41d582be17d401e94331dc1074e7bc83fb0625057e01e8ee100823dbc7bd8d6b1ad2074ca1781c103f23dec0208f6f02be162c01e8ee108ae086c30b415f9ef601047b781d31ad600f47708d6902be50ba0e9c03d1dc201047b78f7b1ad635a414c942e836f0a1415541ada57a07e20d5d2f7001e50fa076c13927bd031692e89e0817b19d44e040a98bce4a5a029c531128214aa008c055002235440298d5f01b20e7c6aa405380a618ec32386490c6602a4220852d0a86149a054cd650023014c0548011275a1104a1980bd0229004600880c502b202a420481ad0c76191c282839f022a115c0c584e4818b06b40d580a90022014c324855f0aca18cc9e98583036e396c7238a87018a099c30982f91cd24f940768c6c818b00440d681b7035602a402980c5022a173c2ec8275006a192431981d305f623720e9d44302a611dca4241b7872e00420d6c0a900a6191c22093230a5906ae1ce8010822b37ac0658d2e815302a405ec39f002102a6054801100a600d456a80bc8153004402980c50c9218cc0548115003e44849f2938300a600440548115018a007c2e785d7013e0ecc05584490abe159413380bd0c76191c32486330a56062c293411582a619242af85650c66015c08f80bd04ce0e4c17c40a98022014c0548057073202f6a038d25019a3792054c2f30022014c06285d9003e0e3c1cc87d68023014c02a86470bb219242af8565015235bc07a80111b4a033406c8d1f1b2e10fc02b943304ce08b4083824d069204549de8d9d1332167c5a083591351004602a8d6f01ea014c0d580551ade014c2af856500ae347c06580891b2e099c3098d93117a074c04f80551b460e8c6d8804d006636540db80108153014c02a809f0766157c2b280bd035a015c68f80cb1b2e099c309840b0c2602a40e9c455033106b605e805500a606ae00f827d1b5502f602a8d6f01ea014c32386490abe15946d280cd01b2347c6cb843f00ae50cc133822d020e093405e811580aa364c21f8d950c9218cc16b82f925fe1c0c0e983871b3d02f69de859f13322d1a054c55f0ac215946738197052628ba02bc0350aca158c2d3405380a6034405480bd27a6160c08a8de31aaa03446f484b3013e0e8c02b8d74822b02f405493d30b06014c02a809f0766157c2b08613022a22f41cc8d511b5236c45178da3096632b448e82f312d2284208ac0bd0c2602a49e9858300aa22f408a839f1b3615846d48db1145e1a0c5f14115917a0e7c2cf40ed813e157c4b0849d0f8e35349f3856b195d02f605e80528153014c05480bd81a601546d280d1073e3792054c0bd00a6) (ReplayFast.packedGroup 6 0x179ca6641fb81e207ea036c42300d900961ff8024867312441e14337801e49ca17cc00f05f10bfe00782fe85f7003c17d415f807e057a197c69109710c8e20b9520863f17cc1e243138cba5292186c033245908a629b924281d3004c206822901d10bf617a894285df084c9ce42e786c20d744df42e58d6e43a416193590b7e0ce216dc31f24090b0633192f2852f19f4a814293828e051434442058fde4dcc2c941fb82ea50620f5c00f05f9043601780d5021907a600988ea83c303244ad41d982ae55120e9c0130cfa0f842ca86f50ada07dc8ba91f7026213920d5c15703550746a22812c837f0a1c142905682533c0477d82831e1103e6160831b03a1030609e813b211d005e0b7801680e304f4094406d848a030404b406b9de23f841428fea80a3004c02391c48073033405b4025899a4bbc01283e2806f0c24a0b4035a1663b2c21690aa8057003c1c3826905f608840df81e2802f00b4067945c8027005c00982bf09360c32009c01311a200dc038802b06ae00d2015c035006e00ac038835900da1ff201ac037006a01c48ef87df22161624035403783b2004c47b402b83b2004c47b8017007200dc134836b069a01c401a802b00a203e400991e9110501460288338807747948d68588806b076401a803b002e239c01c8524806b005c01a8039062607ac0388017007200ec0f481d3267621441ab88c50b1245043f58947286201c20e9c1eb00e2005c00781e110a2074c422884910ae07ec1ac87fc83f716248cc90dc83c307a4038835703d607ec2c491410fd61a6c32881e1128d07ee2f888c483d7005c07c80390076149443941e980e2005c01c803b0bc64cec17741e1807200ec292801683b3126400b4071802625c2037cef7050a3fa2036c03500720e441cd8272802f076400b834d002601b41b3897112da234442d883b16ca245c2f682c106360782036c013040901ae00980f91105005e009896d006a00e43e1801303b2216c009897106ba03e4441806d00d6005c01c806f00e207e4468832f063640b482381cf03da254414b895c83b3004c45441d18cc24ae2015c0f9046a08cc420401383a2004c07c8037006a005c03781d9005607ac0f488a3052620d416d8251039e252c14b891303f6044c73e8283070a3a0216dc0130526074441a8385072e3ad41bb88cc8527004c0f5802b03b201b401a807112ca0a4c12889130a161f1c7624293802607ac0f4806d007201bc1978293205907ae00981d9006e00e41a6896503d6228c00790f905c907ae00981ea805700ac1a68013006e00e416d88a3001e43e446688f301f6259216dc013005607640f5c2d70f1900ae0e881d90462004c0f4802b12960a5c0f5895684af0b0c99341eb8026259433488a30c022334149837705821cba015c01303d2228c0e881d90462180434785e9039e095c0f587130eb6438c2ad83f305b6004c3fd8037006a00ac01c8391072e0e544b290251fb23cb475885a50646033c0bc918885b7103c01a80390076409c75986150c1610ac226890083d307440ec82310c02004c24c88cd271223ca0ecc1d9002600d401c87c310b10766009885912ca004c01a803903b21eec47941d98cd20d340e88013264e0b0c1b588a283a303e4009887a80c30d4c00cc37509a5005633982e6802713d42f581d101f20b6c00984f7111e243c435884d06ba19a4300923b06ee22d2009c2db09ea10a407c8013093200540f48840802b0b6c27a8429002612642f58601002a2144473823106ae120a00ac4f50852004c24c83370cb2560400a83611025005632c958123be1f7c86b9177115d004e0308015002600640ec42db849a0b6c01d926f066d0b6e01a803905b60d343e142db83a213dc16d8601082a13d42f5923b0cd219d446544f78cba223a16dc41509ea03e442e865d0bea17ac01a80390f760ae48d2886504ee0b0c11782da882b074420a44f583a2550c47d441581f200d401c886b06ea1eec46c433781f2126419b834d06d61054177884123ce134e11a864e866f00d401c87c3066e2112241c37509ed07a6439886510be19640f442e78a721a9a0e8c2e703a10a5e2f8848283a303e401a803910be232c300866903a2452c1ba88af0f761264422888906ba43b43f387152a8622cc07c885f046201bc00b81f9006e00d44068297013653641418e7c83a300d401d87f10d6e48bc0e8447186ea4b12173c0f90cea1a3c238887701f6219407c88770cb601b401a8039007601bc3dd884109320cbc42e90ed06ba0c6c3f282e72509126601b8039001e0d9487c4483807200ec3a0447188e245dc3f886b7245e00d401d84830b762232241c65b254a0cda238d1770fe243a41bb8675258a1fc435b90ed006a00e423888ef0f76215a238c7f30f2e196c18d87c70d110cde0078037006a00e419b80fb082a43e43e18846882b0dac1b28846866f00d401c885706270dac3e14297901a044c444418187760602116cf2b1eb215347ae41e98cea25220e9c039007617dc2bd4181a1da471c871412f88e2153a07cc22d0626105432881d303d203e445a80fb11b24a2c0c0888e81f307a418981d3082a04bc14b88af25c21f9c07c9543116503e63d4833701f2486445b8597259a232214bc12f03d2074c189803500764a2c44481cf097607462dd88b2825f074c189806d00d6)) (q (ReplayFast.packedGroup 6 0x17242d5c52b1c6505363218639029a056426f438f8b5636140c18d610312389c72a86950bb645ec2e486b10666384c1c78bcf02c227521c7c309071d1ac672a85c91ac21a543218697173a204c1878309075a37540ff8dfc8b931a5434b85370b922e441bb8ae28b930dcc1ba8ad0871f0e3c6fe45ab8bb6119a2c7c5cf0bae11322c3cea902ee3e2a2bacead1f1e05dc80342ed801e0bb43264413841a40c21e3c3c708260854103904e88270f1c81f820b20c50f1e1048217042641121d3c2df05c640ba1b1ce0b0612356a18cc2172a210c46309840d0b190b3614a8127843607e2006c20f06124ec439987350dc21c140068126858f2d2c5b78375157d04de0ba8b5106661b7c3a58362806f04dc184803705535114192428da51a00a20e9c12f02fa1cf20dcc17502ee39ea097ce97078d03de14282c6818b14dc505408b859a279416689df01160b34325812f1382279c0e987f10d6e03142e489790bda4d4c4ec408b859a27044f389930826278404585970b5a0c643b4408b859a104c4f08637059e279c325812f1382074c3fa89930be21d5430087f30e5a1ecc38d86750d1a204440a863f057e163c94a94690ed225e40e4855903da47942c385ed046206e486f831506220a3414783ed074e484409d82a9011616ac35a86b10ca203da209c2cd0c9604bc4e089e70826074e3d389e70a6e4c8c4ee412f859a21244f18849059a0dbc40b89c113ce0ddc4c9857512f2277c4f2812f0f5e276c3f581d30ca2278a2bac36b0ae9074e29b8817254a1f7c86b81d30e991ebe42482cd1382279c4f283771326277c09789db102e1eba38ec71d254904be328871713ba13bc29c8675249e04ba2bac2cf05a2192432285f5295e15d4471484990920dcc51e81111411212e09981969093272c4e989d506ea264442489c3109627243259322909714dc8a69193139e2d0c0ee8977138e0d5c3a0484993aa0dd44c889d3101e0b3c16882cd0c96192432285750be64aec2f08977048a0d5c2f680290d3e1f7c86b93230fd614dc8c989cf08f2030c1ee84648f5f15042f444238f5e108a331c66325b511be88590d705920dcc2374319a52645da038c0f507ea0c643e38070908f050c0a381491e4119561fb84728a3b121c32a851c908b153c37f8550908719ec4ea47a9a01e3d440b68fbe8f431e843d44841938627e41b989d690770dc44ea47fd905a1ff454b4835941a14ec50c482f961e14ec58d46a1846a1a82416c82d0a6e14e4545482d953e14d454a46718cea19c43398bbc8f531ea453e4813982614d460f480d86ea4d52405c049043e01fa403c0c324450bbe0a282ee8db33d4c84c8ecd02fe1b623fec53b15191f863f085370a722d9a3f0cb710a762da21fdcb7f16ee14d45b74255a0d20fec12782551d790fee1fd8eb68db33d4c84c903b0db21f823fdc37713251fae51189dd06e627223f0c2e312e91f6e12a87d98ad6109a3e7c407168113de27b8ef904a239d23e5c0c3275d1ea6521837714bd1e863d087a88f8b1f146148bd906e22cba3e2c7c515ca0ddc5c947c586ea0dcc56947bd82c244123ddc1a30aa11ee629b89c88f6f15ac1f985aa8f5329bc1b88a4c8f430dd41b98a408c9f43a48b081612946145c2e5864e8c3b16f430e8514884f1e8453b837d084d1e863d08aae894f19741a984a68f4329a407d8aaa84af0d4412b4793a06a41f41708f44884f2ab4550842715321e4c5554427884e2aaa3c9ca69155e03ec53b85370ca21c5c547924914ae2614944835f0fca1af43cb91930d6648f4554442794d22abc07d8a7710aa1e4a19ec23506ea0cf2212c425084d1e4e2a186068f23069ca15478d9e9a0b8481c478b863619bc3444779890e10441dd85c714021d6c3d585470ece10ba3adc3bb2412171a3aad16703f11d46799838d1e3d1c4e80d8713223d1d062f5936b24191cbe3b687de8e3314e429b8ca08e2716b4ac9470f8a7214ec6614407880e0dcc1bb8abc827b0be416781f880e304f428091c300e11c1e33485370d4d1c0e2a9816f2a010b961a982e48dff035c3448685052649822e0c5c30b82566a30cc6cd0a6e4912269c6190c46134a37cc5370d9a1aac356879125ad0b1e10382c68deb055ca2646eb86ea4baa366c5370fee4b643f486cc8db33b3412a903a867718ac19d46cd8d561ab43d386190b7244fc5f3451d89e61472218c5eb06c210c487346a1a41a0584a4f468b836a06cc03f46878d221f6220cc419076103b618580ec8cb302b4057801f259d193e315833e886b04ec18484348027004c3db44278026109a309c0130d1511a600984688c1b004c95943df80260f7a303c01312e5077e00981de892f004c24b4605802647e22fbc0132a3117a6009915e8bc7004ca4045a780264d722d2c013260d167e00991f68b0b004c8fd4583802643522bec01322e915d6009915a8ab7004c3ed4527802644c2292c013224d00a6009802880ff004c03f45058c02126227bc253049e39c227ac96306ee0dd45cc444b8bca194c92e844b22e5134e901851681d7004c20480ea897304ec09344a587ea1e4a0dbc0cb036d03b607a80ec8937010c544405b81fe016a24cc6730f71124629b88be890717d43c541d38a8a074a215c6430355108e34b917c875718041d544158cbe12921f1c5e711c10f162f38b288787) (ReplayFast.packedGroup 6 0xd744d5443993ca10e451d4953a16e42cc2a6900e83874d9c0e149519ed2405c259901e874b0e9463a88a989de13a464c40c1915203047b4494ba14640142a490a68f6f428c802854d213d1206240894b0a92152c8624481a03e40842a3901c88ff120423f807e842308443db494d8a9a3b424a5d0c70a9a432a4a4c6952301228e45f8fcf1e22228c7bf48bf828e15347e687e11e1d1c6638c8cbd0a6a22fa47bc8f7184d01862f58060928f3d4c84382e12075243e4878a3c9287152c85d49418bb219248a94933967e46ac61e4467a86602b49d6809108cd2496a01817892433f9407b8ef4915b22b450f491d81f62722248ca3b13ea28f450f84f50921245e7a88fbf02e63b2a21cc439147d23de47b8ce482f305e47958ead02e63e3a48ac91505060a1c77149159dce0a147cc417982f23c740b78e8682f305e40b68e9e921f243c504491386fa066a487c9e702222752209c2130825182630485e0921b10342048616920324047f880d11d55240606a80cf1d7523f6667894d19a523ee04f83f307ce392a132c55f0b9e159413284fb0c2d23de07d8bd691e70b3c168824b0c19187634f861d0d3923bea6e846291d717ac00c48e787b608da0c0cbed14e6305c0c08b4c91c70a1c55948e1a1d61baa46fc98d137e27e40c08a3491bb179421348db85a603fc62041c5838a00a246cd4330341235e568853715b52276877852a90af1e7c4ff402b870600aa252c54d0949213e0ff889c872704fc1c941b7840e06da14cc09305311d5e071884e8e7b215c3ab442b86d61cf220fc63d08550ce620f833887bf19f41ef41df801e077a2fbc00f0bed045e6a581171b592346021803d1e1918a60448628919b500c0cc48cb8d3e196cac748c9931225e407d8976918b1014a35405b85a6016c3d242ab819602dc8dd82aa8eaf175c23341d38eae074a460c309060e3db245fc71919a51bb620b86ec9173032406a8f008ffb1ff44168aa6916f431c76a842d218122d612887a085330a6489c44f589ea22d461d837117d122d627a8b3c91672b3441f407584da449403a81e2906b317462a853b1899045e0b68d8c818b03145168117142d031641a8117018922be8538fd502e24082456c9c901f6277243dc8ad10f63ca40b88f1a90f722b40bd887a915b3d2c802816d1f6d22a60a281391ee5228e09c87e0913f387c0b88d8c913b4cac10082cf05f1047ead29249023d225676b8e7702e63baa448c02103821f5a447d0fd24b20d1a427d3db268d2126613835116f900de42780368f5f1ebc78c888f1f111ebe3d7888f02de3a0a3d7c8491e491cce39987ae9113178c17f4873838207e23e7c41708c91cce4398f3705ba3cb238dc36b0f9d0f260b981751d8d06fe399871a820f18fc08341b983720f22094c1bf02522224835485f9e0e05c4775441d827603da04bc41d012d217642e885f1d8e05bc7db485f82e2217a447c16d02f23a62446c5cf0bae1122146d37f2b4a0a32445c43520cd22261459040910708ec2ad487b82ea3e3243bc5e305f521ce3d782e305be40923e7c2fb04d2192413740f7861603da36ec03f0db91d5616781ea83a71d543e790250422418a0dcd1ed1e3605bc742412f83a604bc0dc8e911e2921ae1a8835f1735219603e933890bf05f474e485da00a3aac0bb8f8c90b726d4515835313bd216651d89e306a626ea0dfc1bf0251215e262892a8d8b0514362427b8b9e176413d426b9d4e05dc7c4425f84be09ac2f048558b9e176413c48538dda02aa428cf4902da3eca426c5d324f1211e80e88471f9921260b98ea6908f05b47ab48178afa11923d7d02720c20b8479c426f84de51922fcc5f9265a1eba36ec0430db91d563e78754902b102c4f584269023027c1398d091bc237c43ed8db487ff0ffc8e747f586120c3c82547e181121ac2399c0d50e651c6e39980d90e351f3e10a820d04261d5c81947558eae1d523d7c5650c991d5e10193ab078d1d56107821720551d2e01f874a8e9b152c2a690768e9700f476d4119805e04622d5c2170b550e4e42383928e7b076c195826888d715f42354735808a036c03f4733a62e3bbc77f472d881a142238dc0cb1de51c1633e911e8dbf43242a690cc8dbb00f476e46b584a21f62358d1d1235e254a2d5c3f9281d10d607a8434864f17cc460414d8d2a0534193852b1b590ef61848bce822f14e429a8a22800f04fc99f81170dba001c3ab83bc864f1a54193852b1ccd0c9e34a852b064d0fee3f083fa871f054428443278a9639420a6c14d0bb60e7c193840108c50c9e2e88616829b16ac1c786b11cc205341cf838d073a0e5c7108e051bde084c06c83f50bb6119c70281491c6e1a5c0c18d8f02be35ac1998309171e22b427783268b570e5c1c686b1071e176c2a38e2d1c3206cc0da846308ce45ec02581830b5601fa358c6b10ba21034a3946b1829a4cd22e4c18308cd16ae2e486b486c709543d0414d8bb6119c0c486950b56176c929846307aa190c31c870b08ce03740a6807f22f6060c0c486b10d6a1b7c1ce839706c637d236fc6950d2e2f3c5ce83971afa275235ac6b50666353c36f8beb06b2275236fc309073a35e235ac34d0c8a1a5c1ce893d14521f3c53e81db05f11ac6321863909be139c0d186970d6238dc2a88d8f0f320e5c86b8e2123260ccc3b446b18d2a))) (q (q (ReplayFast.packedGroup 6 0x1a4c1814629891222ea290c0530a4116e60cb8459033516d69b692e48b671704882458fa4361ba2284c157121a14220cfc37f033d160e2a1852a89db150c29644b9919e36aa259d3f71b39126e1ba88e10f99124608988ca88fb18fc081447b8b721a7a031c74500c511ce3c69080867b555c875833c883b032c20e428b850e0a2c821446183ea0a8a22fd4dd08c9111e66281611851110e1a5836c83f700bc93881fa8807027c1d9858e8217042c2798a4885db215417682728217042c64b40d581aa100a209cc0109de2fda201cc3f09e6313a1f5c3eb09e613a45b543eb96be13bc5b043938b6a16cc03f42ad8806532a0f4c0891101031e0f480cb018e3a4a0f4cee501a239ba0f0c441029a111a0b4c5d50c2d0436078816916a1035627784e9188d032634a8421110652b2059c3090971000600080b31282016a059c0011cb636ac0a38055279a152473284591a5e362c11387e08003000405980c90f3e0432064c583019102ce06480b3000245fc4578a2d13961dfc1bb837d2175033606682ad01a906fe2f482fa832720bc597410d98d6322429d8c7681ef05847db40c98002016a059c001019202cc8bf837d249203dca19819103d22174516899d06ee272a07bc197271e21ec51580d5037d02ce059943310ba28b44ef8191018604340f440b381da02ca064c001222603240c88b430f8a07a2064c00101ee064c0f082d716864e3c3e2887b1e12403c7df8f5101921e520f0d11104be21ec7a58fb7214640147839097145a277c0a1837503c10b36a0182fa81ef000407b80b39f6e428c8028f07028e032405981ae81ef150c0cb836f00020b3407b8359181230a460a875305a503de07b8ce4859b0b4c5158a2d141a1d4c50c42ad819a0d7c1b08a5481db03b4156836106b229d2156caa506aa309a12fc85b1092216c1ac835f169d06fe8519005028e401478380c9037d07a622c819508c242cc7df90b71eee42b42598070837f3edc78387e1200906c64ca8c5a821b0dd44ce40f7998632a46138bd702c206c2076ca2b28f2260a070c39b05f103564da835d130503365528a2b06b62df202ec4e91425016650284ef13f5002607380092759000602c84810c2a01640009101090201741c4814f271e067443d80e108ae03140f490c312de3f5481090cb1ebe433c02183eb028e0854086405d8742063c9c7887b018a25bc7ea90211e26022406a83930d610166000819100b203b41cd938f01821edc43d805d1f1a40747fe8f290112033436d81fa80bb032402e88bf01123f3a076c61500b102de46f8a3e80bb032435888bf028a423a02cc001032606449c7887b01da1edc4a9930f037e030414380b70da61b548d787250ede1bdc07b82af0852016402e84730352407207bc163261e0abc1568215049a253436f86032a3d03b6000910103260e849c7887b032211e40a7847b08fa149c09982a3025256942488993134e03ec4c840c192e63c42000c00101820e2c0cd40c1800203040cb845908be058c12f885d000203040cb846101ee03b212fc25f2865058e6d686dd1ca103de15c832281db000488080c1032e11644a987b708c2058c29980ed2696444c1a292490efe0b3431f886b0c020ddc2ca86711392274c8a689c281db0ae44c240c187160002004d25908850006000819b0002252c880838912de244c1bf8009115e25c438c4009818203147ea902121963e0484980d501ea03b40d4905f0dee1bf499586e1207a4f64276932e800300041d081970176002443d885d02aa1b34a214009a20200041d0819708b202ec22f89530f6e11840b1853300121b342f98323065a44d442c87eb087225743a988e880130c5ca21894d133e444ca4388410fd613d421c85970e9223b43289374800306541bf80010f6e4c3c0df83890c520304004932b082603dc7c6901d203e3bd47ee9315006246bc3a5949481ef05c47e7854d1f9900260048f6912423ff2004c85f02e203da000c19508aa000442e83890011000623c800081ef3eb47b28fa301ee3e6a004c0c100123e3480f8ffd1dea3fc44a890170426032c98a881d09361b42000c455032a0dbc299838901ce1abc000889f913e36b236ec54d1cb91b36193895f02c918a606088a31f1a407480f8f691ffa3bd41fa821301ee4c547f286d1265652440188fdc801322e40d486f7235e1b844e386b1262a00247e78fc7285a3d92000c0c108da183c0008f8d203e154c7b48ffd1dea254481186b90c521a0c3668cba80031b7445c81a90dee1bec8d786e1138e1ac498a80011f5a3f3c9d98fd6938f3bac7888edf1e1a03d4a16499f92fe262c4c0898923e625ea4b8c35912e126165518439092223a445686510e2d25ce787854d1de925c69a8881292df41e483a85491fe10d3e4f289bd069e262a4b6c8e9142525ae4bc837312ed25963398675138d21ae51f82e713190f961f2886b12ca0dd455d4969927a2d5c1ac8b8a92cb21ac5a046718ce21a9a4a6d30f12ca094c4a68eaa92cb3b4c129930d1fdd1b7e36f9022861f3e04187905e8b5705242d5496392c613cc2748b1492c72c1c2778afc86f719c4355424384860deca3b4961a86e4e124aec93d137d237e46f8a0887fb100c1fe83b091bb17b446e495b8bc250dc0e5429f83ee0a7a24ac49519ed25661b08a4e86af0d5c464495786ae) (ReplayFast.packedGroup 6 0x1ae449c893b10890afe244832f057e0d1219ac2e70c42165c1818657063a1f543ba86b705821a7464d430399ee2adc87687e50eee0b0464c42cb89120b0c0b08302836301840d842c7906a4f120d8c233019a14b41738503115206c41cb8385203e1b74769816f1f9d08ce06685430b9208cc45482578a060b9c1b68467067611e4a5f8625073e4272119c0cd05ce150c2e4836d0363140c29888a9214503261ad82330586058439f833e80c30b2c06682b9168601840b28597093203240d882c70b7614dc19a86690b82095c0b0929d162d0cd66078cb9162a0b0c1ba9118836317d4339840f03620cd45ba8b550a0a2b2219ac5390ce61d4c32883350b6a1bac560440f8a7219cc1f58657063a1f543e9916121ae1a9c2e183ab0f5a12fa1f5c5390ce6103c32e87171836095c59040c981921dfc39283eb16962afc3548b5e87d74a243f287df0f2e442c1f586690d0a44ec4b1825708250fae60784711629032623c8543274e02fc28187450a7218641f580c88c3314e42a18479274e02fc3a285eb09de032672f80c88bd714e4339840f251220bc3f28b070eee0b0224cc94122d501865a182b9019a07c48898499058e16ec03085370cd217041a8825702c22c5c0c98af08b832b8460886010c5d12662fa86730b8206c42da85eb16ea126456445eb8ea60d645ac88eb158106c65a981b102c22dca2e0c5390ce61a3c2f58657075612fc38c84890c0217041618aec8bd714e4339840f0d3619743008717164101866078cb9189e018458a45b58a7219cc5aa8abd0ca2180419a86a68a7714ec576433589de1fcc3fb87970d720c7419a854e8757195c27785390ce64a2492787e50a9e1e5c236952506390b2e06682b91686444c4b482cb02ca165c1d58555197a2dbc6098b191946187c944455592d215545c58b8925ca19b4277865126d915564b485550586134c33684ef0cae1a143ea86b70d3a334c29a864e89a7334467b930b091214d40b0869d09a60cba2aacc3b187a19b427786570b690eae3a280810a86252411f80c88597444c4b48b43075632f45b78c5318262c6439285eb058608d4165816103e2328a1d5c0cd222625a45a182b903e218a41d58b770e822d721d5c0cd12d21ec4314852d251219743f287e90f2e1ae41d584ef063a165ca43846d0a9e1554299881303460c4c1b785b90f3e06721d5cc650d4230ea163c3fb16ce2d2c55f82c702c20eac30c44f38a6e13cc24392b72a0a263a2ddcc07161a16ec64f469b8ce61a6c12b87bd16411a6e34d8c1a83632d4c5c38ac706b206c2207c40f18711a86161835119a21a8459e4629987a33dc3148cd290831804283483582de15423bfc5fb0a861a5420b8b6d162e24a46088257196a44cc3bf8882905f19cc29c86010d4e1fc435b87f30eee095c1609289180511ee23d87c0903b026c4ca87fd8c02292a3f5cc5701362a7236ed2f10db91f8614282aa8e3319cc25f89950f7a2fca14fc719053d1b4e3db86d316a91ede1ad835106be29ea25fc4bf18391bf661e8ab9058608cc0b0833f233a4f1236dc52b2b4e1b6a173c6fd05ce0d7c52e460786fa14b436e878d122517261be860686070c0c9e24279830e17220f0c5fb03c209e23d8cb3f164a1d0457d47a5a0ce1074829479fa8861e3688881b88eff02fca3847719fe23e8c0b78eba8edf3ff4a798f428e972a4c4ca8a8088cf50cc8f584668d0f15642ff86868e4b194432e8b6a8e1f29743878b888e330d7c1b08a508e1f194431846fd97160d6c55c46df86c20d7c529411399a631fc98881128dbb02b40579433003e01cc425429f96da0d6c549415d99720574639424184820a7a36dc7b11e951b568d489328da70d441aa8a5a8ce3333c3b88cd28c53058465e8c67171619b42448629127a19c224cc16106ea1804334825709322db2282c37502c21412368c6510d09053e0a781028d3726545f8462b8cb61944600461f8fbe0b0c0b0910b2af5126e328866d0586126c94445bb8cd2095a2c4cb4701f62e1a219c433192d14ee56c80fb1675146613b836c8a2f02c409281a089d70dcc33a82c906b20ee225fcb7504ae2c8a24dc7df0f121f94346848911350ee623794990771103e5c38b3b06a2126a089c11309d6232a1e5c35f06b22d3219dc5bb21b208da177d10b0f120bbc0b0833b29f10cf634d87df0f12058428c85170b9618ac16542ef963616245e241b186ea0cf2066c857019a1e920c9c65d0795033602d872100b61b3436880cd032617cc0d882ef195217b420b8423161e180416d939f05a50bbe02d845100b61b3436881b1032619cc066837d0d2e0b6c17787df25f22cb466189410c02122491a8ea5081e1fcc3c0847928fe092425f84f18a56537a25fd43328a6065c2328125097d0bbe33990d70d4e180458d84890ed90b6e299852b297906c65528a97151a123452a419380b6114402d86cd0da2140c0c98ca916d23134587865d05b62ee20c9c6d3019a064c0d8860116362b0c596861f15e9064e29685330e1e14ec41a81930bda4be4496892f013608c43f384671da63b1c38a8391072e096c1698ec11d5613c417746d3954a2a5c54687fd14aa187c53f41b18ce61a9c0d887f119861adc97c46d1a226016a366c37d0d63150c303448d8cba1232303c8010c0d06c629d87c1036119c616186570607)) (q (ReplayFast.packedGroup 6 0x22421f5d3c904dd0f462a5854707a10fa644e806087b70e1422143d592d24c143b4835106b216221d5d013224636646cb8608874f1e6c3cc86b721ae1a741afd1a70daa24cc8bb8aec86070e2c1cf83950606066a138c26304e217821adc3d509b90cfe9a595a5067500be7a59067212e3c1c85190a91f6e00bc0a1803d01960a1c73c83f924fd0cf6400828d068e0f6ca41433b8052167c57443359c3e053412f40379e9641fc01b8f7483c33b1c0f08fb6865f41fc7a181751f590c868358f09210a3ddc20e905684af3efc807816f1d95030616980ff1212242c12b40398f52211c190901f1e52050c240819709aa211c46880c1050e00e4190c54d1eb605b47e740399e52407c01c802f299d0c6626584c285b7151c7f7425d84ba0b6a083c59f0b4a041c0144303a22204ba15fc6d30f6e0afa163d003058e3ed2180c45709c905060a081451e4d0b9e8a3932a85b7214480042d98a8a0182165d4131b390b1e0b78ec485833b0c7d9816f20010ad61d38f2f05ba3cf2159c17102fa3a6214fc1bb1121097612e817102f63c6212ecf8902ea3c9212dcf070f4a3dd212bc3f5060108ce1fa850083e315242a3900083c305cc7a541cf8956544a0d8c239056a07820b5c16b0dc5044e850854d200d03262198c028137195c3c5406182260184066829f036207c404d83fb14a22dac5b38b6d0cd219442f686cf067a18045a58451157d026e066811303e201840d8829f04ae08cc334809b05b6073c064825b182226b45fb425b819a044c030829f036207c412b82330cd2026c16d81cf0cae114412d8b170c021a9c3f987f10eee45842798c7284b719a44d686cf0c022bf20e7c4791942097428380c306fe0adc3e785fd02ca558c64e85ad2305026e066829f0362095c11986570cd2096c04d836d058216ec06485c0813714b4347837d08a21b7412e81cf18a22c5c04d84110bde18041188d170f7d073e94485ed0d9e4a7492787e70b8a18042fe87650e2a2bc458987030862536423681cf054e1894588425d99422104586425b8a5a0a7c299853708ce312c04d8ec706da0e5c30342339972327c119853708a21af458a86f906ee2efa12bc0cd105a2a445458a930cd24a743e081610c0229c42288a44846732e464f8c0f0cba17b429b833c83e301840f8854308ce10842e486950be611e48f5955b08060ceca5f85e1017e072c2d686250e1a15da0d8c29f019a2a5465e8b6f0bda06c41d28c750efa12420d8c0cd0a8617240f883a504ad044e06681130a7219cc03081b10466096c12e84ef05661b4c5ba84890eda1e642a88171220a18042288ac885671d4c36f425d970e0d8452c425b8466018408981b1019a14e4159825b06da09742c48b5484bb13bc29c86730ea6194497282c714a6225c449924f0fca0b042a8854f0f2e10a437f425b819a044c29c8061036208cc15984ef0ce611441638a5b114222945ba8ac909121804118876d0d4e200c4ca9235220a1c443cc87f3034e06942de816f0a9e1e0412e825b263a08341f48954858f14e4339875314a6210456042b38ce62e1c5b9847b09121cba119c061022606c406685390ce61a3c11984ef0cae0acc1af835b153a12243b687990fa61544344817105b216ca159c061058e0db408982330cae033427781b10a7219cc15984290be60b9c47e848905961db447a88f10f321f4c42242e78cae13bc29c86730ea64a2492783ab0fca1f7c2a8854f056e1e5c86b81a7034a1a1434486a70caa18043b5886d10de0c62159c65709de19cc29690a3221e02bc76382b30fd60b2c5f9809b14f50ace27785390ce61d4c15980c306fe0adc9d783aa858f1a5c03081130466195c06684ef036214e43398451058e10a42f9894105ce0c0c244876d0fa61a142cb816512c213c2181c935126e2c8c30086a70fe61fdc3cb86b910890b9e34b8417128217cc2f0824907564e1427842c786fa195c27785390ce61b7416384890ea61db438887990fa615442a786850d12069c0d283f706420b9c18188ff12062552181c81d132a17bc2e2860104b621f443c921c85cf1ff43a542c78a5a0df415987eb16463b2c1bb8bcc8567195c944924f0fce1f943ef85510a9e1c543cb90d7034e069434286890d4e0fdc19085c50c02291c579886d10de4874a6c423383620334159835b04660db41f5837f0582105caad82b708f217cc0b29563128a162c295845a85830dfc061852d1c3e387415b9067275e558ca8f938d2a3508ce159835b08a214e433982b3046612243b687730fbe0b049448c9685672a6c2468ab48467333c4208b208363033429c85430b920db40d882b309de08cc36982bf86b22562119c54304650ace2a185c9170e2d4c52c85ed06aa1a7c3ef846f168906c62a185c906da033429c87b7036213bc119c503214906c62a181f12ab617aa089c0610466033408983fb17161c3c5c488ab114e2ddc52e86510fca1fa433684ef091217b43c087970d720cbc159931d230a1a242a883ed060a04ec10b879082270334030823305ce06c415f85550b2e059415382b7060613bc08985350dfa126c9448a7d15de1f9c3ef87e90bda08c438a87890d720b1c12d411385ce2a7c66985ed02250c0e61d82c309a50afe066806104660b9c0d8842906fa0cd416d83030cda13bc32b86db25121f943f482bf0f2e) (ReplayFast.packedGroup 6 0x18ec32386410abe159431989070bf1046e0a28d3a814b28944198a2a802f0fbca1080172222114200ec0a3003a366c1098d96803b508411293c90ac215942b19403003a14c422880a5014e03d401481a902361bdc88f85250dc20b2a051c209040e377a009c3ef013e00cca2e84510026052c04680a30a4a104c8c444519abe15346b143fb80aa4fa43ca9420878f19240f583fb276d09ee13d809f0abe0f1a224c09f0766175c2e7844d13de03b44fe44439b8615346e0443d813e157c6868db90d6a388a068c0551b2e03446814433a84a340a218c09f0766173c2b28223291d107602a8da501b2365a177c2ef013d0b2e6e8942d1bad0836165893f041a36da175c2eb15f236a2209c043007a34aa1f7c09f07de0fc472644079a8a506a1fdc09f07661bc21f5c0cb1a3d0fa67328e4f0a9636aa1f3cde11aea05c46cb43e5a8861cf21ead45712550f1e6c98d9d1a061f6c6d84197832e15149c7432fa34e1b548d942eb8292051c6cd42cb927e377a155c041007e354a132c4b327ee35bc0ba8d3484af504c1658d0302ee35ba0ecc2f726564d942c6411d84ae3eea031c0090556018a037c2d301fe1b02031c58300c501ae0358ff50b563faa035c3c7243a01bc2d5806a803b0074032811c80c709942a2800910f6018c00081d9221e0c9c35742ab8d2a14ac44f40e781ce110435742998a060002148c57f12450996004826482ab055419588d484cb160c42e425f89f20ca212bcea102fa3e420e2c4f70f4100261cb800882d3500c25c41638b9e0cba08bc06900ce0eda057c309225d00262a28008801b4e3c0f540098012150c006938f052100361ca8009070a00bc2a1839106d6173c2b0856305ae02bc132861728ae24aca198583001902be2ec85610aca116423c82a10a5a08041558dea80130e5c00440ada6561d540fc4075882613a43e38c0e80130e9c0048075015a045c34a852b0d2a176c2e8802f05ea0bc41b2834d05ae14cc1c28395015e06441508479089207640b1825e815f0e541c280ae822f02b4004947e815f065ca19800c815b13b4056400d8ee2534c12b800d086102b61ca8385005e01d417a82f1074e196401782d70ee2534c12b800d280610c2006c13b086a3e3474e8f9504a2003203ac583074e002403a8117286602bc056801f00e60e140cb8545026501d62c181b8801300bc00483a70532496403985dd2866003ca1f8385032e03f426b813280130e9c14c802f001217742ea951f088a49640399433096e50dc1b2800f070a0e440cb807505a2071401c40758bba1754a8f84452866003c1ea81ea8073003c23e40098bba175414c84b7298e0e9c00485df2a3e112492c8073286650dc017836502d20e141c8943d0ede084c01c807503d500e60cb82d1026600e402d4075837a15cc03a42998b060e5401781b905d60bc41b283a7001e0b5c3b8838507ce2404a01825729a6065c21882990fea10d41f282831f350f9e2ee84c10baa14221f2c335055d0f562ef85dd0baa256c38982a28397072c3aa824a855f084c15791b706490f2e21e8530866b051419a432f89920cba1d3c36b005d0e4e1f7942a871f05dc757433f880e1f7219ac13b02923d9a197c90d071d0c0e9f68d031b3a05fc69a42f7843e21ca177c3e707e2391216ccec302de3eca11cc5f5090608e491f42c7858e161c0be81711d350aae6ec8d651a5e107470042918a5612e2091c123212d09e6a09881484c719bc1f241e99cda07a4744425f8f8a0b4c1fd87df21ae0bbc96c8c28805f00bc15c839f07160b640ce9433060507060e095368243162c4d24061a3fe0484039945a805f01841f490f1005d07c63fa88c11ee5048e83f90671e0e3b1c048c21311c5020e91b948680af08740d640378a762cfa017c06105b2015c1c68397005e00dc0c1833c806f0d1431f83470492200419f402f805e015c1cb838d073a0fa405580372222060c48b8f3b112a084c0f4888101063a7201bc3e900ae0e741cb802f01560e3416c8061095200dc13f8291057e419c7ba8ec7212e084c184813b01a2163c096403784c600dc0488ec7212e4cac3e188b5206d02ae83f8fad02ee3b02048c263006e429c7ba909720a60c2414188d70f8900de4b4825f03e20f2c29b90ba805f015c1c681b5006e060c21983e9006e444402b839d072e0cbc0c1838d036a0b640308263042647ac23380ab049a0084048856d2ad209e426682010c1e04a401782ab03e23c2201bc2d900ae0e344008397073a06d40d983e903422364a21812305ee00dc19742f78bea0e9c17b82390726405423f9486806f510c1f4806104c611e411b912d02ca105c1098335079a165c1f583d5006e425a1eac1f107a9098e83581f120cd015e16c83e900ae0df48898913033a50cc3c6405785b20fa4030844303360674098911110f606e41b680570372510c43d8263022f045ca3f444385b20fa41c2841910f644440cc9443064e11e40ec848100b510ce8cf9259054110c67b48e8d02de3d9220cc38d081f0e1442e43cb879623f2203c40f080e3a8a207c17102fa3a52203c1771f09071602384d109ae135420c81c50c990fee16992e511ed0d7e3e2835f0aa50f963358be483e313d40f883e4874f0a8c513943286bf1e641d384f521ae19441af41f18636101a089d09d03e2044a1f6d2372656)))) (q (q (q (ReplayFast.packedGroup 6 0x16641e9408180c2001c2b0855f00de4f3c6d58e5b0a92399422a8c6d160213bc0b48a0480d7001c2b0855f00de4f3c6d58e5b0a92399422a8e470086051c02a809f07e600cc31d8647002e035430a849d0f8e13846f58d49042208548888dc505ae019e179845a80c301840038e6880c3001c04f83b300c2183c44640618c1e001c9e788db07de15842af85631b56396c7278055028e0184a2b8401230612a450e94391bb2028c0604061800e027c16980ff1b56396c0a38e4700c213f43c1875d2891018616980ff000e321c04f855f19020ed46d58e5b028e391c1e7865322ae46e463b401d910a045c0258049008e001c2b08e691bb2391c580829080371d7c23a40178abe158462240138972001e0098007022e012c00d804500ce027c1d986490b9e159400b839d073e0e5c01782f9291e215413e892a8027001c009811700960124023863b0c8e157c2b0870b0e8e12b4493891b123e248c2cc8e6b145d004e00b80070036004c13e801c802f001c2af8561107220c4414882b002e194492e866b0b32139c9b6401d8012095a00bc885022e012c023855f0ac2207c4188829105616641a14013800e011405040078a22001c1cf80070c2a0204035801d002e001c2af8565014a03ac009826708dd004e2ec864906920be445e820b0572018413d8013089102961cd8006810300bc00e80070c92157c2b2825704ce0382035c06b0c2a001a035c007003a005c035839b051101ae04f83b31c7a01ac324855f0ac20bfc1cd941d101226d44de89bb136e26e4205859904b2015408d8d4d1b8e0464703406b8c92157c2b2802f0606099c17f401d872a001a00bc611000d004e00b8432800f001c29985d90c92158400981a3003a01ac052846d0a46061c1ce818d0692062c9e982a1019a154c3cc90d70102464c1bd876906be13d41998930814b173c30b806b8026183c110401d872e004e00385cf027204dc2af85cf0aca004c00e82eb0c2e115417780a501be168c068813f03ce078c80d82d704062c0c4d082eb013e00cc0ca918900d636a209fc09f0066157c10684511022093c21e40df8b9e185c04f80330766175c2ec8561049a215413a827d08820234209823901be04fc6cb8d1f01960eaa06fc561040653ec06f413f80aa027c01993d50d8637846ef8d751a4a1bec37340a58b9e004c09b801d0c2e115417782eb000e02942d18256814b027c019824d10aa09f404683e7082607bc89193d507d500760098137000e17642af85cf0ac20c5c179827506f2168c408843d027e109c00e898b1312261c4f8925c803b17642e782750abe027c1d98278802704dc003809f006619242af85650c1e0fbc20e814b05d6058c00984fb05f2083488884a303520aac8c4899880270bac20e855f0b2e215450781c9044a029400e855f0ac216dc200824d083a0fbc04f803300264ffc6cb41638ac2157c04f80330c92159401782f909f6089412685b708020f9c0b180432246084ca068d9a82c736046d1414b8c1e052c20184ec8297176400382f3026e157c2b094390802173c13a860f286624aa09bc0070b9e04dc09cc90d281104de00380090b9e04dc30b845505de0e4417581390b46034417582ef013e00cc1d985d90c92157c1ed82f508a208348c4881482730e442e78617013e00cc1d985d70bb218cc126836b2222074c00893d70756448ca1d8d54826f001c0048af70c1e0fbc1c8838505d6020409b8197286606442ec8649070a0d2c1c8820d05d6183c20e83ef013e00cc25188c9055646244f5413795ee0e44106860f083a027c019824d06d6444425182ab224646246cb4007800e04dc2e7890d0a8a4cd209bc007098a04dc47d814b013e0ecc324855f0b9e1594319822305f6074c30b816327ae04e40f381e510aa2194220853f0a59088e003814b026e131447d85cf02b6113c486816314064fac09c84312776088c15d41398022173c30b809f0066176432482ff04ea00bc2d1827b027246220d4c55f0ac226f44dd89b7137226a422580808297001c09b83910c76191c32486410b9e18cc0a5861702c606a422c85848297176432485cf03d60f6c13b87ed0c2d04de003840d24fa0eda003c00702ca14c2003c007026e19242af8561073a0bec01793c910ae50744d789bd1376052c4db41378c1e001c2ec86490abe158429884030692099442b8919026e0bec9e4943510b250744d789bd029709644dc41378c1e099442b83d51232101c2b0855f0aca50e403b840107121ed40a584fb2776093416b813707f635ba0a5c5d90b9e159413a87d72866007c40b4007800e14c41bc87ed072e0de422a82ef08da10a4004834d0a66027c01985d90c92101c0688391070a0d2c165814b04060864581829d0d7e1b2c170826d06bd0b8669f8d0f28b235fa165c5d90c92173c16540078a620e5c214800910ae183c1f7809f083a0f541c88341041a0f1ca1083fb0886001c170849d1bfd0f569f48d34844315842b1818b0a8a0f52105c221042e082c6e542219c0e08246ee40eb82ae19242af856525ee0be4133822101d611be20185308233083c08c445b813e00cc6d586c51c0109b604f803304d9093e891813f849e094c6824139827e04e46984451813e0ecc2af804310ea209a165c1eb0a3109b608d9188835309b42d1411b827e046a0a5c09f0766) (ReplayFast.packedGroup 6 0x124025838d1001012e0248045008e0662024c8250a6620fc024882b23261fc43a2854310361d244114049907e012c02485910b2a165c4598831052e18fc328880f103e0c743e9838121ae45dc04840198bda00640484035806a0eb40a89497259900d696694970926190c31a92cd22da087c33e950321de01cc0ad815703ae118c95687590afa07dc05686110376118c2e9857b0a5200bc095809110ae070405b809f006a10e40d4807b135a237400c8180806b18041be934b069a00d44bd89ed0d9e27da01ac035116e0ddc3dc41d78c1e4b320e8c54b05b506b62ae869c832317ec11d80ea82d70b241b882350d761cc41478517062901763e3805c82b300bc4dd406d823201b20a4c6ef282904f6017809080e312c42a3807082470744192402380460ebc42940ff9192263207bc54d212102d62a585492115002e8d78701001602d2040c2bf0101035610d813c80b70b4c07f805b17f603544ff405b8662016a076c00900c903a633492d9260244ea063c31b13a902464d38993132203ec4d14067859e0642032c063031a02440c581b5057201942a1852d1c3e0e74095812280cb018c0c680912abe019c1ac80650a8614b433881611f7d019e0178063031a0244aaf85f50572495c947818b034614cc0638037184e30f4197860125fa11b403385430a5a04a2063c02f00c60634048818b0a86151429682b92abe4a3c1ce80c702522bac5708aef0ea62b8a063c5f524ae06b4033884f202a11540ec40af80c60634048802f251e062c15c80ae8123018c1cf802f00c602440c6928f031602be2a18049054614b4094887110d203dc43f409180c60e740748063005e06340c3818b03ae4a3c07692f105ae0e7c0f18159005a05dc063816b0426094c15887230e6e02447de8f630292097ca48409181223ba476c8149015d05ae2988fa282b3078c0ac8e931d723a2c7398ebb0666022407a852d016614340b5415985ae078c0ac85311d95056610981e9086a04ec18480c702b239ba0f1c5310155075e03192f1031606341cf8543024714b40914159850e0aba074c06302b24bc4017818d251e061c0c581b5073a075c206872d101603a42a082a30a5a02ac094832104b600dc1b087a083af075c2a2886483af018c0ac83ff03161a2c204839f08bd04f6995813c83a725944218a1681ef0d6407b408181020d3a0d8c651272d06ae0d589a71076279a0d5c0a313820dd44c841a9857e02020cbc57d0b9a00a20c8c1d705f1039e9c782fa814b02944eb4007800e039a0b9c00711c900e6003803880c7001c0314169800e06c20b1c007063105560038270829f001c0a7414b800e265a0a3c00712c105060038608827f001c4794103800e040a09cc00704dd04de003841e826b001c0d5412b800e1aba08fc0070c19025600380948237001ca3f4119800e50da08bc00708a50456003942e81df001c9a740eb800e1782070ca0900f701ec50240df931a43b44df40d58e4200ba068c6510cb63262060c91d143d02964e180fb13e9028e1b987fa814314f423a409f8cd219d44e8408386ca0cda040c95712f20d4c4ba407b938a03ec4ec406f85be3d3a035c65b0ca22812034c1552779019e093808280cb0cc436a406182da1e52009c07b0025017e334826280ab05240a04033886e0ab200ec37d023d005e32f8778802701f418840118cbe1d6a003c0070026056428594970812266a003c011000e027c1d983268023001c72d8013013e00cc02a8e69002e4f94a0182d70022359401f85ab0039005e0038e69013e396c0098d49093a005c68c839d27ba017c5024017800e39a472d809f1a92127400b81430ac2157c03783f1002600cca2191571b1634bc01e80610c2a0e746f5811527ba380410a8c9718f607ec3a084fe80c3004c97885cf03e501560038e5b013e015468c80611a92500c4a0805b00ce019406a40678c76191c2a284de80c3001c02a8d19013e0184032c42d0c1e393a030c0071cb6027c24e80551a3227a402fc1731b15015604f80071cb60fc4009803325e2510c3ab824d057234bc08a8d491bd600f40a19123042600761ce8e008027004c03280690a160072009c0071b56015402f809f0766140ca1e927d09520184035807f081222342b0855f000e49f44b38e6900de0fa4727809f0026019c372842d07ca3462035c09f000e259c73483f3006615842b2813502ae056c0a88d491c023594077821702560c2c44340138ac2157c003927d12ce39a4037943d00d6004c033946307d101ae04f855f010227d2033c007014236aa030c05f00ce15842af800724fa259c734806f287a36ac030801328c602841f44067800e017c93e89671cd215842af809f07e60ecc31d86470c8218cc6488c8b113216742fc82d71222001c6d58055140a019c00940618abe1584637405f813e001c02f84290ac2157c030806f279e36ac72d8055028e152473284551c8e01ac274849d0f8e3524050940327a6284a050c0070012089a035c007013e0c3430a82151bd5017e030805f00d502061dd8a3080bf001c2b0855f00c201bc9e78dab1cb615247328455013e18ec323805f09d212743e383bb1a9255b4657405f813e001c2b0855f00c201bc9e78dab1cb6152473284551c8e0e8c021814700aa0fcc01986151bd6085402f87610e9e0f0404084a909fe)) (q (ReplayFast.packedGroup 6 0x14dc7c0839f073a02da034d443011a036c03440998306500c43d4023807e0004a21808d01b6008c034c87b0b721a940fd86ec80470ccc0ba80a9005e00fca19800125ea510c2fd818b0046033403480c724ae02641cc80d4818f50cc97a818b004601a400780c701de204c7af40c78c7e030c28f4069973a204c18740238316008c11b94428047062c22b800f011a036c01181a902c650cca218417032201a408340238752008a054c02f007e50cc00092f5288617ec06d86390c861a546c68e33113e387c199818b030606cc73380a9088e053418088128153399c34a86430c7217749a884e509be184c1cf87428143359c21a8e028133495c14a81c6800300bc01f943306d6510c0c48195031e0dfc44f887b082e000404c92ad109e071c2318069a886105ca19836b0bf6023406d91370272065c034809c8133510c22b847728121372000d4430312105ca19836b10f6023406d80010dea1f8c429403f814200fc7c68099005e21741788fad028a0bd47ca820f1d3a033c16b80a9064a1cdc37d81af070a031c0048fd4818f3e346c685330a92066c7e780fd099e04d2054c03f10ba00bc050809905e23eb405483851f7d02a618494031ec900fe050818903063efc7b2803f061203d201fc0c7005e02640a980dd031602847ea8183031203d47b2803f05ae3a74016813b015212d42588fc71f9e115c30986f51f9a080c7e280d3072502a67b280a91f7d031e01780990142060c7b281891f7e12a407a830901530b5c18b813b025a1ba439d912f064a39047d180c701523e6a084c2d704060cac7d6813b0612048a07ac39d1f59031e104820f04263e6c7ca82fd1f450286050840f071a0282055c40d044a11a2054c29501a90286063839d005e031c0c180f505ae0e7c05580a9014205dc445909681e703cc82b40f5872e031a079c1f11eee0c2c84240c7813221740799403018d03ce09280090335031e746816f1ed102a60548e8c816703d4184813b055202ca05bd079086a424a054c1771ee902660dc8099072e07841e481771d09026678d8e9d021202640bf81e1072e06e2050ce8d1d763a7476584351d81027616882f8810f0e7417d4011946a00445114083810617b44c68085a226243a041ca09090a12a428186510d1a13bc336913f03621f943ef87770f2e12843448109062e085c04289bf0106279c088934901e603c46c386c6810b13bc328913f0fca19b43cb80c70d11006e4b68a16802f18040484011805e243c34b8011002e08f408d40178022159c286852b063d00460088017005e279a00bd1130109004600d821b002215ac00b8773010e31244fc84870cc5021e00b87730ec6006c008856b043607342b480310586021412686610822069424392dd0cc610540a1849f085e034c17183f9107a1afc365940b013a021ca7a4017834a086c00d8331058600440188569039a15ac00b87890fde53dc33085570d22121c3638487082219842ab8691107a24f451f86a30fce1f943b28777085e4b740a1849f07ee151c069867f039e51b200bd10b0f1231244fc852f0b9602a2008c0110b9602843c48017189227e4054c4870a35005e05080110b9616fc10d82c3010a093400d8661034a1e242ab8691090e0eec00b83c30b8e0f1450094f70d8e08543d584af0cfe1d9c3bd842f0286034c10682328143086c3d180a10b8e0692008c011090e0692008c21b058619842ab86910152004436340a984361e8c05085c7141222ec8ce852e81431c9c1618c4913f20d4417440118436442c29789f90436442c297801b0822179c50483bb002e171c1e28a0100221eac1fc84af0ece10bc06980a0810b159c01780b68037069400d802f13f1006e243821b0cc2155c348841107760f8c102859303aa02a43d187ab07ea151c3c4877b29aa10540a18663010a043c00d87870de6122c257890502cd006e069801a843700bc4df4143890e0eec20a8143093d069e2a294bc834b00bc504413d8122069409e8aec834b2b9402e8ae10a722bba09ec21b15ca2bac328813d05ae017457084ef0cda219c43185510a9e068c0d281a708da087c3f287df0f021e5c86b8689063a085c1fb942b00c62bbc38b86ab15c60c2421084bd08c5087e0d18aeb0ca204f402e927b24ba18c49728add15ce290c1a682b9077e07ca10dcae515d6194409e805d15c21e743cd87970d6e0c7492e86310b2e086c573405d95da0174572421ba52a290a02ecaef15d619a48778ae3135a2b7a02cc05b00ba016210ac65f0ae2127a108c6230a2908362638784815b02b47fd8ff90a8e3ffa105c02f018907ee37a8000806b0f8401a4045808a17da0cbc045032d07de022828c837f01140df41f3808a0a62083c045020d07be022833a83d301143454001808a000209fc045027d079e022887683cb011444441e3808a11aa0efc04512bd07660228424823f011408f41d7808a077a0e8c045092d07060228604837701142f441a9808a178a0c0c0450b4d055e022918c82a301142d2412b808a167a07bc0450ab500a6022802880ff011403f40b58e9a41ba057c74d20e502b605a80f7211901ee03d90b90a9a42d203dc549058901268598943201d011e7f981d11fd90116022838d100201240238745015d011e1cb80458092011c0228063033101ce88386a6809708c434340499072) (ReplayFast.packedGroup 6 0x4e0d085d30bbe045408b84dd015623ba005c397003e060c0c2839f00260a8c00e800b015206aa005c02f0e42060c0c2839f00260a8c00f801d0f8a0e740058187004201748f590ef0a5a235c829830720fd008644e81288017060c0c2839f002600740c38397073a048c1518091005e1c84091813d012200bc010812300160dcc59281611f3a0c1c7d7400b95a205840058eec8043500c0df400b9f3a3e947dc82070015007e0d98133003e00bc0c18185073e004c151801d072e56940d5401f83660e5c1ce803880270e5c00f8013265600740c28187073e06cc0da8021040207e410e8027035600bc08882690c8a192c01e8039013a4d9417683df0bea046201ed32b04d21e842cd8254804f0d1cad2824907be04ca010d32b053e091c1398362803f004c995801d030a060c1cf81b5003e03f4139829f00ae500c134802f0355007e009801d030a060c1cf81b3036a4cac00f821d268607e401380212806079200fd32b280609a4017810901221ccc143801f040255a402f401fa6560a7c12381c4802706140c18187073e06cc0da801300fe149c0fa8219003e00c609881e30542133426c824502a1007e0c28183233e535c00e8187073e06cc0998039003e0414a29802f007a0954991820a802706140c1919f073e535c0c381b3073a00c40849111008a004c02fc20b02660414991401380fa201c15085dd002501169c6808108e500f64b5898c806300c401c4013a75e090433e83d9012a004c09584da806301f433b9222803b0e7400e802f072e06cc01880388017032c00583550e3e06da018c183030a0e7c0188397003a061c0d1803d005e0a8c390812500be01147cc87291f3e24547738213027a0d543f04045805e1c84022805f054605d404480d50132039c8b6876903da500c3a840e797222e4c29b8b9c813300bc39082a3011205841ac8bcd19a618048bb80fb0cea1fe40b581ed22da3322044c13d02c22b4459280fb1641017e7d88f0520fa41948288089050a084c9f0403d872e0074017863f059900c600e802f072e00c401e870526c900f6018801d005e0e5c0c3940305f609a43258219223e07a400986c8806300740178397036600e200ec397030a060c0c3839f073a017c00e8031271e06fc01e4031a2a2123c01e85df03b20a849959364803b0074018403d8212444409d8099233e4caa018c39d072e06140c381b3018a421c84c8031021200e601c80e680630b5c16f91111ea5007602f839d072e06140c18187073e06d409c8f0b20da421c84c803d019600748cf932b207609cc01882dd053e0fb40848201217a4d942d59367099a42e200ec1b503660e7c0c38183030a0e5c02f801d21320e7409d940305f601a4045413b821244449c68098803b1c84889801d05ce223c36c41398152215c037c139121d017e1ce8857072e06140c18187024a0e7c151809101aa01bc062916d015204e44f38a23147a28e44ea869300be15642ff81ed05923e64824816b0cf2143c340862c827314dc456406f830e06141cb839d280606fc08490ef00b2140c841806f2129035e5ef8be117ba19a432880d7178e273409c929b0a6e2f4209cc02f01ae2f1c0b087211729035e06b90ef1775035e5ef8bd117c2273429c86731186231c5ee865109de043c927854f24a21e5c14980d70d0a1a241fb8217005e0b5ca15413588da08b42a585471e4d03ae30180ea825b17bc86f412385163bf41418f028223087410c82f8821f1f943f9924c821300bc00b4107818602fc1254095848a025415040fd847a0e341a340e5939a274c4e284bb138503262f9844c818f032424a402b80b60e7c03182b900560e5430a814d018e2172015c02b01fa0e7c1ca812e80570ae4072844508760af492c943301fa0e7c031802f033a003c1c1838700560becac9864502e503f61cf8063071603d6a01819a80f701ec80687092021029605289f8807f00fc71940f390ae272430089d10ca21c7438340db86e60b2433a83b8806b0f8401a948c802f215c06d89b3137e14dc07989bd02b21c1c3a989b1002e26fc8c981dd137103ce4de87f1137e036c4d985370d3226ba06dc85702b226f432889bf0cd2201440480f3136213bc29c924f0a9e154407a92d90d4e180406d809081eb19443f987f10f2e1adc93d86fe81e7056421089bf09c62b3a06ecb430121036e06189a906e6090c4d5403b93ce275401d8a3881ab416483682851e15034e1978932819f0acc16c40c78c16051a05bc023112902ce32b82a480ef009c2d040398c8a00e2009c077002502a62a2833c80bb01741ac8036814307c40794099856a1e4a038c00f0d2a03bc0df406988720d5c551403f9b1a02846f64023807e50cc1d38001800200fca199443011a036c017800f01520264034819b00463efc84b8f77217605d47a8807103d20cac0ed936501dd01c623b86ed2166101403890b6804700fca198001005e0264034819b036602dc97a80231eca3f54061808d01b6510c3e280b30e6a11dc3768fcd080a151c7e740b3865604247d685350a720ef2011c03f000200bc04c8069033602dc16b808d01b6510c0118f75214e031c0f48203065602cc83f40c788ee1bb484f840500e2428a05bd443296e01a60c5806880470ccc01f8001005e0264a1982d725ea008c034818b018604f43e283771722))) (q (q (ReplayFast.packedGroup 6 0x43b400b401b8fe21adc952885700221fc435b87f30f2e1e0429c801d0032444c4be898900da006a00ec011004a007442b809f135a038200ec01d00731c8400b401d804a004404f8857135a444c00e835d12f900760128011013e197442b82290a6e4a74289800d003a00ce3008058804b00941be81d113921c8400b80112226287c4c090ed06ba1f943ef872b0f2e435c07c80b30d6645dc50d81c90b2e02442f88579084600cc51940258022017c87780c0802301440128a39121e00e402595650021012e198800f01160d940e040398096215a012ca3d004a28d442b8259141100960428053004a1f9c002800d007201668a480908073014429587b3131a28f43358a23001a17fc01c89f902ca160419140538be202144c685ed147a19ac32880511446003c42b913f0fca1ddc3cb851d1411012e0258a1680a3440451e800d141214c43e381650b2e43bc51e801903a6444c0d885ed1319013e2d885af00fd01367d58f850a923eba024c63d00e20012023c36b06ce0012018c1b5036617d4006800506d610ac17d81e90c960b44018884d290e06042008157076100c6002836b05f60b44134800d0bea495c130811e802713d43e38013074900160178109000a0db41a680dd00be09fc0d587cd22821fe402e95a1121d0016018802f001a001442b4031805e042402f8353087100160178439005e017c0028109094e011c01889c90a6e14ac8534031a1de0062002c109008e00bc4ea80050cba017c00c81ad0122030c0ee837f100e00c40cf4047805e151400c404380b614ac24040418456011a01ac4110c021ab43f891610a2a189c311812c8057051433240298c8a04fa012c0df147d007629b928700a61f7c3f8878904221a9a006c38b073e0adc015839500b6003429881f30c2a15142408049118a0ce40fb81aa801b0ae400681a7113a00361ca838b00560e7c00c81f30d6214aa002c0010031000e0618041000a007482c8003006900160af818f01864cac0028003018602ec01480bf02be060c0218035215e404422b90b5001a009425290b8801b0f741f081a9001900a60af8043043a07fc028803507ae42ba002c15f2686057c88880c302be060c0018035009a3f047a9894700c24042001c0c302be063c00186970662057c0208043001600a482d8f9d1fce013c0024029848e000c014812708ba01647f9869702be0d941b38045271a44447568fdf02f209443ff4059800600a434b815f009e000c1238029024e048402c882100d20cc40024069906e0d341b28165002e064c40c404f88ba2494022c155286500a6198815f00863f240059019000a05b40148f5524b64442002c04d009e0524002402982de50cc76740038082010c9a5800308ae416c014801d068a18fc0e140298536535a001d17f26961a5c198815f0006013c020801d068a4a3c1a386370c7e0b54124819700524e3c0a7810300ee00bc03c81fd1e6a3e74826905505be011202cd0ef003a1a54286815f0006013c020938f0306030c35893230c6a18f40a780351ea63f0482c9011265605b44a3810c806b218401a88b106ea234a01ac86106ee0dc447c401d831e057a00dc6690d1e121494f94c9060a1f2200cc01b121e006415c88570a7219cc02f801d01220dd4300914b0fee1ae43f886b7095210e4172801706d6016407087bb0b5248bc0f98035077e029201ac0d701f628c200ecb43003300644c4805f00d2017c00c8857147a14e401a89d08033215c02f843901fe01a432892130fbe01bc00c82b7003901be0258856803b435c328853901f61c5c96c89c906de1a543e5801c80db186c941405f90ae279c4ec805f003614e405e89e50cb6043c3c0910d079a493c87b846d135a1ce44ee405f93b2279405e89ad21de277202ec78f1479015e5098cb91976015c607835901b62efa02bc02f1972015c3f886b725f60da4548405799762a149458b1480a7458435b861c803b150c00e403188c200c2025ca3f010628f2023c40d02b601fa022c0f10dae2d4201fc7af07a205e201eca67007a298c01f90ef14c900fe5308a6f0a6e29b492a866914d500f65378a6d007a29943a98a6a807b12a45378a6314c2108453685390ce6196c274924f021e153c3c0846d221a150c919403b80120672010c0470042152405a40398bde012a01ac373294e43ac3d34027826e014a010c0af1fe5007e089825d026a05ec0ba8f8b0a8e3e3a00ec421029601b407b4013901a4d5c1bb8b8c80031514000802f071a0e5c005839f0026215c01a914921de201c5a195630432236407f806f04a9004e1cf800b072e0e340008013006a00bc0488109046e059447383cd0b2e07dc0d58439003a027c300914b260a1fc41728768803b253c01d4013801600d40008109005e0e741c683970026024400e86b101fa4dfc2968201014227544e980f312ed007604881ab014a10e432e92050fbe0c4c86b89e722ee2702009c00b071a440a000c545073a0e341cb800b0342000417d863f059e0b4400e4001801643bc0008012803b02fc0f74013801e0b5c1ce838d073e14ac01f80ee80030e340059103036a06cc1cf800b071a18e41cb839d26ca004c0d0928f21de00042ea81bd0126092c0ed81e9121a0d6a000c67d26ca447c0e486390282007426e811b022a14b42f880010142039200ec4cb08c5) (ReplayFast.packedGroup 5 0x674049955b0395005639085df0bba0114047819d06fe072a009c063005e1c840038001025e50cc047819d06fe0e240e54007801a177c2ee80012226011c002801310f604bc031805b000e1c6c298801f290e029c0204013800a10ac2ee85df047e011c0f4839d00620bec0f3864b07f9003e07192588007046c296400180020e740008021071203d2000c021005e00043908003001e0054295400f872e000e010802f0002009c012800328660234a21827d008e019c21d80f70085000e0108001004e004c02d800300460b1c19f85750d06151c00e860f00360472001c02f0026016c01280010042009c01a816f02fa013400182c70a923ee2001c16f001a003c00082f5008e000c2a585491f423f2c7c983cb0c1e094421f8fc30fb23f4a001c02d001a000c7e88f971f4a13e4128802a806b016c0008021004e00d416385491d3e05c476440358042008e1c280f480270084017872100022274295853128060334009819b06fe015c011810b17ce00dc24a867b0071008e011803517622fa43548b98806b19ec01a8c01187613a401cc6010a7201ca01ac56f09d60342011c0230279009601088cc80472cf42758ad68043160c000c0250042054c1cf802303160004071839700ca11e4193841702ca199c232804f28ad008e010800b071a008c0d040338016510ca33402180c6500c0104025a9be008c012885d083200ea012c00101da008c9c78419034100860118198803b0b04067826a80370e3c8044019802614c200bc011037e00ba009c5430202005c23680cd0a06004c006802080270a9c0b2846d002e033400d82a7003a036428181130b920044017841b0d2a165c07582f7045e004c03d8389015a0064019835900ea0092019c0c7092a0574932853902e203a45f38c39006e18043e8402584260b5c008835906c218ac15887230e6e44bc194866f0da206c471785e514f2075c61840138026034c1ac813d05063f8c2a5905c803b0044017841b06fe0e8419685f302d2067451980b92866077c064401b802e140c23680cd07220e14008802f03364e3c0dd803f033a0a040f54019866a500c02a40178a8600440178721072e0e7400ac0490a4100460088439002228ec0088a3f10ae0df400a8a1503a2288429b80170a56274c006898b034e45244fb8091014600d200ac01113a6215c27780150fe61e5c04d8038802b00340088015147d005e00891130871004600e80192226005c4bf801106ba00e2008c01d0032444c00b897f0bda015c00680110d9a452406295950121005e00e8019001a004442b8017002b00cc00a40178fe21adc00e8019222601ac00d803d0e42)) (q (ReplayFast.packedGroup 3 0x18c005800908f2053402d400b8016002629880088017001c08d400980060004023887a800700241cb80028013003c00081b90a62000c004860f0c41002600081b90f5e00642954003800e00bc006800100260024005838d073a068417d80170162191400180b6801b0004017801300120034003929900ca062c0c685f3012e0a841ce802905f50026000802f000e004c00492f080270004097800f80c6119a004c39d05f6191408d4007802a00240038013001e006ca6f80648037160c00ac00700260004017800b0e420e741c6839703420bec16781068027004c1c8801300c600bc3908007000200540dc8531070a) (ReplayFast.packedGroup 1 0x2200240018007008e27cc000806500650006003811b0d2e001432280090006000402380868013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28443 : (runProg 6 (evenMask 217) (s28443,get4 s28443 0) p28443).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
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
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h46 h56 h64 h77 h78 h79 h91 h96 h103 h106 h120 h124 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u120 (R u117 (R u103 Z2835 103) 117) 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u128 (R u120 (R u96 Z3299 96) 120) 128)
  have u126 := (R u128 (R u120 (R u96 Z3305 96) 120) 128)
  have u112 := (R u128 (R u120 (R u96 Z3310 96) 120) 128)
  have good : Claims4 f s28443 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3982 u78 78),Z7447,(R u1 Z4 1)⟩,⟨(R Z969 u91 91),(R (R Z4862 u78 78) u106 106),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1854 68),(R (R Z5548 u106 106) u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2821 53),(R Z6518 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z175,(R Z4249 u127 127),Z7694,Z175⟩,⟨Z1131,(R Z5136 u126 126),Z1131,Z1131⟩,⟨(R u120 Z2072 120),(R (R Z5768 u106 106) u112 112),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3067,Z6739,Z3067,Z3067⟩⟩,⟨⟨(R u65 Z422 65),(R Z4506 u126 126),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1340,(R (R Z5270 u106 106) u112 112),Z1340,Z1340⟩,⟨Z2267,(R Z5966 u77 77),Z2267,Z2267⟩,⟨Z3481,(R Z6978 u46 46),Z3481,Z3481⟩⟩,⟨⟨(R Z678 u46 46),(R Z4760 u78 78),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u79 Z1593 79),Z5403,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2634,(R Z6266 u77 77),Z2634,Z2634⟩,⟨Z3719,(R Z7287 u46 46),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4019 u78 78),(R Z7483 u46 46),(R u65 Z29 65)⟩,⟨(R u68 Z1008 68),(R (R Z4881 u78 78) u126 126),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z5566 u112 112),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u57 Z2920 57),Z6560,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z254,(R Z4305 u126 126),Z7756,Z254⟩,⟨(R Z1179 u119 119),(R Z5172 u112 112),(R Z1179 u119 119),(R Z1179 u119 119)⟩,⟨(R Z2159 u46 46),(R Z5794 u126 126),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z3183 u46 46),(R Z6777 u77 77),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4602,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1409,(R Z5289 u124 124),Z1409,Z1409⟩,⟨(R Z2344 u77 77),Z6046,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3546,Z7071,Z3546,Z3546⟩⟩,⟨⟨(R u79 (R Z757 u77 77) 79),(R Z4779 u78 78),(R u79 (R Z757 u77 77) 79),(R u79 (R Z757 u77 77) 79)⟩,⟨(R u96 Z1653 96),(R (R Z5447 u91 91) u112 112),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2675,Z6318,Z2675,Z2675⟩,⟨Z3763,(R Z7338 u77 77),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4122,(R Z7574 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1062 117),(R Z5058 u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1965,(R (R Z5665 u106 106) u112 112),Z1965,Z1965⟩,⟨(R u121 Z2939 121),Z6622,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u103 Z323 103),(R (R Z4344 u91 91) u112 112),(R Z7812 u46 46),(R u103 Z323 103)⟩,⟨(R u57 Z1239 57),Z5200,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2216,(R (R Z5820 u112 112) u124 124),Z2216,Z2216⟩,⟨Z3352,(R Z6835 u46 46),Z3352,Z3352⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4668 u112 112) u126 126),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1473,(R Z5313 u91 91),Z1473,Z1473⟩,⟨(R u79 Z2440 79),Z6142,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3593,Z7123,Z3593,Z3593⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4799 u78 78) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1736,(R (R Z5479 u91 91) u126 126),Z1736,Z1736⟩,⟨(R u53 Z2726 53),Z6378,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3806,(R Z7367 u77 77),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4195 u91 91),Z7633,(R u68 Z159 68)⟩,⟨Z1108,(R (R Z5092 u91 91) u106 106),Z1108,Z1108⟩,⟨(R u103 Z2021 103),(R Z5701 u127 127),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u57 Z2955 57),Z6680,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4393 u112 112),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1302,Z5226,Z1302,Z1302⟩,⟨Z2239,(R (R (R Z5850 u112 112) u124 124) u126 126),Z2239,Z2239⟩,⟨Z3422,Z6914,Z3422,Z3422⟩⟩,⟨⟨Z609,(R Z4708 u127 127),Z609,Z609⟩,⟨Z1520,(R (R Z5379 u106 106) u124 124),Z1520,Z1520⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6212,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3651,(R Z7177 u77 77),Z3651,Z3651⟩⟩,⟨⟨Z911,(R Z4820 u78 78),Z911,Z911⟩,⟨(R u103 Z1808 103),(R (R Z5498 u91 91) u127 127),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R (R u117 Z2752 117) u119 119),Z6454,(R (R u117 Z2752 117) u119 119),(R (R u117 Z2752 117) u119 119)⟩,⟨Z3874,Z7412,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3987 u78 78),Z7451,(R u1 Z12 1)⟩,⟨(R u4 Z978 4),(R (R (R Z4867 u78 78) u106 106) u127 127),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1862 68),(R Z5552 u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u128 (R u120 Z2899 120) 128),Z6534,(R u128 (R u120 Z2899 120) 128),(R u128 (R u120 Z2899 120) 128)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4254 u91 91),(R Z7708 u46 46),(R u1 Z186 1)⟩,⟨Z1138,(R (R Z5156 u106 106) u127 127),Z1138,Z1138⟩,⟨(R u57 Z2095 57),(R (R (R Z5773 u106 106) u112 112) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3075 u64 64),(R Z6748 u77 77),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z440,(R (R Z4561 u106 106) u112 112),Z440,Z440⟩,⟨Z1347,(R (R Z5275 u106 106) u126 126),Z1347,Z1347⟩,⟨(R (R Z2293 u112 112) u124 124),Z5982,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3495,(R Z7005 u46 46),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z739 79),(R (R Z4765 u78 78) u124 124),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R (R Z5416 u124 124) u127 127),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2648,(R Z6274 u77 77),Z2648,Z2648⟩,⟨Z3733,(R Z7301 u77 77),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4028 u78 78),Z7509,(R u65 Z34 65)⟩,⟨(R u68 Z1015 68),(R (R (R Z4886 u78 78) u112 112) u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1924,(R (R Z5571 u112 112) u127 127),Z1924,Z1924⟩,⟨(R u57 Z2927 57),Z6581,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4310 u127 127),(R Z7764 u46 46),(R Z275 u78 78)⟩,⟨Z1185,Z5178,Z1185,Z1185⟩,⟨Z2189,(R (R Z5800 u112 112) u126 126),Z2189,Z2189⟩,⟨(R Z3233 u64 64),Z6788,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4616 u126 126),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1420 u32 32),(R Z5293 u112 112),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R (R Z2395 u106 106) u112 112) u126 126),Z6062,(R (R (R Z2395 u106 106) u112 112) u126 126),(R (R (R Z2395 u106 106) u112 112) u126 126)⟩,⟨Z3564,(R Z7078 u46 46),Z3564,Z3564⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z4784 u78 78) u91 91),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u65 Z1689 65),(R (R Z5465 u91 91) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2691 u56 56),Z6330,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3780,(R Z7344 u77 77),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4142,Z7579,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1069 117),Z5067,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1971,(R (R Z5671 u106 106) u127 127),Z1971,Z1971⟩,⟨(R u121 Z2943 121),Z6642,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4350 u91 91),(R Z7838 u46 46),(R u4 Z339 4)⟩,⟨(R u57 Z1248 57),(R Z5206 u126 126),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2222,(R Z5829 u124 124),Z2222,Z2222⟩,⟨Z3359,Z6845,Z3359,Z3359⟩⟩,⟨⟨(R u4 Z566 4),(R Z4685 u126 126),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1498 u77 77),(R (R Z5326 u91 91) u127 127),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨Z2461,(R Z6154 u46 46),Z2461,Z2461⟩,⟨Z3599,Z7131,Z3599,Z3599⟩⟩,⟨⟨Z864,(R (R Z4805 u78 78) u91 91),Z864,Z864⟩,⟨(R Z1762 u106 106),(R Z5483 u91 91),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2732 53),Z6402,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3835,(R Z7380 u77 77),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4200,Z7649,(R u68 Z163 68)⟩,⟨Z1116,(R Z5096 u91 91),Z1116,Z1116⟩,⟨(R (R u103 Z2028 103) u119 119),(R Z5753 u106 106),(R (R u103 Z2028 103) u119 119),(R (R u103 Z2028 103) u119 119)⟩,⟨(R u57 Z3000 57),(R Z6694 u46 46),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4399,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1313,Z5230,Z1313,Z1313⟩,⟨Z2243,(R Z5856 u127 127),Z2243,Z2243⟩,⟨Z3428,(R Z6927 u77 77),Z3428,Z3428⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z4724 u124 124) u126 126),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1531,(R Z5383 u112 112),Z1531,Z1531⟩,⟨Z2573,Z6222,Z2573,Z2573⟩,⟨Z3689,(R Z7198 u46 46),Z3689,Z3689⟩⟩,⟨⟨Z917,(R (R Z4839 u78 78) u106 106),Z917,Z917⟩,⟨(R u4 Z1825 4),(R (R (R Z5507 u91 91) u124 124) u127 127),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2760 53),Z6474,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3878,Z7421,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3993 u78 78),Z7458,(R u1 Z18 1)⟩,⟨(R u4 Z986 4),(R Z4871 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1879 53),(R Z5557 u126 126),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u128 (R u120 Z2903 120) 128),Z6546,(R u128 (R u120 Z2903 120) 128),(R u128 (R u120 Z2903 120) 128)⟩⟩,⟨⟨(R u65 Z208 65),Z4278,Z7724,(R u65 Z208 65)⟩,⟨Z1156,(R Z5162 u124 124),Z1156,Z1156⟩,⟨(R u121 Z2123 121),(R (R Z5780 u106 106) u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6764 u77 77),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z453,(R (R Z4579 u106 106) u124 124),Z453,Z453⟩,⟨Z1363,Z5279,Z1363,Z1363⟩,⟨Z2310,Z6002,Z2310,Z2310⟩,⟨Z3527,(R Z7027 u46 46),Z3527,Z3527⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4769 u78 78) u91 91),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z5423 u91 91),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R Z2662 u119 119),(R Z6286 u77 77),(R Z2662 u119 119),(R Z2662 u119 119)⟩,⟨Z3739,(R Z7305 u77 77),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4040 u78 78) u124 124),(R Z7518 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1027 53),(R (R Z4891 u78 78) u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1948 u46 46),(R Z5576 u127 127),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2931 121),(R Z6586 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z281,(R Z4315 u91 91),Z7782,Z281⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z5185 u126 126),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2196,(R Z5805 u126 126),Z2196,Z2196⟩,⟨Z3317,Z6794,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z532 79),Z4631,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1447,Z5298,Z1447,Z1447⟩,⟨(R (R (R (R Z2400 u78 78) u106 106) u112 112) u126 126),Z6102,(R (R (R (R Z2400 u78 78) u106 106) u112 112) u126 126),(R (R (R (R Z2400 u78 78) u106 106) u112 112) u126 126)⟩,⟨Z3579,(R Z7091 u46 46),Z3579,Z3579⟩⟩,⟨⟨(R Z784 u32 32),(R Z4790 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1706,(R (R (R Z5470 u91 91) u106 106) u124 124),Z1706,Z1706⟩,⟨(R u120 Z2699 120),Z6342,(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3787,(R Z7353 u77 77),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z4166,Z7588,(R u4 Z149 4)⟩,⟨Z1088,Z5079,Z1088,Z1088⟩,⟨Z1976,(R Z5678 u126 126),Z1976,Z1976⟩,⟨(R u57 Z2947 57),(R Z6660 u46 46),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4366 u91 91) u127 127),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1271 121),(R Z5214 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2228,(R (R Z5836 u124 124) u127 127),Z2228,Z2228⟩,⟨Z3385,(R Z6870 u46 46),Z3385,Z3385⟩⟩,⟨⟨(R u68 Z581 68),(R Z4690 u127 127),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1506,Z5335,Z1506,Z1506⟩,⟨(R (R Z2477 u46 46) u64 64),Z6174,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3620,(R Z7141 u46 46),Z3620,Z3620⟩⟩,⟨⟨Z885,(R (R (R Z4810 u78 78) u91 91) u124 124),Z885,Z885⟩,⟨(R Z1788 u39 39),(R (R Z5488 u91 91) u112 112),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u117 Z2739 117),Z6422,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3854,(R Z7389 u77 77),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4224,(R Z7674 u46 46),(R u68 Z167 68)⟩,⟨Z1122,Z5106,Z1122,Z1122⟩,⟨(R Z2052 u39 39),(R (R Z5758 u106 106) u124 124),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u57 Z3010 57),Z6717,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4413 u126 126),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1326,Z5249,Z1326,Z1326⟩,⟨Z2250,(R (R Z5866 u124 124) u126 126),Z2250,Z2250⟩,⟨Z3445,Z6935,Z3445,Z3445⟩⟩,⟨⟨Z655,(R (R Z4730 u126 126) u127 127),Z655,Z655⟩,⟨Z1564,(R Z5390 u112 112),Z1564,Z1564⟩,⟨Z2585,(R Z6238 u77 77),Z2585,Z2585⟩,⟨Z3697,Z7235,Z3697,Z3697⟩⟩,⟨⟨Z940,(R Z4843 u78 78),Z940,Z940⟩,⟨(R u4 Z1833 4),(R Z5529 u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6486,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,⟨Z3882,(R Z7430 u46 46),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4003 u78 78),Z7471,(R u65 Z23 65)⟩,⟨(R u68 Z999 68),(R (R Z4876 u78 78) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1903 117),Z5561,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2914 57),Z6552,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z228,(R Z4286 u112 112),Z7738,Z228⟩,⟨Z1167,Z5166,Z1167,Z1167⟩,⟨Z2138,(R (R (R Z5787 u106 106) u124 124) u127 127),Z2138,Z2138⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6773 u77 77),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z466,(R (R Z4587 u106 106) u127 127),Z466,Z466⟩,⟨Z1397,(R Z5284 u127 127),Z1397,Z1397⟩,⟨(R Z2319 u46 46),(R Z6014 u46 46),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3534,(R Z7062 u77 77),Z3534,Z3534⟩⟩,⟨⟨(R u79 (R Z753 u77 77) 79),(R Z4775 u78 78),(R u79 (R Z753 u77 77) 79),(R u79 (R Z753 u77 77) 79)⟩,⟨(R u96 Z1649 96),(R (R Z5428 u91 91) u124 124),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2668,Z6304,Z2668,Z2668⟩,⟨Z3758,(R Z7323 u77 77),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4044 u78 78) u126 126),Z7528,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1053 117),(R (R Z4897 u78 78) u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1954,(R (R Z5584 u124 124) u126 126),Z1954,Z1954⟩,⟨(R u121 Z2935 121),Z6594,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u79 Z315 79),(R Z4338 u91 91),Z7788,(R u79 Z315 79)⟩,⟨(R u120 (R u96 Z1223 96) 120),(R (R Z5192 u126 126) u127 127),(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨Z2212,(R (R Z5814 u124 124) u126 126),Z2212,Z2212⟩,⟨Z3337,Z6820,Z3337,Z3337⟩⟩,⟨⟨(R u4 Z551 4),(R Z4645 u127 127),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1469,(R Z5306 u127 127),Z1469,Z1469⟩,⟨Z2407,Z6118,Z2407,Z2407⟩,⟨Z3585,Z7108,Z3585,Z3585⟩⟩,⟨⟨Z833,(R Z4794 u78 78),Z833,Z833⟩,⟨Z1726,(R (R Z5474 u91 91) u112 112),Z1726,Z1726⟩,⟨(R u53 Z2721 53),Z6362,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3799,(R Z7359 u77 77),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4182 u126 126),Z7602,(R u4 Z155 4)⟩,⟨Z1099,(R Z5085 u124 124),Z1099,Z1099⟩,⟨(R u103 Z2012 103),(R (R Z5690 u112 112) u124 124),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u57 Z2951 57),(R Z6673 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4382 u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1289,(R (R Z5220 u91 91) u126 126),Z1289,Z1289⟩,⟨Z2235,(R (R Z5842 u112 112) u127 127),Z2235,Z2235⟩,⟨Z3413,(R Z6901 u77 77),Z3413,Z3413⟩⟩,⟨⟨(R u68 Z590 68),(R Z4703 u126 126),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1510,Z5355,Z1510,Z1510⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6194,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3639,Z7160,Z3639,Z3639⟩⟩,⟨⟨Z899,(R (R Z4816 u78 78) u106 106),Z899,Z899⟩,⟨Z1799,(R (R (R Z5493 u91 91) u112 112) u127 127),Z1799,Z1799⟩,⟨(R u117 Z2748 117),(R Z6434 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3861,Z7399,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4245 u126 126),(R Z7682 u46 46),(R u68 Z171 68)⟩,⟨Z1126,Z5110,Z1126,Z1126⟩,⟨(R u120 (R u103 Z2059 103) 120),(R Z5763 u106 106),(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,⟨(R u57 Z3014 57),(R Z6732 u77 77),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4419 u127 127),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1336,(R Z5256 u126 126),Z1336,Z1336⟩,⟨Z2259,Z5903,Z2259,Z2259⟩,⟨Z3470,Z6949,Z3470,Z3470⟩⟩,⟨⟨Z663,(R Z4754 u78 78),Z663,Z663⟩,⟨(R (R Z1574 u15 15) u32 32),(R Z5397 u112 112),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2609,(R Z6252 u77 77),Z2609,Z2609⟩,⟨Z3712,Z7269,Z3712,Z3712⟩⟩,⟨⟨(R Z964 u91 91),(R (R Z4848 u78 78) u127 127),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1838 4),(R Z5543 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2786 117),Z6506,(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨Z3886,Z7438,Z3886,Z3886⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3984 u78 78),Z7448,(R u1 Z8 1)⟩,⟨Z970,(R (R Z4863 u78 78) u106 106),Z970,Z970⟩,⟨(R u68 Z1857 68),(R (R Z5549 u106 106) u126 126),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u128 (R u120 Z2896 120) 128),(R Z6520 u46 46),(R u128 (R u120 Z2896 120) 128),(R u128 (R u120 Z2896 120) 128)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4250 u127 127),Z7700,(R u1 Z176 1)⟩,⟨Z1134,(R Z5137 u127 127),Z1134,Z1134⟩,⟨Z2083,(R (R Z5769 u106 106) u112 112),Z2083,Z2083⟩,⟨Z3072,Z6742,Z3072,Z3072⟩⟩,⟨⟨(R u65 Z427 65),(R Z4507 u126 126),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1342,(R Z5271 u106 106),Z1342,Z1342⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),Z5970,(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,⟨Z3488,Z6979,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z736 79),(R (R Z4761 u78 78) u112 112),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u96 Z1634 96),(R Z5407 u127 127),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2635,(R Z6270 u77 77),Z2635,Z2635⟩,⟨Z3725,Z7290,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4020 u78 78),(R Z7484 u46 46),(R u65 Z30 65)⟩,⟨(R u68 Z1010 68),(R (R Z4882 u78 78) u127 127),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z5567 u112 112),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u57 Z2921 57),Z6562,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z257,(R Z4306 u126 126),(R Z7759 u46 46),Z257⟩,⟨(R Z1180 u119 119),(R (R Z5175 u112 112) u124 124),(R Z1180 u119 119),(R Z1180 u119 119)⟩,⟨Z2160,(R Z5795 u127 127),Z2160,Z2160⟩,⟨(R (R Z3184 u46 46) u64 64),Z6782,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4604,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1410,(R Z5290 u126 126),Z1410,Z1410⟩,⟨(R Z2345 u77 77),Z6050,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3547,Z7072,Z3547,Z3547⟩⟩,⟨⟨Z758,(R (R Z4781 u78 78) u124 124),Z758,Z758⟩,⟨(R u1 Z1663 1),(R (R Z5452 u91 91) u126 126),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2680,Z6322,Z2680,Z2680⟩,⟨Z3775,(R (R Z7339 u46 46) u77 77),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4126,Z7575,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1064 117),Z5059,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1966,(R Z5666 u106 106),Z1966,Z1966⟩,⟨(R u121 Z2940 121),Z6630,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u103 (R u79 Z327 79) 103),(R Z4345 u91 91),(R Z7827 u46 46),(R u103 (R u79 Z327 79) 103)⟩,⟨(R u57 Z1242 57),(R Z5201 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2217,(R (R Z5821 u112 112) u126 126),Z2217,Z2217⟩,⟨Z3353,Z6842,Z3353,Z3353⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4669 u112 112) u127 127),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1495,(R (R Z5320 u91 91) u112 112),Z1495,Z1495⟩,⟨(R u103 (R u79 Z2442 79) 103),Z6146,(R u103 (R u79 Z2442 79) 103),(R u103 (R u79 Z2442 79) 103)⟩,⟨Z3594,(R Z7124 u46 46),Z3594,Z3594⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4801 u78 78) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1744,(R (R Z5480 u91 91) u127 127),Z1744,Z1744⟩,⟨(R u53 Z2728 53),Z6382,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3823,(R Z7372 u77 77),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4197,Z7641,(R u68 Z160 68)⟩,⟨Z1110,(R Z5093 u91 91),Z1110,Z1110⟩,⟨(R (R u103 Z2024 103) u119 119),(R (R Z5705 u124 124) u126 126),(R (R u103 Z2024 103) u119 119),(R (R u103 Z2024 103) u119 119)⟩,⟨(R u57 Z2956 57),Z6682,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4395 u112 112),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1305,Z5227,Z1305,Z1305⟩,⟨Z2240,(R (R (R Z5851 u112 112) u124 124) u127 127),Z2240,Z2240⟩,⟨Z3424,(R Z6919 u77 77),Z3424,Z3424⟩⟩,⟨⟨Z618,(R (R Z4721 u124 124) u126 126),Z618,Z618⟩,⟨(R Z1521 u32 32),(R (R Z5380 u106 106) u126 126),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6214,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3671,(R Z7179 u77 77),Z3671,Z3671⟩⟩,⟨⟨Z913,(R (R Z4823 u78 78) u124 124),Z913,Z913⟩,⟨Z1815,(R (R Z5500 u91 91) u124 124),Z1815,Z1815⟩,⟨Z2753,Z6466,Z2753,Z2753⟩,⟨Z3875,Z7418,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3988 u78 78),Z7455,(R u1 Z13 1)⟩,⟨(R u4 Z980 4),(R Z4868 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1863 68),Z5553,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u128 (R u120 Z2900 120) 128),Z6536,(R u128 (R u120 Z2900 120) 128),(R u128 (R u120 Z2900 120) 128)⟩⟩,⟨⟨(R u1 Z188 1),Z4258,Z7718,(R u1 Z188 1)⟩,⟨Z1146,Z5157,Z1146,Z1146⟩,⟨(R u57 Z2100 57),(R (R Z5776 u106 106) u124 124),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3078 u64 64),Z6752,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z446,(R (R Z4563 u106 106) u112 112),Z446,Z446⟩,⟨Z1349,(R (R Z5276 u106 106) u127 127),Z1349,Z1349⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),Z5986,(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨Z3498,Z7006,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z740 79),(R (R Z4766 u78 78) u126 126),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R Z5417 u126 126) u127 127),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2649,(R (R Z6278 u46 46) u77 77),Z2649,Z2649⟩,⟨Z3735,(R Z7302 u77 77),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z35,(R Z4032 u78 78),Z7510,Z35⟩,⟨(R u68 Z1016 68),(R (R (R Z4887 u78 78) u112 112) u126 126),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1931,Z5572,Z1931,Z1931⟩,⟨(R u57 Z2928 57),Z6582,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4311 u127 127),(R Z7772 u46 46),(R Z276 u78 78)⟩,⟨(R Z1203 u32 32),(R Z5180 u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2190,(R (R Z5801 u112 112) u127 127),Z2190,Z2190⟩,⟨(R Z3234 u64 64),(R Z6789 u46 46),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z517,(R Z4619 u127 127),Z517,Z517⟩,⟨(R u96 Z1431 96),(R (R Z5295 u112 112) u124 124),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R (R (R (R Z2397 u78 78) u106 106) u112 112) u126 126),Z6074,(R (R (R (R Z2397 u78 78) u106 106) u112 112) u126 126),(R (R (R (R Z2397 u78 78) u106 106) u112 112) u126 126)⟩,⟨Z3566,Z7079,Z3566,Z3566⟩⟩,⟨⟨(R Z780 u15 15),(R Z4785 u78 78),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u65 Z1692 65),(R (R (R Z5466 u91 91) u106 106) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2692 u56 56),(R Z6334 u46 46),(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3782,(R Z7348 u77 77),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4143,(R Z7584 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1070,(R Z5071 u126 126),Z1070,Z1070⟩,⟨Z1972,Z5672,Z1972,Z1972⟩,⟨(R u121 Z2944 121),Z6646,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4358 u91 91) u124 124),(R Z7843 u46 46),(R u4 Z340 4)⟩,⟨(R u57 Z1250 57),(R Z5207 u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2223,(R Z5830 u126 126),Z2223,Z2223⟩,⟨Z3373,(R Z6852 u46 46),Z3373,Z3373⟩⟩,⟨⟨(R u68 Z574 68),(R Z4686 u126 126),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1499 u77 77),Z5331,(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨Z2463,(R Z6156 u46 46),Z2463,Z2463⟩,⟨Z3603,(R Z7133 u46 46),Z3603,Z3603⟩⟩,⟨⟨Z875,(R (R (R Z4806 u78 78) u91 91) u112 112),Z875,Z875⟩,⟨(R Z1763 u106 106),(R (R Z5485 u91 91) u124 124),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2735 53),Z6406,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3837,(R Z7383 u77 77),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4214 u106 106),(R Z7656 u46 46),(R u68 Z164 68)⟩,⟨Z1118,(R (R Z5099 u91 91) u124 124),Z1118,Z1118⟩,⟨(R (R u103 Z2029 103) u119 119),(R (R Z5754 u106 106) u112 112),(R (R u103 Z2029 103) u119 119),(R (R u103 Z2029 103) u119 119)⟩,⟨(R u57 Z3001 57),Z6702,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4401,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1320,(R Z5232 u124 124),Z1320,Z1320⟩,⟨Z2245,(R (R Z5860 u124 124) u126 126),Z2245,Z2245⟩,⟨Z3430,(R (R Z6928 u46 46) u77 77),Z3430,Z3430⟩⟩,⟨⟨(R Z625 u15 15),(R (R Z4725 u124 124) u127 127),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u96 Z1537 96),(R Z5387 u124 124),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2576,Z6224,Z2576,Z2576⟩,⟨Z3691,Z7212,Z3691,Z3691⟩⟩,⟨⟨Z928,(R Z4840 u78 78),Z928,Z928⟩,⟨(R u4 Z1827 4),(R (R (R Z5508 u91 91) u126 126) u127 127),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2761 53),(R Z6478 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3879,Z7423,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3994 u78 78),Z7461,(R u65 Z20 65)⟩,⟨(R u4 Z987 4),(R (R Z4873 u78 78) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1888 53),(R Z5558 u127 127),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u120 Z2904 120),Z6548,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u65 Z213 65),Z4281,(R Z7727 u46 46),(R u65 Z213 65)⟩,⟨Z1160,(R Z5163 u126 126),Z1160,Z1160⟩,⟨(R u121 Z2125 121),(R (R Z5781 u106 106) u126 126),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6767 u77 77),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z459,(R (R Z4582 u106 106) u126 126),Z459,Z459⟩,⟨Z1364,Z5280,Z1364,Z1364⟩,⟨Z2313,Z6006,Z2313,Z2313⟩,⟨Z3530,(R Z7031 u46 46),Z3530,Z3530⟩⟩,⟨⟨(R u79 Z750 79),(R Z4770 u78 78),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u96 Z1646 96),(R (R Z5424 u91 91) u112 112),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2663,Z6294,Z2663,Z2663⟩,⟨Z3741,(R Z7315 u77 77),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4041 u78 78) u126 126),Z7520,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1032 53),(R (R Z4892 u78 78) u126 126),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1949 u46 46),(R Z5578 u124 124),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2932 121),(R Z6588 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),(R Z4322 u91 91),(R Z7783 u46 46),(R (R Z303 u15 15) u39 39)⟩,⟨(R u96 Z1210 96),(R Z5186 u127 127),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2198,(R Z5806 u127 127),Z2198,Z2198⟩,⟨Z3323,Z6796,Z3323,Z3323⟩⟩,⟨⟨(R Z543 u91 91),(R Z4638 u124 124),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1450,(R Z5301 u126 126),Z1450,Z1450⟩,⟨Z2401,(R Z6106 u77 77),Z2401,Z2401⟩,⟨Z3581,Z7098,Z3581,Z3581⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z4791 u78 78),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1712,(R (R (R Z5471 u91 91) u106 106) u126 126),Z1712,Z1712⟩,⟨(R u120 Z2704 120),Z6350,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3789,(R Z7356 u77 77),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4167,(R Z7593 u46 46),(R u4 Z152 4)⟩,⟨Z1090,Z5080,Z1090,Z1090⟩,⟨(R u103 Z2007 103),(R Z5679 u127 127),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u57 Z2948 57),Z6662,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4367 u91 91) u127 127),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1279 121),(R (R Z5215 u91 91) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2232,(R (R Z5837 u126 126) u127 127),Z2232,Z2232⟩,⟨Z3388,(R Z6874 u46 46),Z3388,Z3388⟩⟩,⟨⟨(R u68 Z583 68),(R Z4691 u127 127),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1507,(R Z5337 u124 124),Z1507,Z1507⟩,⟨(R (R Z2478 u46 46) u64 64),Z6182,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3632,Z7142,Z3632,Z3632⟩⟩,⟨⟨Z887,(R (R (R Z4811 u78 78) u91 91) u126 126),Z887,Z887⟩,⟨Z1789,(R (R Z5489 u91 91) u112 112),Z1789,Z1789⟩,⟨(R u117 Z2740 117),Z6426,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3858,(R Z7390 u77 77),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4230,Z7675,(R u68 Z168 68)⟩,⟨Z1123,Z5107,Z1123,Z1123⟩,⟨(R (R Z2053 u39 39) u56 56),(R (R Z5759 u106 106) u126 126),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u57 Z3011 57),Z6719,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4414 u126 126),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1328,Z5250,Z1328,Z1328⟩,⟨Z2254,(R (R Z5867 u124 124) u127 127),Z2254,Z2254⟩,⟨Z3446,Z6940,Z3446,Z3446⟩⟩,⟨⟨Z657,(R Z4751 u78 78),Z657,Z657⟩,⟨Z1566,(R Z5394 u124 124),Z1566,Z1566⟩,⟨Z2602,(R Z6242 u77 77),Z2602,Z2602⟩,⟨Z3707,(R Z7244 u46 46),Z3707,Z3707⟩⟩,⟨⟨Z941,(R Z4844 u78 78),Z941,Z941⟩,⟨(R u4 Z1834 4),(R Z5530 u126 126),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6494,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,⟨Z3883,Z7431,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4004 u78 78),Z7472,(R u65 Z24 65)⟩,⟨(R u68 Z1002 68),(R Z4877 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1905 117),(R Z5563 u124 124),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2916 57),(R Z6553 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z248,(R Z4288 u112 112),(R Z7744 u46 46),Z248⟩,⟨Z1172,(R Z5169 u124 124),Z1172,Z1172⟩,⟨Z2140,(R (R (R Z5788 u106 106) u126 126) u127 127),Z2140,Z2140⟩,⟨(R Z3180 u64 64),(R Z6774 u77 77),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z469,(R Z4596 u112 112),Z469,Z469⟩,⟨Z1398,(R Z5285 u112 112),Z1398,Z1398⟩,⟨(R Z2320 u46 46),Z6018,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3540,(R (R Z7064 u46 46) u77 77),Z3540,Z3540⟩⟩,⟨⟨(R u79 (R Z754 u77 77) 79),(R Z4776 u78 78),(R u79 (R Z754 u77 77) 79),(R u79 (R Z754 u77 77) 79)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R Z5429 u91 91) u126 126),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2669,Z6306,Z2669,Z2669⟩,⟨Z3759,(R (R Z7328 u46 46) u77 77),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4046 u78 78) u127 127),Z7536,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1056 117),(R (R (R Z4901 u78 78) u124 124) u126 126),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1959,(R (R Z5585 u124 124) u127 127),Z1959,Z1959⟩,⟨(R u121 Z2936 121),Z6602,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u103 (R u79 Z316 79) 103),(R (R Z4341 u91 91) u112 112),(R Z7791 u46 46),(R u103 (R u79 Z316 79) 103)⟩,⟨(R u120 Z1224 120),(R Z5193 u91 91),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2213,(R (R Z5815 u124 124) u127 127),Z2213,Z2213⟩,⟨Z3339,(R Z6825 u46 46),Z3339,Z3339⟩⟩,⟨⟨(R u4 Z554 4),(R Z4647 u127 127),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1470,(R (R Z5310 u124 124) u126 126),Z1470,Z1470⟩,⟨Z2413,Z6126,Z2413,Z2413⟩,⟨Z3586,(R Z7114 u46 46),Z3586,Z3586⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4796 u78 78) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1729,(R Z5475 u91 91),Z1729,Z1729⟩,⟨(R u53 Z2722 53),Z6366,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3800,(R Z7360 u77 77),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4186 u127 127),Z7615,(R u4 Z156 4)⟩,⟨Z1100,(R Z5086 u126 126),Z1100,Z1100⟩,⟨(R u103 Z2014 103),(R (R Z5691 u112 112) u126 126),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u57 Z2952 57),(R Z6674 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4386,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1290,(R (R Z5221 u91 91) u127 127),Z1290,Z1290⟩,⟨Z2236,(R (R Z5844 u112 112) u124 124),Z2236,Z2236⟩,⟨Z3415,Z6902,Z3415,Z3415⟩⟩,⟨⟨(R u68 Z592 68),(R Z4705 u127 127),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1517,(R Z5356 u112 112),Z1517,Z1517⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6196,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3641,(R Z7163 u46 46),Z3641,Z3641⟩⟩,⟨⟨Z901,(R Z4817 u78 78),Z901,Z901⟩,⟨(R u103 Z1802 103),(R Z5494 u91 91),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u117 Z2749 117),Z6438,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3866,Z7402,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4246 u126 126),(R Z7683 u46 46),(R u68 Z172 68)⟩,⟨Z1127,(R Z5113 u126 126),Z1127,Z1127⟩,⟨(R u120 (R u103 Z2062 103) 120),(R (R Z5765 u106 106) u124 124),(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨(R u57 Z3015 57),Z6733,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4474 u106 106),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1337,(R Z5257 u127 127),Z1337,Z1337⟩,⟨Z2261,Z5954,Z2261,Z2261⟩,⟨Z3471,(R Z6967 u46 46),Z3471,Z3471⟩⟩,⟨⟨Z664,(R Z4756 u78 78),Z664,Z664⟩,⟨(R u96 Z1581 96),(R (R Z5400 u112 112) u124 124),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2611,(R Z6254 u77 77),Z2611,Z2611⟩,⟨Z3713,Z7275,Z3713,Z3713⟩⟩,⟨⟨Z966,(R (R Z4859 u78 78) u106 106),Z966,Z966⟩,⟨(R u68 Z1848 68),(R (R Z5544 u106 106) u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2789 117),Z6510,(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨(R Z3967 u126 126),Z7439,(R Z3967 u126 126),(R Z3967 u126 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3985 u78 78),(R Z7449 u46 46),(R u1 Z9 1)⟩,⟨(R u4 Z973 4),(R (R (R Z4865 u78 78) u106 106) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1859 68),(R (R Z5550 u106 106) u127 127),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u120 Z2897 120),Z6524,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4251 u127 127),(R Z7701 u46 46),(R u1 Z180 1)⟩,⟨Z1135,(R Z5151 u106 106),Z1135,Z1135⟩,⟨(R u57 Z2086 57),(R (R (R Z5771 u106 106) u112 112) u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3073 u64 64),(R Z6744 u46 46),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4510 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1344,(R Z5272 u106 106),Z1344,Z1344⟩,⟨(R (R Z2290 u106 106) u112 112),Z5974,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3489,Z6992,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z737 79),(R Z4762 u78 78),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u128 (R u96 Z1636 96) 128),(R Z5411 u127 127),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2637,(R Z6272 u77 77),Z2637,Z2637⟩,⟨Z3726,(R Z7296 u77 77),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4024 u78 78) u112 112),Z7501,(R u65 Z32 65)⟩,⟨(R u68 Z1012 68),(R (R Z4883 u78 78) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1914 117),(R (R Z5569 u112 112) u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2922 57),Z6578,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z264,(R Z4307 u126 126),Z7760,Z264⟩,⟨(R Z1181 u119 119),(R (R Z5176 u112 112) u126 126),(R Z1181 u119 119),(R Z1181 u119 119)⟩,⟨(R Z2161 u46 46),(R Z5796 u112 112),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3231,Z6783,Z3231,Z3231⟩⟩,⟨⟨Z493,(R Z4609 u124 124),Z493,Z493⟩,⟨(R Z1415 u32 32),(R Z5291 u127 127),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2346 u77 77),Z6054,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3550,Z7076,Z3550,Z3550⟩⟩,⟨⟨Z771,(R (R Z4782 u78 78) u126 126),Z771,Z771⟩,⟨(R u1 Z1668 1),(R (R Z5453 u91 91) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2681,Z6326,Z2681,Z2681⟩,⟨Z3776,(R Z7340 u77 77),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4130 u91 91),Z7576,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1065 117),Z5064,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1968,(R Z5667 u106 106),Z1968,Z1968⟩,⟨(R u121 Z2941 121),Z6634,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z334,(R Z4346 u91 91),(R Z7833 u46 46),Z334⟩,⟨(R u57 Z1244 57),Z5202,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2220,(R (R Z5822 u112 112) u127 127),Z2220,Z2220⟩,⟨Z3355,Z6843,Z3355,Z3355⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4671 u112 112) u127 127),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1496 u77 77),(R (R Z5324 u91 91) u124 124),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R u103 (R u79 Z2445 79) 103),Z6150,(R u103 (R u79 Z2445 79) 103),(R u103 (R u79 Z2445 79) 103)⟩,⟨Z3595,Z7128,Z3595,Z3595⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4803 u78 78) u91 91) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1760 u106 106),(R (R Z5481 u91 91) u112 112),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2729 53),(R Z6386 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3830,(R (R Z7373 u46 46) u77 77),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4198,Z7643,(R u68 Z161 68)⟩,⟨Z1113,(R Z5094 u91 91),Z1113,Z1113⟩,⟨(R (R u103 Z2026 103) u119 119),(R (R Z5706 u124 124) u127 127),(R (R u103 Z2026 103) u119 119),(R (R u103 Z2026 103) u119 119)⟩,⟨(R u121 Z2981 121),(R Z6690 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4397,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1310,(R Z5228 u112 112),Z1310,Z1310⟩,⟨Z2241,(R (R (R Z5852 u112 112) u126 126) u127 127),Z2241,Z2241⟩,⟨Z3425,(R Z6920 u77 77),Z3425,Z3425⟩⟩,⟨⟨Z619,(R (R Z4722 u124 124) u126 126),Z619,Z619⟩,⟨(R u96 Z1527 96),(R (R Z5381 u106 106) u127 127),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6218 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3675,(R (R Z7184 u46 46) u77 77),Z3675,Z3675⟩⟩,⟨⟨Z914,(R (R Z4824 u78 78) u126 126),Z914,Z914⟩,⟨Z1818,(R (R Z5502 u91 91) u127 127),Z1818,Z1818⟩,⟨(R u53 Z2758 53),Z6470,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3876,(R Z7419 u46 46),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3990 u78 78) u91 91),Z7456,(R u1 Z15 1)⟩,⟨(R u4 Z982 4),(R (R Z4869 u78 78) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1864 68),Z5554,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u120 Z2901 120),Z6538,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u65 Z202 65),Z4266,Z7720,(R u65 Z202 65)⟩,⟨Z1151,(R Z5158 u112 112),Z1151,Z1151⟩,⟨Z2105,(R (R Z5777 u106 106) u126 126),Z2105,Z2105⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6760 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z447,(R Z4566 u106 106),Z447,Z447⟩,⟨Z1352,Z5277,Z1352,Z1352⟩,⟨Z2295,Z5990,Z2295,Z2295⟩,⟨Z3501,(R Z7018 u46 46),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z741 79),(R (R Z4767 u78 78) u127 127),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R Z5421 u91 91) u106 106),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R Z2660 u119 119),(R (R Z6280 u46 46) u77 77),(R Z2660 u119 119),(R Z2660 u119 119)⟩,⟨Z3737,(R (R Z7303 u46 46) u77 77),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4038 u78 78) u124 124),Z7512,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1018,(R (R (R Z4888 u78 78) u112 112) u127 127),Z1018,Z1018⟩,⟨Z1937,(R Z5574 u124 124),Z1937,Z1937⟩,⟨(R u57 Z2929 57),Z6584,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4313 u91 91),(R Z7778 u46 46),(R Z279 u78 78)⟩,⟨(R (R Z1206 u32 32) u56 56),(R Z5181 u126 126),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z2194,Z5802,Z2194,Z2194⟩,⟨(R Z3235 u64 64),Z6790,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4621 u112 112),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u96 Z1432 96),(R (R Z5296 u112 112) u126 126),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R (R (R Z2398 u78 78) u112 112) u126 126),Z6078,(R (R (R Z2398 u78 78) u112 112) u126 126),(R (R (R Z2398 u78 78) u112 112) u126 126)⟩,⟨Z3575,Z7083,Z3575,Z3575⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R Z4787 u78 78),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R u65 Z1694 65),(R (R Z5467 u91 91) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u120 Z2693 120),(R Z6336 u46 46),(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3784,(R (R Z7349 u46 46) u77 77),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4150 u106 106),Z7585,(R u4 Z144 4)⟩,⟨Z1076,(R Z5072 u127 127),Z1076,Z1076⟩,⟨Z1973,(R Z5673 u112 112),Z1973,Z1973⟩,⟨(R u121 Z2945 121),Z6654,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4362 u91 91) u126 126),(R Z7844 u46 46),(R u4 Z341 4)⟩,⟨(R u121 Z1268 121),(R (R Z5212 u91 91) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2224,(R Z5831 u127 127),Z2224,Z2224⟩,⟨Z3375,Z6853,Z3375,Z3375⟩⟩,⟨⟨(R u68 Z577 68),(R Z4687 u126 126),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1500,Z5332,Z1500,Z1500⟩,⟨Z2472,Z6162,Z2472,Z2472⟩,⟨Z3606,Z7134,Z3606,Z3606⟩⟩,⟨⟨Z879,(R (R Z4807 u78 78) u91 91),Z879,Z879⟩,⟨Z1765,(R (R Z5486 u91 91) u126 126),Z1765,Z1765⟩,⟨(R u53 Z2736 53),Z6410,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3840,(R (R Z7384 u46 46) u77 77),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4221,Z7657,(R u68 Z165 68)⟩,⟨Z1119,(R (R Z5100 u91 91) u126 126),Z1119,Z1119⟩,⟨Z2030,(R Z5755 u106 106),Z2030,Z2030⟩,⟨(R u57 Z3002 57),Z6714,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z387,Z4403,Z387,Z387⟩,⟨Z1322,(R Z5233 u126 126),Z1322,Z1322⟩,⟨Z2247,(R (R Z5861 u124 124) u127 127),Z2247,Z2247⟩,⟨Z3441,(R Z6929 u77 77),Z3441,Z3441⟩⟩,⟨⟨Z653,(R (R Z4726 u124 124) u127 127),Z653,Z653⟩,⟨(R (R Z1551 u78 78) u126 126),(R Z5388 u126 126),(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨Z2581,Z6226,Z2581,Z2581⟩,⟨Z3692,(R Z7223 u46 46),Z3692,Z3692⟩⟩,⟨⟨Z935,(R Z4841 u78 78),Z935,Z935⟩,⟨(R u4 Z1828 4),Z5524,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2762 53),(R Z6480 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3880,Z7428,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3995 u78 78),Z7466,(R u65 Z21 65)⟩,⟨(R u4 Z989 4),(R (R Z4874 u78 78) u126 126),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1891 53),(R Z5559 u112 112),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u128 (R u120 Z2905 120) 128),Z6549,(R u128 (R u120 Z2905 120) 128),(R u128 (R u120 Z2905 120) 128)⟩⟩,⟨⟨(R u65 Z214 65),Z4282,Z7736,(R u65 Z214 65)⟩,⟨Z1161,(R Z5164 u127 127),Z1161,Z1161⟩,⟨(R u121 Z2126 121),(R (R Z5782 u106 106) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6768 u77 77),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z461,(R (R Z4585 u106 106) u127 127),Z461,Z461⟩,⟨Z1367,(R Z5282 u124 124),Z1367,Z1367⟩,⟨(R Z2316 u46 46),Z6010,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3531,(R Z7053 u77 77),Z3531,Z3531⟩⟩,⟨⟨(R u79 Z751 79),(R Z4772 u78 78),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z5425 u91 91),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R Z2665 u119 119),Z6298,(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3750,(R (R Z7316 u46 46) u77 77),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4042 u78 78) u126 126),Z7522,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z4893 u78 78) u127 127),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1950 u46 46),(R Z5579 u126 126),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u121 Z2933 121),Z6589,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z304 u39 39),(R (R Z4330 u91 91) u106 106),Z7784,(R Z304 u39 39)⟩,⟨(R u120 Z1212 120),(R (R Z5190 u124 124) u126 126),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2207,(R Z5809 u126 126),Z2207,Z2207⟩,⟨Z3327,Z6797,Z3327,Z3327⟩⟩,⟨⟨Z546,(R Z4641 u126 126),Z546,Z546⟩,⟨Z1453,(R Z5302 u127 127),Z1453,Z1453⟩,⟨Z2402,Z6110,Z2402,Z2402⟩,⟨Z3582,Z7104,Z3582,Z3582⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R (R Z4792 u78 78) u112 112),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1718,(R (R (R Z5472 u91 91) u106 106) u127 127),Z1718,Z1718⟩,⟨(R u120 Z2705 120),Z6354,(R u120 Z2705 120),(R u120 Z2705 120)⟩,⟨Z3792,(R Z7357 u77 77),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4168,Z7594,(R u4 Z153 4)⟩,⟨Z1093,(R Z5081 u112 112),Z1093,Z1093⟩,⟨(R u103 Z2008 103),(R Z5680 u112 112),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u57 Z2949 57),Z6664,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4368 u91 91) u127 127),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1280 121),(R Z5216 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2233,(R (R Z5840 u112 112) u124 124),Z2233,Z2233⟩,⟨Z3390,(R Z6878 u46 46),Z3390,Z3390⟩⟩,⟨⟨(R u68 Z586 68),(R Z4692 u127 127),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1508,(R Z5338 u126 126),Z1508,Z1508⟩,⟨(R (R Z2480 u46 46) u64 64),Z6186,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3633,Z7155,Z3633,Z3633⟩⟩,⟨⟨Z888,(R (R (R Z4812 u78 78) u91 91) u127 127),Z888,Z888⟩,⟨(R u103 Z1796 103),(R (R (R Z5491 u91 91) u112 112) u124 124),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u117 Z2741 117),Z6428,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3859,(R (R Z7392 u46 46) u77 77),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4232,(R Z7678 u46 46),(R u68 Z169 68)⟩,⟨Z1124,(R Z5108 u112 112),Z1124,Z1124⟩,⟨(R (R Z2055 u39 39) u56 56),(R (R Z5760 u106 106) u127 127),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u57 Z3012 57),Z6721,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4415 u126 126),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1331,(R Z5251 u112 112),Z1331,Z1331⟩,⟨Z2256,(R (R Z5868 u126 126) u127 127),Z2256,Z2256⟩,⟨Z3458,(R Z6942 u46 46),Z3458,Z3458⟩⟩,⟨⟨Z658,(R Z4752 u78 78),Z658,Z658⟩,⟨Z1568,(R Z5395 u126 126),Z1568,Z1568⟩,⟨Z2607,(R Z6246 u77 77),Z2607,Z2607⟩,⟨Z3708,(R Z7253 u46 46),Z3708,Z3708⟩⟩,⟨⟨Z944,(R (R Z4846 u78 78) u124 124),Z944,Z944⟩,⟨(R u4 Z1836 4),(R Z5531 u127 127),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6496,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩,⟨Z3884,Z7432,Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4013 u78 78),(R Z7475 u46 46),(R u65 Z25 65)⟩,⟨(R u68 Z1004 68),(R Z4878 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1907 117),(R Z5564 u126 126),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2917 57),(R Z6554 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z249,Z4290,Z7754,Z249⟩,⟨(R Z1177 u119 119),(R Z5170 u126 126),(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨Z2151,Z5791,Z2151,Z2151⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z6775 u46 46) u77 77),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4599,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1403,Z5286,Z1403,Z1403⟩,⟨Z2321,Z6022,Z2321,Z2321⟩,⟨Z3543,(R Z7065 u77 77),Z3543,Z3543⟩⟩,⟨⟨(R u79 (R Z755 u77 77) 79),(R (R Z4777 u78 78) u112 112),(R u79 (R Z755 u77 77) 79),(R u79 (R Z755 u77 77) 79)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R Z5430 u91 91) u127 127),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2670,Z6310,Z2670,Z2670⟩,⟨Z3760,(R Z7329 u77 77),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4047 u78 78) u127 127),(R Z7561 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1058 117),(R (R (R Z4902 u78 78) u124 124) u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1961,(R (R Z5586 u126 126) u127 127),Z1961,Z1961⟩,⟨(R u121 Z2937 121),Z6606,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u79 Z321 79),(R (R Z4342 u91 91) u112 112),Z7794,(R u79 Z321 79)⟩,⟨(R u120 (R u96 Z1228 96) 120),Z5194,(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2214,(R (R Z5816 u126 126) u127 127),Z2214,Z2214⟩,⟨Z3341,Z6826,Z3341,Z3341⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4662 u112 112) u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1471,(R (R Z5311 u124 124) u127 127),Z1471,Z1471⟩,⟨(R (R Z2426 u15 15) u39 39),Z6130,(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨Z3589,Z7119,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4797 u78 78) u126 126),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1734,(R Z5476 u91 91),Z1734,Z1734⟩,⟨(R u53 Z2724 53),Z6370,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3801,(R Z7365 u77 77),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4190,Z7624,(R u4 Z157 4)⟩,⟨Z1101,(R Z5087 u127 127),Z1101,Z1101⟩,⟨(R u103 Z2016 103),(R (R Z5692 u112 112) u127 127),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u57 Z2953 57),(R Z6676 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4387,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1299,Z5223,Z1299,Z1299⟩,⟨Z2237,(R (R Z5845 u112 112) u126 126),Z2237,Z2237⟩,⟨Z3417,Z6910,Z3417,Z3417⟩⟩,⟨⟨Z605,(R Z4706 u127 127),Z605,Z605⟩,⟨Z1518,(R Z5362 u127 127),Z1518,Z1518⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6206,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3642,Z7164,Z3642,Z3642⟩⟩,⟨⟨Z905,(R Z4818 u78 78),Z905,Z905⟩,⟨(R u103 Z1803 103),(R (R Z5496 u91 91) u124 124),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u117 Z2750 117),Z6442,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3868,(R Z7407 u46 46),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4247 u126 126),Z7688,(R u68 Z173 68)⟩,⟨Z1128,(R Z5114 u127 127),Z1128,Z1128⟩,⟨(R u120 (R u103 Z2066 103) 120),(R (R Z5766 u106 106) u126 126),(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,⟨(R u121 Z3039 121),Z6735,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4491,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1338,(R Z5268 u106 106),Z1338,Z1338⟩,⟨Z2264,Z5958,Z2264,Z2264⟩,⟨Z3472,Z6968,Z3472,Z3472⟩⟩,⟨⟨Z666,(R (R Z4758 u78 78) u106 106),Z666,Z666⟩,⟨(R u96 (R u79 Z1582 79) 96),(R (R Z5401 u112 112) u126 126),(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨Z2613,(R Z6256 u77 77),Z2613,Z2613⟩,⟨Z3716,Z7280,Z3716,Z3716⟩⟩,⟨⟨(R Z967 u91 91),(R (R Z4860 u78 78) u106 106),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1851 68),(R Z5545 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2817 53),Z6512,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨(R Z3978 u78 78),(R Z7440 u46 46),(R Z3978 u78 78),(R Z3978 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3986 u78 78),Z7450,(R u1 Z11 1)⟩,⟨(R u4 Z976 4),(R (R (R Z4866 u78 78) u106 106) u126 126),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1860 68),Z5551,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u120 Z2898 120),Z6526,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4252 u127 127),Z7702,(R u1 Z181 1)⟩,⟨Z1137,(R (R Z5155 u106 106) u126 126),Z1137,Z1137⟩,⟨(R u57 Z2089 57),(R (R (R Z5772 u106 106) u112 112) u126 126),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3074 u64 64),Z6745,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z436 u77 77),(R Z4512 u127 127),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨Z1346,(R (R Z5274 u106 106) u124 124),Z1346,Z1346⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),Z5978,(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,⟨Z3493,(R Z6997 u46 46),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z738 79),(R Z4763 u78 78),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u96 Z1637 96),(R (R Z5415 u124 124) u126 126),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2639,(R Z6273 u77 77),Z2639,Z2639⟩,⟨Z3729,(R Z7297 u77 77),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4027 u78 78),Z7502,(R u65 Z33 65)⟩,⟨(R u68 Z1013 68),(R (R Z4884 u78 78) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1917 117),(R (R Z5570 u112 112) u126 126),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z2926 57),Z6580,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z270,(R Z4309 u127 127),(R Z7763 u46 46),Z270⟩,⟨Z1182,(R (R Z5177 u112 112) u127 127),Z1182,Z1182⟩,⟨(R Z2162 u46 46),(R Z5797 u112 112),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R Z3232 u64 64),Z6787,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4612 u124 124),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R Z1419 u32 32),(R Z5292 u112 112),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2347 u77 77),Z6058,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3563,Z7077,Z3563,Z3563⟩⟩,⟨⟨Z773,(R (R Z4783 u78 78) u127 127),Z773,Z773⟩,⟨(R u1 Z1672 1),(R (R Z5464 u91 91) u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2689 u56 56),Z6329,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3778,(R Z7343 u77 77),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4134,Z7578,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1067 117),Z5065,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1970,(R (R Z5669 u106 106) u124 124),Z1970,Z1970⟩,⟨(R u121 Z2942 121),(R Z6638 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4347 u91 91),(R Z7837 u46 46),(R u4 Z335 4)⟩,⟨(R u57 Z1245 57),(R Z5205 u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2221,(R Z5826 u126 126),Z2221,Z2221⟩,⟨Z3357,(R Z6844 u46 46),Z3357,Z3357⟩⟩,⟨⟨(R u4 Z564 4),(R Z4682 u124 124),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1497 u77 77),(R (R Z5325 u91 91) u126 126),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨Z2459,(R Z6153 u46 46),Z2459,Z2459⟩,⟨Z3596,Z7129,Z3596,Z3596⟩⟩,⟨⟨Z859,(R (R Z4804 u78 78) u91 91),Z859,Z859⟩,⟨Z1761,(R Z5482 u91 91),Z1761,Z1761⟩,⟨(R u53 Z2731 53),Z6394,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3833,(R (R Z7379 u46 46) u77 77),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4199,(R Z7648 u46 46),(R u68 Z162 68)⟩,⟨Z1114,(R (R Z5095 u91 91) u112 112),Z1114,Z1114⟩,⟨(R (R u103 Z2027 103) u119 119),(R (R Z5707 u126 126) u127 127),(R (R u103 Z2027 103) u119 119),(R (R u103 Z2027 103) u119 119)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z6692 u46 46),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u68 Z373 68),Z4398,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1311,Z5229,Z1311,Z1311⟩,⟨Z2242,(R Z5855 u126 126),Z2242,Z2242⟩,⟨Z3427,(R Z6923 u77 77),Z3427,Z3427⟩⟩,⟨⟨(R Z620 u15 15),(R (R Z4723 u124 124) u126 126),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u96 Z1528 96),Z5382,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2560,(R Z6220 u46 46),Z2560,Z2560⟩,⟨Z3677,Z7197,Z3677,Z3677⟩⟩,⟨⟨Z915,(R (R Z4825 u78 78) u127 127),Z915,Z915⟩,⟨(R u4 Z1822 4),(R (R (R Z5506 u91 91) u124 124) u126 126),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2759 53),Z6473,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3877,Z7420,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3992 u78 78) u91 91),(R Z7457 u46 46),(R u1 Z17 1)⟩,⟨(R u4 Z984 4),(R Z4870 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1871,(R Z5556 u124 124),Z1871,Z1871⟩,⟨(R u128 (R u120 Z2902 120) 128),Z6542,(R u128 (R u120 Z2902 120) 128),(R u128 (R u120 Z2902 120) 128)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4274 u106 106),(R Z7723 u46 46),(R u65 Z207 65)⟩,⟨Z1155,Z5159,Z1155,Z1155⟩,⟨(R u121 Z2121 121),(R (R Z5778 u106 106) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6761,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z450,(R (R Z4578 u106 106) u124 124),Z450,Z450⟩,⟨Z1358,(R Z5278 u112 112),Z1358,Z1358⟩,⟨Z2308,Z5994,Z2308,Z2308⟩,⟨Z3505,(R Z7023 u46 46),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z748 79),(R Z4768 u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u96 Z1644 96),(R Z5422 u91 91),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2661 u119 119),(R Z6284 u77 77),(R Z2661 u119 119),(R Z2661 u119 119)⟩,⟨Z3738,(R Z7304 u77 77),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4039 u78 78) u124 124),Z7513,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1023,(R Z4889 u78 78),Z1023,Z1023⟩,⟨(R Z1945 u46 46),(R Z5575 u126 126),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2930 121),(R Z6585 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4314 u91 91),Z7779,(R Z280 u78 78)⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z5182 u127 127),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2195,(R Z5804 u124 124),Z2195,Z2195⟩,⟨Z3237,Z6791,Z3237,Z3237⟩⟩,⟨⟨(R u79 Z526 79),(R Z4623 u112 112),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z5297 u112 112) u127 127),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),(R Z6086 u46 46),(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩,⟨Z3577,Z7086,Z3577,Z3577⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4789 u78 78) u106 106),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u65 Z1698 65),(R (R Z5468 u91 91) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 Z2698 120),Z6338,(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3786,(R Z7350 u77 77),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4164 u112 112),Z7586,(R u4 Z145 4)⟩,⟨Z1087,Z5074,Z1087,Z1087⟩,⟨Z1974,(R Z5677 u124 124),Z1974,Z1974⟩,⟨Z2946,(R Z6658 u46 46),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4365 u91 91) u127 127),(R Z7849 u46 46),(R u4 Z345 4)⟩,⟨(R u121 Z1270 121),(R Z5213 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2225,(R (R Z5835 u124 124) u126 126),Z2225,Z2225⟩,⟨Z3382,Z6866,Z3382,Z3382⟩⟩,⟨⟨(R u68 Z580 68),(R Z4689 u127 127),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1505,(R Z5333 u112 112),Z1505,Z1505⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6172 u77 77),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3613,Z7140,Z3613,Z3613⟩⟩,⟨⟨Z882,(R (R Z4808 u78 78) u91 91),Z882,Z882⟩,⟨(R Z1787 u39 39),(R (R Z5487 u91 91) u127 127),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u117 Z2738 117),Z6414,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3841,(R (R Z7388 u46 46) u77 77),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4223,Z7673,(R u68 Z166 68)⟩,⟨Z1121,(R (R Z5101 u91 91) u127 127),Z1121,Z1121⟩,⟨Z2045,(R Z5756 u106 106),Z2045,Z2045⟩,⟨(R u57 Z3003 57),(R Z6715 u77 77),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4410 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1325,(R Z5234 u127 127),Z1325,Z1325⟩,⟨Z2248,(R (R Z5862 u126 126) u127 127),Z2248,Z2248⟩,⟨Z3443,Z6934,Z3443,Z3443⟩⟩,⟨⟨Z654,(R (R Z4727 u124 124) u127 127),Z654,Z654⟩,⟨Z1553,(R Z5389 u127 127),Z1553,Z1553⟩,⟨Z2582,(R Z6234 u77 77),Z2582,Z2582⟩,⟨Z3696,Z7224,Z3696,Z3696⟩⟩,⟨⟨Z938,(R (R Z4842 u78 78) u112 112),Z938,Z938⟩,⟨(R u4 Z1831 4),(R Z5525 u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2763 53),Z6484,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3881,Z7429,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3996 u78 78),(R Z7470 u46 46),(R u65 Z22 65)⟩,⟨(R u4 Z990 4),(R (R Z4875 u78 78) u127 127),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5560,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u120 (R Z2908 u119 119) 120),Z6550,(R u120 (R Z2908 u119 119) 120),(R u120 (R Z2908 u119 119) 120)⟩⟩,⟨⟨(R Z225 u77 77),Z4283,(R Z7737 u46 46),(R Z225 u77 77)⟩,⟨Z1163,(R Z5165 u112 112),Z1163,Z1163⟩,⟨(R u121 Z2128 121),(R (R (R Z5786 u106 106) u124 124) u126 126),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6769 u77 77),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z462,(R (R Z4586 u106 106) u127 127),Z462,Z462⟩,⟨Z1394,(R Z5283 u126 126),Z1394,Z1394⟩,⟨(R Z2318 u46 46),(R Z6013 u46 46),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3533,(R Z7058 u77 77),Z3533,Z3533⟩⟩,⟨⟨(R u79 (R Z752 u77 77) 79),(R (R Z4774 u78 78) u106 106),(R u79 (R Z752 u77 77) 79),(R u79 (R Z752 u77 77) 79)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z5426 u91 91),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2666,Z6302,Z2666,Z2666⟩,⟨Z3756,(R Z7317 u77 77),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4043 u78 78) u126 126),(R Z7527 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1041 53),(R (R Z4896 u78 78) u126 126),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1951,(R Z5580 u127 127),Z1951,Z1951⟩,⟨(R u121 Z2934 121),Z6592,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),(R Z4334 u91 91),(R Z7787 u46 46),(R (R Z306 u15 15) u39 39)⟩,⟨(R u120 (R u96 Z1217 96) 120),(R (R Z5191 u124 124) u127 127),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z2210,(R Z5810 u127 127),Z2210,Z2210⟩,⟨Z3331,Z6803,Z3331,Z3331⟩⟩,⟨⟨(R u4 Z548 4),(R Z4643 u126 126),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1459,(R Z5305 u126 126),Z1459,Z1459⟩,⟨Z2404,Z6114,Z2404,Z2404⟩,⟨Z3583,Z7107,Z3583,Z3583⟩⟩,⟨⟨(R u1 Z814 1),(R Z4793 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1724,(R Z5473 u91 91),Z1724,Z1724⟩,⟨(R Z2716 u124 124),Z6358,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3793,(R (R Z7358 u46 46) u77 77),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4178 u124 124),(R Z7601 u46 46),(R u4 Z154 4)⟩,⟨Z1098,Z5082,Z1098,Z1098⟩,⟨(R u103 Z2010 103),(R Z5685 u126 126),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u57 Z2950 57),Z6666,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4374,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1288,(R (R Z5219 u91 91) u124 124),Z1288,Z1288⟩,⟨Z2234,(R (R Z5841 u112 112) u126 126),Z2234,Z2234⟩,⟨Z3412,(R Z6897 u46 46),Z3412,Z3412⟩⟩,⟨⟨(R u68 Z587 68),(R Z4702 u126 126),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1509,(R Z5339 u127 127),Z1509,Z1509⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6190,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3637,(R Z7159 u46 46),Z3637,Z3637⟩⟩,⟨⟨Z895,(R Z4814 u78 78),Z895,Z895⟩,⟨(R u103 Z1797 103),(R (R (R Z5492 u91 91) u112 112) u126 126),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u117 Z2747 117),Z6430,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3860,(R (R Z7393 u46 46) u77 77),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4242 u124 124),Z7679,(R u68 Z170 68)⟩,⟨Z1125,Z5109,Z1125,Z1125⟩,⟨(R u103 Z2057 103),(R (R Z5761 u106 106) u112 112),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u57 Z3013 57),(R Z6727 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4418 u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1335,Z5252,Z1335,Z1335⟩,⟨Z2258,(R (R (R Z5872 u124 124) u126 126) u127 127),Z2258,Z2258⟩,⟨Z3469,Z6944,Z3469,Z3469⟩⟩,⟨⟨Z660,(R (R Z4753 u78 78) u91 91),Z660,Z660⟩,⟨Z1571,(R Z5396 u127 127),Z1571,Z1571⟩,⟨Z2608,(R Z6250 u77 77),Z2608,Z2608⟩,⟨Z3710,(R Z7261 u46 46),Z3710,Z3710⟩⟩,⟨⟨Z956,(R (R Z4847 u78 78) u126 126),Z956,Z956⟩,⟨(R u4 Z1837 4),(R Z5542 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2785 117),Z6501,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3885,Z7434,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4016 u78 78),(R Z7479 u46 46),(R u65 Z28 65)⟩,⟨(R u68 Z1006 68),(R (R Z4880 u78 78) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z5565 u127 127),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u57 Z2918 57),(R Z6556 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z250,Z4294,(R Z7755 u46 46),Z250⟩,⟨(R Z1178 u119 119),(R Z5171 u127 127),(R Z1178 u119 119),(R Z1178 u119 119)⟩,⟨(R Z2157 u46 46),(R Z5793 u124 124),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6776 u77 77),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R Z490 u106 106),Z4600,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1404,Z5287,Z1404,Z1404⟩,⟨Z2342,Z6042,Z2342,Z2342⟩,⟨Z3545,Z7069,Z3545,Z3545⟩⟩,⟨⟨(R u79 Z756 79),(R Z4778 u78 78),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5446 u91 91),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2674,Z6314,Z2674,Z2674⟩,⟨Z3762,(R Z7334 u77 77),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4048 u78 78) u127 127),Z7567,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1059 117),(R (R (R Z4903 u78 78) u126 126) u127 127),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1963,(R Z5663 u106 106),Z1963,Z1963⟩,⟨(R u121 Z2938 121),(R Z6614 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u103 (R u79 Z322 79) 103),(R (R Z4343 u91 91) u112 112),(R Z7808 u46 46),(R u103 (R u79 Z322 79) 103)⟩,⟨Z1235,Z5199,Z1235,Z1235⟩,⟨Z2215,(R Z5817 u112 112),Z2215,Z2215⟩,⟨Z3351,Z6829,Z3351,Z3351⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4664 u112 112) u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1472,(R (R Z5312 u126 126) u127 127),Z1472,Z1472⟩,⟨(R u103 Z2438 103),Z6134,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3591,Z7120,Z3591,Z3591⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4798 u78 78) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1735,(R (R Z5478 u91 91) u124 124),Z1735,Z1735⟩,⟨(R u53 Z2725 53),Z6374,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3803,(R (R Z7366 u46 46) u77 77),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4194 u91 91),(R Z7627 u46 46),(R u4 Z158 4)⟩,⟨Z1105,(R Z5088 u91 91),Z1105,Z1105⟩,⟨(R u103 Z2018 103),(R Z5700 u126 126),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u57 Z2954 57),Z6678,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4390,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1300,(R Z5225 u106 106),Z1300,Z1300⟩,⟨Z2238,(R (R Z5846 u112 112) u127 127),Z2238,Z2238⟩,⟨Z3418,(R Z6913 u46 46),Z3418,Z3418⟩⟩,⟨⟨Z607,(R Z4707 u127 127),Z607,Z607⟩,⟨Z1519,(R Z5373 u106 106),Z1519,Z1519⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6210,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3647,(R Z7167 u46 46),Z3647,Z3647⟩⟩,⟨⟨Z908,(R (R Z4819 u78 78) u112 112),Z908,Z908⟩,⟨Z1805,(R (R Z5497 u91 91) u126 126),Z1805,Z1805⟩,⟨(R u117 Z2751 117),Z6450,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3873,Z7408,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4248 u126 126),(R Z7693 u46 46),(R u68 Z174 68)⟩,⟨Z1129,(R Z5131 u112 112),Z1129,Z1129⟩,⟨(R u120 Z2068 120),(R (R Z5767 u106 106) u127 127),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3060,Z6738,Z3060,Z3060⟩⟩,⟨⟨(R u65 Z421 65),(R Z4505 u126 126),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1339,(R Z5269 u106 106),Z1339,Z1339⟩,⟨Z2266,Z5962,Z2266,Z2266⟩,⟨Z3475,Z6976,Z3475,Z3475⟩⟩,⟨⟨Z669,(R Z4759 u78 78),Z669,Z669⟩,⟨(R u96 (R u79 Z1587 79) 96),(R (R Z5402 u112 112) u127 127),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨Z2623,(R Z6258 u77 77),Z2623,Z2623⟩,⟨Z3718,(R Z7283 u46 46),Z3718,Z3718⟩⟩,⟨⟨(R Z968 u91 91),(R (R (R Z4861 u78 78) u106 106) u112 112),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1853 68),(R Z5546 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2819 53),Z6514,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨(R Z3979 u78 78),Z7441,(R Z3979 u78 78),(R Z3979 u78 78)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28443 ok28443)
