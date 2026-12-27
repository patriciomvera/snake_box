import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s20693 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1026915279752036396) (lf 90117) (lf 90117)) (node (lf 11611234443) (lf 8117540246923703418892) (lf 11611234443) (lf 11611234443)) (lf 5839167571) (lf 14093884496544902529118)) (node (node (lf 13624369291) (lf 139651667968076) (lf 13624369291) (lf 13624369291)) (node (lf 417827) (lf 7969876246530466807864) (lf 417827) (lf 417827)) (lf 1876195) (lf 3375413)) (node (node (lf 98966248267908) (lf 1044959917515800588) (lf 98966248267908) (lf 98966248267908)) (lf 138551150198964) (lf 7584194661) (lf 3539315)) (node (node (lf 855771350710796430) (lf 1022435875017654328) (lf 855771350710796430) (lf 855771350710796430)) (lf 13490512069) (lf 2023669) (lf 1089656))) (node (node (node (lf 1597603) (lf 113261375242286) (lf 1597603) (lf 1597603)) (node (lf 97318390243469) (lf 7969822183543728963604) (lf 97318390243469) (lf 97318390243469)) (lf 102762974726248130400632900) (lf 17249042672)) (node (node (lf 43433863667727) (lf 15301640276) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702859493557) (lf 140751985410136) (lf 134702859493557) (lf 134702859493557)) (lf 108203214782563847118798886) (lf 3522875)) (node (node (lf 5972893717) (lf 1022431474555158548) (lf 5972893717) (lf 5972893717)) (lf 8523341883) (lf 15906676909) (lf 3506557)) (node (node (lf 88255274414894044227608580) (lf 15235252318) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 13893197963) (lf 8389566565) (lf 1026919677798285340))) (node (node (node (lf 1368199) (lf 963869282075836468) (lf 1368199) (lf 1368199)) (node (lf 105015240155303) (lf 140750106050582) (lf 105015240155303) (lf 105015240155303)) (lf 1108004270018969750) (lf 3244303)) (node (node (lf 401425) (lf 139652339056726) (lf 401425) (lf 401425)) (lf 466997) (lf 62129454227529) (lf 3391829)) (node (node (lf 102815008776331) (lf 1022425977399590938) (lf 102815008776331) (lf 102815008776331)) (lf 175926021652528) (lf 17114734831) (lf 11543085061)) (node (node (lf 1035923583082487942) (lf 1022435876628267088) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 121510062301325) (lf 1040503) (lf 1035953265466703900))) (node (node (node (lf 1384601) (lf 117660227125306) (lf 1384601) (lf 1384601)) (node (lf 7583703085) (lf 140750106263600) (lf 7583703085) (lf 7583703085)) (lf 120960373571738) (lf 3244321)) (node (node (lf 12013707411) (lf 139654083887216) (lf 12013707411) (lf 12013707411)) (lf 105016045559963) (lf 811051) (lf 3506533)) (node (node (lf 2080595991) (lf 1022425978204897318) (lf 2080595991) (lf 2080595991)) (lf 118211393151171) (lf 141303419314385) (lf 13825531982)) (node (node (lf 15637749927) (lf 8117243009348296425484) (lf 15637749927) (lf 15637749927)) (lf 1071971074416656526) (lf 1711436586065756252) (lf 10603888670)))) (node (node (node (node (lf 548875) (lf 117659287601196) (lf 548875) (lf 548875)) (node (lf 12550758563) (lf 6789077437138304417806) (lf 12550758563) (lf 12550758563)) (lf 14430134467) (lf 115457101795695841518534718)) (node (node (lf 42334217707533) (lf 117661569302606) (lf 42334217707533) (lf 42334217707533)) (node (lf 12550824099) (lf 1153042463234687032) (lf 12550824099) (lf 12550824099)) (lf 57731139018789) (lf 3506485)) (node (node (lf 118207768879251) (lf 1022424877082640398) (lf 118207768879251) (lf 118207768879251)) (lf 516155) (lf 8389501029) (lf 3424633)) (node (node (lf 1297053187236364304) (lf 990893081346408504) (lf 1297053187236364304) (lf 1297053187236364304)) (lf 14027399365) (lf 2023651) (lf 16912449543))) (node (node (node (lf 303109) (lf 95665565368366) (lf 303109) (lf 303109)) (node (lf 6936768500368374268044) (lf 936852086518841364) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 48934106587159) (lf 3547567)) (node (node (lf 113811198828687) (lf 16912449620) (lf 113811198828687) (lf 113811198828687)) (node (lf 9002857885867424759972) (lf 8117540274411494113342) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 9076870068535266394278) (lf 3440961)) (node (node (lf 10268893333) (lf 1044959918052671508) (lf 10268893333) (lf 10268893333)) (lf 8523341871) (lf 1957999) (lf 3408255)) (node (node (lf 125906229502117) (lf 140752723623998) (lf 125906229502117) (lf 125906229502117)) (lf 51132727140421) (lf 7852564533) (lf 13690830876))) (node (node (node (lf 598057) (lf 98964100251700) (lf 598057) (lf 598057)) (node (lf 7010555477762724118670) (lf 7010591495007622332442) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 66526426865737) (lf 3277077)) (node (node (lf 11879456911) (lf 8855473100950141190230) (lf 11879456911) (lf 11879456911)) (lf 8120639541) (lf 1080992019110461608) (lf 3178841)) (node (node (lf 12550627467) (lf 1044959918455324698) (lf 12550627467) (lf 12550627467)) (lf 13624729795) (lf 16040911055) (lf 12080021509)) (node (node (lf 3288670247) (lf 1022438076188426328) (lf 3288670247) (lf 3288670247)) (lf 8707800064226900869260) (lf 17114783975) (lf 126451891093532))) (node (node (node (lf 1138699) (lf 12483231802) (lf 1138699) (lf 1138699)) (node (lf 132503030849709) (lf 990888681353740336) (lf 132503030849709) (lf 132503030849709)) (lf 51132995575837) (lf 3260709)) (node (node (lf 14161240211) (lf 1135032458745413732) (lf 14161240211) (lf 14161240211)) (lf 105015911276699) (lf 1958125) (lf 3457383)) (node (node (lf 6375596055) (lf 1022424879364341808) (lf 6375596055) (lf 6375596055)) (lf 8486430125394151096454) (lf 9445818464107210014928) (lf 1106004)) (node (node (lf 12416589993) (lf 846773496364531724) (lf 12416589993) (lf 12416589993)) (lf 44535523155985) (lf 141304224719037) (lf 131951999451166)))) (node (node (node (node (lf 1204359) (lf 139649520484396) (lf 1204359) (lf 1204359)) (node (lf 11068262641749675245580) (lf 855762000834707470) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 51133264076883) (lf 1153061708850118846)) (node (node (lf 81000834017453136398098436) (lf 138552290541646) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 31339638464533) (lf 972881985733853246) (lf 31339638464533) (lf 31339638464533)) (lf 134705812644005) (lf 3424567)) (node (node (lf 7895918115861830975622) (lf 1022399588717477908) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 516143) (lf 8389500973) (lf 3539321)) (node (node (lf 12013838499) (lf 140749837393976) (lf 12013838499) (lf 12013838499)) (lf 15638077641) (lf 1859763) (lf 131949449314309))) (node (node (node (lf 1351813) (lf 131953073193006) (lf 1351813) (lf 1351813)) (node (lf 8707709974640019669132) (lf 140750106034196) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 52232641372183) (lf 3227913)) (node (node (lf 7600842271574514024582) (lf 1144039658134208596) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 9002857885867424645268) (lf 1153042464845299792) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1908841) (lf 3162439)) (node (node (lf 14563877013) (lf 1022431474689376278) (lf 14563877013) (lf 14563877013)) (lf 140200551768223) (lf 7584210991) (lf 3539327)) (node (node (lf 1368103) (lf 1022438074846249028) (lf 1368103) (lf 1368103)) (lf 100344237589254090412032012) (lf 16443547829) (lf 125351037141020))) (node (node (node (lf 1384583) (lf 131953475846196) (lf 1384583) (lf 1384583)) (node (lf 8781505959783715618958) (lf 140750106083354) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 14564376776) (lf 3211543)) (node (node (lf 14027202705) (lf 15301804132) (lf 14027202705) (lf 14027202705)) (lf 101716906541208) (lf 909421) (lf 3244383)) (node (node (lf 6241361947) (lf 124807187562532) (lf 6241361947) (lf 6241361947)) (lf 918844288368394372) (lf 16040714415) (lf 12482723845)) (node (node (lf 3825541157) (lf 1044959922884509788) (lf 3825541157) (lf 3825541157)) (lf 44535523106831) (lf 13872496543863466164312) (lf 9297942726354516951070))) (node (node (node (lf 9597722763) (lf 927853681478058060) (lf 9597722763) (lf 9597722763)) (node (lf 1080961229026328744) (lf 972880885953790008) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 16913244364) (lf 3309863)) (node (node (lf 46732801155093) (lf 1022418279878557708) (lf 46732801155093) (lf 46732801155093)) (lf 855787295844155546) (lf 1958115) (lf 3408241)) (node (node (lf 87421577519247) (lf 103366441852984) (lf 87421577519247) (lf 87421577519247)) (lf 5436416071) (lf 9445818464106941382832) (lf 15301640197)) (node (node (lf 3154485291) (lf 1153022669072302092) (lf 3154485291) (lf 3154485291)) (lf 132505178595533) (lf 139104664395965) (lf 783720898799976492)))) (node (node (node (node (lf 1335435) (lf 102266258800686) (lf 1335435) (lf 1335435)) (node (lf 11068532859376786243596) (lf 8117261028144852451348) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 51133264076869) (lf 141304359002353)) (node (node (lf 918813498284261508) (lf 1026938369496236116) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103916265447603) (lf 140750777450566) (lf 103916265447603) (lf 103916265447603)) (lf 9003056068993060733092) (lf 3391803)) (node (node (lf 204823) (lf 103364025933844) (lf 204823) (lf 204823)) (lf 8523341871) (lf 16175177933) (lf 3391869)) (node (node (lf 55528894341157) (lf 124808529936464) (lf 55528894341157) (lf 55528894341157)) (lf 13893214411) (lf 8389599349) (lf 11543085084))) (node (node (node (lf 319495) (lf 102266661453876) (lf 319495) (lf 319495)) (node (lf 91277957943850287122169894) (lf 846761402407534614) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1108004270019068102) (lf 3195149)) (node (node (lf 5435957263) (lf 125358687682646) (lf 5435957263) (lf 5435957263)) (lf 11437512784544570687526) (lf 62129454243913) (lf 3490125)) (node (node (lf 32437539397651) (lf 1022413882771505178) (lf 32437539397651) (lf 32437539397651)) (lf 139650795946142) (lf 8523735119) (lf 10604290078)) (node (node (lf 88859811084653856798556166) (lf 1022431477910601798) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 112713566560397) (lf 8121147479) (lf 16107044892))) (node (node (node (lf 1646725) (lf 112162668904506) (lf 1646725) (lf 1646725)) (node (lf 62125695688749) (lf 846777896827027504) (lf 62125695688749) (lf 62125695688749)) (lf 14832722075) (lf 3162395)) (node (node (lf 1812127763) (lf 15436021862) (lf 1812127763) (lf 1812127763)) (lf 11585104751532957909018) (lf 892971) (lf 3514795)) (node (node (lf 6241361941) (lf 1022413883576811558) (lf 6241361941) (lf 6241361941)) (lf 1026932878649892996) (lf 13577312605488510992432) (lf 13691297868)) (node (node (lf 7046897705) (lf 6789068428839538032652) (lf 7046897705) (lf 7046897705)) (lf 113813078204559) (lf 1040507) (lf 9297996769550045495326))) (node (node (node (lf 10403045515) (lf 126457528238156) (lf 10403045515) (lf 10403045515)) (node (lf 1466419) (lf 7674701319752812838968) (lf 1466419) (lf 1466419)) (lf 1576312102153994270) (lf 3440943)) (node (node (lf 810731505810817156) (lf 1022431474018287628) (lf 810731505810817156) (lf 810731505810817156)) (lf 139100906021045) (lf 1859755) (lf 3506545)) (node (node (lf 87421510402190) (lf 1022424879901212728) (lf 87421510402190) (lf 87421510402190)) (lf 7047028805) (lf 974899) (lf 15436144742)) (node (node (lf 3959775243) (lf 1044938477039058956) (lf 3959775243) (lf 3959775243)) (lf 1080978823360118928) (lf 1153060609204125884) (lf 112161729380396))))) (node (node (node (node (node (lf 90119) (lf 1035922479140995116) (lf 90119) (lf 90119)) (node (lf 11745452195) (lf 1153040261258608652) (lf 11745452195) (lf 11745452195)) (lf 5704933443) (lf 14093884496544902529086)) (node (node (lf 7453250302387237781643) (lf 1035940072535146572) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550840499) (lf 8117450199120411656248) (lf 12550840499) (lf 12550840499)) (lf 1892579) (lf 3391797)) (node (node (lf 1237015) (lf 140752723214348) (lf 1237015) (lf 1237015)) (lf 138551150198956) (lf 8389533805) (lf 3252619)) (node (node (lf 253981) (lf 972878682836893752) (lf 253981) (lf 253981)) (lf 14027399367) (lf 2007267) (lf 1106040))) (node (node (node (lf 7158066364012550996100) (lf 927837188803641390) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915728511117) (lf 8117396136133673811988) (lf 103915728511117) (lf 103915728511117)) (lf 102762974726248130400632852) (lf 3162371)) (node (node (lf 81604190059559036492267526) (lf 15435874388) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 101716973625493) (lf 140752253845596) (lf 101716973625493) (lf 101716973625493)) (lf 108203214782563297027211302) (lf 3350935)) (node (node (lf 466969) (lf 1022435872601735188) (lf 466969) (lf 466969)) (lf 34638576082975) (lf 16980484301) (lf 3539325)) (node (node (lf 99517413499043) (lf 127558584074344) (lf 99517413499043) (lf 99517413499043)) (lf 1663171) (lf 8389566549) (lf 1035926877187244060))) (node (node (node (lf 1630343) (lf 12080283700) (lf 1630343) (lf 1630343)) (node (lf 97318524477583) (lf 1153040261929697302) (lf 97318524477583) (lf 97318524477583)) (lf 1108003719927611542) (lf 3260687)) (node (node (lf 663569) (lf 8486529212276024311894) (lf 663569) (lf 663569)) (lf 8120639541) (lf 66528037642281) (lf 3424597)) (node (node (lf 10671579275) (lf 1022431474957811738) (lf 10671579275) (lf 10671579275)) (lf 4765294659) (lf 16175194319) (lf 11543814188)) (node (node (lf 1035923583015338118) (lf 1044959922079203408) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 121509793800333) (lf 7986798679) (lf 1080989262411497500))) (node (node (node (lf 1646745) (lf 125356808634426) (lf 1646745) (lf 1646745)) (node (lf 7583703057) (lf 8117423173124600873008) (lf 7583703057) (lf 7583703057)) (lf 14094516378) (lf 3277089)) (node (node (lf 14161191059) (lf 16912449656) (lf 14161191059) (lf 14161191059)) (lf 103916399648939) (lf 1007659) (lf 3359079)) (node (node (lf 2080595983) (lf 1044959919260631078) (lf 2080595983) (lf 2080595983)) (lf 127007486173379) (lf 141303419314353) (lf 688133)) (node (node (lf 11879653541) (lf 846761401736445964) (lf 11879653541) (lf 11879653541)) (lf 1071970524325265550) (lf 1711436586065690716) (lf 1026907583170641950)))) (node (node (node (node (lf 286739) (lf 131952938975276) (lf 286739) (lf 286739)) (node (lf 12550758539) (lf 846777894545326094) (lf 12550758539) (lf 12550758539)) (lf 14430134419) (lf 141304358953151)) (node (node (lf 42334217805837) (lf 126457662455886) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550824083) (lf 882809993186279486) (lf 12550824083) (lf 12550824083)) (lf 107598678076773038304280644) (lf 3522869)) (node (node (lf 118208171548823) (lf 1022431474152505358) (lf 118208171548823) (lf 118208171548823)) (lf 4228341807) (lf 7315693645) (lf 3449251)) (node (node (lf 2617548835) (lf 1044959920468590648) (lf 2617548835) (lf 2617548835)) (lf 14564270277) (lf 2023635) (lf 16912539772))) (node (node (node (lf 565253) (lf 117659421818926) (lf 565253) (lf 565253)) (node (lf 8707709976289488486564) (lf 972880883537870868) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 52232775721031) (lf 3383707)) (node (node (lf 6420178585566483398790) (lf 17046683732) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9002857885867424759956) (lf 1153040264614051902) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 8781695141208057757862) (lf 3473729)) (node (node (lf 12416393367) (lf 140752723279892) (lf 12416393367) (lf 12416393367)) (lf 105015911243935) (lf 7584211047) (lf 3441023)) (node (node (lf 8412490009117514285188) (lf 1022425980218163268) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 44535388872717) (lf 7852433461) (lf 112158239719452))) (node (node (node (lf 79791760605869320014184452) (lf 117659824472116) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8781505959783715651750) (lf 1153022670011826202) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 66526426865689) (lf 3293461)) (node (node (lf 14026940559) (lf 1035945570093285462) (lf 14026940559) (lf 14026940559)) (lf 12416614568) (lf 8855486620552901755048) (lf 3277145)) (node (node (lf 837756402512576650) (lf 140752723329050) (lf 837756402512576650) (lf 837756402512576650)) (lf 8338874188302428700867) (lf 16040911023) (lf 12080685108)) (node (node (lf 3825541159) (lf 1044959922616074328) (lf 3825541159) (lf 3825541159)) (lf 8707854109071898132620) (lf 17114783959) (lf 131949449314332))) (node (node (node (lf 1006739467) (lf 138550948364346) (lf 1006739467) (lf 1006739467)) (node (lf 132503030833321) (lf 855787295641944120) (lf 132503030833321) (lf 132503030833321)) (lf 68725718556701) (lf 3309861)) (node (node (lf 7748434236364146507923) (lf 1022398488668962828) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 105015911211163) (lf 1941731) (lf 3359083)) (node (node (lf 4228112399) (lf 1022438073504071728) (lf 4228112399) (lf 4228112399)) (lf 8486466154191170060422) (lf 9445818464107210014896) (lf 14362001413)) (node (node (lf 15637815465) (lf 1153018271025725452) (lf 15637815465) (lf 15637815465)) (lf 12396576851988690042896) (lf 141304224653533) (lf 10604183582)))) (node (node (node (node (lf 1335431) (lf 1080958476622889004) (lf 1335431) (lf 1335431)) (node (lf 11068532859376786292772) (lf 1153049057485979662) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 48933972369477) (lf 140754603131070)) (node (node (lf 112711552835723) (lf 8855473096552094679118) (lf 112711552835723) (lf 112711552835723)) (node (lf 11363716797751741530148) (lf 104466221875262) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 9003074085041039229124) (lf 3473719)) (node (node (lf 963857191877664902) (lf 1022407285298987028) (lf 963857191877664902) (lf 963857191877664902)) (lf 516127) (lf 7315497005) (lf 3187075)) (node (node (lf 11476983971) (lf 124807321976894) (lf 11476983971) (lf 11476983971)) (lf 15638143177) (lf 1728691) (lf 131949449314311))) (node (node (node (lf 1613957) (lf 11677925422) (lf 1613957) (lf 1613957)) (node (lf 8707709976289488437388) (lf 7969849205141493235732) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 119311441748167) (lf 3260681)) (node (node (lf 1187857) (lf 1080990361923141716) (lf 1187857) (lf 1187857)) (node (lf 4228325415) (lf 1153042465382170712) (lf 4228325415) (lf 4228325415)) (lf 62129454243941) (lf 3227975)) (node (node (lf 14564139161) (lf 1022435872735952918) (lf 14564139161) (lf 14564139161)) (lf 105015844126878) (lf 8523735143) (lf 98959536390151)) (node (node (lf 3154452519) (lf 124807723860036) (lf 3154452519) (lf 3154452519)) (lf 100344827939109294114947084) (lf 2023543) (lf 14362001436))) (node (node (node (lf 1646727) (lf 12080578612) (lf 1646727) (lf 1646727)) (node (lf 8781505959233624260750) (lf 140750106165284) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 14564376728) (lf 3227927)) (node (node (lf 1204243) (lf 138553766936676) (lf 1204243) (lf 1204243)) (lf 1531963) (lf 893027) (lf 3277151)) (node (node (lf 15944730714125) (lf 1022424878559035428) (lf 15944730714125) (lf 15944730714125)) (lf 8412634141899923931268) (lf 1974385) (lf 12483338298)) (node (node (lf 7046766629) (lf 127558583386206) (lf 7046766629) (lf 7046766629)) (lf 52232238784527) (lf 13872496543863466164280) (lf 9371729702649489375262))) (node (node (node (lf 10403029131) (lf 13690896460) (lf 10403029131) (lf 10403029131)) (node (lf 1080961229026328720) (lf 990895284463304760) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 69825364418639) (lf 3375405)) (node (node (lf 46732801187861) (lf 124807187365900) (lf 46732801187861) (lf 46732801187861)) (lf 846779546229620890) (lf 1958091) (lf 3441009)) (node (node (lf 105014032031895) (lf 124807187726392) (lf 105014032031895) (lf 105014032031895)) (lf 5973286983) (lf 9445818463007429755056) (lf 15301640199)) (node (node (lf 3959791659) (lf 855787292689154060) (lf 3959791659) (lf 3959791659)) (lf 132505178595473) (lf 139104127525053) (lf 95669054717996)))) (node (node (node (node (lf 1597579) (lf 9297996778346138517550) (lf 1597579) (lf 1597579)) (node (lf 103915728511147) (lf 1153006176934510612) (lf 103915728511147) (lf 103915728511147)) (lf 51133264076821) (lf 141304291885296)) (node (node (lf 918828891447050372) (lf 1035945568885194836) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103915996995749) (lf 140751448539216) (lf 103915996995749) (lf 103915996995749)) (lf 9003074083391570215076) (lf 3440955)) (node (node (lf 5972893719) (lf 124807187431444) (lf 5972893719) (lf 5972893719)) (lf 8523341855) (lf 16175177901) (lf 3416479)) (node (node (lf 88253503491431971867082756) (lf 118759873077336) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1679563) (lf 8121131109) (lf 11677319196))) (node (node (node (lf 581639) (lf 112162266251316) (lf 581639) (lf 581639)) (node (lf 91277957943850287122169870) (lf 8117360108436166410262) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 972895731106496662) (lf 3244301)) (node (node (lf 139277) (lf 131955757547606) (lf 139277) (lf 139277)) (lf 11437512784544570687510) (lf 66527500755017) (lf 3244369)) (node (node (lf 10404098780955983101962) (lf 1022418280818081818) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 516153) (lf 8523735087) (lf 10604306462)) (node (node (lf 783718705347707014) (lf 1022435875957178438) (lf 783718705347707014) (lf 783718705347707014)) (lf 121509793849485) (lf 991351) (lf 983068))) (node (node (node (lf 1253521) (lf 113262180548666) (lf 1253521) (lf 1253521)) (node (lf 3288719401) (lf 1153022671488221232) (lf 3288719401) (lf 3288719401)) (lf 14765670602) (lf 3244315)) (node (node (lf 5570256915) (lf 138553901154406) (lf 5570256915) (lf 5570256915)) (lf 11585104751532957843482) (lf 909411) (lf 3391845)) (node (node (lf 6241361933) (lf 1022418281623388198) (lf 6241361933) (lf 6241361933)) (lf 1630279) (lf 13577312605488510795824) (lf 13690830855)) (node (node (lf 11342766245) (lf 846758103201513484) (lf 11342766245) (lf 11342766245)) (lf 131405532684431) (lf 1007675) (lf 112160789856286))) (node (node (node (lf 11476787339) (lf 131955086458956) (lf 11476787339) (lf 11476787339)) (node (lf 434227) (lf 7969849224932702535736) (lf 434227) (lf 434227)) (lf 1576329145188270110) (lf 3457327)) (node (node (lf 83572884127876) (lf 1022435872064864268) (lf 83572884127876) (lf 83572884127876)) (lf 139100906021037) (lf 1663147) (lf 3359091)) (node (node (lf 104464276209814) (lf 1022425979412856888) (lf 104464276209814) (lf 104464276209814)) (lf 5973352521) (lf 811059) (lf 16107217008)) (node (node (lf 11745468587) (lf 140750105968652) (lf 11745468587) (lf 11745468587)) (lf 1080978823360086160) (lf 1153060608667254972) (lf 113261241024556))))) (node (node (node (node (node (lf 155655) (lf 1080958476085788716) (lf 155655) (lf 155655)) (node (lf 12550791339) (lf 990868890144440332) (lf 12550791339) (lf 12550791339)) (lf 5704933395) (lf 14093884496544902398014)) (node (node (lf 1155085) (lf 13825114190) (lf 1155085) (lf 1155085)) (node (lf 12148170915) (lf 8117540271112959230008) (lf 12148170915) (lf 12148170915)) (lf 1859779) (lf 3424565)) (node (node (lf 5838725143) (lf 1022401787338113038) (lf 5838725143) (lf 5838725143)) (lf 138551150149804) (lf 7584194637) (lf 3375481)) (node (node (lf 237593) (lf 990893079735795768) (lf 237593) (lf 237593)) (lf 14564270279) (lf 2007251) (lf 16912449541))) (node (node (node (lf 106501) (lf 11677630510) (lf 106501) (lf 106501)) (node (lf 130304812916909) (lf 1153022669609173012) (lf 130304812916909) (lf 130304812916909)) (lf 1761367) (lf 3260675)) (node (node (lf 81605370651179753903570950) (lf 16107044948) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 134702859460757) (lf 17181409374) (lf 134702859460757) (lf 134702859460757)) (lf 128108608413863) (lf 3375425)) (node (node (lf 729113) (lf 1022438071625023508) (lf 729113) (lf 729113)) (lf 69823216705583) (lf 16980484269) (lf 3359103)) (node (node (lf 125905692565667) (lf 17181728956) (lf 125905692565667) (lf 125905692565667)) (lf 1663115) (lf 8389566517) (lf 98964099989532))) (node (node (node (lf 598033) (lf 1035926877187506228) (lf 598033) (lf 598033)) (node (lf 105015240155279) (lf 846773497304055834) (lf 105015240155279) (lf 105015240155279)) (lf 1777753) (lf 3178773)) (node (node (lf 5436219409) (lf 8855464093750886432854) (lf 5436219409) (lf 5436219409)) (lf 466969) (lf 132506789404901) (lf 3490133)) (node (node (lf 12550660251) (lf 1022435873004388378) (lf 12550660251) (lf 12550660251)) (lf 13356277955) (lf 16175194287) (lf 11543085063)) (node (node (lf 1384489) (lf 140752723771472) (lf 1384489) (lf 1384489)) (lf 130306960629901) (lf 974951) (lf 125352379449372))) (node (node (node (lf 1646761) (lf 126456320278586) (lf 1646761) (lf 1646761)) (node (lf 91882494582086001678942224) (lf 1153025970023153712) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1810525) (lf 3178789)) (node (node (lf 10403111059) (lf 17046683768) (lf 10403111059) (lf 10403111059)) (lf 103916399648923) (lf 614443) (lf 3408231)) (node (node (lf 6375596059) (lf 1022418282294476848) (lf 6375596059) (lf 6375596059)) (lf 127008023044291) (lf 132506789224625) (lf 1089620)) (node (node (lf 12416524453) (lf 8117261023746805940236) (lf 12416524453) (lf 12416524453)) (lf 1712209) (lf 14020088513050675347548) (lf 117658348077086)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11543707692) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 828740403070435342) (lf 1417261) (lf 1417261)) (lf 1728707) (lf 141304358887615)) (node (node (lf 80999653353768227677749252) (lf 131955220676686) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 837768498751226002) (lf 891817192441036862) (lf 837768498751226002) (lf 837768498751226002)) (lf 107598678076773038304280612) (lf 3359031)) (node (node (lf 118208171532435) (lf 1022435872199081998) (lf 118208171532435) (lf 118208171532435)) (lf 4228341791) (lf 7315693613) (lf 3473785)) (node (node (lf 2885984291) (lf 140749837197368) (lf 2885984291) (lf 2885984291)) (lf 15638012101) (lf 2023603) (lf 17046683653))) (node (node (node (lf 1155205) (lf 125356003328046) (lf 1155205) (lf 1155205)) (node (lf 8707655931444491223180) (lf 990895282047385620) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 52232775720983) (lf 3178761)) (node (node (lf 7600770206283894702214) (lf 1035953265466703956) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 9002839869819446395028) (lf 1153042463637340222) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 9076843046387410583718) (lf 3522881)) (node (node (lf 14563877015) (lf 124807187447830) (lf 14563877015) (lf 14563877015)) (lf 140200551866543) (lf 8523751535) (lf 3473791)) (node (node (lf 8412526037914533249156) (lf 1022431477776384068) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 51132727140365) (lf 16980549861) (lf 13825064988))) (node (node (node (lf 1187975) (lf 125356405981236) (lf 1187975) (lf 1187975)) (node (lf 8781442908838841073806) (lf 936852086921494554) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 12691760790363645214744) (lf 3326229)) (node (node (lf 11879456909) (lf 126459138850916) (lf 11879456909) (lf 11879456909)) (lf 12416614552) (lf 1049465172316979368) (lf 3293529)) (node (node (lf 1946378261) (lf 1022408385884373028) (lf 1946378261) (lf 1946378261)) (lf 1613893) (lf 17114718415) (lf 12080021511)) (node (node (lf 7046766631) (lf 140751984681048) (lf 7046766631) (lf 7046766631)) (lf 1695823) (lf 16577781975) (lf 94568603549726))) (node (node (node (lf 1812045835) (lf 139650460008506) (lf 1812045835) (lf 1812045835)) (node (lf 132503030833297) (lf 882808893406216248) (lf 132503030833297) (lf 132503030833297)) (lf 68725718491165) (lf 3162407)) (node (node (lf 1220629) (lf 1022401787203895308) (lf 1220629) (lf 1220629)) (lf 855787295844221098) (lf 1941707) (lf 3457387)) (node (node (lf 6375596047) (lf 1044959919931719728) (lf 6375596047) (lf 6375596047)) (lf 8486466157489704943750) (lf 8892402629997261095088) (lf 14362001415)) (node (node (lf 15637881001) (lf 846777894411108364) (lf 15637881001) (lf 15637881001)) (lf 12396716465226540187664) (lf 141304224653501) (lf 138549069316126)))) (node (node (node (node (lf 1597575) (lf 810743596075876398) (lf 1597575) (lf 1597575)) (node (lf 11068532859376786292748) (lf 6789077440436839301140) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 48933972369429) (lf 140754603065534)) (node (node (lf 112711552868493) (lf 1035941172046774350) (lf 112711552868493) (lf 112711552868493)) (node (lf 11363716797751741530132) (lf 140750240579646) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 9003074085041039229092) (lf 3522871)) (node (node (lf 1253401) (lf 1022413882368851988) (lf 1253401) (lf 1253401)) (lf 1040447) (lf 16175177957) (lf 3219847)) (node (node (lf 12013887651) (lf 124807724630084) (lf 12013887651) (lf 12013887651)) (lf 1663051) (lf 1108019663920054450) (lf 10603446300))) (node (node (node (lf 122887) (lf 138550143057966) (lf 122887) (lf 122887)) (node (lf 1433647) (lf 1153029266679037972) (lf 1433647) (lf 1433647)) (lf 135804250415303) (lf 3293449)) (node (node (lf 1140973581) (lf 131949449314388) (lf 1140973581) (lf 1140973581)) (lf 3825524759) (lf 66527500755045) (lf 3375437)) (node (node (lf 1269787) (lf 1022407285701640218) (lf 1269787) (lf 1269787)) (lf 139650796044462) (lf 7449927759) (lf 1089564)) (node (node (lf 56628003266595) (lf 1044959921273897028) (lf 56628003266595) (lf 56628003266595)) (lf 100344827939107644646129676) (lf 8523817079) (lf 15301640220))) (node (node (node (lf 1253509) (lf 138550545711156) (lf 1253509) (lf 1253509)) (node (lf 1450033) (lf 846777896155938854) (lf 1450033) (lf 1450033)) (lf 14564262040) (lf 3277079)) (node (node (lf 1543675923) (lf 139653278580836) (lf 1543675923) (lf 1543675923)) (lf 32439015923739) (lf 1007725) (lf 3318163)) (node (node (lf 51129237069845) (lf 1022435873675477028) (lf 51129237069845) (lf 51129237069845)) (lf 1026930679425286276) (lf 62129454063665) (lf 12483354682)) (node (node (lf 3825606697) (lf 140753059471464) (lf 3825606697) (lf 3825606697)) (lf 52232104501263) (lf 13872496543863466033208) (lf 98966650126366))) (node (node (node (lf 11476770955) (lf 117661435084876) (lf 11476770955) (lf 11476770955)) (node (lf 1080961229026295952) (lf 103366441812024) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 69825364418591) (lf 3440941)) (node (node (lf 83417800140907063963435012) (lf 1022424876948422668) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 855786745484361882) (lf 1958059) (lf 3457393)) (node (node (lf 105014032031887) (lf 103366442049592) (lf 105014032031887) (lf 105014032031887)) (lf 7047028807) (lf 958515) (lf 15301927012)) (node (node (lf 3959808043) (lf 972880883000999948) (lf 3959808043) (lf 3959808043)) (lf 1080978823360118984) (lf 1153060609204256988) (lf 98967589650476)))) (node (node (node (node (lf 1335443) (lf 112161863598126) (lf 1335443) (lf 1335443)) (node (lf 97318390292621) (lf 846777894947979284) (lf 97318390292621) (lf 97318390292621)) (lf 48933972254741) (lf 17249059068)) (node (node (lf 918828891648401540) (lf 1080981565829988436) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 103916265447589) (lf 990910677894529112) (lf 103916265447589) (lf 103916265447589)) (lf 57731273252903) (lf 3473723)) (node (node (lf 204821) (lf 1022424877485293588) (lf 204821) (lf 204821)) (lf 4228341807) (lf 16980484325) (lf 3441021)) (node (node (lf 88255274378863047984037892) (lf 124809066807384) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 13893198019) (lf 8121131093) (lf 1080959575597105180))) (node (node (node (lf 1171591) (lf 113261777895476) (lf 1171591) (lf 1171591)) (node (lf 91277957943850287122137102) (lf 846777895082197014) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 1108004270019068054) (lf 3293453)) (node (node (lf 3288473613) (lf 14362280022) (lf 3288473613) (lf 3288473613)) (lf 11437512784544570589206) (lf 66527500754985) (lf 3260753)) (node (node (lf 102815008776339) (lf 124807187480602) (lf 102815008776339) (lf 102815008776339)) (lf 516145) (lf 7449731119) (lf 94563637493765)) (node (node (lf 8486285992611741450374) (lf 124807858077766) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 121510062301381) (lf 8523800679) (lf 16912449564))) (node (node (node (lf 1384593) (lf 12482936890) (lf 1384593) (lf 1384593)) (node (lf 7583703087) (lf 855787295105073200) (lf 7583703087) (lf 7583703087)) (lf 14765670554) (lf 3490077)) (node (node (lf 10134659219) (lf 16107110512) (lf 10134659219) (lf 10134659219)) (lf 94905178124557991190806554) (lf 909387) (lf 3424613)) (node (node (lf 10478164980977407000588) (lf 124807187578918) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 56630687948871) (lf 141303419363505) (lf 13691314252)) (node (node (lf 11879653543) (lf 8117234002149041668108) (lf 11879653543) (lf 11879653543)) (lf 1071971074416656582) (lf 2072701) (lf 918821193455861790))) (node (node (node (lf 13624270987) (lf 13691191372) (lf 13624270987) (lf 13624270987)) (node (lf 3959857203) (lf 8117423177522647384120) (lf 3959857203) (lf 3959857203)) (lf 827491) (lf 3260721)) (node (node (lf 810731505810817156) (lf 1022438071088152588) (lf 810731505810817156) (lf 810731505810817156)) (lf 139100905971885) (lf 1071986468854513834) (lf 3391859)) (node (node (lf 104464276209806) (lf 1022431476971077688) (lf 104464276209806) (lf 104464276209806)) (lf 7047094345) (lf 679987) (lf 16107044871)) (node (node (lf 11611234467) (lf 8117423153333391573004) (lf 11611234467) (lf 11611234467)) (lf 1080978823225868432) (lf 1139544861982818492) (lf 963864884029325356))))) (node (node (node (node (node (lf 155659) (lf 94566053740588) (lf 155659) (lf 155659)) (node (lf 11745452171) (lf 6124994650483552600078) (lf 11745452171) (lf 11745452171)) (lf 1761491) (lf 14093884496544365527102)) (node (node (lf 42334217674763) (lf 1080977167783460942) (lf 42334217674763) (lf 42334217674763)) (node (lf 12148170899) (lf 1153040264211398712) (lf 12148170899) (lf 12148170899)) (lf 1859747) (lf 3473717)) (node (node (lf 84023517438318590189256710) (lf 124807187382286) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1564735) (lf 7584194605) (lf 3408249)) (node (node (lf 237585) (lf 1022438074040942648) (lf 237585) (lf 237585)) (lf 15638012103) (lf 2007219) (lf 16912523388))) (node (node (node (lf 172037) (lf 1026916379263664174) (lf 172037) (lf 172037)) (node (lf 103915460010125) (lf 855787293226024980) (lf 103915460010125) (lf 103915460010125)) (lf 52232775721043) (lf 3416479)) (node (node (lf 113810124955787) (lf 983124) (lf 113810124955787) (lf 113810124955787)) (node (lf 6936804533563976614036) (lf 7674737351848366751806) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 9076870068535266394310) (lf 3408193)) (node (node (lf 5973155865) (lf 124804502634516) (lf 5973155865) (lf 5973155865)) (lf 69823216705567) (lf 15906480301) (lf 3383707)) (node (node (lf 125906229436579) (lf 1022424880303865918) (lf 125906229436579) (lf 125906229436579)) (lf 1679437) (lf 7852564565) (lf 12482723868))) (node (node (node (lf 598041) (lf 1080962874132299828) (lf 598041) (lf 598041)) (node (lf 105015105904783) (lf 846777895350632474) (lf 105015105904783) (lf 105015105904783)) (lf 66526426882133) (lf 3195157)) (node (node (lf 9731956877) (lf 1026938370838528086) (lf 9731956877) (lf 9731956877)) (lf 991289) (lf 1080992019110461640) (lf 3539285)) (node (node (lf 12550627475) (lf 1022438072027676698) (lf 12550627475) (lf 12550627475)) (lf 13624713411) (lf 17114718439) (lf 11543830572)) (node (node (lf 2751782949) (lf 990910671921840216) (lf 2751782949) (lf 2751782949)) (lf 8707854109071898132676) (lf 974935) (lf 1080990361923141660))) (node (node (node (lf 7379454317793767374980) (lf 131953878499386) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318524526737) (lf 8117540266714912718896) (lf 97318524526737) (lf 97318524526737)) (lf 68725718556749) (lf 3195173)) (node (node (lf 12013756563) (lf 139654889193596) (lf 12013756563) (lf 12013756563)) (lf 103916399583387) (lf 109412288176133264657432618) (lf 3424615)) (node (node (lf 2080563215) (lf 124807187660848) (lf 2080563215) (lf 2080563215)) (lf 127008023109831) (lf 141303419117745) (lf 688135)) (node (node (lf 15637749925) (lf 1153006176397639692) (lf 15637749925) (lf 15637749925)) (lf 62127843434573) (lf 141304224719069) (lf 125354929586206)))) (node (node (node (node (lf 1138823) (lf 138550008840236) (lf 1138823) (lf 1138823)) (node (lf 26941055082509) (lf 140750105985038) (lf 26941055082509) (lf 26941055082509)) (lf 1728659) (lf 140754603131118)) (node (node (lf 81000833945388945089052676) (lf 13825409102) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1482805) (lf 936853188714823742) (lf 1482805) (lf 1482805)) (lf 107598678076771388835266596) (lf 3408183)) (node (node (lf 711652314142883974) (lf 1044959917650018318) (lf 711652314142883974) (lf 711652314142883974)) (lf 8523341883) (lf 8389501005) (lf 3506553)) (node (node (lf 11208532131) (lf 140752723574840) (lf 11208532131) (lf 11208532131)) (lf 14564335817) (lf 1859795) (lf 17046683655))) (node (node (node (lf 1220741) (lf 126455514972206) (lf 1220741) (lf 1220741)) (node (lf 8707709976289488486540) (lf 1044938477575929876) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 48934106488855) (lf 3211529)) (node (node (lf 7600842263877932630150) (lf 1135032458745249876) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9002857884217955877012) (lf 1153042464039993412) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 9076870067985174806694) (lf 3547567)) (node (node (lf 12416393365) (lf 1022424877619511318) (lf 12416393365) (lf 12416393365)) (lf 140200551866527) (lf 7584211023) (lf 3506559)) (node (node (lf 8412526040113556504708) (lf 1022435875822960708) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 100344827939109294114947140) (lf 16980549813) (lf 688156))) (node (node (node (lf 1253511) (lf 126455917625396) (lf 1253511) (lf 1253511)) (node (lf 8781505959783715651726) (lf 972880883940524058) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 12691900403601495359512) (lf 3162391)) (node (node (lf 14026940557) (lf 131956697071716) (lf 14026940557) (lf 14026940557)) (lf 12416516248) (lf 1080992019110232232) (lf 3342681)) (node (node (lf 1946378253) (lf 1022418281489170468) (lf 1946378253) (lf 1946378253)) (lf 55531042086981) (lf 17114718383) (lf 12080701492)) (node (node (lf 3288670245) (lf 140752723837016) (lf 3288670245) (lf 3288670245)) (lf 52232238784583) (lf 66527500640313) (lf 95668115193886))) (node (node (node (lf 1812062219) (lf 113263388508236) (lf 1812062219) (lf 1812062219)) (node (lf 797232803100295312) (lf 936852088934760504) (lf 797232803100295312) (lf 797232803100295312)) (lf 16980353229) (lf 3260711)) (node (node (lf 46731190542357) (lf 1022407284762116108) (lf 46731190542357) (lf 46731190542357)) (lf 855787295844221082) (lf 1941675) (lf 3285391)) (node (node (lf 52228882882575) (lf 140752723509296) (lf 52228882882575) (lf 52228882882575)) (lf 1646665) (lf 9445818464107209818288) (lf 14362402902)) (node (node (lf 1400875) (lf 8117396131735627300876) (lf 1400875) (lf 1400875)) (lf 12396716465226405969936) (lf 141304224522429) (lf 139648580960286)))) (node (node (node (node (lf 1204363) (lf 98967723868206) (lf 1204363) (lf 1204363)) (node (lf 11068532857727317475340) (lf 846761402273316884) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 46734814781461) (lf 140204243271870)) (node (node (lf 774698310208405636) (lf 14362001492) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11363716796102272647188) (lf 140750643232836) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 8707908163813707907236) (lf 3359035)) (node (node (lf 1677910037) (lf 1022418280415428628) (lf 1677910037) (lf 1677910037)) (lf 4228243487) (lf 16980517101) (lf 3375485)) (node (node (lf 1351717) (lf 124807858847814) (lf 1351717) (lf 1351717)) (lf 5302231115) (lf 2007157) (lf 94563637493788))) (node (node (node (lf 188423) (lf 139649654702126) (lf 188423) (lf 188423)) (node (lf 26941189316623) (lf 1153035863748902932) (lf 26941189316623) (lf 26941189316623)) (lf 119311441649815) (lf 3326217)) (node (node (lf 139279) (lf 138546787582036) (lf 139279) (lf 139279)) (lf 4228177943) (lf 66528037642343) (lf 3457357)) (node (node (lf 32437673631771) (lf 1022408385213284378) (lf 32437673631771) (lf 32437673631771)) (lf 139650796044446) (lf 7449927727) (lf 1105948)) (node (node (lf 6912598055) (lf 140752723673156) (lf 6912598055) (lf 6912598055)) (lf 100344827939109294114897932) (lf 8121147495) (lf 15435874332))) (node (node (node (lf 1384581) (lf 139650057355316) (lf 1384581) (lf 1384581)) (node (lf 3288719405) (lf 140750106181670) (lf 3288719405) (lf 3288719405)) (lf 14832787611) (lf 3326231)) (node (node (lf 1812111379) (lf 131956831289446) (lf 1812111379) (lf 1812111379)) (lf 11585104751532957909034) (lf 893003) (lf 3342687)) (node (node (lf 1946329101) (lf 1044959919126413348) (lf 1946329101) (lf 1946329101)) (lf 1026932878448541828) (lf 13577312605488510992464) (lf 13690830853)) (node (node (lf 7046832169) (lf 5682263784414951669772) (lf 7046832169) (lf 7046832169)) (lf 114912858267791) (lf 1024123) (lf 102265185058846))) (node (node (node (lf 13624254603) (lf 125358016593996) (lf 13624254603) (lf 13624254603)) (node (lf 1080961228892078224) (lf 140750106329144) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 69825364353055) (lf 3457325)) (node (node (lf 83418980732527781374738436) (lf 1022425976460066828) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 103916399665325) (lf 1859787) (lf 3482023)) (node (node (lf 105014031999119) (lf 1022421581366280248) (lf 105014031999119) (lf 105014031999119)) (lf 5436416069) (lf 974947) (lf 15435874311)) (node (node (lf 3959775267) (lf 990895281510514700) (lf 3959775267) (lf 3959775267)) (lf 941365585509941392) (lf 1153060609204256956) (lf 102266124582956)))) (node (node (node (node (lf 1597587) (lf 918829989548884014) (lf 1597587) (lf 1597587)) (node (lf 103915728511141) (lf 7231952420594004721684) (lf 103915728511141) (lf 103915728511141)) (lf 51132995510293) (lf 17249059056)) (node (node (lf 1171471) (lf 117655797940308) (lf 1171471) (lf 1171471)) (node (lf 103916265447573) (lf 118759873036376) (lf 103916265447573) (lf 103916265447573)) (lf 108203214782563847118798918) (lf 3506491)) (node (node (lf 3825410069) (lf 1022425976996937748) (lf 3825410069) (lf 3825410069)) (lf 4228341791) (lf 15906676941) (lf 3473789)) (node (node (lf 88255274414891845003001860) (lf 118759873273944) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 1695947) (lf 8121131061) (lf 12080021532))) (node (node (node (lf 1237127) (lf 927840487338524724) (lf 1237127) (lf 1237127)) (node (lf 97318524510351) (lf 828744801116946454) (lf 97318524510351) (lf 97318524510351)) (lf 9076770979996205891734) (lf 3162383)) (node (node (lf 5435957261) (lf 138552827412566) (lf 5435957261) (lf 5435957261)) (lf 1515577) (lf 66528037642341) (lf 3342673)) (node (node (lf 10671579283) (lf 1022424877887946778) (lf 10671579283) (lf 10671579283)) (lf 466993) (lf 16175194343) (lf 94563637493767)) (node (node (lf 1035920284480454790) (lf 1044959921408114758) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 114912724033677) (lf 8523800663) (lf 17046683676))) (node (node (node (lf 1646737) (lf 1026922976333430842) (lf 1646737) (lf 1646737)) (node (lf 3288702993) (lf 972880885416919088) (lf 3288702993) (lf 3288702993)) (lf 14765605018) (lf 3211553)) (node (node (lf 10403094675) (lf 138554572243056) (lf 10403094675) (lf 10403094675)) (lf 105016045559979) (lf 909355) (lf 3457381)) (node (node (lf 1302559) (lf 1022424878693253158) (lf 1302559) (lf 1302559)) (lf 98530627489893313900199942) (lf 141303419347121) (lf 13825515598)) (node (node (lf 12416524455) (lf 1153002877862707212) (lf 12416524455) (lf 12416524455)) (lf 8781587041621250719886) (lf 1711436586065756268) (lf 113260301500446))) (node (node (node (lf 11476885643) (lf 138552156323916) (lf 11476885643) (lf 11476885643)) (node (lf 483379) (lf 1153025970560024632) (lf 483379) (lf 483379)) (lf 843875) (lf 3309873)) (node (node (lf 98966046916740) (lf 124803965763596) (lf 98966046916740) (lf 98966046916740)) (lf 103916332548268) (lf 1941613) (lf 3424627)) (node (node (lf 104464276177038) (lf 972878681226281016) (lf 104464276177038) (lf 104464276177038)) (lf 7047159881) (lf 111830139851395718072385586) (lf 16107233392)) (node (node (lf 12550774955) (lf 8117450174931155845132) (lf 12550774955) (lf 12550774955)) (lf 1728595) (lf 2089087) (lf 11543412780))))))
set_option maxRecDepth 524288 in
private def p20693 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25e0668096967b120459e4b2f8a722cba587c1db161d2c160178b0481f300bc07c46b180e61ac20ddc041037506f602081bc837f01040df41c38082070a1b5c04306d50db6021836c86d3010c1b4434980860d220e0c041038106ae01881aa95af11bc56b409b805a026a04cc02d01310d2e242834a81ff00bc07f40fb805e03ea057c03d015d02c601e80b0895f120c2574aeb805e2baa088c03f0221044e01f8112815700f405540ad807a02b204ec02d013903f601780fc821f00fc0874101805e040224ac481092912662408498895b120c25644ab890612aa254c4830951129e24184a6835b00c40d641af806206ba1a9c03306a50d46019835086af00cc1ab435580660d521acc03306b12b3e2eb8ace892f120424b449b8902126a009c03100252cee0208b3a961b00cc58646238c46003203ec07d09f92eb62ca80eb1755102e204840b00452eae27c84f701062cc2530ca77067e29825d4c1fb0196033c126800304592e9e1cd846305d613f25d2c50d0332084a1f9c26d07e52e8e512814d149527960a6815713c92e862a1839907c1004e028801303592e7e3f68b9d83061ef236fc54307e215ba1f9c54307e615ba350c32115721a8435786de8d2f11fc29b85c5036e1282315c62b0d2d2e6e2d08509162d2e6625882550ad519de37b8676937b0d744de4b4583ea2d922f0c5d70bc12b260fa8ac893c705340ab89e28bbf175c5a285de891b06642464b9784fa0a4a5cac28d0b291b7e3988b428b532dbc576448d8a1a11f42d4827b0582123414986df0dee1a1a5c9c1f316c92bb613d82c105711bfe38583ff0dfd19e6576857e847b14dc2e281b70cf208f25c8c1c712c52e265c4804a971f012c5c48090971b2b843524b8b8dee1b7a5bdc533093d18c6381863100950fb61f68b7b00952df60258b7d0335090612081bc97071b24327c7130c9d1bf638d86fd0afd1c560c48b830ca5191e38a864697132e043174b8781aa041a32fc12d021d18e632f86388d231c2c3484b858e161bfe37f857e8d071c6c341463f8e2618fa5c1c7030cc12bee0648afa97031c5431c4b7f809606745bec0090c5d18ce02586330d952dee31887030d752de601e825295832b041a04b7784d2151412741cf839e066a5bac6170b16116a5b3c45f08ba13cc5b34b7396ba118427e840f081a08040fe80228bc714442f14b3f8a9e2cfa566c5db06422b325b8c6af0d412dbe34986e98dee1ba255cc5db06422ae25b6c5db04fe0c7c16b46038bb2180c2bc82d696d72b8438b4b6988c62d9e2c5861696cb176c1848ab896c717dc2c382ec96c32cc427e44a388fe128a5afc5d915992d7627b858f08c12ce61ae849e957b07a416843df87e20f7a55acab505e62af41448b3896b7145c30f46598e2619625acc63300952ad627d820904162ad2376c32d0c2918ae315867289cf1bb42734b578a82183a5aac58508b52d4e2e5860e966b164c144828b0e332cd423146278c4e1c622adc3e70ab52d4610284fc969f02a41f04adf82920e9456f8b4d8416052417946078a72181a5a5c7190e361a9a584c5431611114e17a859308b91146228806308a509ce197861684e309cc02e82709693175c2f1444189e62c5221dc4410b1610ea5a3c53b0bb217041948602873b0e841ce8022968b1c945a1c5d90b7a14cc3014b4187322c9259fc32d0c212cf60f081db09292cee241848703791bae31586eb09cd2ce61458b35874a2cd259bc081028e2cd61d18022966709842ac4b31890a121c0114b2f8b7e11cc3004b2d8e3e1ade37b86b6965717043004b298a0e0f9c1cb808b07652c9e2ac87190e361bc2592c52716112c8e2968b218bb2180a58fc4810b5a147424a4b1d890214845844b15828a0b32392cb150e4919e625086790dcf1c2c37344a386ba128a58dc1f504fe0b7258cc503162f175c2ef46018bb2180258ac7270e2d19ee37b867a962701040dd854b000518ce3778632856300c40ed818f03590a9e15385870561025e0168223012d197e38a865e81c7101c22e40e181c603842ca4b1185060bb2587c18f03552c36240848506a52c2e0ee81db04552c260ff84fc81f3037c07c4b078666153c19b4b0581be04bc07c4b038cce0264580c1fb0a4e2bfe1cd84fc95fb15841fe4afb80860e1c0334af9890617242ca46b1844e199e016809680131c54333400383b601040c781be80030024001800100960d7c31687130d612bde0ff823104560bcc03980cd01312bd628e85ad0bed2bce57785e515e31c5c31586970df60b5c270857e95df134c26c857f05ae2bb637f870b0d352bae06e80fe95d313941da4ae78aa20f8a572c13f0286008a571c3a306d12b86393869687f3176413f85c105ba2b2c30143f587ea017c1fc4adf8b26118a56ec20904161326264846286c30d8401142178a26085a56dc283055d2b660bd824502f1124e240849295af148c1cd85fd0b0a1182356c1f305b518a631486ac95ab101c569c39f08b52b461cf8462959f169428885de959b17043024acb8e521a6638d8698842f022c10b4ac984fa0b5a563c145158b0e7c166c40708c50b2e166806105952b0e12b853b06320d043018ac18d4a2afe3938724957b11842c982f29577101c22d4ab984fe0b5a55bc135156b1184264c40d081e008a1a4c34906d9131e26380650991) (ReplayFast.packedGroup 6 0xc545af82c717d21caa2b9c619190904b609684548ae315cc27485708def11fc37b44b983a612e25dbc52f08fe12dc5db41138256044a64dc44508792f0e5e18b2099330d9c2e68438992f2c540a284fb05e932562918c9388de17f2648cb710e622c82647c39b059932361cf83dc99172c8426f82d699131a1436a8b85052a10542ea4c878daa1bca5cbc2c9172d2cce2838b3285ab138416a86fc990b15045a946e1876a1ae43704c83871a0d62640c27b0c6931fe21e869102060aea63ec2c706122e4c5c6cb8d068131ee130834098f307cc16b4c77826a117a63ac58d05512fce5f9872c98e70a0c56d82a9025e03ea378c1a90a4208aa36cc6d90de13136626872a98e312fc2454c6f8db21c1a636cabf16412fce36b85588817170459043c5828a0ce2084c52117e5007600e80170212102a1ddc3c5077613f25fbc45108aa01845fb84ce8123055c04846718b62126a332c5470c2d1306317867104c912e601c8029031612e40dc86370cca1894260819c98d70f041fe4c1780c2305a634c54f066218525bfc527180512e601484b909662dfa633c40708713196072865e98c7037407d4b278a062c9a325c3750c610fee06883fb00ca09d231ec5030b4a2c5a248c4ed09f608aa0edc5250b5e17f2073c0e70b29012624881ac808f076c0dd4045808e0114024819b0cd6192c31e8c6181ea001c0464c5f81be03ea62ec6430da5309e03980988cb703d461381068ca7036409d81070ca6196a62dc071018e02b2301cabf15c2180a62cc5db0aee139c34e872d0c0515de2bb857b15972c8456582d698af078c0d64b27964e1792612c39d184931560f281aa98a709ec160829287db0dec06183ec8d830cd4054833688431084360870698a32dac5c94c4f8b76174a626c6d50ba5312e2688b20989318d43824c4784fe1c22622c12f053e0b42621c37b1385310609782ae987f19ac3174c3d80c601941674c3780ba30da61dc407087930e609582ce8d4714442d18b168caf1a8c32b440b881610f261bc05b059d08ee0fa823a986b018c1674c338316066a618c221035530ae12280c904dd2f461798bd105dd30560ff8c2b182930be0988100985b07fc1784c2b8b0e0bca614c28b05e51c9639285e0984f191c3284c258a9213f2611c5ab18430b0413d8c1f81e60a52608c313182130760e98b589673168c59c4c1b8a16123a60cc27d05b1305e02d8274982304142e38c10982b149417d85f69827143c5a44c11858209ec15d4af785062bda607c5490b9a0d9c2534c0d84f62e12605c5af0bed30260fd822e980f07ec1274c05890216c42ca4c0383f613f2600c54f065a185a247c34f091d2bde0d48af697ff0b1c2ea4bfd83061ee2172c2e50b292fee1ce84fc97f31794392860497ef17342574bf58252043a5f9c1a909292fc60db823896df2dbc15c4bef8a7a1baa5f6c4b109512fae2d285e097d31b542ea4be7814214f411d4be58c6219025b0c06500c21152175c27f05b105260a4814705d62d825f1c25706812f8609b82d897bf0a0c1554bdd8b96185a5e3c477178d2f6e27b8bd297b306a4290849a97af016c22a4bd58daa1a6a5e9c2830b292f461028338979f1ca431385e4979b14242d085e4979707fc5884bc980ea199a5e3c31b0c0d2f162e485470c1d2f062888b168d5f1abc35d44ad894e12b4274854b167a2f040dd4bc38e4a2c5a5e0c18f09292efe58b8b6b05b12ef609b8ac2977707840dd4bb98a3a16b42fa4bb78dee174435ec6bd0e092c0e28e8b02976b01e40554bb38c4e1c1a5d8c0e5175304ac0874b8f83da132a5c3c59b096a174a176c20505d92dee03c80b08e37142c38d4b398a22179258dc64f0c492c0e2d6849295e7153c5a94aef8a1e1792564c52308de17d2561c1f50bca2dac16d49e58a4617da393c54d16a51c6e1a7848a8e271534307470b804a2e3a384c5d715e5099e1338ba88e0700b4581470189aa2bba37dc5d9158508f623f823c8def170c59c43f986420fe237ac15913c91bbe2ed8ac88dc700dc5c346dd88fe2dea120c04104811ab62ed86ac839f00a40e745e38bae178a36dc31d16350b6e2ed82da891711f424540f5804e03d224fc47f093d0676014819c833f00a40cf419b8052066a046c0250119023e012808e812300940484107806e041a051c0350145029601a80a4837300e40dc41a18052068207bc02701ed0d7e01d835e8c0b176430244a188fe1282360c71b0d811b6638d86da8c6b1c9c31a46bd8e4e1b8a346c7270d190036377800c8cdf1bbc33746698dde19a233ec6ef0cf9190e37786428d671bbc35e46538e06194a357c7030d651a5635786948d171abc34546c58db21b1235cc6d90d71197636c865c89cf1bdc27346d78dee1bd236ac70b0e111a1638586848d871c2c36146cf8e161b72351c6a30dad1afe35186ce8cff1a8c35f46718daa19fa336c6d50ce119ae36a866a8c471c4c31146378e2619b22bfc7010afd18d637d857e809718dc025462f8c6a012a316c62f00951896316804a801b18940064baf869e142c2d383b5010a08c40cb848e8c0f176430342d78bb60b5a16ec5db05b90b662ed82d88bcb175c2f246098bb21822247c47d091d2b8e0218ae287e7146c1f9465f807e197a5d0c3f117411b7e28c86de96ef07ec5bb46ed8a9e1bb2589c1db1625)) (q (ReplayFast.packedGroup 6 0x62c5be49118902120c429884d096a213a151c4f90ace0f04067822b184e03e4151877711db246c0a6893c918f027c4d148c5825e317a44dc525013e13e411880f90546232c3bb89a2913302ec06188f88eef23b43dd43538c8e3182157c5250b06027c2fe84f90eee226c115823103d20abc09782ce85a30f0c1ab42af8b2212042428583055e1dc41688133025618e41e183528c7316242c7843f0902226448f8929122224744918913085e122431c88c7096e231244cc58f0b1210fc4d18997125a26544ce842f083a226444f489b8eee14942c1809f0bfa13c427b80f90546226c48a83c1019e0fd404c807107c52496013802b1239226e07c82a3013e226c1108915919606d44d148cb91e6055c48d489b83ca1ddc04f8483090e06fc24ec4f109ee0f744cc895d0906268c4b389a1132e155424e400f801e013404c47778a4a160c04f85fd09f2226c3bb88cb045623f615180f89197149404f85830bfa226c3bb812f03d20b3a44dc04309f2120c242838306d631ac118822f006207940688cb51136019a464c071015d1dde24184850eee30f41b447778a4a027c27c8483090e1ddc3e2cb0b037d1dde1e6809f0f8a1ddc4cc89a3036a246c1be80c3004e04740ab814d11e6257449e80cd039a309c31883a70d760faa3e2c525013e13e4117822b03ca1f12461c99906fa0dec4e548938aaa32ea3e3c7c712da07244b147c783ae07344ac477780721ddc4b147c5805a010c27884f707c2031c0388b310f8630d40218589090612141b5801d00cd1f0e099838508a91f0632a8106893b0f3c24e88928efb053449f47738aca2e3a3b8c06300ca0b4231cc4810906230c46584bf119106d62408483036912f60838b83089912ee48b83ab81be03fa0dac7c50f8612dc25f87c0833b18e40c4409f85fa0b2c04f40f98902121c658409f813e0eac4768187030a03e417e84830efa17bc660896f185e087c0ce884f059223c40ab8916833b12042418487041a12d425d84bd0f8e21343b987710c5a09ac13482c9001206f4416894f033a06d44ad48ed8902120c3db84b50f691df6476877d02b623ec2e788f08efb261c2e789c8875703e41d5809f05fa149448088fd122a262c16489d50e9e1d2c3cf85ef0ef924560f48c4505a224a4031813302ae272c65e89b5083a1eba47ec4f90902121c1168cb112d503e61d5809f05fa14941138223059603e23e3c4b5096e233a1dfcae10d0103e6278848312de25ac2f788fd0f8e12d425f884f0f6e235c16480f90ada249403183be8f8f120442687b50eea0b240ac8151122e1f2449d43ab813e0bec17e84f109ee12042418525098e251c266806307220e3416889150bde15bc11183c907561f1c41d43ab938a26dc1d58902922b120c24084c70962160c2fa85630c3224524a3c4830902131c2c18525189a17d430c8946989b120c2408cb6928f07ac0f68061013e12c417d82fd122b313407cc8fd128e24540a880f91275313624084830f6e1ed43cf87bf0f4e16dc2cd830f059231345a14947928e23f265bc4c70bde32da662c3d706d11e863d184b50f41330e08c8106961b0cfc4b443bf877e2c3244dc12b198522662408483113612d444c4cc38b12163c21e4cc1939e173c4c747c78592263a3e1c48109061f1c25a87c2997f120424381e7035909b6136856e997b12042428354997708dc2604cb984fe0c2434b81f50dca1a6416b45a98b8a0c4434b81b70b5132de13581ed12dd26f61de838906a51f2601789bc8f8b120424187c50f9612cc3e449d3825e04024e8c7290d320b624a3c159128d25ae4c5833f12d9251e48b891582a2056419f8914924b253c2448978922b245407c893891fb261c19f896a91db23b447e8157029e2494652894691db056c0a8815911da3294475415582aa0a523bec9d102a2274a3bbc48109061dcc3bb84b30ef931ae0678c6a996b04cc03381e903ca08b2657c0cf07ed18de31b86248ef3050c65743f38b1213c427b858f090600fc01e80430ef2110c1f1876f07e61d82658c1e5035932be09f8b3092df263c19f896e97e309a42b549d3929227440ac815b125224044dec0df00e62cc235fc4f70b1e116a11dc13508c1027e27b858f1962120c46c8589195e237465988e50a660bec434830905fa214c2788525013e12c42b5825504d220cc0fa86ef025b1a7433d8bf0813f120c46c8589195e237465988e50a6616f417d886906120bf442984f109f212042428525013e04b41ad86bf070e127c26683690dca09ac34c856f0dde0f5c1268832825b162465988e509062364292823b111e04b445e83f388e626f2096c5890b1e110c21c8393025908ee27884f709f2120424183f307c60f742b2839107e213340f3822d00e2026204fc48311b214cc2de84f109ee15ac4e9825504d220cc377869d0cf61ba411d86dd013e0d6c1ea83e3111d32ce30c8b56995f162427884f70b1e32bc3078cb18bde116a657c4830902154c26388d911a212cc30f89d4995b16b42fe4cab8a5a16d459041098b620422319c63308991afe0f083870999193632686bf089932a61a2835497770e7c1f041df83be06fa257c4af1776129a653c49b03ce124a652c13101f131c62cd8c70830300fc01e81809947051459a8c9c9943051455a4c9f95ba0bca64ec14505ea2b7627d8adc97d3) (ReplayFast.packedGroup 6 0x2284439839b16391d9e55b81ff0f5e134c45584ff05f618645b1832f18ad134e269885d04fe0c3c61f44d592ae129a269cab709a213fc3b284d310e6143c28588a911420bec18a88a70b6a2c8439587310d0a18a46298af71085134e4538ab703fe1ebc62288a90a1222842408bb5110a135426984d10ed21d942cc85b50ece1cac39486270bc211941cd8c61156a118417b83ff181a210a630c14518af060c3f04c45956e134417d88a7062a16d4590872b0e621a143148c451086314e0ff84ff0b3e0b241a082550456065c6294c4588de076a55bc7ff0a2222a46228619114e22ac2da8ab7104a313616386fa956f15143ff85111152311430c88ab114e16d428688a10902144c43984d109fe13643b48765073611bc27e82050406081c42e830f16421ca434c8ab705b531163ff850d1142144445485ad0a2631065648872987f17043b147678c022cbc23b88970fc20e6c58a476389a21364565463387362aea0d9c85d114e07d45b28ae10d4a2dc4391869b0daa1a4413f830b0ec61d9c16385bb0b321ddc15c82bb068217542e98701024a06cc060837f085218ca110c1e3044209da61ec6fd0d1e0ae203ec0cf013901ee06480af00f601f2252c4a506d1049e0938630986b146c2b64c1d819a27121e0c0cf0782309a274c1630939020627484f5045501fe040807f09f92ede1428022808f063c0234bb58a860e6428c84fc972309f437783bf052918462a783310c210e76142828707390ebe1cb83ae971f09742ac4b05890a120c2c7858908722bf61c1836884a3153c307858909f9092612884f504912b061cd852308b616142fe49d58a3a32b24e4c01b003e10340a58460938b01cc33346cb8b86111c5db465991421314451435f86be1ebc23387a886bf11b4235887281d32d64365844e81cf03a407340b580d602d4047434386860d7a015c02b06ee2d62329c1610ca506760ce808e8277053c0368025018604640b080370c4a196409d44ef933203d2157cb590cc60622119c0cf055d08a611484ef046526761c9845493330a3c1654987802e199a1aac38d06a9259e1e1809892af0d141c0835092a301b4047494d8b961e821afc37106bd1c5608c81610e2a041a49ec0b5014924b603880c70131249662d832b1191246e06f81308c9700ec325419183220a3248ac371079e0faa1a9cb8106a524461c88afc920f07b426648f3853e2c12476c07500ee13f2465c3d302da0292461c175176909b628d826c8f93031c33347a5871e0ff23d0c54d0c2d1bbe18586ee8eef166458b4603861e07cc30143db8b820c541608ac11641076e17e81da87b30f641ed84fc8433035c14880f48423084426c82188c9b00a408d803706fe307231cc64d01ed08fe2f7861c826304c407d419f838e062c0cf407b80f608fc057449d80de028a244c22b0462033404c409181760242151c079166109ae2c78ad0836b0c24436409f8f4a25ca033c0b71215017648a89b506ee270a02cc94d1722255a028c563098d0136092811d1245004604f82a3138a01342c8809f00221214240858300b20d544e482a304420aa402888ed12e630bc4d18951132a267424485cf11a1014604f82a300222e3a026c01113920a8c292809f09f208bc02681b50eed013649e814f11e5004604f84f90a4a0044026823103c608ba026c52509f2027c0088b0b038a018402e8051090a12042c185fd00b20d544e481a109e2120c0398c270f922cc41d383c1124a039422a804d03c615b44cc895d1186030c01c891b023a18c435d83eb079a0da424e404d89f216242c78483090a08ac1358639087a0daa008c5250b06027c2fe82a300ce0134008846f184d004602780110a4a160c04f84f90b2212042438231132e06b2033c4810a4a160c04f82a309f21644243898700ce016c06688ca80cf149404f82a3130e01644e484f90342019c3d082210b22160c15487c912e61e9448889a28f430454292809f05461214240858300b20d544e484f9034216442418487046206b415580df025204c4598806900f225cc4d1899511e62674483892d06fe076401580bb006a059c312863f014608d415a81bd12b90686018802d046101664e482a30a4a160c04f85fd09f21644240848700a6016402f806300ca0dbc4b3898703421e84465c231035a317c15547778eee262a3d0c2210f9216442c182a9134625cc3d287a08343261c10689a312e6076409188cb044201cc61387c912a22cc41e183c1124a1e940728995133224b424480c3006e0682465cc5f1195261e27c85910902121c2c1822f04561f244c349678546027c4b98967013e275447680630546160c2c8893d029e23cc11082a90201275604f82a313aa2e3e4b981b58b2213e404f82f3139214942c185f7134606d430c826906760cd44c94b8381762df6036808c93ab027c15189c493930a8c2928583013e17dc2408483098e158c4e2c97312cf0cfc4b349a18902121c62b499781f60aaa4c3c2ab035925be240848505a125b60948c62918f0cc430b489b856a24ba3d2c91b05222542151c2a3090612040f68c3509990abe1e080988547226c2928583013e17dc2fe82af09e2164446382a30ada07a411089588f43120424187a10f4925661658c41059d25360e981cd1299068661f81a0928f00ac0148952922b0df41bc89ac9227))) (q (q (ReplayFast.packedGroup 6 0x167434286d512b20a542ea841b130933c622484c099df061c26045d18ba22cca66ac59d19a933b62a8839f09f933ae13e8c1e8af315e414a4cdb83e61ab4130869d0cee056c2834b1394b2336c4f64ab783521f6400d8488849307ec1248b3d162608aa331c3310cc9193613f82c7171903c61648c7506120d0406085bb04fa16743778b910d3603c407986850d221b540c48ab705760b3c2ea864d0cc52fb60d88bec96372c6c6614b8d83ea09745c682d699d3111c2114c8983de139a20fc76704fa16741848c7505d60d0434d82630d0a1a4436a8ab7052a03c420f469587562872341c27d05920c342ce85bb02c20aec34786950d321a0c3888b65052a175420a82d498eb16ec13e82c90bb61aa435389590d3213845b249598b3a322220fc5bb059e12e4576441d8006256463a4419883e106420e43b983f60d1c29381fb09022f640d483b8868f12042908bd9068e1f62637c26118f9314e2ce834f197631bc6294c3d8a8e12a2606c1b109510e36338838d09292bfe2588c870ab1206e00d801f02951f665ec8109071b0e341a847d190361f6418587d090370c3418b881a8db30d3c36c4a818a322bfa51fc5bb181928b623f8c3c943f022c289821494130b1c1a0406180c2016c13749f7945a055c4fb441f883a106c20f8a808833287c20c8a2082cf059c51f816d1411339e538841b14e52f2e0ff828305ee0bca2d4c4b70b51156e17b8bca8a5f14bc2ad44a1836e1282670cadd19c1339622e845f0b26338e27d82f296d30bd427a84fb16d130f60db8c3c99c32cd41794cdf851603fc1658a1c99bb23b404c4231891201cc11846d98a0212fc62986d90ab10d1e1a384fc99b7033404e4cd9868e0d5a639c19718e5335e0798a1c948b14c42ac49e9834e008a28fc32b162112664f4814f14890d1624a849907020d1428f835099ab16e422385d486cb010c1b2802299a716342c9861709e6118a658c0cf1389301e658845a883b2a14511841d15050926117892d04912cf6117892d180d114e0a2845309f6117a3e9c31306221f4a35ecca7099e124a0decb3d037912862db852b096e128435e85d28a0f141c10a4c87990e0b3a2e8cc870ba11b2e2ce86ca913f16d42df889e99a314642a1839917420f743e48c4507912d3e2a88b4e999f0c542054ccd840a0cac17a43cb873214645d087c907952b6e4fd8a51132f01cc04d41e58506079406f8adb18aa0aaa0f2c28318e606ac03081e5132d1a4e15c82390cf61a4a63ac58118e92c461028b10993f051464f411181ba0442665c5c1157e2b8459084df16c933261cd85190291331e5cd871715c22afc2d08509177e0b6c2bc8cc189be2c822b8c2550ae132ee25f82ce8e33164c1438718996f1cac34882c502320aea625c39f02912e3e2da85990d4e1a943138abf18962c5a592c531171d2bde20683a308b50b3e2dd8af6854f0e6c59240578062015c0178055059e0a9a65ac023008612ba658c58f09f92db658b8b6b16d932b628d81ff04552fce2968501195612fc5f943bf833230241df8ab6995314b413083da974b095c0f88ba498e30b041848a6a98d70b041888a6a98c707d45cd8c6196d62d925b7c1b716de12d434b4c4f962e1c5c570830f0b822d9426f8bc2984b07ec28d84fc9613146c1cf8b0896c714940ff8b6297c309f45f04c0984fa31e25fbc2c3189d0e4e1c98bf697eb120c6124bb78a062eda5f4c5b517d10fb609283ec979f17046044b8f8a062e3a38ac0d90e2904ee06c813a803b015400e44e381ba2fd216ac4e305a915de26d8576958309fc5e744af8a8e12ba205c52d0815232e2378ac08433047c10c40b98172232a4e4c3a313912e1e2db8b868443033411044a5870e1292024c1e70091249606389249867071c6194c538a0231c25c1c14f17051bde29a86f6982b0bec60a4b3988d62ce2618c1e318611b8e08b86e28dbb16f436e424183ba090236dc5db0db51f2603887c8988b0e0465448c9818e2322620c38b197919962e4866497b316c45ec4b13831e2c4a587c031161d30fe2a880a904a530261908c9115712f3e0f9832105ad12be2e484ae941b131430f476784ba1d9a0b3c16702d228325dbcbcf08152e5e1438bb696ff055c50e4ab584ba0f6a0d9c1b3114a140c454850510e611bc55a4af7858e174a55bc59f172d2ad60d988a50a02228428387ff0a0622a44ea82fb10ba0c240d988a50a0622a428387ff03b6210c28088a1156a22ac453859f0592275417d885d04fa16b4240850510e613fc26c82d70d362b8434286a5172e0d040cb825504ba126c412854f03f60ee65bf83b904592ad60d988a50a0622a428387ff03b6210c28088a113aa0bec42e827d0a0a21cc18787630b7e18cc44b46398c322bd2090c1210c711d9e1858b8d0ddd134e1348c0883672adc26988ab0a821d9c55a81b311512ad655a84d3115616046594ab589a622ac30c8ab51142142c6204ab595ee210c3b3885d09b230fc0cb88a70b3e2e5c55a8680987f13fc26988ab0c3217d455b801115ee210c2a0849b092a12c426288a30b52209413481fb0ade08b427e80cf00ee259a57bc4d311562adc27f8af711521864605c2fd18152bde3b38ab709a622ac2a081b38a12143c450887309020e6c5bf81b310492ad65708b648ecf2adc26988ab0a821d9c45485090a1e) (ReplayFast.packedGroup 6 0x273c43587bd03062c743f648db8846236c516cac90b022d5a46dc5db0a82108c5a982e30b3a22fc20085b9173a1fb430a8bc518d20c1c46d8835058e09fc51649cf8b5e2b2245cc451058e0b2c2ce87e50faa1e542238c2112fe320434043bf909622e41df88088f171b6c60c881685c7108c2a0859d07362d4c228878b1486327422389cf15020b8c6a78ace85c711442ee859d08d62a842bc82e705be0b8c5b44c9d96a61f944308b1d865e1852521c54108462d4c2ce8b1d1a2a183a3c5c54108462d4c228815f0f0e111c089c2c7020a2a1c0898a428f0f060c3d947398b3a218438ac4470af1108e2a086190e2a1ef439c87ed1a7221ac69f832f117e1004223878710aa108c23284528f0f1c5430c87390fda150469c886b065e1e2c3c38283193934e62ce839b058e0c2468b88bf0802111c66a8c490e0e1a6460f4d178b960b3420386171a0f04d4682c1731a8d1ce630c87151739024e1f880928e2b15042ce839b1a921c5439c8d07159e11ac2f0871d0daa341469c8273065e05142c68b689a0f167458e846b0bc21c7434286d50d4e341c4254b1d9a2e1eca38acd490736150438a8d5303062b3e3cf87b30f4e0b2466a87070c4e2b3c5cd8799163a1ed26a9c1831a8b16743cf87b3059210042dc8cd51a8a1c1a6a4c59d0e7235246a7846b0bc21c7436a8d531a660a0c67d8d55865e05145b44d538b3a150439c8d491a9e11ac2f0871715c234dc68a86170662345c6a8cb45105534562ce846b0bc21c5c570839b0b1634542314d4f8e6a1cdc3ca87b30802171c3d382831a9b0cbc64e4d4983061ce42a0859d0e6a1cdc3d98d490f4e353438e8bc10f32156c6648bca9a9b111c2ce8d4b8daa2ffa6a4c7390f6610042ce85c68e730e6c30c85410b3a2aec2e5840708ca185c23181350e2a178438b8ae11a921ce469f8173193615e239cc7390e7633243eb4d498b96185c18382ea9a8f10f42228bd48e2b060c1cd840708c615042e58617060e2aec232859d0e6a1cdc66487a70e2a1782387c8090e1e20aa67dc59d19f61f921e5c3f107952b0e0fa8ac29a8b1a642ed827d061a350e60f86fc9a8325fc1964d058faa34143f24d3f8b9609ca69ec1e50f9d34ee0f288189a73218468288389a6f345c3f24d35888e2a42699c59d1a6533ee2238bfe881b10342078cfb09f934ce5ff844710c134c61a684208e1f0b1c0f246c7858e1fe40f2881c884316742108bfe8af321ac2f08bb317fd108e2ce82c901e6108c36386c50d161c3c2bc4d2d85f607fc66f82cb1a5934be130825d0fe534b650e83ab05e534ae07987d49a530cc43d04b1185f22c425eacbd505a915e62bc85d49a4b167469287f49a4f0cb43cf4d25990209ec34086c297ab2f545ff4d2397fe2f545c9432d97fe320438242ed865a0bb2640c5bb190131262ed827f0b7631245ff4d218a8e129a601c5250022300a522c25d1489347e5458a9107160d622e8c5cb118d16de29584b70b6e174257fcc6f0fe5233663787cc905b0b243b346938a0a167462988b90b961a4c463882c8d270b1c2dd827f061207d412e853109421a4c46681b10a8e2bfc2544d1d859e340466a885b09622194607886093d300cc018849a871b27a41c64b11865a2c423d2c5cb08710e3e3d2838f17ad1566282852f0ab2216c2588c0e918f153c4634bff8b762ffa68dc86718a6218a68cc197052d345e20085c69a2b04d416a4ce9880233a2623c71d0daa335209cc30902712f8e1848c4683cb0c445f140938732150c28c83dd1742311404983c8812b160c24081e48127024c04a80aa9a2707c412b8a1e9a2323b404d42af8892112c1574d0f92ae124a578c3e507651c0616382cf068212c412a856c8b8f175c184827f0b8e1c045788b169a1b1c64685c4f70b2919be13f85a30cdd1c6614287189a1304dc16a4c1f89c215ec16b466f880219ba33ec34d09250f161e28bca89cf081419582f0878b0f142ad4265872e139a09cc7230c521c5c570871d0daa1a442d182c70b7609fc3298715059e2e4c16a82bb057233542ea83410272046c08381cd030e099433e8654882311ac2d184110ca613643bb4ac398c21782208c46b0b460b1c2dd827f16ca194c34d87770daa1c0420885d48e1314f427346c38582307a337c5c70e11130e23585a30a062c5c39186290e2e2b8438e86c30e3e1b5c56181f504ba2c9416b83410b9e15f40a6842284c70b1c2dd827f05aa2d94167826319aa340415d8b8d057207dc2618139030a041c33781b88e2b168c0c186528cdf19bc32a4263858e16ec13f830905aa33541a082bb04c61c52329c71715c21c7436a8691058e16ec13f82d516ca33542ea82bb03f2112c3294c478b76311a683c2c719a934161648cd498f716ec13d895897cf0c5c5f34c678b96319a31bcbc1169631ea15ec54f17b90a0615d82bd050200e431b81b89a0709ec20d4c87990e2c920cec06d0176053c0ce4d01896e16dc2e940e181c203fa67fc39f08bd2e5600f8021172933f62078cfb840e080c0114cf987ce0eba67bc0e7029533d61cf8b4e8cf3176c13f8b930b8e19e2675cb9317aa0b3a353c2c919d50b5618482ea801b167416385bb04fe0c241a086a90d4e1a4436a86990576175466a8b6505d6112c0fb81f9026e04e416a81070806003432a4cf385920c2463a83408837)) (q (ReplayFast.packedGroup 6 0x215c3df80f30d2a0bec408859d18421a2c38886850d5211bc1cd85230c3e33540f288c1106e101c4d484bb08c11a5634a8ad684a31b7c237839b0a460a7c16382cb04a217642da83150f0a1d543a9883904f6106c3958b210a5214ec603845b15ee33f440c477b94fe17bc53e46df8ef616d436f829f05960b1c0a5861d131a263c4c8859d14ee0c5418282a70a522c84395872918f6189c3cf8bfd10a91dee1cd86df0296239c5f487be8dbf0a7c16582c7029618743bd4527884a111c2288a86853f1e246438c93062a1b7c0a5861d0736324c3c4829f12560bdc2938a430fd231b45cf492b8b3a203c1638bfd03061c743e686d5162a335440447e985ee156c4d28a430c6f26a419c429f8dbe324c2da87890506167414f82c70df61fa439d88310c6e20d23f4c5b505c614b43f4473b828a3332171c8b9173d0a7e39d86df029618741cd8c930b6a1e242ce8519058e1bec14f883517fa2e3c45c871d0a52208436a83f10e010a7e102854513520b8c4c782e1053e252c0a6892a8e77083436f814b0c3a324c2da87890506167402b8a951766147c5e88183173e1cec45c8c6d0a5233225d9cc930296187454a839b0f120ce458a84511542111c45f8b8f0e1d1b7e64983150296187464987890b3a1b7c5d982f70f312ece2ce87891926052c30e86df0736269454a8a4306721e645d98c249487051458a8bcb08a2290c40446df858e16d43de8b8f117218dc1a085390f72095436f87ac9a2b1cac39886d50c521c02649c78902960e6c3df8be911ce321e29185af05f2324a5f4c2c70b3a2ff438e86d519aa230458a8a7b83061fba3c4c14b0b3a09441cd87850f4e1e2423789cf03b6187c55d8861088e34545f44789862a16d40a5859d0c3a21ac5fe846b14f61c5c42d8abf0a722c823c2c39b04a216d42ce830f04fe1044237857f07fe116a208c27f058e0c3c2da859d0822060c665857f0ec615dc3528705080a313c348834117fe1e143c482b9057607240c28187089218943278401198510462ce84110f7915fe2ec857e96d31d8c6274a7b858e0c545c785e106821c5c12a8abf0dbe333c43342518296167443685bb058e09fc18487bf14f62304200825094f70e6c55d82cd08de04d44738c8705a9104620886530bc128ce2da879f05922da24e9ca7b13a628ca128c2511a47176c34c8d429a2b11cc1e5885a96bb14ec590440d96ba10342304a9f888e2a7a683c84b16ae218264ec8bf17822022643cb710e462ff2410c53b104132063d38b570f3d31b62ce8bfd0e2e2afc65587e983061fa2612c5b50f7a1ee429685031785305e636871697fb11ac2f04bb38a8a2c02510ca2106361f5a5cec7f50df6205a5b4c79b0df61e625a8c31b16a12d5e18785b50bb20b2413e84e112b215de34d85768aff13842bf8b8516e215de3958c8a89c313842bb4b5186321f3a555c17f02f601e405748218a722082510c30f061a1fba392c53b06321c9459049a98a8a2d4245cc51117851f462a28c248cc71154204c43d087610241b4463d8a722f0a171c9a909f9052e171839b02960b2c16387d108a22aac31e846f0cc622e422f83ab028a20e443087a701e6111c51048b982961f4422882c7059616743c38401088e260c4bf8d27030622e2196c32d1071198e171814b0fa22aac31e8451163a198c207801114112c7616382cb0b3a1004223897f189118f622882c7059618844c8898d150e111c425863d117d2aae3e8845102960b1c16582e30b3a214445d8a3f8802111c4c18d408fa3052c16382cb07360b8c2038abb08c611bc1d58621144a2b3c57987d1147e2c5441c80f30f4d28fe19982e114ed1f4631082d30ef70c0453b4663909620b441542518e0e33520a5c39b05c616740a5877b0fa2198c3108a2d04a2119439c82831aa909465e2845b08be162c0a2871304a128b6228859d0f0e111c5cf8113030611ac2f08bb319f5044e08987948cc71674171814b0ef61f4423785230b5e076c2fe82f90f4e218469987f7088e0b1c38885b7030618a443287d70cc634ea3e8c39b0b96101c55d846308de18845678bc515e61f4458a886b1032219425b8c868fa318842038333028e0b845168c6508861f0c1c287d108a928b621e8ba9021e1f4660b8a608ef7052c171877b0efe219c14187b9030635343f446cb97fa1fa2261c7a703061f5a128c86110b61b2c432414b87361674516814b139e09443e88451147e0c1c26189cd8802111c4e68c48947f1854555854d147d1f463e8859d0b96101c1668d07159d1f46169859d06662b3c55587d1061a34da555c4511556111c2614acf8b96184a128c39b0a9e2d4c567852703f60942567c45105a60c0c2078a43888e2a823c3c7870fc9130e45f87b3098620aa504c54f1601103e6378808840f0b1c53f414b945a0e6c171862108de148c0ed814b15fe34bc185845f026a1b6c57086a51411052e169854f16ea0cc422d8c0708be103c103814a947f0c2c41588210d9619944174a2d85c616743dc8a2d0c42237c23581830bc21fa438b8ae118d22d144184a2d85c60e6c2ce846f1576076c45d880b088e348a46dc59d0612098a3f6ca3f107118f62dd827b0c7a108e4ac871c85c7108c51687ed11b615042118b5308a20b8c42a886b117e0b2422382cb130229c415383048fdb236c2a0842305c6) (q (ReplayFast.packedGroup 6 0x1f0c31481671a79190e21e8ba912da106231cc2cb058e29da285c2c7188d12fe285887e8897114404589f5081b111c0c187e487e7114454889f3088e022c3d9419f88a222043df88c10253022c22389f4812b121c27c809505e5021e3ca83170f3501fe0a4808707e6021c3fb819f0b6a17fc16386fb10320c542ec807f051e0b2c4b88a6b18f61cac5908b430a72219442d839f0d820d9c573407f880e067c04381290fee17fc18a84bf0b6a0b1c37d88190a8a145c0a488590a261d4c3aa859d107210342d785f908ca1e9c045843f066e112c43284830b9a165414382850e3201fc0b983650885112e163831516861cb43958d150d6e1b541f28561170e0edc33e8862887f29ac4f98417986e02721f9c45110c2111c3fb88590f4e022c4fa809d0136265c02d8017149e03ec0a68a2a810f067c2da859d061e021c3a28741058e09fc665857f0aee1a943828401080a1a441a085d50ba60aec0eb80c1089611243cc8b5903061f02043c19f0bfe04a45ab808708a20fcc2fc85af163a212a1f9c19f010e119415ec20304fe0af21b0c07d17750af618785b50b3a0af2101c59d02920c3c27081310a2607cc2da84470f6609fc6658bcf011615fc35a84dd08260ed2098c8750113100433c408783e6067c5ab830f0b6a05242ce862f0a260a04043883d05960b1c562827f026a0eac2bf8bd5082a2872043c19f061e17fc09481f30b3a05243178513050210942d781310c3e2a542fb8335066e13b411a815f059a2a9409a817508f22b6c50786d3010e022432180a2826304a40cf85ff0b5e0c3c0f9859d029218bc28982810b6a145c098833706c20cd42a2820286c30c3c0f985130502101c20b836100ae165427b83f30ef20b321b0c445061e16d413c82bd9a9615da101c5ff066e16242e680570c721b041cf8ac519da2b9c15e807f027e080c1b04417880e10e421e804302e62b14166875f1a1904c6203830f132619342e684930b2a10fc13c8287088a04c42bf8d1f082e289a326c30f03e6144c1408639158a04d44cb86ad13e62dc4045873116861eda31cc6a1111510fe54889930b2a09e42bf8413082a2a2c513895712da10fa317c1f3179e33ac29985390d2916de3cc83bf83061f3215ec04307c61d82140c539072e3162094c19f0bfe1874140814910b221ac2338128850310440cf425f8a1e313a0cfc1490b3a0a0415e878f11021e344368811036a144c0f986e10b760b1c13f8c6f172633ac63e885711c21a7434d84b103ae095412b825f0b5e145c35b86770d221b5441b85f905722ffc2a28465089611242b687bf0c5e0f9404582170cd60edc1a7819e857b05242ce83bf060e0c2442c87f7058e0c4431c881910ce0af44308665088e16dc43243bf829216741df88590fee0b1c31c8d1b10ce2754130846506821e9c35586a90d6e1b545948d1c8c7318642bd899914ed0efe31c83bf0f0a1fcc326880a8f0b0efc31c8c6f0af91d462238a5e8afb15f441847158ff231bc43d43bf8a820efa31cc54f077e18e440587990306233419885d108a234d420746398a9e0efc2ce863908a224ac207c40f117518e62e88c6f0d950efe2ce81490e2a186431c857b16a60a3c2288b1d077d1c563fc8c6f19d631f443d84b104aa145c30c856a8dc31674604869b0d0a1a9c3df457b8a82186420644b588a220ac2238aa10c3209c44188d2f14bd0a063708281060e12d40da8bdd0e962b3a25ac59d061221ac43084670e290a063708281096a16743fb886b1032119c57782c703cb2d2c0f244b5896a15ec407857d84ae31f22bdc1f50b3a119c6308aee896b167441a8aff0f110a06370859d046a0a04436881111ce119c5778c6f02710a0611a859d0f0a1d4443585d708ce2bbc2dd82c70af21c743918445088e112c22486910daa18a443082cf0682172c20381d7018210f408182bb050215f42bd8279096a1fb460288628f0b153c11a87850662167443c8451145a18842a987e9101e22fc495c401088e266c33c48798b3a172c2038b530c42154c3f4880f03e616ec163827f16ca1a6c34886d505762ffc0818c9a8fd316743c4c46702722bba3c2c59d152a18842a98bdd08a22a4422388bf027232723a5c5410c4104a62388aa2822304a408846e18292167442c887f0ff231445e046df86322d72363c5b50ff220ec40e82c90df51a5643c84b1181e21ba2fec2cb058e2a222fdcc7b0e39124e29f84928bf317e45ad85fc8a172f0439186290d8d135635b8b8b08fa142c6448bae897f17fc30f886715ea09845f98862881b2bd428b840d0bee2a5c2d7834f1099124e26284d5092512ee285834f0a2e15141348c0303f60e54248822f032e0214370848e891b20ec43d882d103910366418359071215a2173c44715650a7e1a6834f17b2218a128cd2f1016052e12b8830829312342da85d90dbe0944237839b0a460a7c16382cb029612ec17d831505ce1cac39886290682340c3fa814904c22142173c5b5164214a460382e708bd05263a5874f173a15144d4840d029225da25dc46f0736148c56b85fb12e6051430f89a9062a0ce4535448d8dbe0944237839b0a460a7c16382cb0296167442b87bf01e6308434386770d2a0bec40884bb15922ee42c1858511aa11842468ba505ce12fc41b84fd0a8a238225dc14b0dbe094414f82cb058e) (ReplayFast.packedGroup 6 0x44c03f83030292050c2f7829910b21fdc3d3841790c2022c16384470a4e105c501429988a2167414c89cd10110a661638b930d362b8436a86a519aa1c3c63488c08287114403f8303029219e40a1846905321fdc430808b058e103e22382e99402105c542429988d211442ce82990802111c4e38c4885332304247840e82871e9c3cc87bf18de123c3dc413f80fe0c0c2d7811302921674203813f08ca17cc2f781430b6a080c17488590fee022c18a82c70df6206421f8255053209844334299858e0c5418185af0a8a15bc2b5807d0962240c4f882cf05321c142ca8abf0b9a2d0c432443f86821aac3528677157e330450f42e98b3a05240a182030b6a10940af830f05d21d143a082c704fe0e360068ccb0afe15dc38284050d222ffc16782bb030a061c22481d716350ba6187820303e618bc289808b05020ba41c6857d111a332c5e78cf50d6a1374578438d83e614b41c5c2610c0619cc50f42e983e61b82101c7a70f320ba43218ceb18fa31bc2a884b104aa15ac3dc41438292050c10188590fee21b4045838c840705242ce82030e8a1d04408800d0ba232141c542038406022c1c68ceb18fa31bc258825504ae23842b58545106d0e362e88c8516a609c40a584f313d6265c16642039102321438a41438f4e1e643df8c7d0ba232140a5413f80fe0c0c2d7811302922b540718abb15ee265c09f814309da080c321843f0eaa21643fb838d08d2022c4318357069e27fa21fc5b50292038c4cb813515aa0c3c21f87fb05aa14e4648443f861e038c212815f029216740f9862f08d2144c0458281140a10fc32b84788c871e9c18786a0840701fc18185af02262aec27b84ed01c6050c09f8af7080e052433c82030d5a190c3a1874710222e5c39ac5cb0b29190e234814901c6265c212815f01162814321865708f51ab62d781490eaa21b41c6848f1a35190e0a48997061210fe09a815f13fa1ab40b9869f13c21974371815c84071e9c3cc87bf18fa123c2e8814a822701fc181859d087e114433581130bde130c2db8643061e13842ff83370da611a41018aa88da702243d941138986044c0c183090d2b167467d87e50b7609fc38384011a45044e22887b3088e044a321c07f0606130c3218a7b091e1b2c0c188cc887f01fc18181490b3a1a5421f85f30bde1b4c0c187d7119a1f340f986cb0dc333ac63e8bcf09620954294856a8da717fc51087a70f320ba43508c6f19d631f42a88b990d9510fe2ff8a2102922b54350864d03061f5c3e6843f0fbd1a863d387990f5210fc3d6469580fe0c0c34a85ef0d4229ec360cacf160e2d4a350c7a70f321efc63785cb19661b2a34ac07f0606190c53d867d8b962aec07184f7074a33da33cc8591102123c38a46438f4e1e643df8c6f091e1b2a173c45108e21ef43d9835f05cd184e3de87990f2a1eb41af8511063611dc5fc457b8fde060c3df45798f520d3c3da448f8a2e18642fa444b8bde2d9a196c5d9058e0b2c2ce84511a0e10042238b1d065910fe0f985130501106664e8b4b0e1d0fce4c1832d92fe0cb21a8c05f00b60d4422a8418871b27a41c6429b8292216443584670e7104a62ce812908fa31220cfc1490b3a216443584670af104a65f188d2812b0a6c2ca40878c261d2c30b407f80fe0fcc0a4809508a204a416582c714e2111c43a880911821ecc04583150b76021c37d843f02a70cac4154129812a01fc1f981490506015c5a6809b02521d1c64f85b6825311440a4819f0b6a054c28f82e9058e1bec415812910390ba62da8c4d0f35054e0a4819f08a219ac22587950f6611d454f4095812a054c04385b682a7025416382cb00fe0fcc0a48145096a291c56f8cdf05d2054c04d89ec810f0b1c03f83f3010e337c17481831a550ba616382cb0e6a1cdc3df831514d60ba459a4087858e0b2c03f808707e625d44b88149169a2f4404d83ab13da28740ab87350e6e1efc3ca879f062a28cc6548c7b14d61ee439585170a8a2f1c62587ac812b101c03f808707e605241418095169a16cc2c485cd013612d424785b6896b05146718b14891f16bc2fc828302922f4425a814708b231cc24744b597a21164326808b13f6187c2f5818313521fbc62687ce891f05242ce87a90f7e1edc18a82c70a262d0c37d872d0e561e6c5c586d5091e34043da87b90a3a26a21f9c4b500fe021c1f984510e861d1c3cc88090802111c4cf899b030634943e68283193d12d603f808707e611440a484b505960b1c31c8a710c32111c43a87b31176022c1308b12896b01fc04383f308a2052414782831622015c5a684b50136095c32181450cd615ec22582710ea21eca335c1490cbf1ea4326c1830fb5190e141814905de0bcc1978add0eba112c39b43f3880e172c6008cb304e2025416582c704a229621c5cd2f1015052e130814a812b0a0c2d780950b29059e33d8be6810f052423880870c3a2a8c058c35f10fe11a43de4087829201fc1c58471016211440b38086871711c43a18747194216da0b3c28305960b1c6738cde810f02c4228814908e201fc2ce8b4d05da026c25f8087065e1e1c22584470f7a119c54e408785de0fcc0a2844b010d02c60a4847100fe101c2e58ad515be33946008af7028a051c05885b702ce255c1a8838b0f49059e203814908e216741638643088a197c5ff84430e22))))) (q (q (q (ReplayFast.packedGroup 6 0x197c163827f18a6060c5c681530f3607ec55b401580ae16bc03b82fd0a4a17dc0ed84650292167420380150c3e01fc42c886d0b760b1c2ec83150206043440c853b16421cb439586d5059e2ffc25884450212218c5c384d510ca0e5c64c885a8207130c03fc015036a015c2d7807705fa14942fb861f084a05242ce85bb058e09fc0a1815f028e043419a8a6b152601fc665857f0aee1c143488bff057610540818a27118a05ea03fc07700ae0bf41638a6b186e05242d785250bee187c03f81470f1e1e343df88d5106e11ec0068185030e0d3c12d86d11a3e1124318410d83b6119417e80110a4a07ec25d82690a8a2adc117822b0eea13f449681a308b2044c0868178828f09fc16385bb0292167444087570eb60e343d441438b3a052403b8057002a0bf413f82c70b7606d419b857b199615fc2bb87050d222ffc15d84450826040c5458957087504e6134824880ff04243ec81a90ac6006c04c8228802b101c02b85af00ee0bf429285f7002205242e586190b2a0a1400a88591a362f640848ab712ae13d40fd8c67095e06f41c940158612101c03b8057002216bc2e58595050a0a1c13c82fd0a4a17dc30c8425029216742dd82c700fe00542e881390d261dfc467883102262dbc68b854711ad04e63ec8ab7074613d468b401580ae16bc03b852502921b2c62981530fb227a400a881b0e3101fe3d4887b0c9a2e342e8881c80af01dc0a4807f05ee2f2c0a284710162015c2288787088e2a7202bc47105ee015c09c861d154504e656a8bcb028e0bdc1418b4d03fe0bb42e58abb15ee13b424481a3166e32d4094c053007e013c331407f829211c4058807f0c3a04a4228829b1566111c20888c0825301fc0a484710b3a2b54094885910d621b442d850f0b760c5431e4129829211c456a807f0c3a02c403b859d036a2ab419a8abb03f62bdc279834706ae050c557834f11a6097c46a407f829211c403f829b0f4e101c2e5819f08ba021c222843d030605cc3eb407f80fe0524058847100ee0a840af8af70fb204a445f8309027104a62008447025104e62ce85e10e3a1c5c39186910daa2b84314866f1aa208d446d813885430524058847100ee1e1c4e48401088e1f64094407f829211c403b859d080e172c04380e315ee04d43ec807f054234145cf42a1829211c407181350b96021c183859d0a1e09fc5df407f8b96021c18387a90c9a174403f41b5861e06d2103c401088e266c62441538f6a060c3f34143910221dc43f885910de16d4284830f0c7904fe55d84f316a5044e27d83a3074a0684011407f90b2207443b887f08fa07d42ed8b9b0a121c7c38b8ae105b604d41668ac5072a1c2443740778292167403f8113060a0bfc16582c7027e01dc3fc87990fea204423483150b7630840c1877b0d021f341958abf16ba1fca03bc14300ee0b8c09f8113058e0b2c03f82ff0292149c17288c1062a16ec37d8153040d050e03b82e302260b1c165807f060a05242f782a10286022c23489ef013a026c02d801b02020d420a1c07705c6114409f8113058e01fc17f8149110220ec43a86c7062a03cc223832b13a501de03b8143027e044c16382cb00fe0bfc0a482e5028a2c541d2809b13e2022c3ac875d11021b1c59a873a85cb1934045818313e21f5404e80f300b604045124143827e044c16382cb00fe0bfc3df8a330f3e0c542dd85d904f629fc4c6895905c20cac3958a4b0f2a05945af4077880e04fc08982c7059601fc17f8305029217bc56a820302861934045846900ee27ba0a1c7bf0f3e1eb43ca85bb0bb209ec5e3841b0e5504fe08982c700fe0bfc18281490b3a04fc3fc87990fea11a461080f30d121a1436286a9028633a440441438b96300465987f310160c446978340827f01fc089830505fe0b2c163813f0286149c4c68991109631ec35486ed0e1d0b8e08982c70596052a15ec5ad0929050e03f811305fe0c142f781430543044c16582c7029601fc18285ef08a219ac234840d1509052e228859d0f6628fc3cf413f8b96300465982710296259409f8acf16a60b8414cc4f3059904fe20385ef0bd20b9407140778136265c03b846082631efc2b987b8822701fc0a4859d02260a0c17c8471026217fc30e813f08a228b4173873b0832111c559835f08d221fa09fc11302620c542da814900fe0be4238859d15aa04fc3fc880f0ff6143c31e413f8226052403f82f908e2080c2ce81310b6a2b54309831505c614e40c187de8263052403f811305f211c41418131027e20442db8143865e114a09fc451029211c42ce813f058e0a6439d8419028612fa14cc451029211c43c3866b0287111c045846905d104fe2ce87bd0f66142c5e04131829201fc08982f908e2080c09881430af504c6089814900fe0be42388203054216c409f83bf0261080e0a280e28287101c2e58bdb157504fe0a4807f02260be4238859d0b020a9415085b102620b1c09f808b08d227bc04e809b00360d4209fc881180212fa098c14908e21ef42bc835f058e2aec66c8a82822701fc0a4859d060616bc09f8451022604c423285f30bde080c0a18859082e1fda0a1c5b50b3a0c3c15e8142826311440a4813110b21fdc3d3886101160b1c234840e826316d42ce830f0262050e404827f080215fa098c30f09c205242ce86d3026211a415e411388a2) (ReplayFast.packedGroup 6 0x141a03fc07f0ade05242b541f78aa2300a0dec46f16aa17d20dac53f0b9a131425341a585e616445da41a38a7e01fa0d0c4b1036230f20cfc5470b9230320c3c515098a061a0c7c1b70d361a4415c41879a1e12aa0c2c5170b5a124a098c40702622b120a4c2670291059620384630296038a085c5cd080e110c21c84a7021626720a9c92d0459052e1cd847080ff145403f414987220fda0a3c52d176d050e0f986a316d60b5a09cc39b08de2aea098c5cd06ce326463284428253051459a8c96822704d45df410d87e23342084c08b069e14345c586b70cee1c6c1db8a1f09620f942b84103864a14ec0fa8aca81e304dc19389d1164102c60548551169e13ec127409397ba13cc55d407f898a15aa03bc53d072e1baa02bcad5012611c200ac46b17d5003600a800d00ee015c03f82fb0212003416382cb00ae01fc00a807705f6004429281490162040c0a280f08207052403b800d002a015c03f852500220bec0588b0905960b1c081814b03fe0bc4179830704f20a2c07f8cd708a2167442b884b0bb216d44108b210802111c394897f0df9040e00682c700ae01fc00a807705f6052408181098c3e18e2081c52500220bec05882cb03fe068408180f1028a12d458a83a5166a004c24440f185f603c2081c01116120bec0ff8525034216b40788145096a163459a8493025103c619c8a6b16a21f4a058cb0903fe26a42a2826902720e94656822f124a1c0c12680cf00060ac42b78a0d186901fe02b861d001a052423880b10bf9015e03b801503fe00342ce80570a4a0bec0d082cb058e01fc228814b02061d3c42585bb0802111c66a897f1306060c38387d50dfa09e464f407f801a005403b8057058e0bec0ff8525034217fc0a484070b96300456f848901e2040c3d481310f36314c2d487b500fe1eda081c0f31a5903c602b801500ee0bec0ff852502922b7c24485cb19663004203800d058e06842ce883b10a2205c62984a1109a213c03fc5ad034a12bc57c828b06c9015e078800d058e015c16584510292167423880b1130a2a144c48c7b088e1c7403f887481e3005400681490b96021c16582c708e202c407182e114e502060fd8cec802b020400a8861088e10040068839059211442ce82cb07e5020600a8451001a02041968b1d1181020600a8451001a167416582c7163a212c040882b172203c40798d44810301dc0a48875001a212c18480810022149410681fb19da222408488bb07ea107c1f38683020629e2084c00d0c3229fc6a9810386621f92040c5db0b3a22fc0408049183e17ea040c59d0d362dc436a872319aa01fe02488be80af00340a4859d107621544258c470091005600a800d059620e40a4885900fe21b418a808110320cd402b8c6a810301dc04080110a4a005403f886d062a16ec0fd8ced10b614e4590872b0d0a005400688390b3a30843d34081802a01fc43685d9001a20e413d85bb05960b240a488590b3a21ac30e8049131a108a03fc0150b76003441c814910b216742e5807f1966219c0408819062216a4298825d10ca151c2ac86f30d221b545768bed17ed02062e884c280ff172c0068015107209ec2dd82c902922164203859d10d6021c0248307033e1c742228c7e8093119c5774015801a0b1c1658015036a0204024833514d6015e00682c7059629fc30e877b08d232043df404980ee08d4024801103f614946768015036a08342ce805716ae1e3c3c685bb18ea33cc06087bf0d4e060c0c286810d161a34570871115da098c5ff81c919e1015e040800d058e176c2ce87490e9a215c41e85b51996138413f8539072e15dc5c286a50e0a1d8c5908c59080610141a082cf17fe32dc0fb81f90c4603040eb84490c49012600a800d0c3a0c0431c40158b9600546598049061217fc00682c70596101c2ce807f0206057c02b86a701e61a04342868b17221a3457086a90e22098c418410386661b040868a6a802b012418485cb001a1674043833302be040c00a810908ce2bbc38e86850d4e194a084c0f11069005642a84670029040e0068149107603c440e40498b96003416382cb00ee05242a785d115e607ec0248525002232cc6018ced02060424086c5ef0bd219f2084c3f514ea29bc08484590d96291c1f381650fbd04264ea8a7319b20ea45364103801a0b1c03b820d029220ec43d87db0d06107a024c07715e617442e5800d058e0b2c0a48621060209a428d81fb0a9e25cc117822b19da316c1268003031e0ac424980491a4230d41c18cae810300340a4888116ae20ea03fc149001a123403b8011102e21442988b8d04ba09e436c85950b5a213202bc79f026220b43cd40158bb6205c42a81f515de143c38b8ae10f16307c09a82cd158a0e545f7883c801b01dc02b85af0a4a00440ed82fd0bee00342ad8bcb028a115c22c8bd30c1618dc30f400d80ae01dc0ed846502920054006885910c21004223829f0841003600681b5002a114402b807705fa16742dd82c704fe040c3d9876b0eda23040c1838c801b005402b85af00ee0bf429285f703b611940a48619001a21644308d1b0802111c6988bd8801b0c2402b85af00ee0bf429285f70c320054228814900fe0b1c13f81030f6621d43b5876d117600343498b8d04aa06a441580810771040e2ce820680ff005402b807705fa14940a486cb0d2a)) (q (ReplayFast.packedGroup 6 0x11ac0f7880d1066179412b81670e3d01260508049116a14b406285c1021a16bc45b85090b2e2f0a062c31501410126024888f01422374296810d078a081c2c280ef0736116c2328bcd0e2e2afc23180c50b7e11d459087eb028a0c8443440c581422374296810d078a081c2c280ef0736116c2328bcd0e3e1b5c3748b8b074e01242848597117a042c46c84b3164e122c2ab86dd018a0d0c357891481df01242d785850772223a024c207014211cc45e80a1040e11dc1e2804911ba161422d84650b2e1fac58a81a110d101261cd887d073616c466c839509da028429c810d078a14242ff85d908fa16bc1478467069e012411e871f0f221e4c5c586b704ca0b8c17283af076a1f2c0e9837d031a0fa404588130336135400482a50c5a186c0778a34840f16bc471810d040e2f3423587ba840f028446e852d040e1c5a11ec50108ce0d3c1c98048840f2afc59541a18642051a050c0a1111e23942d78581077d02860d087eb11ba2394103883304ba0c5c050810d0b5e18845e288d9096608f2103c20711ca16bc2c08621167e21a2103c323040e0f1418888e510660c7c13f85831412050c4064323840e04341e28509062223942cb85831052153c580880703e62db2103c8a7078a043428483230b2e081c3dd43c58b5e238a188c5af0622238a1dfc6210e250c4618888a687272cb467c4311862216bc31043118622119c23587aa862323942c0871311ba04340d085b10b2e16143078bc509e6153c263846316f60c441df87dd1106207c2598392877f14241a78cf90d6e1c7c2f243118b022f140868311112a208c36784b30de62c921dcc47115a50c463898bc50622225425982e286231c4c43841a1834223920f2c6271735068608685af0b02188430888e30f061e0441982e718c621a2086c5b111a204342d885970b0200341df88270b760b1c18883c51162079442f827f05d2063c3478707115a0ae40d082ce83cb16c40068597021a0efc41382c703ca20041e288b10ab60cbc1dc41e583ca2f021e2c00d0b620efc4138311021a16ec2cb85ff010214ec42f88b9078a20021dfc5b1001a161c1df88b10102217c39d83b8877f00342d885810a9e185c19883b98fc6060c3d843a9828a2f2a1c9c0a1142504362d885af11d20034457405795aa11c402b810c871b33242384367870a0daa1b2c25d01b50d7e23b860686a30b242cf85d286530ca45e1434583d62bea1a0c0f31a310ce60e38912866f088c60e4333867a29fa105c09b132e082c17940fd80b603f212ccb89170508be2a281fb04d20964117432d8dae1a72193c081064b003445542ed8b322ffc38382e98d32189c5b284d9162d0b9e1978ca2809f168c5fe401d809e007212fc5bf04bd0b962d38c1a8093168c02442e38b4e1c6a16ec2fb16c5063e13f818f168906f61cd852303790aee02383448543016c1fb410b8a92042a142c05f17ad09264cb809b074a0b32054c0a915cd06e65b58b448263035432d40f183ea0b5a06dc5050a5d02060068131073e16ec0dc832101b62c840788acd119614a426e84d10dbe2d0c65588a50a2e228c085824908ca225c23a87af104a020443987e10ffe33d4665808b07ca1ad41d942498372036c19085bb1642137c07885ff0bf2165c124413181b60c842dd8b210a722212085c10b0261092663b828481b70034394869917261ffc07880db0b3616742cf82c71086092445040db801a1cac36a8bff04fe16ec1908691058e0aec2bf84290e521a6417580db059e0dfc0b0811a84931cc431487290d320c8455c824906810a7e00688a88537146c2a28bf0853311c467f42938a862fea08dc11b09790996287826481032c845a186df0a72228c412888509060202143c59f17ed0a16190827f0bb60b741fc845b0d36136c37f417d866a05f20c3c53f030d096e2928c0a82170d9c085424f858e0aea125c1fb0a8a09a412540f181e206e600688a90b76166412d4107896e1bda078c0f103e62f3c2968107036300344524107820e03c600680f105fa1ffa078c00d01e2167c4214107864209fc2dd85770d22003407885970b360b1c15c81b118fa09540f98bcf0a7214cc29486590a2e15b445088a3110a0fc40c340f181e216ec190827f0afe15dc36a86910206003408381b905fa0a1440287f1058e2ffc16782bb0572340425884290362200c12787fc850b16ec190827f0afe0ffc2bb86d5001a07cc5608bcf16e214b429985390e6222cc4438acd17fe109c2228c99113906e62dd8815108e0b1c5ff82cf05760ae468084b1085206c4422824f1081041e0838553064209fc2dd85770daa1a44081800d02420bf43cb873d0e7e0b1c6658bff059e0aec15c86a506fe073408d8cef068104860068842820f145c2dd832104fe15fc1ff85770daa1d8c00681f315822f3c34e8ae109ba14a435b86a5020e119423787af10e6022c5788700820f2f3c29c800d08b60e7c44240f18b760c8413f857f0aee1b543488685020600341618bf7052a0a4c2ea82bb0572073406a811706fe10a40c5844d02421b34364866d0c9e06e4083853301e1099e476870284c714e45e7425f8a7211cc304425b84fe0c845b44259925a0932127c5cd0a9612a2114cb7b045109260f782550de108a605084771421081e2358bbc83f30a645a9414983ea022c12c82d70c56) (q (ReplayFast.packedGroup 6 0x660d187bb00ae21a450484810b1223444638b9b00321faa0c7c50f10fa0e6c28488d10902140c46e87d11066015c434818f08ca01d4561418f8a1e21f41cd850911a2120428188dd0fa220cc0d1854109fe1eec02b88690f061e045b98135114e1b6c5b5804e82bb342c231409d880216fc2bf409b8b8a063a03ec3a1014e0f8a03ac5a3114d006638b8ae11a11005e06d86b90f06021401683a70f7611a4173834d069e2344240807d08e206a42d6851d15ea126c17782270766027404d839700be006400b8075111e0a4c5fa86bc80fb036c35c80850f7611a4173834f11a20d341d3815d13aa01f44718bd90a1e0b8c1d980cf072e309c67f888e82bb036c35c80850f7611a4173834f11a20d3432e83a705de0ecc1ca8397111e0bc42908bd9044e214c24d80f30b0a08ec0ae42f1932e33fa177c4ff0a1e144c471880d0b5a089c24d41a988e216b428e8b030bde126c177807d03520b8a177c0cf12210b8e3dd885301e601f4171809900b6040451442e7876e135c1d842e38f76006c00b87d901fe214c0798a2880fb1eec04e807d0136265c02d8017149a03ec0a68a28858b1bbc1968a448553120c24084cc84130d341a78bd911a1068e02b8869034613642688bcf11c9068e472805710d20c8402b88690412068c406827f0287050c45341a391ca14cc46c853b10660aa446e85dd00ae21a4134861d034623442d08c4e8413082447242a991ca14b402b8869064208262e08b210e52189c104428980ae2d1443440db81b60a24471420984221eea06dc0db11ca015c434832101b6239410488dd0e5e102a152c88f165e22f2078c35d151903be1868be081b71a7c02b886901b6214c37788330a9e0b5416581350f7604dc3f5833118e2112c30a40db85361a7c02b88690612036c078883281b71a7c02b886901de153c34f805710d22e4c4068c0303f60bf429280490f061e0419880db111e34a461f839d0b922c2c20e40db8d3e015c4348b93101a300c0fd82fd0a4a082446e86f907362cf443e825501b50a6e02b827f10d1082602b886904120a24471829b10a6096c30c88e5061e1cbc34f827f05490a6e02b88690512238c397869f04fa0a6c30c88e5061e0a962e08c8a85371a7c02b88690dde20cc2a2828911c60824601826903f609f43dd80110a361a2414d856f07220e7c5808caf114e08b42d5834085131eec3908210842731a43f54211809e229a104c69f101a015c5c98868840b015c1848868825b0c740968b4483cf06dc46c419d83ce06aa0aac28904120bd202bc2e704e6015c19582a5199a0a0c16588530582292410282f102aa1eec18281510ef5015e0aa880d1066095c02b821111ca14ec10982f90339084e47285c10a760554406825703e20b9c471851116421cb439486770c4e08542f1815b0f750846171827280af20cc0aa880d04ae09cc15282e700ae0cbc1778a5d0506018455e8c6b10a5015e0aa880d04ae239429d8057033b0f6c4294057854a0a0c177804911ca14ec13985c102aa203412b81f102be0b9c02b86fb0e5a0afc16286770cf60aa45ef8239032e0ad410882130a2606744b68a38852b056414a42e7862a239418982e30fd50a9e29a84a282ab1eec0aa88e305f60a9a118c0ff075630a20c2c5b30b7a061446c41558f76081c3dd823110a616942ee827b05c623942e0814505961874160831514fe292c195805710661cac392868502a90b8e3c1878105cd015e19580568577051460a42a78462214c45380f30576161c2c6859101c20a9a15dc23110a61eec45380f303fe0bcc1d582a78462214c16582c114390a960a282738fd609960c187ba847b01cc01142318f762f2c0a2820783061faa0c3c27f0bae18d438b8b16808f2b4c1cf854906c60d2c05483dd07c60e241de80cb07720ff41ac84c5030e011c58f41e594be17bc533414b898a12b415d84a88093052c024410d8c422f1203bc0390671012610381e500ee0124086858110ba08c441288c70fc22e6c114c71d0e2e1a4457082d5061a16ec13f82288463079442e810d18c6081a114c161049d081e2d788a883cb01dc3b481a18f5e1d941738c5680ef052c03b418d870e0da20b3c51b09a501de03b88aa82970034024410988c6052c22e40778092003403b40c58102217203bc315009216d42d788a900ee20940d9810d0b2e161c2c280c510ba2f0c6638539026a2b4444240c58e76028662b87ae80ef06cc2cb853b0651015e5a388328093028443487bb114e0f140868b9b0e3e1adc5c5805708da0e9c03b8509009216bc2cb834f05ca065c062861d0212203202bc87d078a043402b81e50e51015e02485190b060e6c4d48585078a059c08685090b6216bc2cb883306321b7c2ef85bf11b222f429f8b1500ae05945d387eb0452223a0b3c07711c90426084808b15d103160ff80c481430f1403b810d0a12165c62788e480ef0f14086807717361c5c5708581014203be3f58d090f7502864638c63106501de03b80490a8216bc2c285810f061e0444788690f422b4c1cf838d08c501de08683c50a12012423e8597114e21a4050887d08ce0d3c1cb80770bca1c7c5c586b705ca0ed40cb80c5101a022c3dd40c58a362f2c17b823080ef175c0f78205106601dc38b85e4814316042a082730fd6165c2c185190f760e6c54082a71352) (ReplayFast.packedGroup 6 0x2474497802f007e2eaa0edc8f3132906e60a981a703632c344bc41a9934e16242788617062a02a20d3c483090e07740df41498292010427884f906562de40a4c5910291068e0178487090a01e406f802283330b841804197858e005a075c17701d5063e241848703c206fa0c6c3811979061e0c3837f06fa27020c3cc431395061624084851379059e1bc837f135d054e241848703bd05266668141827a050459841438902120c1c88772813b07b404e413591ea0eb44d6412d8906121421b836a82070a444aa40a7814e0f82078c483090a0632072c481090e087c0f181aa81c323d449f80bb023a096206dc0e5054502a61928016813b0e441544019801a0062045c00d0ec901fe2e5840700fd010e2a18043007a0e641ef40898a220c645ae825703e21cb439486770c4e08540ad8b48810b003400b407f807e010c221407d83ee0cd203ac1b1002d015e0a28cd31aa9011e0db81530dca1a645a24017840a005a00cc05710d20c8400bc8a70032238c00b8075159211bc02388e500ae21a403e85750b56214c0ed861f101a31e45b8813907961cc4152407d80ae21a402388e50032238c00b84e108de01f442981db101a04e404488bc80fb00644718017008e239402b886904fa027409c88bc80eb005c1cd801911c611bc5aa4017914e015c434808b10a609f43dd801705ae1a6c34285ab0d85005e453801911c601f402b886903ea20cc05481ef00ea237428b801119da223c134854509ca13643dd808b10a609f443e804711ca16ac0798017045a065c14b86870d022e2c55f8ae105ca097c60c88d1117a04d407185ef00fd005e3dd84690a8a006447180110a2e036c35c8085044e005c13383b507ca09b41a6834f0bd2126c46840a980fa01d446e82690a8a00644718c030f76015c434808b10a609f428b804711ca08bc24888a7032e0ac42d580f3030a0a5c3428576811701f403a88dd10fa006447180db0d72015c43481db05fa119445382090116136427281f5076a20cc0428166811702a4045888e8153015c434804704c62392045c05710d20064471807511ba01f4008804711ca0e7c3e888330a762f3a03ec07511ba21f402388e500ae21a440681f30a260a0444780e110a601f413287eb0116332c339408b8f7621f400c88e3114e11a41cf808b00ae21a40f9851701b61ae410b8d13032e20cc5a780a907ca15844ab82e7092e0d3c46840e18f76015c434880d03e60064471807511ba145c43e804711ca302434e8b710cee1cc410b8b43032e066446c88d1098a0af203ec7bb10fa0064471807511ba145c453880d0a26015c43481f3008e23942ed87830f02060c3f580e1069a0d3c4688671034e2c0c0cb84b1098a085c46c86750ce611fc29986e715c21bac36e82db072a0e5c1ad8135111e13242a1807c81c31eec06d801911c6145c4538469101a022c0c187eb0a261ae43c083b505ce0e541cb83e5111e33d42a1856f0ad20f745dd8061068901d602388e50a5a21f43dd805710d201d440681f3071501d602385530c3e23943dd805710d221f4282801911c6036c35c80110a4a096c42988a704fa11a42d580f3013a22f403a883303f633b444783f519f20f9c54d834d069e28dc55885f111a204040708b03194e018c2e684ce80eb015c43480470aa6187c00c88e304b6214c13e88a711ca16ac04e88bd0a0a07d408182c5050216f4258888f181e2362023c01911c61eec06d86b900ae21a43c1878100ea2374078883303ea14c412e81830fd6061c4298049029221f42828143101a004429281db08ca229c1048cf9111e0e7c2a684fd03fa080409684c911b2115c0238ae48293061c42980f1106601d446e825d00ae21a43dd814903061fac00c88e308de0e6c09c81db08be22f4228880d04e204d466d81e514c629a421681731475061e078883300ea237402b886905821d9a0a4c0f1106601d446e825d0a62015c43481f50292214c377869d0cf608e45e281e6829301d446e80f11066006447187bb00ae21a44e7825b10fa20340a1c27f029103c62a780750032238c078869d0cee09cc46383310ba216242e4814308de0e6c5ba414391ba1eec02b886910fa050c40681f304c2287a0a1c87d11b222f446e801911c614940fd8c0319da0d2444783f506ba0f9c553413787060daa078c7bb00ae21a407887eb026e0a6c16c40f182860064471805710d2231c19885d10b16172445e82eb11b204d422e8ad108c617bc447834901e1050e3dd8057030e21a203ac01911c61eec02b88690c3201d40a18833030f34241094143851201d602b88690d3a050c41981f500e9050e00c88e30c321eec634820680eb1ba400c88e30c32150428b814304aa15ac258807482870064471861900ae21a45e288d90a6e04b203ac01911c618645e2869711b1006600c880d0f7601d459c88a680eb01d44198057037221a203ac019101a144402b88690346050c46383310ba219942d988bd11b211fc03a81870802229a0a1c7eb0032203402b886904fe0c7c0a141538b860a9a00cc1a30f76015c43485dd031e006443e846d16921c5c57081a91066054c68487ea82a707ec463833118d2172410880030476146c5bb826902a508ee3108c688423092c31041a98f76015c434818f003221f423681b9169100663dd805710d2006441981b90421)))) (q (q (ReplayFast.packedGroup 6 0x6ba005c005125e035400989ad00a225e408f8481017e002407a828f0522254c15882b512bd002601b805112f2047c013864916b2017415a818f12bd001600989ad00a225e408f80ed004e00fc022806f0c92030c0028909006a18b4004803112a60a4410c80f5127e034c005819b005a23d4107817712d100b62438485005a08f2018c013135a030c013804500a225e408f8005121200d43168b8100de192401f80ed09e213e424084eb090e121401881e312d2015414780f501a6001c06b8023127e01cc47a808d041a067458789b50ada257c1268555046e1e7202ac05101da078c4b4803512f2047c0138481090e0ac465f81af12be26d41068892800b004c4d680c300de1924022803f00a225e408f80270902121c02a8969000a254c01880db127e035c07a828f056232fc0d7899512be26d41068227034e23d45c0806a800b01bc324805512d2004c4d680c3008a00fc0288979023e009c148821901ea24fc002800b01b618b4016800911ea083c0cd4055807e01444bc811f01da078c4a98291043203d449f80d300aa036a037c013013a01ba03bc1dd04862cea037c027002626b4022805112f2047c5ac803912be01444bc848100de0ac44a982910e6501be07685910906160c00182ac808b0dbc1bd8371025a26ba009c05101da16442c18013055a078c0d8401380a225e45868045127e035c0288979023e004c07a86490cd203b40f1895300f22424037807680f3120c243833b136e269c2b38241048a09c44af820d186501de022893f01ae01444bc811f002603d4322863f016e13a40b18235014a0f344db856707f501ae03680bd0119004e022893f00a225e4035811f01da009c2c4858f0b2212042418487090a160c1488953132a00c40f181ad197e004c0d782b1044e25a403289b5041a257c47a80bd00722df431d86310c9607944d58cc5175901160288979023e03b402280c1017602dc4b488f51212078c0168337007a036c04f89b3125e06dc0b48130808b01444bc811f004e120c243833b067e26dc4ca89a712d2159c07283370482254c47a895f0522062c041823504e20834022807680d7120424181c503b207544da89690aca0e44265405180a22e04048807912d2031c060806b023a02ac0048647067a269c4ca82e1012e2714358820d0022254c180828f039e002c07a4097815601e44b48995067a269c17080c1018e04740288647170213e427588f5012e02341a98007051e076c11682fe80d7033c06588f51212025c035808c80f301e4063c0ab0122055c0ac88f5078226c203cc0ab00f223d4051c337132901e60488051170202ec03c890900d6031c0464079814602ac0288647007a01e408e80f501a60354598892f00ab01540b8810e814702ec14780f912a602440a189b503a601445c080c9011a001c4d98abd014601443238027022a04cc09580f7135e059c49781b702d20abc07440c98122031e10681e901a209dc2b389b6814700e405140ab927e035c02886470efa047427740a382a6257a048c0ed004e163c2c88487090a054c4af8039013a02444b481c9023a0cf44d380a3046a08dc484803d0192038401680c700e2008c07580aa81c303240a9895f012225a40e48039022e009c47a809701c10326048896902a6257c0138039013a072408e89ad067a269c0518237121208d40ef817511862dec02f805b079a0fb422a89ae814726b40ef81170c62190427b84eb0982083404b89b7132a23d43e4890909d224fc4cb82e1078e17bc18140978902121c106820f18aa254a048c0911212025c47a815312be027401c8117004e04740dc815712a6071c3188661031205ac4d3815f0192058c4978bb1127d025e048890903d2054c4af809d0072045c0138481090e30c40668953038e2654111833704de24fc11a806f023a058c31886410145024604b815312be01445c084f709d623d41e4816f041a0044048813508e226c20b7c1e91856269c15b81e7125d025e04b8994822f0dbc0f5405182a6014204ec0c3135901464af81ed125e045c02880270072194404e862d03de1b8c15b89a7019203044b4409d925e120c242836f03d602744da837513560da41b583d7084a26cc484816f0dc507ae240848303d507be0db89b283db07b40f3896883db03044af81c912be00e4013848109060474316836f03ca241c4da41eb920e01720f3c1e91871077e24084830aa6155426389b480a307240e6896900a226d20dbc425090612142168431135e0d9c4d540c9836e242406482451186058449f41b782de26ca0d3c039039a18b20bbc91d034e257c2c884830b060afc04181e3036e254c15682910f45020e0ef81e7005e072c01c84f709f2120424382b5056624bc4d3803f01ba138c598815f02ee05cc0418909127e30c409181eb093a251c5f241df936e077c44d41eb816e02ec48488f502ee091403880b30155079e15f81e3123a254c14885910b060ab4163885283bf1204241836f03ca077c4da41e586de059c1ba812d825a26aa0f1c5910b06039415589a080a312042418051136d025e038809683bf07ac2b184ca83b723f407c891d051e055c08e80f4837303944ca41a98352077c0b9892f01aa24740ed81b912bd07860358483090a02e449e89ad079a0f5457e89aa83b70ad40ed897883bf034c49f80d701b2) (ReplayFast.packedGroup 6 0x163c2c48068814b030455140698b2201a40ae4047808e235a04cc4ed09e60262000c001069a029206dc4ed09e615b206cc7f908da1e62031c063054101c6195807081af1f241b04003856206d400140d589ee01a416640d38a8234fa068c32f159d033e2d28842819705fc1708178805f00bc51240c9801a221204ac0950321029e21980a6818f060c3d740bd810a1eba02cc01700b202a201dc03b017a2992062c191051a065411540c182b228c205dc54d1919028e05180bb143502fe0c981ba817b0cec52d40b58dea02d40a8815b13ad02ee0ab89e681730a0c105409991da026205ac6f51432053c4ee40b393f2055c51740ad93ee05640ad89da81330e6c04c40ab94de0cec54740a786d212145ca4035806e00d201cc11d014d00d601c8035140d029e09181191429029627584f7079100964f180248147053c0a689de8103020400b409f864e005a04ac0490129027630c825a8137086c11283d8812f0f0c613409181161caa047c5bf08ea1812046c4070e69022e3428c228107305c027406586162e32010c1c10386019401083688017002c0a440798016050203bc00b19c101c6005812880df002c651406d8016327a035c00b15b901a6005877880cf002c59a40238016008a02ec53f0295016600680c480af16ec12740558a3608ba029c59b1975014600c8768809b09a43e4404b8daa1a442dd82c3050e0ae4258819e808328c40ab89fa80770cfc1994033865e015a018c309013500be0ab89f0805b09d41164029862a051a012c9db029e285a009c5cb1875002e04587808013010401e84fb09e6094a003c13d05163332002c21d179100060028c41000a120424283550002001c0e6801302a61f1c0a9805901ca2572003c0010026001c07c829d1345001e0a980588003004c00286bf030a061c24084850002270400382d1025e23ec62f8945027625b449940078002002c4dd80130062001435f81851382030c4e58187090212140268923004e192c316863b0c8e0d5c1d383c3000e23ea000c0050902121401680050d7e061401786bf000a06140c380130012002c0008031024a0afc01d8051004a00cc316804b170219fc0148053123e23144a04053830a014c47e812f197a01b462f805f00ca0fbc1e88935120a154c2aa893904ee01dc13a820d126e08d425c405392420f3c49340338062049415f8025009619fc019405192de001201dc6bf000a06140c38013001600c40928481090a009c316804b1702191c33f800705a200ce002818511f223dc48a88fe800f004c0028157011e001c07a828f0ee232f2000c031024a0afc0028185006612042428cbd06ae014c03183c311320094316804b170219fc1f589b911f200a4036894302ae023c05a8001121610bc06d89308053053c4a84025804e00a4012806711d500c60a9805c805f02cc028889900e2259a005c18d000900260028481188a001435f81851386030c0928187090212144df803b0016240401280090c5a012c3188b810cfe19840c4815f197a0d5c02f83a7011e02d41f58069121e0f34056400b80160012009c0050d7e1204242802f002600c416889008063001435f802f002612042428357078623ec01888f0805f13e424084eb0906121c0e2802f03ae07640e981cd12ca253c4ad81ab01ca1f12017c1c50906121c4c581cb037e258a009c055000a1afc0c28187005e272c4e18009131602ec01280050902121465e8357188a017c03283a7137e00ec009870b0d7625ac10683ef0aa609da004c00502ae053c4948009129100be002802f00d6055c0a78917001224ea035c0050d7e0614017897d0176009402a8187031a25ec01d864b0d7612042428cbd06ae017c03283a70e160fbc10682610aa609dc4b2402f8176009402a8005090212140358031124632f41ab8c4500c60e9c4dd8c5f0c96251431d814f005d01b64908c5f128501ae02a80050d7e06140c3818d006226ec0ec815701760094002803b0c9618ec012862d0c8e12042438485197a0d5c03283a7011e1c2c003820d01ea06ac081402f811e02d4036890d005e2512033c8ef11fa23c2022c1610089017601d803912c101560928123130101460618066808b036408d40318b9e005a016c3a706ad004e1b98126801725bc35f400981be32f403180fa800b13dc2c7845b1366002400589af0026001448e85890b1e16442c1815d078223d4017802d121100be01e81a2802710942158013135500b64d98483090a00b4582888906da0f544d5402d93660f340b681e118ba11e2009c483090a04da005c005123a16242c785910b0600c2004c5890b1e16442c1815d135a26cc002891d005e037c48d89af024a002c00986c90c7e193c004803f01b62cc44848069017100264d98009000a247406f85890b1e24bc21e802d198500c648d815c805b1dbc3f2802d034606a2009c9ad1366001448e837b002606dc00580dd125d004e226800d089d002e4d98005123a00bc27884f70906121421281b7085624bc4d5803f02220db40538b308013001448e802f02d205b44978909007e036a002c05112f22c3400480050016055c47a400b80120014051877c801301444bc80ed03aa07444b481e312a50016009805112f2047c002892f01aa002c47a803101ea0274004403180a225e42408487051e0a444a98995044e)) (q (ReplayFast.packedGroup 6 0x40407f805b130d000e0018145001f004c02c4003800e2b14166800300ba012c00d802509e613b4007810100c6036a00dc0130c39003e5758c2f02f205ec21d838701e200742e68ae306d213f400d801f048e03f40574003802608fc02e800f0096004c00380330046014c1668ac5074612440168055094a000a019c04b000e0b341d2823301b5006616580a90032013c019405d800e004c09c861c80a7323c1244027804e173c01940518b02161421e404f85820b1c424404b8026187a021c2c1008500d603982850ccd00b6464817c804f28ac0ab89f48027001c2e5802d01a6186404383010596009c0718173002632940274027800e00b430c807f01aa101c06985cb010e150416583010ba210940af805102ca11c40b981751502004c5b080bf004e0b040254027806a00e450e8a0b006628f452a8027016e0f041e180050dc629bc5368a590caa0ddc0e48b58809f065c5398159143900b6003802d0a9a2534562839f02e605d41f080130c4204e41c7402d805a012e0908016805b001c2e885cb0c420074025804f00a60cbc0b9805d0bd217b417f801101ce004c2038abb011a0a145b0809509f60264016405d815a004c1428139184d014e0258093000d013e02580e3000d012e31085ef0bd6179c0258053065e183400385cb003a0b2c16089730066039c03f804e80a7012c31085ef000e172c00e805302e20b2c1608033143a29d450583c101e602ac1e9888480a719942e885cb1556017c1428408809718842f780070b960074025404f8ba20354465808d1a22013c062404b8596012a028caeb185e10f2027c271019a004466e404b8582291c0a68a1c803b040407f8c2f003901260b2800680870b1c41f4005819a00141dd400187e2010c2a181ff168201e400082230349011e0238a2302ae27ba023c15902b62762019cb7f13d900c62a187c91742035a011c14500ce01b200ac3ab184e0102004c59904fe0bb418485c705d210a43478056800f001c0198009000e008c30c8017001a31a45e280148047005c006885d000e00c40048023002e00342a6839f114a228c25b8c6f01be300c3ff40318062005c00688968063008c0038017001a21740068031114a231c2c4854f0b760034023852b096e032408386e70dd21bcc3868b3306a21ffc4218053141207ec1a388a0808f00344514031806220c4023888c8063003401884b701bd00c6014882e8047008c003402984fe0b1c0324023802e00342e488c7058e229442e882504fe0192004c009053e005a004c0070066002400b8599001a162c0d9885d02120c2413f81128013001c0048033118e005c006801590ba209401888a28013005c00688a9000e00cc0038009002e0054024800d0b92231c42e882500ba318c4504015802e166400680070b92231c3328307002a06cc58b40158e3a1c5c570800b01c220e2005c27b009500260038017001a229444b88a90b322c6438f86e90dae005c2dc800d0366229408688a30a5612dc083849f0aae22141ad83e50175001e05e80a90012001c024805900160be464a400b80b2001c0a28bcb05061cec00480150b82002c01186010e52189c0288029106a013c4124051901e013c3ff40238a72008a014c08901b9002e01184730015008e0a2839b08c6163c037830700460b7c03580770ec1008e5408bb50a522244041888480130054003800900b1002e45f8809011220aa004c5c10506051439d8bcb0012014405c4009828a0a64060872d0e5219dc313800900ea178c044846d1039002640787f901b2304a003c0150046145c02c81450052002c003832b001226a2014c029012102e6060872d0cee006407240918032227c3ff88250122210a028c1450a2e150c1cf8ad10b1e13f4028806a81230b0437d402980b2051401182fb03fe0064179876900cd008e00a805900520c140a284e70b82008c03b80c10e561ca4342862701d603a4235809080ef0514021807680470c140a284e705320304396872b0e5219dc3428627004601d405c85e280eb21fc68988348053016400a85c1005201d4060872b0e521a1431380eb019e03a458b846b036503ae42a8c23115103a606785e0818320840768b20817311b441d85a504f60b0414a4075828a002c003832b0fa200260aa8008805305141358b088047203c3fa80d917d5005602c801500460be428f8049028a32545e580b904e2094424c40238046016400a884b117603a40a2852d05f6139c55a882a804701d402c80150052008a004c3a507460022011c019108632a43ff40098012008a014c1450b7e176417d81ff01822b5c11884e705e60c1c13c859316462b44396872b0dae00a420080eb1076205c1b2883c81d716ac0798919170900a6412887306ca221200ac015117622fc44b85a308d600a200ac5bf002a01641d480eb00b200541d485bf05061cec06e852d0a0602442d180f481232094045c0890ffd005600a88bb00b21704048401581ee237c4528851002a022c38e40f780b216fc048c0f710aa024445440f78a5a033c28180f5978603b6183806e81d7237c40582830e76022441840e999522022037c145030201ba048c091199d039641288731a261ffa070cb45102d037e65c882481bb006445440cf8b46033a018c2c7006102d6518814d14a1009605a85ef0049030617d8c2c80d3) (q (ReplayFast.packedGroup 5 0x1cec3f0831b001d0016001885d05f2147c0504003813e028400188a5002e001c2e880291049000e001801703661ddc38b8ae10e3a1b54348859904fe00241768309059e015c16a837f0089000e45480051086005c04088ab013a18643ff81f3190a225c00387e104fe2d94082869b0d22000a002c28f000a22ac18787af00021f840778b710e62003a002c013051e001400687e0800b001400588a8800b005430c88a5002e167c16480110d361b540024015861a22ac00780150e51001668080051145004e00987e105a6004434d869118221b0444b40158d320042009c28f0019004607787ae801f2d0c1af88a3110a042c0478896801706cc0058016801b00043d7400b84521dda002c3130015000e189805680030b2c0008007001a000c00783ab000a00440208ac705fd004660e8cb1006202c40cb825114b500160028001000e05cc0088041132e00d402889e480230b8417f400d8002001c0068acf00de0162006c00f02ea05cc0018001000e00442e88bc501a20bfc0064011801e051402c400f80220004001801b032e003a001c007000200140018acf05ba0162008c001032e2e8a001c00500020aec0038001000a000c393839f00f9000e0038005000206f420380590b962f140fc813f02e610f42218285070a00542f88002801f292c0a789f0800b004457580050002065c0074011800a0004008801f000e00040088019000a10940af8039001e010411080cd014a010405a8a411462294c1e08097006e1b8c0e88a9b152e1954061802a8023001c002801106020c14065803d00e2004a00cc0190002001400e801f86020c1411181450145007600380010aa610940af8041019a01040528a31016a29043718c27012e0f0432a83a7152e2a6c359837701860fba00cc007000a00441808305019609a4009c225185e007421d85890136110403d40118002065c53b400f974600bc19b8a76801b29045078a77154a0ad40218a5707aa008454c4005809200040028199007500160008a60800710d40534001859600040028003002e00341d5804f008d000e00280010006001c0668633184d0016002800f185e004c30e85ef0031003e009861d0bde001402580030ac6003c0598027002d003e1d58000800b000402580030abe15740098c1d0c3a00440024001800e038c00780130002009430e40018026012c0018001007e157c2ae80050b0601a2002c0cd0009000656c817b000205e2007c0070026012c0018aeb15b205ec0bc8c2f0876157c2ae8335003a162403d83d903fe01840804001801e1f2449680010669003e02688c8800b001466e4003800e000c101800e8037) (ReplayFast.packedGroup 2 0x850ed2000c42e8001034222aa000c00310ba031c3f080070f5e000400288a905060be425a4005818e1f84001885d028a031c3f0800310ba17043d78001000a20945e5808a800b001400680a0800b000c42e800511561ebc60085cb000e315a002c0051152005c0d987770e2e2afc001885d0506))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20693 : (runProg 6 (evenMask 217) (s20693,get4 s20693 0) p20693).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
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
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6551 := (m.poolC false [29, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  intro h16 h27 h30 h32 h48 h64 h78 h91 h96 h106 h109 h111 h112 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s20693 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5151 u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u117 Z1059 117),Z6874,(R u117 Z1059 117),(R u117 Z1059 117)⟩,(R u57 Z2086 57),(R Z3232 u64 64)⟩,⟨⟨(R u65 Z219 65),(R (R Z5692 u48 48) u112 112),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u57 (R u27 Z1250 27) 57),Z7707,(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,(R u121 (R u117 Z2538 117) 121),Z3563⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z6022,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,(R (R Z1549 u78 78) u96 96),(R u53 Z2754 53),Z3841⟩,⟨⟨(R Z757 u111 111),Z6514,(R Z757 u111 111),(R Z757 u111 111)⟩,(R u68 Z1848 68),(R u121 Z2930 121),(R (R (R Z4662 u48 48) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5261 u48 48) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1114,Z7123,Z1114,Z1114⟩,Z2157,(R (R (R Z3316 u96 96) u112 112) u124 124)⟩,⟨⟨Z301,(R (R (R Z5768 u48 48) u106 106) u112 112),Z301,Z301⟩,⟨Z1327,(R (R Z7762 u30 30) u64 64),Z1327,Z1327⟩,Z2635,Z3596⟩,⟨⟨(R u4 Z561 4),Z6146,(R u4 Z561 4),(R u4 Z561 4)⟩,(R u27 Z1566 27),(R u117 Z2786 117),Z3878⟩,⟨⟨Z890,(R (R Z6558 u30 30) u111 111),Z890,Z890⟩,(R u117 Z1913 117),(R u57 Z2951 57),(R Z4793 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5373 u106 106),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1160,(R (R Z7256 u30 30) u64 64),Z1160,Z1160⟩,(R Z2240 u111 111),Z3385⟩,⟨⟨(R u16 (R u4 Z351 4) 16),(R (R Z5801 u48 48) u112 112),(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,(R u32 (R u27 Z1395 27) 32),Z2678,Z3708⟩,⟨⟨Z639,Z6266,Z639,Z639⟩,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R u117 Z2834 117),(R (R Z4161 u48 48) u112 112)⟩,⟨⟨(R Z968 u91 91),Z6654,(R Z968 u91 91),(R Z968 u91 91)⟩,Z1965,(R u57 (R u27 Z3012 27) 57),(R Z4889 u78 78)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5552 u48 48) u112 112),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u32 Z1197 32),(R (R Z7651 u30 30) u64 64),(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R (R u109 Z2346 109) u125 125),Z3471⟩,⟨⟨(R u65 Z421 65),(R (R Z5849 u48 48) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1476,(R u53 Z2732 53),Z3782⟩,⟨⟨(R u16 Z706 16),Z6422,(R u16 Z706 16),(R u16 Z706 16)⟩,Z1802,Z2902,(R (R Z4528 u48 48) u112 112)⟩,⟨⟨(R u68 Z1006 68),Z6760,(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R Z2027 u111 111),(R (R Z3181 u30 30) u64 64),(R (R (R Z5014 u48 48) u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5158 u48 48) u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1067 117),Z6906,(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u121 Z2123 121),Z3237⟩,⟨⟨Z244,(R (R Z5718 u48 48) u112 112),Z244,Z244⟩,⟨(R u121 Z1279 121),(R Z7729 u64 64),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2576,Z3569⟩,⟨⟨Z523,Z6070,Z523,Z523⟩,(R u32 (R u27 Z1554 27) 32),(R u53 Z2758 53),Z3860⟩,⟨⟨(R (R u16 Z780 16) u48 48),Z6519,(R (R u16 Z780 16) u48 48),(R (R u16 Z780 16) u48 48)⟩,(R u68 Z1857 68),(R u121 Z2936 121),(R (R Z4667 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5274 u106 106) u124 124),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1123,(R Z7131 u30 30),Z1123,Z1123⟩,Z2193,Z3339⟩,⟨⟨Z327,(R (R (R Z5772 u48 48) u106 106) u112 112),Z327,Z327⟩,⟨Z1336,Z7787,Z1336,Z1336⟩,Z2661,Z3616⟩,⟨⟨(R u68 Z574 68),Z6162,(R u68 Z574 68),(R u68 Z574 68)⟩,(R u27 Z1571 27),Z2806,Z3882⟩,⟨⟨Z908,(R Z6598 u64 64),Z908,Z908⟩,Z1935,(R u57 Z2955 57),(R (R (R Z4842 u48 48) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z5379 u106 106) u124 124),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1176,Z7344,Z1176,Z1176⟩,Z2256,Z3417⟩,⟨⟨(R u68 Z366 68),Z5807,(R u68 Z366 68),(R u68 Z366 68)⟩,(R u32 Z1407 32),(R Z2714 u124 124),Z3725⟩,⟨⟨(R u109 Z645 109),Z6286,(R u109 Z645 109),(R u109 Z645 109)⟩,(R u65 Z1698 65),(R u117 Z2844 117),(R (R Z4285 u48 48) u112 112)⟩,⟨⟨(R u4 Z976 4),Z6674,(R u4 Z976 4),(R u4 Z976 4)⟩,Z1973,(R u121 Z3036 121),(R (R Z4895 u78 78) u124 124)⟩⟩,⟨⟨⟨Z175,(R (R (R Z5569 u48 48) u112 112) u124 124),Z175,Z175⟩,⟨Z1212,(R Z7682 u111 111),Z1212,Z1212⟩,Z2366,Z3493⟩,⟨⟨(R u65 Z431 65),(R Z5860 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1485,(R u117 Z2737 117),Z3789⟩,⟨⟨(R u16 Z712 16),Z6462,(R u16 Z712 16),(R u16 Z712 16)⟩,Z1814,Z2906,(R (R (R Z4564 u48 48) u106 106) u112 112)⟩,⟨⟨(R u68 Z1013 68),(R Z6819 u30 30),(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2034,Z3197,(R (R Z5038 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5177 u48 48) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1097 u30 30),(R Z7006 u111 111),(R Z1097 u30 30),(R Z1097 u30 30)⟩,Z2137,(R Z3259 u125 125)⟩,⟨⟨Z254,(R (R Z5736 u48 48) u112 112),Z254,Z254⟩,⟨Z1302,(R Z7736 u30 30),Z1302,Z1302⟩,Z2601,Z3575⟩,⟨⟨Z541,Z6102,Z541,Z541⟩,(R u32 (R u27 Z1558 27) 32),(R u53 Z2762 53),Z3864⟩,⟨⟨(R u65 Z845 65),(R Z6531 u64 64),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u68 Z1863 68),(R u121 Z2943 121),(R Z4709 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5294 u48 48) u112 112),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1127,(R (R Z7136 u30 30) u64 64),Z1127,Z1127⟩,Z2207,Z3353⟩,⟨⟨Z333,(R Z5778 u106 106),Z333,Z333⟩,⟨Z1340,(R Z7839 u64 64),Z1340,Z1340⟩,Z2666,Z3642⟩,⟨⟨(R u68 Z587 68),Z6210,(R u68 Z587 68),(R u68 Z587 68)⟩,Z1599,(R u53 Z2810 53),Z3886⟩,⟨⟨Z917,Z6614,Z917,Z917⟩,Z1946,(R u121 Z2981 121),(R (R Z4862 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5399 u48 48) u112 112),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1180,(R (R Z7361 u30 30) u64 64),Z1180,Z1180⟩,(R (R (R Z2289 u106 106) u112 112) u124 124),Z3424⟩,⟨⟨(R u68 Z379 68),(R (R (R Z5840 u48 48) u112 112) u124 124),(R u68 Z379 68),(R u68 Z379 68)⟩,(R (R Z1446 u96 96) u124 124),(R u53 Z2721 53),Z3753⟩,⟨⟨(R u16 Z656 16),(R Z6362 u30 30),(R u16 Z656 16),(R u16 Z656 16)⟩,(R Z1760 u106 106),(R u117 Z2848 117),(R (R Z4393 u48 48) u112 112)⟩,⟨⟨(R u4 Z984 4),Z6694,(R u4 Z984 4),(R u4 Z984 4)⟩,Z1984,(R Z3073 u64 64),Z4935⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5660 u124 124),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1230 u96 96),(R Z7692 u30 30),(R Z1230 u96 96),(R Z1230 u96 96)⟩,(R (R (R Z2400 u78 78) u106 106) u112 112),Z3505⟩,⟨⟨Z456,Z5986,Z456,Z456⟩,(R Z1497 u125 125),(R u117 Z2742 117),Z3827⟩,⟨⟨Z742,(R Z6493 u30 30),Z742,Z742⟩,(R u4 Z1825 4),Z2910,(R (R Z4649 u48 48) u112 112)⟩,⟨⟨(R u53 Z1027 53),(R Z6838 u64 64),(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2059,Z3203,(R Z5063 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5228 u48 48) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1102 u30 30),Z7064,(R Z1102 u30 30),(R Z1102 u30 30)⟩,Z2147,Z3292⟩,⟨⟨(R Z276 u78 78),(R Z5755 u106 106),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1315,(R (R Z7753 u30 30) u64 64),Z1315,Z1315⟩,Z2610,Z3591⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R Z6129 u30 30),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,(R u32 Z1562 32),(R u117 Z2782 117),Z3874⟩,⟨⟨Z882,(R Z6546 u30 30),Z882,Z882⟩,(R u117 Z1900 117),(R u57 Z2947 57),(R (R (R Z4761 u48 48) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5333 u48 48) u112 112),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1151,(R Z7178 u30 30),Z1151,Z1151⟩,(R Z2236 u111 111),Z3373⟩,⟨⟨(R u4 Z341 4),(R (R Z5796 u48 48) u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,(R u27 Z1363 27),Z2672,Z3677⟩,⟨⟨Z605,Z6246,Z605,Z605⟩,(R (R Z1604 u91 91) u96 96),(R u53 Z2820 53),(R (R Z4094 u48 48) u112 112)⟩,⟨⟨Z940,Z6630,Z940,Z940⟩,Z1957,(R u57 Z3002 57),(R (R (R Z4885 u48 48) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z5525 u48 48) u112 112),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1186,(R Z7633 u30 30),Z1186,Z1186⟩,(R u109 Z2330 109),Z3441⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5844 u48 48) u112 112) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1470 u30 30),(R u53 Z2725 53),Z3763⟩,⟨⟨(R u16 Z665 16),Z6402,(R u16 Z665 16),(R u16 Z665 16)⟩,(R Z1764 u106 106),(R Z2881 u64 64),(R (R Z4486 u48 48) u112 112)⟩,⟨⟨(R u4 Z990 4),Z6737,(R u4 Z990 4),(R u4 Z990 4)⟩,Z2016,(R u57 (R u53 Z3116 53) 57),Z4977⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z5688 u48 48) u112 112),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1235,Z7699,Z1235,Z1235⟩,(R (R Z2423 u45 45) u48 48),Z3539⟩,⟨⟨(R Z487 u78 78),Z6006,(R Z487 u78 78),(R Z487 u78 78)⟩,Z1533,(R u117 Z2748 117),Z3831⟩,⟨⟨(R (R Z753 u80 80) u111 111),Z6502,(R (R Z753 u80 80) u111 111),(R (R Z753 u80 80) u111 111)⟩,(R u4 Z1834 4),(R u57 Z2922 57),(R (R Z4656 u48 48) u112 112)⟩,⟨⟨(R u53 Z1043 53),(R Z6846 u30 30),(R u53 Z1043 53),(R u53 Z1043 53)⟩,(R Z2080 u112 112),(R Z3207 u125 125),(R (R Z5131 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5152 u106 106),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u117 Z1062 117),(R Z6877 u64 64),(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R u57 Z2091 57),(R Z3233 u64 64)⟩,⟨⟨Z225,(R Z5699 u124 124),Z225,Z225⟩,⟨(R u121 Z1268 121),Z7708,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u121 (R u117 Z2544 117) 121),Z3564⟩,⟨⟨Z493,(R Z6026 u64 64),Z493,Z493⟩,(R (R Z1550 u78 78) u96 96),(R u53 Z2755 53),Z3854⟩,⟨⟨(R u32 (R u16 Z761 16) 32),Z6515,(R u32 (R u16 Z761 16) 32),(R u32 (R u16 Z761 16) 32)⟩,(R u68 Z1851 68),(R u121 Z2932 121),(R (R (R Z4664 u48 48) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5265 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1116,Z7124,Z1116,Z1116⟩,Z2159,Z3317⟩,⟨⟨Z302,(R (R (R Z5769 u48 48) u106 106) u112 112),Z302,Z302⟩,⟨Z1328,(R (R Z7765 u30 30) u64 64),Z1328,Z1328⟩,Z2639,Z3613⟩,⟨⟨(R u16 (R u4 Z563 4) 16),Z6150,(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,Z1567,(R u117 Z2787 117),Z3879⟩,⟨⟨Z895,(R Z6562 u30 30),Z895,Z895⟩,(R u117 (R u109 Z1914 109) 117),(R u57 Z2952 57),(R Z4794 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z5375 u48 48) u106 106) u112 112),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1161,(R Z7286 u64 64),Z1161,Z1161⟩,(R Z2241 u111 111),Z3386⟩,⟨⟨(R u16 (R u4 Z352 4) 16),Z5802,(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,(R u27 Z1398 27),Z2684,Z3710⟩,⟨⟨(R u109 Z640 109),Z6270,(R u109 Z640 109),(R u109 Z640 109)⟩,(R u1 Z1663 1),(R u117 Z2835 117),(R (R Z4162 u48 48) u112 112)⟩,⟨⟨(R Z969 u91 91),Z6666,(R Z969 u91 91),(R Z969 u91 91)⟩,Z1968,(R u57 Z3013 57),(R Z4890 u78 78)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5566 u48 48) u112 112),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u32 Z1202 32),Z7656,(R u32 Z1202 32),(R u32 Z1202 32)⟩,(R (R (R u109 Z2347 109) u111 111) u125 125),Z3472⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5850 u48 48) u112 112) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1478,(R u53 Z2734 53),Z3784⟩,⟨⟨(R u16 Z707 16),Z6442,(R u16 Z707 16),(R u16 Z707 16)⟩,Z1803,Z2903,(R (R (R Z4561 u48 48) u106 106) u112 112)⟩,⟨⟨(R u68 Z1008 68),(R Z6769 u30 30),(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R Z2029 u111 111),(R (R Z3182 u30 30) u64 64),(R Z5015 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5174 u48 48) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1069 117),(R Z6982 u30 30),(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R u121 Z2125 121),Z3244⟩,⟨⟨Z248,(R (R Z5733 u48 48) u112 112),Z248,Z248⟩,⟨(R u121 Z1280 121),(R Z7733 u30 30),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2581,Z3570⟩,⟨⟨Z526,Z6078,Z526,Z526⟩,(R u32 Z1555 32),(R u53 Z2759 53),Z3861⟩,⟨⟨(R u1 Z814 1),Z6526,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u68 Z1859 68),(R u121 Z2937 121),(R (R Z4668 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5278 u48 48) u112 112),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1124,(R Z7132 u30 30),Z1124,Z1124⟩,Z2194,Z3341⟩,⟨⟨Z328,(R (R (R Z5773 u48 48) u106 106) u112 112),Z328,Z328⟩,⟨Z1337,(R Z7790 u64 64),Z1337,Z1337⟩,Z2662,Z3617⟩,⟨⟨(R u68 Z580 68),(R Z6166 u64 64),(R u68 Z580 68),(R u68 Z580 68)⟩,Z1593,(R u53 Z2807 53),Z3883⟩,⟨⟨Z913,Z6602,Z913,Z913⟩,Z1937,(R u57 Z2956 57),(R (R Z4846 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5383 u48 48) u112 112),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1177,(R Z7352 u64 64),Z1177,Z1177⟩,Z2258,Z3418⟩,⟨⟨(R u68 Z367 68),(R Z5808 u124 124),(R u68 Z367 68),(R u68 Z367 68)⟩,(R (R (R Z1442 u91 91) u96 96) u124 124),Z2715,Z3729⟩,⟨⟨(R Z646 u78 78),(R Z6290 u64 64),(R Z646 u78 78),(R Z646 u78 78)⟩,Z1706,(R u117 Z2845 117),(R (R Z4286 u48 48) u112 112)⟩,⟨⟨(R u4 Z978 4),Z6682,(R u4 Z978 4),(R u4 Z978 4)⟩,Z1974,(R u121 Z3037 121),(R (R Z4898 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5570 u48 48) u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1221,(R Z7688 u30 30),Z1221,Z1221⟩,Z2367,Z3495⟩,⟨⟨Z436,Z5958,Z436,Z436⟩,Z1487,(R u117 Z2738 117),Z3801⟩,⟨⟨(R u16 Z713 16),Z6478,(R u16 Z713 16),(R u16 Z713 16)⟩,Z1815,Z2907,(R (R Z4593 u48 48) u112 112)⟩,⟨⟨(R u68 Z1015 68),(R Z6828 u64 64),(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R Z2052 u48 48),Z3198,(R (R (R Z5039 u48 48) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5187 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1098 u30 30),(R Z7036 u64 64),(R Z1098 u30 30),(R Z1098 u30 30)⟩,Z2138,(R (R Z3260 u111 111) u125 125)⟩,⟨⟨Z264,Z5743,Z264,Z264⟩,⟨(R Z1310 u30 30),(R (R Z7738 u30 30) u111 111),(R Z1310 u30 30),(R Z1310 u30 30)⟩,Z2607,Z3577⟩,⟨⟨(R Z544 u91 91),Z6114,(R Z544 u91 91),(R Z544 u91 91)⟩,(R u32 (R u27 Z1559 27) 32),(R u53 Z2763 53),Z3866⟩,⟨⟨(R u65 Z849 65),(R Z6534 u30 30),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u68 Z1864 68),(R u121 Z2944 121),(R Z4711 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z5295 u48 48) u112 112) u124 124),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1128,Z7140,Z1128,Z1128⟩,Z2217,Z3355⟩,⟨⟨Z334,(R Z5779 u106 106),Z334,Z334⟩,⟨(R u27 Z1346 27),(R Z7845 u64 64),(R u27 Z1346 27),(R u27 Z1346 27)⟩,Z2667,Z3645⟩,⟨⟨(R u68 Z592 68),Z6214,(R u68 Z592 68),(R u68 Z592 68)⟩,(R (R Z1600 u91 91) u96 96),(R u53 Z2817 53),(R Z3987 u78 78)⟩,⟨⟨(R u27 Z922 27),(R Z6618 u111 111),(R u27 Z922 27),(R u27 Z922 27)⟩,Z1948,Z2999,(R (R (R Z4869 u48 48) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z5400 u48 48) u112 112) u124 124),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1181,(R (R Z7530 u30 30) u64 64),Z1181,Z1181⟩,(R (R (R Z2291 u106 106) u112 112) u124 124),Z3425⟩,⟨⟨Z387,(R (R Z5841 u48 48) u112 112),Z387,Z387⟩,Z1447,(R u53 Z2722 53),Z3754⟩,⟨⟨Z657,Z6370,Z657,Z657⟩,Z1761,Z2859,(R (R Z4394 u48 48) u112 112)⟩,⟨⟨(R u4 Z986 4),(R Z6702 u111 111),(R u4 Z986 4),(R u4 Z986 4)⟩,Z1986,(R Z3074 u64 64),Z4936⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R (R Z5665 u48 48) u106 106) u112 112),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1232 u96 96),(R Z7693 u30 30),(R Z1232 u96 96),(R Z1232 u96 96)⟩,Z2418,Z3527⟩,⟨⟨Z459,(R Z5990 u30 30),Z459,Z459⟩,(R Z1498 u125 125),(R u117 Z2744 117),Z3828⟩,⟨⟨Z743,(R Z6494 u30 30),Z743,Z743⟩,(R u4 Z1827 4),Z2911,(R (R Z4651 u48 48) u112 112)⟩,⟨⟨(R u53 Z1032 53),(R Z6839 u30 30),(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2066,Z3204,(R (R Z5066 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5233,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1104,(R Z7067 u64 64),Z1104,Z1104⟩,Z2149,(R (R Z3312 u96 96) u124 124)⟩,⟨⟨(R Z279 u78 78),(R Z5756 u106 106),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1319,(R (R Z7758 u30 30) u64 64),Z1319,Z1319⟩,Z2611,Z3593⟩,⟨⟨(R u4 Z555 4),(R Z6130 u30 30),(R u4 Z555 4),(R u4 Z555 4)⟩,(R u32 Z1563 32),(R u117 Z2783 117),Z3875⟩,⟨⟨Z885,(R Z6549 u30 30),Z885,Z885⟩,(R u117 (R u109 Z1905 109) 117),(R u57 Z2948 57),(R (R (R Z4777 u48 48) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5356 u48 48) u112 112),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1153,Z7234,Z1153,Z1153⟩,(R Z2237 u111 111),Z3375⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R (R Z5798 u48 48) u112 112),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,(R u27 Z1364 27),Z2674,Z3691⟩,⟨⟨(R Z621 u45 45),Z6250,(R Z621 u45 45),(R Z621 u45 45)⟩,(R u32 (R u16 Z1612 16) 32),(R u53 Z2821 53),(R (R Z4096 u48 48) u112 112)⟩,⟨⟨(R Z964 u91 91),Z6634,(R Z964 u91 91),(R Z964 u91 91)⟩,Z1959,(R u57 (R u27 Z3003 27) 57),(R (R (R (R Z4886 u48 48) u78 78) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5535 u48 48) u112 112),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u32 Z1187 32),(R Z7642 u64 64),(R u32 Z1187 32),(R u32 Z1187 32)⟩,(R (R (R u109 Z2342 109) u111 111) u125 125),Z3445⟩,⟨⟨(R u1 Z405 1),(R (R Z5845 u48 48) u112 112),(R u1 Z405 1),(R u1 Z405 1)⟩,(R Z1471 u30 30),(R u53 Z2726 53),Z3776⟩,⟨⟨(R u16 Z667 16),Z6406,(R u16 Z667 16),(R u16 Z667 16)⟩,Z1765,(R Z2883 u64 64),(R (R Z4487 u48 48) u112 112)⟩,⟨⟨(R u68 Z999 68),(R Z6738 u30 30),(R u68 Z999 68),(R u68 Z999 68)⟩,Z2022,(R u57 (R u53 Z3123 53) 57),(R (R Z4995 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z5689 u48 48) u112 112),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z7700,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,(R (R Z2424 u45 45) u48 48),Z3540⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z6010,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,Z1535,(R u117 Z2751 117),Z3833⟩,⟨⟨(R (R Z754 u80 80) u111 111),Z6506,(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,(R u4 Z1836 4),(R u57 Z2927 57),(R (R Z4658 u48 48) u112 112)⟩,⟨⟨(R u117 Z1053 117),(R (R Z6847 u30 30) u64 64),(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R Z2081 u112 112),(R Z3208 u125 125),(R (R Z5141 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5153 u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u117 Z1064 117),(R Z6878 u111 111),(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R u57 Z2093 57),(R Z3234 u64 64)⟩,⟨⟨Z228,(R (R (R Z5710 u48 48) u106 106) u112 112),Z228,Z228⟩,⟨(R u121 Z1270 121),Z7723,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u121 (R u117 Z2550 117) 121),Z3566⟩,⟨⟨(R u27 Z512 27),Z6038,(R u27 Z512 27),(R u27 Z512 27)⟩,(R (R Z1552 u78 78) u96 96),(R u53 Z2756 53),Z3858⟩,⟨⟨(R u32 (R u16 Z770 16) 32),Z6517,(R u32 (R u16 Z770 16) 32),(R u32 (R u16 Z770 16) 32)⟩,(R u68 Z1853 68),(R u121 Z2933 121),(R (R Z4665 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z5270 u48 48) u106 106) u112 112),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1117,(R Z7127 u64 64),Z1117,Z1117⟩,Z2189,Z3323⟩,⟨⟨Z303,(R (R (R Z5770 u48 48) u106 106) u112 112),Z303,Z303⟩,⟨Z1333,(R (R (R Z7767 u30 30) u64 64) u111 111),Z1333,Z1333⟩,Z2649,Z3614⟩,⟨⟨(R u16 (R u4 Z564 4) 16),Z6154,(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,Z1568,(R u117 Z2788 117),Z3880⟩,⟨⟨Z897,(R (R Z6566 u30 30) u64 64),Z897,Z897⟩,(R u117 (R u109 Z1917 109) 117),(R u57 Z2953 57),(R (R Z4796 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z5377 u106 106),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1163,(R Z7333 u30 30),Z1163,Z1163⟩,Z2242,Z3412⟩,⟨⟨(R u4 Z353 4),Z5803,(R u4 Z353 4),(R u4 Z353 4)⟩,(R u32 (R u27 Z1400 27) 32),Z2693,Z3713⟩,⟨⟨(R u109 Z641 109),Z6274,(R u109 Z641 109),(R u109 Z641 109)⟩,(R u65 Z1689 65),(R u117 Z2836 117),(R (R Z4163 u48 48) u112 112)⟩,⟨⟨Z970,(R Z6670 u64 64),Z970,Z970⟩,Z1970,(R u57 (R u27 Z3014 27) 57),(R (R Z4891 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5567 u48 48) u112 112),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1205,(R Z7659 u64 64),Z1205,Z1205⟩,Z2348,Z3488⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5851 u48 48) u112 112) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1479,(R u53 Z2735 53),Z3786⟩,⟨⟨(R u16 Z709 16),Z6450,(R u16 Z709 16),(R u16 Z709 16)⟩,Z1805,Z2904,(R (R (R Z4562 u48 48) u106 106) u112 112)⟩,⟨⟨(R u68 Z1010 68),Z6775,(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2030,(R Z3183 u30 30),(R (R Z5022 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5175 u48 48) u112 112) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1076,(R Z6989 u111 111),Z1076,Z1076⟩,(R u121 (R u109 Z2126 109) 121),Z3246⟩,⟨⟨Z249,(R (R Z5734 u48 48) u112 112),Z249,Z249⟩,⟨(R Z1282 u91 91),(R Z7734 u30 30),(R Z1282 u91 91),(R Z1282 u91 91)⟩,Z2582,Z3572⟩,⟨⟨Z532,Z6082,Z532,Z532⟩,(R u32 Z1556 32),(R u53 Z2760 53),Z3862⟩,⟨⟨(R u1 Z817 1),(R Z6529 u64 64),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u68 Z1860 68),(R u121 Z2938 121),(R (R Z4669 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5292 u48 48) u112 112),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1125,(R Z7133 u30 30),Z1125,Z1125⟩,Z2196,Z3351⟩,⟨⟨Z329,(R Z5774 u106 106),Z329,Z329⟩,⟨Z1338,(R Z7793 u64 64),Z1338,Z1338⟩,Z2663,Z3619⟩,⟨⟨(R u68 Z581 68),(R Z6194 u30 30),(R u68 Z581 68),(R u68 Z581 68)⟩,Z1594,(R u53 Z2808 53),Z3884⟩,⟨⟨Z914,Z6606,Z914,Z914⟩,Z1939,(R u121 Z2977 121),(R (R (R Z4852 u48 48) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5397 u48 48) u112 112),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1178,(R Z7356 u30 30),Z1178,Z1178⟩,(R Z2264 u48 48),Z3420⟩,⟨⟨(R u68 Z372 68),(R (R Z5838 u48 48) u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z2716 u124 124),Z3730⟩,⟨⟨(R u16 Z653 16),Z6350,(R u16 Z653 16),(R u16 Z653 16)⟩,Z1712,(R u117 Z2846 117),(R (R Z4287 u48 48) u112 112)⟩,⟨⟨(R u4 Z980 4),(R Z6685 u64 64),(R u4 Z980 4),(R u4 Z980 4)⟩,Z1977,(R u121 Z3039 121),(R (R Z4914 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z5571 u48 48) u112 112),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1224,(R Z7689 u30 30),Z1224,Z1224⟩,Z2368,Z3498⟩,⟨⟨Z440,Z5966,Z440,Z440⟩,(R Z1495 u125 125),(R u117 Z2740 117),Z3806⟩,⟨⟨(R u16 Z714 16),Z6486,(R u16 Z714 16),(R u16 Z714 16)⟩,Z1817,Z2908,(R (R Z4595 u48 48) u112 112)⟩,⟨⟨(R u68 Z1016 68),(R Z6829 u30 30),(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R Z2055 u48 48),Z3199,(R (R Z5040 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5198 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1100 u30 30),Z7042,(R Z1100 u30 30),(R Z1100 u30 30)⟩,Z2140,(R (R Z3261 u111 111) u125 125)⟩,⟨⟨Z270,(R Z5744 u124 124),Z270,Z270⟩,⟨(R Z1311 u30 30),(R (R Z7740 u30 30) u64 64),(R Z1311 u30 30),(R Z1311 u30 30)⟩,Z2608,Z3579⟩,⟨⟨Z546,Z6122,Z546,Z546⟩,(R u32 (R u27 Z1560 27) 32),(R u117 Z2780 117),Z3868⟩,⟨⟨(R u65 Z854 65),(R Z6538 u30 30),(R u65 Z854 65),(R u65 Z854 65)⟩,Z1871,(R (R u121 Z2945 121) u125 125),(R (R (R Z4744 u48 48) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5296 u48 48) u112 112),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1129,(R Z7151 u64 64),Z1129,Z1129⟩,Z2223,Z3357⟩,⟨⟨(R u4 Z335 4),(R (R Z5783 u106 106) u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,(R u27 Z1349 27),Z2668,Z3671⟩,⟨⟨Z599,Z6238,Z599,Z599⟩,(R (R Z1601 u91 91) u96 96),(R u53 Z2818 53),(R (R (R Z4022 u48 48) u78 78) u112 112)⟩,⟨⟨Z930,Z6622,Z930,Z930⟩,Z1949,(R u57 Z3000 57),(R (R (R Z4883 u48 48) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5401 u48 48) u112 112),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1182,(R Z7578 u30 30),Z1182,Z1182⟩,(R (R (R Z2294 u106 106) u112 112) u124 124),Z3427⟩,⟨⟨(R u1 Z389 1),(R (R Z5842 u48 48) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1464,(R u53 Z2723 53),Z3756⟩,⟨⟨Z659,Z6382,Z659,Z659⟩,(R Z1762 u106 106),Z2878,(R (R Z4396 u48 48) u112 112)⟩,⟨⟨(R u4 Z987 4),(R Z6710 u64 64),(R u4 Z987 4),(R u4 Z987 4)⟩,Z1995,(R Z3075 u64 64),(R (R Z4945 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z5673 u48 48) u112 112),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1233 u96 96),(R (R Z7694 u30 30) u111 111),(R Z1233 u96 96),(R Z1233 u96 96)⟩,Z2420,Z3530⟩,⟨⟨Z461,Z5998,Z461,Z461⟩,(R Z1499 u125 125),(R u117 Z2745 117),Z3829⟩,⟨⟨Z745,(R Z6495 u30 30),Z745,Z745⟩,(R u4 Z1828 4),(R u57 Z2918 57),(R (R Z4652 u48 48) u112 112)⟩,⟨⟨(R u53 Z1038 53),(R Z6843 u30 30),(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R Z2077 u112 112),(R Z3205 u125 125),(R (R Z5081 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5251 u48 48) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1105,(R Z7118 u30 30),Z1105,Z1105⟩,Z2151,(R (R (R Z3313 u96 96) u112 112) u124 124)⟩,⟨⟨(R Z280 u78 78),(R Z5757 u106 106),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1325,(R Z7759 u30 30),Z1325,Z1325⟩,Z2623,Z3594⟩,⟨⟨(R u16 (R u4 Z557 4) 16),Z6138,(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,(R u27 Z1564 27),(R u117 Z2784 117),Z3876⟩,⟨⟨Z887,(R Z6550 u30 30),Z887,Z887⟩,(R u117 Z1909 117),(R u57 Z2949 57),(R Z4780 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5366 u48 48) u112 112),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1154,(R Z7238 u30 30),Z1154,Z1154⟩,(R Z2238 u111 111),Z3378⟩,⟨⟨(R u4 Z346 4),(R (R (R Z5799 u48 48) u112 112) u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,(R u27 Z1366 27),Z2675,Z3692⟩,⟨⟨Z637,(R Z6254 u30 30),Z637,Z637⟩,(R u32 (R u16 Z1614 16) 32),(R u53 Z2822 53),(R Z4149 u106 106)⟩,⟨⟨Z966,(R Z6642 u111 111),Z966,Z966⟩,Z1961,(R u57 Z3010 57),(R (R (R Z4887 u48 48) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z5544 u48 48) u106 106) u112 112),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u32 Z1191 32),(R Z7643 u30 30),(R u32 Z1191 32),(R u32 Z1191 32)⟩,(R (R (R u109 Z2344 109) u111 111) u125 125),Z3456⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5847 u48 48) u112 112) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1473,(R u53 Z2728 53),Z3778⟩,⟨⟨(R Z677 u30 30),(R Z6410 u30 30),(R Z677 u30 30),(R Z677 u30 30)⟩,Z1782,Z2894,(R (R Z4488 u48 48) u112 112)⟩,⟨⟨(R u68 Z1002 68),Z6744,(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R Z2024 u111 111),Z3158,(R Z4999 u124 124)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R (R Z5690 u48 48) u112 112) u124 124),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u57 Z1242 57),Z7701,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u57 (R u53 Z2512 53) 57),Z3548⟩,⟨⟨(R Z490 u106 106),Z6014,(R Z490 u106 106),(R Z490 u106 106)⟩,Z1544,(R (R u117 Z2752 117) u125 125),Z3835⟩,⟨⟨(R (R Z755 u80 80) u111 111),Z6510,(R (R Z755 u80 80) u111 111),(R (R Z755 u80 80) u111 111)⟩,(R u4 Z1837 4),(R u57 Z2928 57),(R (R Z4659 u48 48) u112 112)⟩,⟨⟨(R u117 Z1056 117),Z6852,(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R Z2082 u112 112),(R Z3209 u125 125),(R Z5148 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5154 u106 106) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1065 117),Z6904,(R u117 Z1065 117),(R u117 Z1065 117)⟩,(R u121 (R u109 Z2121 109) 121),(R Z3235 u64 64)⟩,⟨⟨Z238,(R Z5713 u106 106),Z238,Z238⟩,⟨(R u121 Z1271 121),(R Z7726 u64 64),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u121 (R u117 Z2551 117) 121),Z3568⟩,⟨⟨Z515,(R Z6062 u30 30),Z515,Z515⟩,Z1553,(R u53 Z2757 53),Z3859⟩,⟨⟨(R u32 (R u16 Z772 16) 32),Z6518,(R u32 (R u16 Z772 16) 32),(R u32 (R u16 Z772 16) 32)⟩,(R u68 Z1854 68),(R u121 Z2934 121),(R (R Z4666 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5271 u106 106),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1119,(R Z7128 u30 30),Z1119,Z1119⟩,Z2190,Z3331⟩,⟨⟨Z322,(R (R (R (R Z5771 u48 48) u106 106) u112 112) u124 124),Z322,Z322⟩,⟨Z1335,Z7776,Z1335,Z1335⟩,Z2660,Z3615⟩,⟨⟨(R u4 Z566 4),(R Z6158 u111 111),(R u4 Z566 4),(R u4 Z566 4)⟩,Z1569,(R u117 Z2789 117),Z3881⟩,⟨⟨Z899,Z6570,Z899,Z899⟩,Z1924,(R u57 Z2954 57),(R (R (R Z4819 u48 48) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z5378 u106 106),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1169,(R Z7343 u30 30),Z1169,Z1169⟩,Z2245,Z3413⟩,⟨⟨(R u68 Z361 68),(R Z5804 u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,(R u32 (R u27 Z1401 27) 32),(R Z2713 u124 124),Z3715⟩,⟨⟨(R u109 Z644 109),Z6278,(R u109 Z644 109),(R u109 Z644 109)⟩,(R u65 Z1692 65),(R u117 Z2843 117),(R (R Z4164 u48 48) u112 112)⟩,⟨⟨(R u4 Z973 4),Z6673,(R u4 Z973 4),(R u4 Z973 4)⟩,Z1971,(R u57 (R u27 Z3015 27) 57),(R Z4894 u78 78)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z5568 u48 48) u112 112),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1211,Z7678,Z1211,Z1211⟩,Z2365,Z3489⟩,⟨⟨(R u65 Z430 65),(R (R Z5852 u48 48) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1481,(R u53 Z2736 53),Z3787⟩,⟨⟨(R u16 Z710 16),(R Z6454 u30 30),(R u16 Z710 16),(R u16 Z710 16)⟩,Z1808,Z2905,(R (R (R Z4563 u48 48) u106 106) u112 112)⟩,⟨⟨(R u68 Z1012 68),(R Z6778 u64 64),(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2033,Z3196,(R (R Z5036 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5176 u48 48) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1088,(R (R Z7000 u30 30) u64 64),Z1088,Z1088⟩,(R u121 (R u109 Z2128 109) 121),(R (R Z3258 u111 111) u125 125)⟩,⟨⟨Z250,(R (R (R Z5735 u48 48) u112 112) u124 124),Z250,Z250⟩,⟨Z1288,(R Z7735 u30 30),Z1288,Z1288⟩,Z2585,Z3574⟩,⟨⟨(R Z540 u91 91),Z6094,(R Z540 u91 91),(R Z540 u91 91)⟩,(R u32 Z1557 32),(R u53 Z2761 53),Z3863⟩,⟨⟨(R u65 Z840 65),(R Z6530 u64 64),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u68 Z1862 68),(R u121 Z2942 121),(R (R Z4671 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5293 u48 48) u112 112),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1126,(R Z7135 u30 30),Z1126,Z1126⟩,Z2198,Z3352⟩,⟨⟨Z330,(R Z5777 u106 106),Z330,Z330⟩,⟨Z1339,(R Z7814 u64 64),Z1339,Z1339⟩,Z2665,Z3620⟩,⟨⟨(R u68 Z586 68),Z6202,(R u68 Z586 68),(R u68 Z586 68)⟩,Z1595,(R u53 Z2809 53),Z3885⟩,⟨⟨Z915,Z6610,Z915,Z915⟩,Z1945,(R u121 Z2979 121),(R (R (R (R Z4861 u48 48) u78 78) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5398 u48 48) u112 112),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1179,(R Z7357 u30 30),Z1179,Z1179⟩,(R Z2267 u48 48),Z3422⟩,⟨⟨(R u68 Z373 68),(R (R Z5839 u48 48) u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z2717 u124 124),Z3732⟩,⟨⟨(R u16 Z654 16),Z6358,(R u16 Z654 16),(R u16 Z654 16)⟩,Z1729,(R u117 Z2847 117),(R (R Z4288 u48 48) u112 112)⟩,⟨⟨(R u4 Z982 4),(R Z6686 u64 64),(R u4 Z982 4),(R u4 Z982 4)⟩,Z1982,Z3072,(R (R Z4930 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z5656 u48 48) u112 112),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1229 u96 96),(R Z7691 u30 30),(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R u109 Z2382 109),Z3503⟩,⟨⟨Z453,Z5974,Z453,Z453⟩,(R Z1496 u125 125),(R u117 Z2741 117),Z3823⟩,⟨⟨Z723,(R Z6490 u64 64),Z723,Z723⟩,Z1818,Z2909,(R (R Z4596 u48 48) u112 112)⟩,⟨⟨Z1023,Z6835,Z1023,Z1023⟩,(R Z2056 u48 48),Z3200,(R (R Z5041 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5201 u48 48) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1101 u30 30),(R Z7058 u30 30),(R Z1101 u30 30),(R Z1101 u30 30)⟩,Z2145,(R (R Z3263 u111 111) u125 125)⟩,⟨⟨(R Z275 u78 78),(R (R (R Z5754 u48 48) u106 106) u112 112),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R Z1313 u30 30),(R (R Z7747 u30 30) u64 64),(R Z1313 u30 30),(R Z1313 u30 30)⟩,Z2609,Z3589⟩,⟨⟨(R u4 Z548 4),Z6126,(R u4 Z548 4),(R u4 Z548 4)⟩,(R u32 Z1561 32),(R u117 Z2781 117),Z3873⟩,⟨⟨Z864,(R Z6542 u30 30),Z864,Z864⟩,(R u53 Z1874 53),Z2946,(R (R Z4758 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5297 u48 48) u112 112),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1135,(R Z7162 u64 64),Z1135,Z1135⟩,Z2224,Z3359⟩,⟨⟨(R u16 (R u4 Z339 4) 16),(R (R Z5786 u106 106) u124 124),(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,(R u27 Z1358 27),Z2671,Z3675⟩,⟨⟨Z602,Z6242,Z602,Z602⟩,(R (R Z1602 u91 91) u96 96),(R u53 Z2819 53),(R (R (R Z4024 u48 48) u78 78) u112 112)⟩,⟨⟨(R u27 Z935 27),(R Z6626 u64 64),(R u27 Z935 27),(R u27 Z935 27)⟩,Z1950,(R u57 Z3001 57),(R (R (R Z4884 u48 48) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z5402 u48 48) u112 112),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u32 Z1184 32),(R (R Z7596 u30 30) u64 64),(R u32 Z1184 32),(R u32 Z1184 32)⟩,(R u109 Z2328 109),Z3430⟩,⟨⟨(R u1 Z392 1),(R (R Z5843 u48 48) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1469 u30 30),(R u53 Z2724 53),Z3757⟩,⟨⟨(R u16 Z663 16),Z6394,(R u16 Z663 16),(R u16 Z663 16)⟩,(R Z1763 u106 106),(R Z2880 u64 64),(R (R Z4485 u48 48) u112 112)⟩,⟨⟨(R u4 Z989 4),Z6732,(R u4 Z989 4),(R u4 Z989 4)⟩,Z2010,(R u57 (R u53 Z3110 53) 57),(R (R Z4972 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5687 u48 48) u112 112),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1234 u96 96),(R (R Z7696 u30 30) u64 64),(R Z1234 u96 96),(R Z1234 u96 96)⟩,Z2421,Z3531⟩,⟨⟨Z462,Z6002,Z462,Z462⟩,Z1531,(R u117 Z2747 117),Z3830⟩,⟨⟨Z748,Z6498,Z748,Z748⟩,(R u4 Z1831 4),(R u57 Z2920 57),(R (R Z4655 u48 48) u112 112)⟩,⟨⟨(R u53 Z1041 53),(R Z6844 u30 30),(R u53 Z1041 53),(R u53 Z1041 53)⟩,(R Z2078 u112 112),(R Z3206 u125 125),(R (R Z5108 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5255 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1113,Z7120,Z1113,Z1113⟩,Z2154,(R (R (R Z3315 u96 96) u112 112) u124 124)⟩,⟨⟨Z281,(R (R Z5758 u106 106) u124 124),Z281,Z281⟩,⟨Z1326,(R (R Z7760 u30 30) u111 111),Z1326,Z1326⟩,Z2634,Z3595⟩,⟨⟨(R u4 Z560 4),Z6142,(R u4 Z560 4),(R u4 Z560 4)⟩,(R u27 Z1565 27),(R u117 Z2785 117),Z3877⟩,⟨⟨Z888,(R Z6551 u30 30),Z888,Z888⟩,(R u117 (R u109 Z1911 109) 117),(R u57 Z2950 57),(R (R (R Z4792 u48 48) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5370 u124 124),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1158,(R Z7245 u111 111),Z1158,Z1158⟩,Z2239,Z3382⟩,⟨⟨(R u4 Z347 4),(R (R Z5800 u48 48) u112 112),(R u4 Z347 4),(R u4 Z347 4)⟩,Z1394,Z2677,Z3696⟩,⟨⟨(R u109 Z638 109),Z6262,(R u109 Z638 109),(R u109 Z638 109)⟩,(R u32 (R u16 Z1623 16) 32),(R u117 Z2833 117),(R Z4151 u106 106)⟩,⟨⟨(R Z967 u91 91),Z6646,(R Z967 u91 91),(R Z967 u91 91)⟩,Z1963,(R u57 Z3011 57),(R (R (R Z4888 u48 48) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5545 u106 106),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u32 Z1196 32),(R Z7647 u30 30),(R u32 Z1196 32),(R u32 Z1196 32)⟩,(R (R (R u109 Z2345 109) u111 111) u125 125),Z3470⟩,⟨⟨(R u65 Z418 65),(R (R Z5848 u48 48) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1475,(R u53 Z2729 53),Z3780⟩,⟨⟨Z705,Z6418,Z705,Z705⟩,Z1787,Z2900,(R (R Z4526 u48 48) u112 112)⟩,⟨⟨(R u68 Z1004 68),(R Z6747 u64 64),(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2026,(R (R Z3180 u30 30) u64 64),(R (R Z5005 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z5691 u48 48) u112 112),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z7704 u64 64),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,(R u57 (R u53 Z2518 53) 57),Z3550⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z6018 u111 111),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,(R (R Z1547 u78 78) u96 96),Z2753,Z3837⟩,⟨⟨(R (R Z756 u80 80) u111 111),Z6513,(R (R Z756 u80 80) u111 111),(R (R Z756 u80 80) u111 111)⟩,(R u4 Z1838 4),(R u57 Z2929 57),(R (R Z4660 u48 48) u112 112)⟩,⟨⟨(R u117 Z1058 117),Z6859,(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2083,Z3211,(R (R (R Z5150 u48 48) u106 106) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20693 ok20693)
