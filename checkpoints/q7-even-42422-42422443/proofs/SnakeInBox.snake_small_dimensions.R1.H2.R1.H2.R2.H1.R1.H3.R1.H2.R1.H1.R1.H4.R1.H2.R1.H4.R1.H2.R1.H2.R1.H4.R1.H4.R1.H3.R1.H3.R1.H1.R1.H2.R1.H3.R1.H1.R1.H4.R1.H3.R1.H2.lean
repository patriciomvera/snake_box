import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s34422 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457393) (lf 7231844330904412749838) (lf 90117)) (node (lf 10805829785) (lf 1035930175722176540) (lf 7674737355146901635140) (lf 10805829785)) (node (lf 12685090993) (lf 837768494254080052) (lf 12685090993) (lf 12685090993)) (node (lf 925737) (lf 846754801915494414) (lf 925737) (lf 925737))) (node (node (lf 1646737) (lf 98966650789940) (lf 990888684977258516) (lf 1646737)) (node (lf 1400875) (lf 954858789118050350) (lf 1400875) (lf 1400875)) (node (lf 14564335817) (lf 117654455762998) (lf 14564335817) (lf 14564335817)) (node (lf 2023669) (lf 1022413883174158368) (lf 2023669) (lf 2023669))) (node (node (lf 14026940559) (lf 7516635143) (lf 990879889286758426) (lf 14026940559)) (node (lf 7010555477762724118670) (lf 117658348404822) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14698586323) (lf 1035940071326990412) (lf 14698586323) (lf 14698586323)) (node (lf 3211529) (lf 1022424880169648188) (lf 3211529) (lf 3211529))) (node (node (lf 12416393367) (lf 9060728944) (lf 7969885240535582031904) (lf 12416393367)) (node (lf 1515577) (lf 94566322405420) (lf 1515577) (lf 1515577)) (node (lf 14564368537) (lf 981902373222563926) (lf 14564368537) (lf 14564368537)) (node (lf 3391803) (lf 6936669403027247153164) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335429) (lf 3391869) (lf 990888684574605326) (lf 1335429)) (node (lf 55528894275619) (lf 126450682937372) (lf 55528894275619) (lf 55528894275619)) (node (lf 13624729795) (lf 963869284625989684) (lf 13624729795) (lf 13624729795)) (node (lf 1941675) (lf 1130500273425743892) (lf 1941675) (lf 1941675))) (node (node (lf 11476787339) (lf 10604290160) (lf 990906277163565076) (lf 11476787339)) (node (lf 12550758563) (lf 98966650716212) (lf 12550758563) (lf 12550758563)) (node (lf 12249124497688531337228) (lf 8322416694) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2007157) (lf 124809335013408) (lf 2007157) (lf 2007157))) (node (node (lf 10403111059) (lf 112155421147143) (lf 990900780007997466) (lf 10403111059)) (node (lf 11879686313) (lf 6862972516317008347180) (lf 11879686313) (lf 11879686313)) (node (lf 12544308436063486509076) (lf 112157703045196) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3195157) (lf 972885278296047684) (lf 3195157) (lf 3195157))) (node (node (lf 102815008776339) (lf 10604232732) (lf 7674638259462424887334) (lf 102815008776339)) (node (lf 94905178124558541550665754) (lf 837765193437495342) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832804045) (lf 119855089746010) (lf 14832804045) (lf 14832804045)) (node (lf 3342661) (lf 7674584201973245181964) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1220741) (lf 10604306460) (lf 7674521155976508391444) (lf 1220741)) (node (lf 30239724199971) (lf 119853479051292) (lf 30239724199971) (lf 30239724199971)) (node (lf 954875284410613892) (lf 102259816349750) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 8389501029) (lf 1022405086409916438) (lf 8389501029) (lf 8389501029))) (node (node (lf 774698310208405636) (lf 94566926385196) (lf 6936723451720333836310) (lf 774698310208405636)) (node (lf 103915460059301) (lf 963872585442574394) (lf 103915460059301) (lf 103915460059301)) (node (lf 8707800064226900869260) (lf 102262098214970) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974903) (lf 1022418281623388198) (lf 974903) (lf 974903))) (node (node (lf 810731505810817156) (lf 7516831751) (lf 7674593220167616217120) (lf 810731505810817156)) (node (lf 33538930286629) (lf 94565516623916) (lf 33538930286629) (lf 33538930286629)) (node (lf 1761367) (lf 117655261069390) (lf 1761367) (lf 1761367)) (node (lf 3211553) (lf 6051171644292049518604) (lf 3211553) (lf 3211553))) (node (node (lf 33537051025429) (lf 95664222879772) (lf 7305757426680649449520) (lf 33537051025429)) (node (lf 33539064504349) (lf 95665028448302) (lf 33539064504349) (lf 33539064504349)) (node (lf 14564335777) (lf 138001863434308) (lf 14564335777) (lf 14564335777)) (node (lf 3375445) (lf 7231970430594467725324) (lf 3375445) (lf 3375445)))) (node (node (node (lf 335889) (lf 9060515868) (lf 6936696429023057936404) (lf 335889)) (node (lf 3288670247) (lf 810742501530304556) (lf 3288670247) (lf 3288670247)) (node (lf 1646665) (lf 112158642372662) (lf 1646665) (lf 1646665)) (node (lf 7449731119) (lf 1130500273828397082) (lf 7449731119) (lf 7449731119))) (node (node (lf 783713206245908614) (lf 963869285229969460) (lf 7674692293861860409366) (lf 783713206245908614)) (node (lf 8707709976289488437388) (lf 117658348077134) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12396716465226540187664) (lf 8486484160886587736122) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1711436586065756268) (lf 1022435874480783408) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 963853893275631750) (lf 119855693824090) (lf 990893083829141536) (lf 963853893275631750)) (node (lf 103915996881045) (lf 8043735273822407524396) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108004270019068102) (lf 963886876006727764) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3375405) (lf 6936642381429482881036) (lf 3375405) (lf 3375405))) (node (node (lf 105014032031895) (lf 112155286749212) (lf 990895284463042616) (lf 105014032031895)) (node (lf 34638576148527) (lf 981880384734838830) (lf 34638576148527) (lf 34638576148527)) (node (lf 131407143297191) (lf 1022424876948422668) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162463) (lf 6493920524759159963662) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 155655) (lf 3391859) (lf 990879888481452046) (lf 155655)) (node (lf 2617548835) (lf 112155421147164) (lf 990906280519008326) (lf 2617548835)) (node (lf 1548465) (lf 918833287546896436) (lf 1548465) (lf 1548465)) (node (lf 892971) (lf 1022431474152505358) (lf 892971) (lf 892971))) (node (node (lf 7379454317793767374980) (lf 10604306486) (lf 7969822183543728963604) (lf 7379454317793767374980)) (node (lf 3020251147) (lf 1035923582410866734) (lf 3020251147) (lf 3020251147)) (node (lf 6107537483) (lf 119853479051318) (lf 6107537483) (lf 6107537483)) (node (lf 2007219) (lf 1022420480244023328) (lf 2007219) (lf 2007219))) (node (node (lf 11879587985) (lf 102263641718842) (lf 990883187821690906) (lf 11879587985)) (node (lf 8781505959783715618958) (lf 119857371660378) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430134467) (lf 8486457149184428113996) (lf 14430134467) (lf 14430134467)) (node (lf 3326217) (lf 1022431477239513148) (lf 3326217) (lf 3326217))) (node (node (lf 14563877013) (lf 98966650126364) (lf 990910676015448096) (lf 14563877013)) (node (lf 3825655833) (lf 8486313017503677579310) (lf 3825655833) (lf 3825655833)) (node (lf 50033349713947) (lf 981902374967394390) (lf 50033349713947) (lf 50033349713947)) (node (lf 3522875) (lf 6125039685380314759180) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335435) (lf 3506557) (lf 7969840194643703595022) (lf 1335435)) (node (lf 88255274414891845003001860) (lf 981901273039798300) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 55530505150531) (lf 981883683269722164) (lf 55530505150531) (lf 55530505150531)) (node (lf 1958059) (lf 1022420479438716948) (lf 1958059) (lf 1958059))) (node (node (lf 7453250302387237781643) (lf 10604290174) (lf 990876590483390486) (lf 7453250302387237781643)) (node (lf 24741897609229) (lf 10603839542) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793849485) (lf 7896125300132025040954) (lf 121509793849485) (lf 121509793849485)) (node (lf 958517) (lf 1022418281489170468) (lf 958517) (lf 958517))) (node (node (lf 7748434236364146507923) (lf 112158642372615) (lf 6493992592248802672672) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 6862999537914772619308) (lf 3691421747) (lf 3691421747)) (node (lf 121510599237781) (lf 1035940072937799756) (lf 121510599237781) (lf 121510599237781)) (node (lf 3326229) (lf 1022431477910601798) (lf 3326229) (lf 3326229))) (node (node (lf 120409073901723) (lf 954857684640038940) (lf 990893084231794726) (lf 120409073901723)) (node (lf 105016045559963) (lf 837765194913890350) (lf 105016045559963) (lf 105016045559963)) (node (lf 8523571279) (lf 119855224062042) (lf 8523571279) (lf 8523571279)) (node (lf 3260743) (lf 990883186882166796) (lf 3260743) (lf 3260743)))) (node (node (node (lf 122887) (lf 98964972404764) (lf 6051225691885624573972) (lf 122887)) (node (lf 88859811120685952419553286) (lf 119855223881756) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 98530627489893313900199942) (lf 102261292744758) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8389500973) (lf 846759199962005526) (lf 8389500973) (lf 8389500973))) (node (node (lf 918828891648401540) (lf 837765197128482862) (lf 7969741119849947774998) (lf 918828891648401540)) (node (lf 97318390243469) (lf 102265185501242) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465223) (lf 8043735281518988918842) (lf 5436465223) (lf 5436465223)) (node (lf 7986798679) (lf 1022425978204897318) (lf 7986798679) (lf 7986798679))) (node (node (lf 954862087250813060) (lf 116555749425157) (lf 6936768493214165762080) (lf 954862087250813060)) (node (lf 93091568025198314593337380) (lf 837764096207568940) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7986683991) (lf 1035947767908483150) (lf 7986683991) (lf 7986683991)) (node (lf 3178789) (lf 6936615359831718608908) (lf 3178789) (lf 3178789))) (node (node (lf 33537319477261) (lf 95665967710236) (lf 7674701315354766327856) (lf 33537319477261)) (node (lf 68723570860061) (lf 954858786031042606) (lf 68723570860061) (lf 68723570860061)) (node (lf 827491) (lf 1022399588180606988) (lf 827491) (lf 827491)) (node (lf 3359063) (lf 7674701295563557027852) (lf 3359063) (lf 3359063)))) (node (node (node (lf 598057) (lf 8321728517) (lf 7674566191972782178324) (lf 598057)) (node (lf 3825541157) (lf 963864888861179948) (lf 3825541157) (lf 3825541157)) (node (lf 598087) (lf 6711525430) (lf 598087) (lf 598087)) (node (lf 13577312605488510795824) (lf 882790196004290586) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 2214731791) (lf 1035926879402246196) (lf 990896381692985366) (lf 2214731791)) (node (lf 26941189316623) (lf 10604216398) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912656949392) (lf 1035930175722520634) (lf 114912656949392) (lf 114912656949392)) (node (lf 14020088513050675347516) (lf 846777891659677752) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1677910037) (lf 126452897726564) (lf 7969840204539308245024) (lf 1677910037)) (node (lf 9002839869819446395028) (lf 8043744281021662281772) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108004270018969750) (lf 981901274516242516) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3244337) (lf 7969660049559096819724) (lf 3244337) (lf 3244337))) (node (node (lf 720663361889681550) (lf 119852807667740) (lf 7969876246530466807864) (lf 720663361889681550)) (node (lf 1432179320012849198) (lf 95665968152622) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 1071983720075411622) (lf 1022435872064864268) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3318163) (lf 7231790287708884205582) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286731) (lf 3252619) (lf 6789149494732342476814) (lf 286731)) (node (lf 11476967587) (lf 1035940071326973980) (lf 11476967587) (lf 11476967587)) (node (lf 1515681) (lf 1035926877187457076) (lf 1515681) (lf 1515681)) (node (lf 811083) (lf 1022401787740766228) (lf 811083) (lf 811083))) (node (node (lf 2885787659) (lf 116558836850772) (lf 7674692292762348781588) (lf 2885787659)) (node (lf 90067113590792198824411146) (lf 98966650142772) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13758980235) (lf 119855223881782) (lf 13758980235) (lf 13758980235)) (node (lf 2023603) (lf 1022424878290599968) (lf 2023603) (lf 2023603))) (node (node (lf 1204243) (lf 981886982274367546) (lf 6936804518712649908250) (lf 1204243)) (node (lf 62125695672361) (lf 10604232804) (lf 62125695672361) (lf 62125695672361)) (node (lf 1744981) (lf 8486466156383682871372) (lf 1744981) (lf 1744981)) (node (lf 3260685) (lf 124809335242812) (lf 3260685) (lf 3260685))) (node (node (lf 7969822190145161576596) (lf 10603839516) (lf 990888686051000356) (lf 7969822190145161576596)) (node (lf 12416622761) (lf 918829986595913774) (lf 12416622761) (lf 12416622761)) (node (lf 1126020867820241098) (lf 117656200708182) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3277119) (lf 7010483400919983849484) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597603) (lf 3408255) (lf 7674728318260832927758) (lf 1597603)) (node (lf 99517413499043) (lf 116556554731548) (lf 99517413499043) (lf 99517413499043)) (node (lf 97926681079912863791333380) (lf 98964503035956) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2056363) (lf 1022425976996937748) (lf 2056363) (lf 2056363))) (node (node (lf 42334217805837) (lf 810742499852582956) (lf 7010483406417541988374) (lf 42334217805837)) (node (lf 33538124849165) (lf 10604019766) (lf 33538124849165) (lf 33538124849165)) (node (lf 121510062301325) (lf 918836586081779770) (lf 121510062301325) (lf 121510062301325)) (node (lf 7852564565) (lf 882795693562429476) (lf 7852564565) (lf 7852564565))) (node (node (lf 83417800140907063963435012) (lf 117656670355534) (lf 7674584212968361459744) (lf 83417800140907063963435012)) (node (lf 12550840499) (lf 810742499248603180) (lf 12550840499) (lf 12550840499)) (node (lf 121510330671253) (lf 963886874261880910) (lf 121510330671253) (lf 121510330671253)) (node (lf 3277079) (lf 972891875365814352) (lf 3277079) (lf 3277079))) (node (node (lf 981871590588432522) (lf 94565516541980) (lf 990895283255083046) (lf 981871590588432522)) (node (lf 105015911211163) (lf 837765196658720814) (lf 105015911211163) (lf 105015911211163)) (node (lf 192422991282254) (lf 8322416740) (lf 192422991282254) (lf 192422991282254)) (node (lf 3457357) (lf 7674638245168773726220) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1171591) (lf 102263507337244) (lf 6936669407425293664276) (lf 1171591)) (node (lf 127005338427555) (lf 8456536092) (lf 127005338427555) (lf 127005338427555)) (node (lf 98531217821735768159698950) (lf 102263037575222) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1957999) (lf 972859989528608790) (lf 1957999) (lf 1957999))) (node (node (lf 9961593089371192508422) (lf 95666437914670) (lf 7674638250666331865110) (lf 9961593089371192508422)) (node (lf 130304812884133) (lf 954875281792467020) (lf 130304812884133) (lf 130304812884133)) (node (lf 100949364581849158054887438) (lf 954865383906115642) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 729145) (lf 828759095103651888) (lf 729145) (lf 729145))) (node (node (lf 84023517546404981246148614) (lf 981902375571374166) (lf 7969786161343779700768) (lf 84023517546404981246148614)) (node (lf 101716973740181) (lf 918828889500385324) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511405016791359471638) (lf 126450683117646) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3309861) (lf 990869992742436876) (lf 3309861) (lf 3309861))) (node (node (lf 10478020865789331144716) (lf 98961281417244) (lf 990899681972748336) (lf 10478020865789331144716)) (node (lf 68723570745373) (lf 8486466139891008454702) (lf 68723570745373) (lf 68723570745373)) (node (lf 1892579) (lf 1022407284762116108) (lf 1892579) (lf 1892579)) (node (lf 3277145) (lf 7674737324360576057356) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1384583) (lf 8455946247) (lf 6936714443421567451156) (lf 1384583)) (node (lf 466985) (lf 94568604106796) (lf 466985) (lf 466985)) (node (lf 5973352521) (lf 8456355894) (lf 5973352521) (lf 5973352521)) (node (lf 958515) (lf 972862188551864346) (lf 958515) (lf 958515))) (node (node (lf 3288473613) (lf 112159112134710) (lf 990906277297782806) (lf 3288473613)) (node (lf 97318524510351) (lf 116558836564052) (lf 97318524510351) (lf 97318524510351)) (node (lf 5704933443) (lf 1035930176393625658) (lf 5704933443) (lf 5704933443)) (node (lf 3195139) (lf 1022425979412856888) (lf 3195139) (lf 3195139))) (node (node (lf 2214797333) (lf 8926511204) (lf 7674701306558673305632) (lf 2214797333)) (node (lf 34638441930791) (lf 981879284283686956) (lf 34638441930791) (lf 34638441930791)) (node (lf 5973401625) (lf 116555749556308) (lf 5973401625) (lf 5973401625)) (node (lf 3506485) (lf 6493929530858903093260) (lf 3506485) (lf 3506485))) (node (node (lf 855771350710796430) (lf 8321941532) (lf 990896384243122236) (lf 855771350710796430)) (node (lf 105015911243935) (lf 95665968349230) (lf 105015911243935) (lf 105015911243935)) (node (lf 843877) (lf 1022398488803180558) (lf 843877) (lf 843877)) (node (lf 3457381) (lf 6936651389728249266190) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 548899) (lf 3449251) (lf 990883187016384526) (lf 548899)) (node (lf 12013887651) (lf 116553870327836) (lf 12013887651) (lf 12013887651)) (node (lf 4765294659) (lf 8486457135990288580660) (lf 4765294659) (lf 4765294659)) (node (lf 1958125) (lf 1022407285298987028) (lf 1958125) (lf 1958125))) (node (node (lf 10403029131) (lf 119857371365381) (lf 990896381558767636) (lf 10403029131)) (node (lf 11611234443) (lf 963869286907691060) (lf 11611234443) (lf 11611234443)) (node (lf 44535388872717) (lf 8456536118) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859795) (lf 972865487086747680) (lf 1859795) (lf 1859795))) (node (node (lf 10134659219) (lf 102262098051079) (lf 7969840201240773361690) (lf 10134659219)) (node (lf 11216124826914660876304) (lf 10604216432) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 48933972254741) (lf 981896876469731404) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260687) (lf 120959030550590) (lf 3260687) (lf 3260687))) (node (node (lf 50031738707979) (lf 10604019740) (lf 990896382632509476) (lf 50031738707979)) (node (lf 34638710399003) (lf 981880382318624814) (lf 34638710399003) (lf 34638710399003)) (node (lf 1126020317460381850) (lf 117656200806486) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3195205) (lf 990879888347234316) (lf 3195205) (lf 3195205)))) (node (node (node (lf 172037) (lf 119855693643783) (lf 5903633724897170210836) (lf 172037)) (node (lf 810740302977712260) (lf 1035945568885194780) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 117111747322053) (lf 98964368916532) (lf 117111747322053) (lf 117111747322053)) (node (lf 7584194661) (lf 120956211978260) (lf 7584194661) (lf 7584194661))) (node (node (lf 81000834017453136398098436) (lf 954857687928700972) (lf 990879889018322966) (lf 81000834017453136398098436)) (node (lf 90673421238057828838834188) (lf 10604232758) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130305886822541) (lf 963872580610670650) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443408564) (lf 972867686110003236) (lf 16443408564) (lf 16443408564))) (node (node (lf 99516071190675) (lf 6711525381) (lf 6789149504627947126816) (lf 99516071190675)) (node (lf 12550824083) (lf 963864884029079596) (lf 12550824083) (lf 12550824083)) (node (lf 9003002018649834406036) (lf 116556688949326) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3277083) (lf 120960775381080) (lf 3277083) (lf 3277083))) (node (node (lf 18143888236565) (lf 837765192095219740) (lf 7674674293757002055728) (lf 18143888236565)) (node (lf 9224218816401005428890) (lf 918829989951537198) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1810641) (lf 126452293828710) (lf 1810641) (lf 1810641)) (node (lf 3211601) (lf 7674674273965792755724) (lf 3211601) (lf 3211601)))) (node (node (node (lf 139271) (lf 5234720775) (lf 6051252713483388846100) (lf 139271)) (node (lf 1035923583082487942) (lf 8322416668) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 963880284776317062) (lf 112156897542198) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8523735143) (lf 1022405086678351898) (lf 8523735143) (lf 8523735143))) (node (node (lf 96217938911371) (lf 837768495663366196) (lf 7969822184643240591382) (lf 96217938911371)) (node (lf 8707709976289488486564) (lf 112160790151244) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62127843434513) (lf 8486466146488078221370) (lf 62127843434513) (lf 62127843434513)) (node (lf 1007707) (lf 1130506872374657072) (lf 1007707) (lf 1007707))) (node (node (lf 118208171548823) (lf 117656670568534) (lf 7231952427191074488352) (lf 118208171548823)) (node (lf 103916265447573) (lf 981879282807193644) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441649815) (lf 126451354222670) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227943) (lf 6051198665889813790732) (lf 3227943) (lf 3227943))) (node (node (lf 88521357582479) (lf 98963563118620) (lf 990906279042613296) (lf 88521357582479)) (node (lf 103916399665325) (lf 981880382990008366) (lf 103916399665325) (lf 103916399665325)) (node (lf 107598678076771388835266596) (lf 1022418279878557708) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3440987) (lf 990906276626694156) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1384581) (lf 95668115193861) (lf 7010510426915794632724) (lf 1384581)) (node (lf 11879653541) (lf 95668115259438) (lf 11879653541) (lf 11879653541)) (node (lf 14027399367) (lf 116555749425206) (lf 14027399367) (lf 14027399367)) (node (lf 811091) (lf 138003474497562) (lf 811091) (lf 811091))) (node (node (lf 5436219409) (lf 119855693643830) (lf 6936696432321592819738) (lf 5436219409)) (node (lf 96218744414351) (lf 981902377114878038) (lf 96218744414351) (lf 96218744414351)) (node (lf 5839151123) (lf 102263038017594) (lf 5839151123) (lf 5839151123)) (node (lf 3416479) (lf 120958627897400) (lf 3416479) (lf 3416479))) (node (node (lf 5972959257) (lf 8926494832) (lf 7674728328156437577760) (lf 5972959257)) (node (lf 34638307581975) (lf 94566322307116) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384981) (lf 1035944470984310868) (lf 14564384981) (lf 14564384981)) (node (lf 3211577) (lf 5903651734897633214476) (lf 3211577) (lf 3211577))) (node (node (lf 158331889221656) (lf 954865381221548060) (lf 990906279847919676) (lf 158331889221656)) (node (lf 12819308705) (lf 98964502659124) (lf 12819308705) (lf 12819308705)) (node (lf 925797) (lf 1022407284896333838) (lf 925797) (lf 925797)) (node (lf 3457387) (lf 6493974567954688507918) (lf 3457387) (lf 3457387)))))) (node (node (node (node (node (lf 155653) (lf 3482023) (lf 7305631307199385174030) (lf 155653)) (node (lf 1319071) (lf 102262098051100) (lf 990900782826569796) (lf 1319071)) (node (lf 12685090977) (lf 837768495059386420) (lf 12685090977) (lf 12685090977)) (node (lf 909421) (lf 882783598934523918) (lf 909421) (lf 909421))) (node (node (lf 1384601) (lf 98966650806324) (lf 6936804515414115024916) (lf 1384601)) (node (lf 3154485291) (lf 963865988372807726) (lf 3154485291) (lf 3154485291)) (node (lf 972891882211819716) (lf 1035945568885194806) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 2056437) (lf 1022418281220735008) (lf 2056437) (lf 2056437))) (node (node (lf 10805715085) (lf 8926494774) (lf 990882088310046746) (lf 10805715085)) (node (lf 8781505959783715651750) (lf 119857371447386) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14295916739) (lf 112157702864972) (lf 14295916739) (lf 14295916739)) (node (lf 3227913) (lf 891816086956720188) (lf 3227913) (lf 3227913))) (node (node (lf 14563877015) (lf 9060728956) (lf 990900780410650656) (lf 14563877015)) (node (lf 31339772813353) (lf 94566456623148) (lf 31339772813353) (lf 31339772813353)) (node (lf 977398781112287384) (lf 8486484176279750525014) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3440955) (lf 7010456379322219577356) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1138823) (lf 3416479) (lf 7305739393590442262542) (lf 1138823)) (node (lf 55528894341157) (lf 7516831772) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161600707) (lf 963869284760207412) (lf 14161600707) (lf 14161600707)) (node (lf 1958115) (lf 828743701940862996) (lf 1958115) (lf 1958115))) (node (node (lf 13624270987) (lf 10604306544) (lf 990910675210141716) (lf 13624270987)) (node (lf 12550758539) (lf 98966650732596) (lf 12550758539) (lf 12550758539)) (node (lf 114912724082829) (lf 8456634422) (lf 114912724082829) (lf 114912724082829)) (node (lf 1024117) (lf 138003474546720) (lf 1024117) (lf 1024117))) (node (node (lf 12013723795) (lf 963882479369502796) (lf 990906277566218266) (lf 12013723795)) (node (lf 11879686289) (lf 783720900679024684) (lf 11879686289) (lf 11879686289)) (node (lf 119311307530389) (lf 112158508351564) (lf 119311307530389) (lf 119311307530389)) (node (lf 3227925) (lf 1022435875822960708) (lf 3227925) (lf 3227925))) (node (node (lf 120407194820755) (lf 94561624227868) (lf 990888686185218086) (lf 120407194820755)) (node (lf 94905178124558541550600218) (lf 7822257252446690033710) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510666338508) (lf 119855223963738) (lf 121510666338508) (lf 121510666338508)) (node (lf 3162439) (lf 990882087370522636) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1351813) (lf 94566925828124) (lf 7969669061156398088212) (lf 1351813)) (node (lf 88858040197222780681601030) (lf 1035947767908483100) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 954875284611965060) (lf 954865381221548086) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7315693645) (lf 1022407285433204758) (lf 7315693645) (lf 7315693645))) (node (node (lf 918813498284261508) (lf 94565516541959) (lf 7231871356900223533078) (lf 918813498284261508)) (node (lf 95119232770189) (lf 981886983952089146) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132620) (lf 102262903521338) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523800679) (lf 846767996055027750) (lf 8523800679) (lf 8523800679))) (node (node (lf 954846693886673028) (lf 8926511182) (lf 7969741125347505913888) (lf 954846693886673028)) (node (lf 33538930286613) (lf 94566321930284) (lf 33538930286613) (lf 33538930286613)) (node (lf 5973401683) (lf 117656066375758) (lf 5973401683) (lf 5973401683)) (node (lf 3244321) (lf 6124958620587021942796) (lf 3244321) (lf 3244321))) (node (node (lf 33537051025421) (lf 1035923578652311580) (lf 7674692308155511570480) (lf 33537051025421)) (node (lf 68723570860085) (lf 95665967972398) (lf 68723570860085) (lf 68723570860085)) (node (lf 1777825) (lf 1022395190134030348) (lf 1777825) (lf 1777825)) (node (lf 3391829) (lf 7674692288364302270476) (lf 3391829) (lf 3391829)))) (node (node (node (lf 598033) (lf 126452897726492) (lf 7010483405318030360596) (lf 598033)) (node (lf 3825541159) (lf 94568603631660) (lf 3825541159) (lf 3825541159)) (node (lf 4899528773) (lf 116553870327862) (lf 4899528773) (lf 4899528773)) (node (lf 16040911023) (lf 1022418280818081818) (lf 16040911023) (lf 16040911023))) (node (node (lf 783713206178758790) (lf 981883683739484212) (lf 7969840199041750106134) (lf 783713206178758790)) (node (lf 1433647) (lf 10604019790) (lf 1433647) (lf 1433647)) (node (lf 12396716465226405969936) (lf 981886980865081402) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 14020088513050675347516) (lf 120958091026480) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 963857191877664902) (lf 119854284357639) (lf 7010609512704666730528) (lf 963857191877664902)) (node (lf 6936804533563976614036) (lf 954857685714108460) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 972895731106496662) (lf 963886876812034132) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3457325) (lf 7010429357724455305228) (lf 3457325) (lf 3457325))) (node (node (lf 105014032031887) (lf 5234933788) (lf 7674701319752812838968) (lf 105014032031887)) (node (lf 69823216705591) (lf 1035923578652753966) (lf 69823216705591) (lf 69823216705591)) (node (lf 135805189808295) (lf 1022425976460066828) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211615) (lf 6789068429939049660430) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 286727) (lf 3424627) (lf 6125057700878335901710) (lf 286727)) (node (lf 2885984291) (lf 963882476215304220) (lf 990910679236673616) (lf 2885984291)) (node (lf 1548449) (lf 918833288352202804) (lf 1548449) (lf 1548449)) (node (lf 909411) (lf 1022435872199081998) (lf 909411) (lf 909411))) (node (node (lf 1138699) (lf 102265185689658) (lf 990893083023835156) (lf 1138699)) (node (lf 3959808043) (lf 95668115734574) (lf 3959808043) (lf 3959808043)) (node (lf 6107553867) (lf 1035947767908483126) (lf 6107553867) (lf 6107553867)) (node (lf 2056439) (lf 855771896774901792) (lf 2056439) (lf 2056439))) (node (node (lf 14027071633) (lf 954865384510095418) (lf 6936768489915630878746) (lf 14027071633)) (node (lf 8781505959233624260750) (lf 126454441230436) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134419) (lf 954875278705459276) (lf 14430134419) (lf 14430134419)) (node (lf 3178765) (lf 972880880249536572) (lf 3178765) (lf 3178765))) (node (node (lf 12416458905) (lf 10603642908) (lf 6789194542823244169252) (lf 12416458905)) (node (lf 3825639465) (lf 810743597954924590) (lf 3825639465) (lf 3825639465)) (node (lf 12765696388194831515674) (lf 1035945568885309526) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3277117) (lf 6493974566855176880140) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1597579) (lf 3539325) (lf 990895281644470286) (lf 1597579)) (node (lf 88255274414894044026257412) (lf 116554944118812) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 46734412161093) (lf 1035926877187637300) (lf 46734412161093) (lf 46734412161093)) (node (lf 1859787) (lf 882786897469407252) (lf 1859787) (lf 1859787))) (node (node (lf 1155085) (lf 10604232711) (lf 6125039690877872898070) (lf 1155085)) (node (lf 33538393350181) (lf 116558836432950) (lf 33538393350181) (lf 33538393350181)) (node (lf 121510062301381) (lf 8043699252721969889338) (lf 121510062301381) (lf 121510062301381)) (node (lf 8389566565) (lf 846766896543399972) (lf 8389566565) (lf 8389566565))) (node (node (lf 1220629) (lf 116553870327813) (lf 6789140497428692369440) (lf 1220629)) (node (lf 3959857203) (lf 810742496161595436) (lf 3959857203) (lf 3959857203)) (node (lf 119311307415701) (lf 112158508449868) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162391) (lf 972886377807675462) (lf 3162391) (lf 3162391))) (node (node (lf 120409073868947) (lf 963864884028997660) (lf 7010609516003201613862) (lf 120409073868947)) (node (lf 103916399648923) (lf 8486340039101441851438) (lf 103916399648923) (lf 103916399648923)) (node (lf 8523538511) (lf 119855224160346) (lf 8523538511) (lf 8523538511)) (node (lf 3293511) (lf 6789194529629104635916) (lf 3293511) (lf 3293511)))) (node (node (node (lf 188423) (lf 98965106622492) (lf 6125012668180596998164) (lf 188423)) (node (lf 96218610196643) (lf 126450683117596) (lf 96218610196643) (lf 96218610196643)) (node (lf 98531217785703672605851654) (lf 1035930175722176566) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315497005) (lf 1022424877619511318) (lf 7315497005) (lf 7315497005))) (node (node (lf 1171471) (lf 918829990421299246) (lf 990883187553255446) (lf 1171471)) (node (lf 130304007577765) (lf 102265185599546) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535523106831) (lf 954865382295502906) (lf 44535523106831) (lf 44535523106831)) (node (lf 7986667575) (lf 1022431475763118118) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237015) (lf 116557158940756) (lf 7010555469509138186272) (lf 1237015)) (node (lf 93091568025198314593337364) (lf 837764097012875308) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5973401623) (lf 119854284357710) (lf 5973401623) (lf 5973401623)) (node (lf 3195173) (lf 7010402336126691033100) (lf 3195173) (lf 3195173))) (node (node (lf 33537050976269) (lf 98959670804508) (lf 990896383437815856) (lf 33537050976269)) (node (lf 33538661785629) (lf 954858786970566702) (lf 33538661785629) (lf 33538661785629)) (node (lf 843875) (lf 1022401787203895308) (lf 843875) (lf 843875)) (node (lf 3178841) (lf 990896381021896716) (lf 3178841) (lf 3178841)))) (node (node (node (lf 79791760605869320014184452) (lf 8926494748) (lf 7969714097152671875092) (lf 79791760605869320014184452)) (node (lf 335909) (lf 981879287370694700) (lf 335909) (lf 335909)) (node (lf 5436416069) (lf 126450682937398) (lf 5436416069) (lf 5436416069)) (node (lf 974965) (lf 1022424877887946778) (lf 974965) (lf 974965))) (node (node (lf 3288473615) (lf 98964972896308) (lf 7674728322658879438870) (lf 3288473615)) (node (lf 34637904994319) (lf 10604232782) (lf 34637904994319) (lf 34637904994319)) (node (lf 1728595) (lf 102262098395194) (lf 1728595) (lf 1728595)) (node (lf 8523735103) (lf 1022420481854636088) (lf 8523735103) (lf 8523735103))) (node (node (lf 2214797335) (lf 8926396516) (lf 990895282852429856) (lf 2214797335)) (node (lf 9002857884217955877012) (lf 963864886579478572) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108003719927611542) (lf 981901275321548884) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3260721) (lf 990873291277369356) (lf 3260721) (lf 3260721))) (node (node (lf 855771900802187414) (lf 6711328796) (lf 990900782021263416) (lf 855771900802187414)) (node (lf 12819325103) (lf 1035923579323858990) (lf 12819325103) (lf 12819325103)) (node (lf 1108012517094375590) (lf 120955675107340) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3342687) (lf 7969660050658608447502) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 548875) (lf 3375481) (lf 6936723447322287325198) (lf 548875)) (node (lf 12013838499) (lf 112157702848540) (lf 12013838499) (lf 12013838499)) (node (lf 1450145) (lf 98963563331636) (lf 1450145) (lf 1450145)) (node (lf 811051) (lf 720657310883774484) (lf 811051) (lf 811051))) (node (node (lf 5033271307) (lf 117658348462166) (lf 7969840197942238478356) (lf 5033271307)) (node (lf 11745468587) (lf 837768497341087796) (lf 11745468587) (lf 11745468587)) (node (lf 14698504387) (lf 126450683117622) (lf 14698504387) (lf 14698504387)) (node (lf 2056419) (lf 1022425977802244128) (lf 2056419) (lf 2056419))) (node (node (lf 1543675923) (lf 102263507681338) (lf 7674674281662374150170) (lf 1543675923)) (node (lf 11215841098488869093392) (lf 126454441312358) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48933972369477) (lf 963882477960216652) (lf 48933972369477) (lf 48933972369477)) (node (lf 3162383) (lf 1022424880303865918) (lf 3162383) (lf 3162383))) (node (node (lf 1269787) (lf 116558836432924) (lf 990893084097576996) (lf 1269787)) (node (lf 12416622745) (lf 95662746550318) (lf 12416622745) (lf 12416622745)) (node (lf 1126020867820241050) (lf 1035945569556414550) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3350935) (lf 7305631306099873546252) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 3441023) (lf 7969885230639977381902) (lf 7158066364012550996100)) (node (lf 99517413531813) (lf 116556688949276) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926681115941660810297348) (lf 1035926877858742324) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1663147) (lf 1022431474555158548) (lf 1663147) (lf 1663147))) (node (node (lf 80999653353768227677749252) (lf 94566925910060) (lf 7231844335302459260950) (lf 80999653353768227677749252)) (node (lf 90671650296583557193433100) (lf 126454441230390) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130306155323533) (lf 918836586887086138) (lf 130306155323533) (lf 130306155323533)) (node (lf 7852564533) (lf 1022424878559035428) (lf 7852564533) (lf 7852564533))) (node (node (lf 83418980732527781374738436) (lf 117653516173319) (lf 7969732118148251156512) (lf 83418980732527781374738436)) (node (lf 12148170915) (lf 810742499382820908) (lf 12148170915) (lf 12148170915)) (node (lf 134704470204565) (lf 981901273039798350) (lf 134704470204565) (lf 134704470204565)) (node (lf 3293463) (lf 1022435876628267088) (lf 3293463) (lf 3293463))) (node (node (lf 981886983952621714) (lf 94566321848348) (lf 7674701309857208188966) (lf 981886983952621714)) (node (lf 9224227824150620029098) (lf 8043699246124900122670) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832836817) (lf 8456634468) (lf 14832836817) (lf 14832836817)) (node (lf 3359055) (lf 990888684440387596) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1237127) (lf 102263641554972) (lf 7010456383720266088468) (lf 1237127)) (node (lf 783718705347707014) (lf 126451354222620) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 118210990497987) (lf 112155421147190) (lf 118210990497987) (lf 118210990497987)) (node (lf 8523751535) (lf 1022435872735952918) (lf 8523751535) (lf 8523751535))) (node (node (lf 81605370723237347941498886) (lf 95666572132398) (lf 7969786155846221561878) (lf 81605370723237347941498886)) (node (lf 130303739076749) (lf 963882481047224396) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 954865384040333370) (lf 1712209) (lf 1712209)) (node (lf 1693418338862694456) (lf 1022418282294476848) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 10256777044238889312262) (lf 117656670470230) (lf 990888685782564896) (lf 10256777044238889312262)) (node (lf 103915996995733) (lf 918828890305691692) (lf 103915996995733) (lf 103915996995733)) (node (lf 119311441748167) (lf 7517012046) (lf 119311441748167) (lf 119311441748167)) (node (lf 3326245) (lf 5534689831825006821388) (lf 3326245) (lf 3326245))) (node (node (lf 88521357615255) (lf 954862082686615580) (lf 7674737344151785357360) (lf 88521357615255)) (node (lf 11658900734476825231388) (lf 963865985285799982) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1859779) (lf 1022408384273760268) (lf 1859779) (lf 1859779)) (node (lf 3342681) (lf 7969885229540465754124) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1646727) (lf 9060728860) (lf 7231862348601457147924) (lf 1646727)) (node (lf 11342766245) (lf 94568604205100) (lf 11342766245) (lf 11342766245)) (node (lf 663625) (lf 963886874261880886) (lf 663625) (lf 663625)) (node (lf 974947) (lf 1022435873004388378) (lf 974947) (lf 974947))) (node (node (lf 5435957261) (lf 8926117942) (lf 6125039693076896153626) (lf 5435957261)) (node (lf 105015240155303) (lf 116558836662356) (lf 105015240155303) (lf 105015240155303)) (node (lf 5704933395) (lf 1035930177198932026) (lf 5704933395) (lf 5704933395)) (node (lf 3260675) (lf 1022431476971077688) (lf 3260675) (lf 3260675))) (node (node (lf 3825410069) (lf 8456536071) (lf 7969849211738563002400) (lf 3825410069)) (node (lf 34638441930775) (lf 981879285088993324) (lf 34638441930775) (lf 34638441930775)) (node (lf 5973385289) (lf 116556554862676) (lf 5973385289) (lf 5973385289)) (node (lf 3522869) (lf 6936651388628737638412) (lf 3522869) (lf 3522869))) (node (node (lf 1318945) (lf 8456159260) (lf 7674728343549600366652) (lf 1318945)) (node (lf 12819341489) (lf 837768490630168628) (lf 12819341489) (lf 12819341489)) (node (lf 6913040425) (lf 1022399588314824718) (lf 6913040425) (lf 6913040425)) (node (lf 3457383) (lf 6936669404126758780942) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 6936768483318561112078) (lf 77978150488493595035746308)) (node (lf 8338730055520019054755) (lf 117653516173340) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13356277955) (lf 954862084565925940) (lf 13356277955) (lf 13356277955)) (node (lf 1941731) (lf 747678908648046612) (lf 1941731) (lf 1941731))) (node (node (lf 11476770955) (lf 119857371365383) (lf 7305793440084505690132) (lf 11476770955)) (node (lf 11745452195) (lf 981883685417205812) (lf 11745452195) (lf 11745452195)) (node (lf 12249124497688531386436) (lf 126451354222646) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1859763) (lf 1022435873407041568) (lf 1859763) (lf 1859763))) (node (node (lf 10403094675) (lf 102263641997370) (lf 990895282449776666) (lf 10403094675)) (node (lf 11879702701) (lf 10604232816) (lf 11879702701) (lf 11879702701)) (node (lf 12544308436063486623812) (lf 981896877275037772) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3293455) (lf 124809335259198) (lf 3293455) (lf 3293455))) (node (node (lf 10404368996933625331722) (lf 126454441230364) (lf 990906278237306916) (lf 10404368996933625331722)) (node (lf 33539064487963) (lf 95664222945326) (lf 33539064487963) (lf 33539064487963)) (node (lf 14832853205) (lf 117656200904790) (lf 14832853205) (lf 14832853205)) (node (lf 3227973) (lf 6789140486433576091660) (lf 3227973) (lf 3227973)))) (node (node (node (lf 303109) (lf 9060515845) (lf 6493929535256949604372) (lf 303109)) (node (lf 810742502000967812) (lf 117655261069340) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 7822338331541218279556) (lf 98964503134260) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8389533805) (lf 124809334915092) (lf 8389533805) (lf 8389533805))) (node (node (lf 95117487743115) (lf 963864887183458348) (lf 6125057705276382412822) (lf 95117487743115)) (node (lf 90673421238059478307602444) (lf 918836589168787514) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130306960629901) (lf 981886979388588090) (lf 130306960629901) (lf 130306960629901)) (node (lf 2023543) (lf 1022435873675477028) (lf 2023543) (lf 2023543))) (node (node (lf 117108257235091) (lf 8926298190) (lf 7010510433512864399392) (lf 117108257235091)) (node (lf 837768498751226002) (lf 981879282806997036) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 9002984002601856041108) (lf 981902372551442510) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3326235) (lf 124809335472216) (lf 3326235) (lf 3326235))) (node (node (lf 18143888236557) (lf 95662746484764) (lf 990893084902883376) (lf 18143888236557)) (node (lf 9224227823600260169882) (lf 963865983540903982) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832771233) (lf 126452293927014) (lf 14832771233) (lf 14832771233)) (node (lf 3244369) (lf 7969822179145682452492) (lf 3244369) (lf 3244369)))) (node (node (node (lf 204807) (lf 116557158711324) (lf 6125039689778361270292) (lf 204807)) (node (lf 1035923583015338118) (lf 8456634396) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1035937878814244998) (lf 1035940071326974006) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449927759) (lf 1022407285701640218) (lf 7449927759) (lf 7449927759))) (node (node (lf 6420178585566483398790) (lf 98964972617780) (lf 990893083158052886) (lf 6420178585566483398790)) (node (lf 8707655931444491223180) (lf 112160790249548) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62127843418185) (lf 963872582355566650) (lf 62127843418185) (lf 62127843418185)) (node (lf 1007675) (lf 882802290632196144) (lf 1007675) (lf 1007675))) (node (node (lf 118208171532435) (lf 117656670683222) (lf 7305739403486046912544) (lf 118208171532435)) (node (lf 101716973625493) (lf 94564711514156) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415255) (lf 8322416718) (lf 135804250415255) (lf 135804250415255)) (node (lf 3260711) (lf 6124985642184786214924) (lf 3260711) (lf 3260711))) (node (node (lf 105014166282391) (lf 98964368424988) (lf 7010609525898806263864) (lf 105014166282391)) (node (lf 12685058221) (lf 8486484154289517969454) (lf 12685058221) (lf 12685058221)) (node (lf 1892455) (lf 846753702403866636) (lf 1892455) (lf 1892455)) (node (lf 3473755) (lf 990910674673270796) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1646725) (lf 95668115906606) (lf 6936768486617095995412) (lf 1646725)) (node (lf 12416524453) (lf 837765198806204462) (lf 12416524453) (lf 12416524453)) (node (lf 14564270279) (lf 116556554731574) (lf 14564270279) (lf 14564270279)) (node (lf 811059) (lf 1022407286104293408) (lf 811059) (lf 811059))) (node (node (lf 9731956877) (lf 8926298166) (lf 7010483408616565243930) (lf 9731956877)) (node (lf 105015105872015) (lf 117658348191830) (lf 105015105872015) (lf 105015105872015)) (node (lf 6107586627) (lf 102263038115898) (lf 6107586627) (lf 6107586627)) (node (lf 3514795) (lf 124809335210040) (lf 3514795) (lf 3514795))) (node (node (lf 5973155865) (lf 9060712560) (lf 7969876233336327274528) (lf 5973155865)) (node (lf 93696104730989123407855654) (lf 94566456524844) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564384969) (lf 116556554960980) (lf 14564384969) (lf 14564384969)) (node (lf 3227961) (lf 6125012663782550487052) (lf 3227961) (lf 3227961))) (node (node (lf 158331889221648) (lf 963872580610506780) (lf 990910677894496316) (lf 158331889221648)) (node (lf 1564857) (lf 7527109350565335220276) (lf 1564857) (lf 1564857)) (node (lf 827465) (lf 1022408384407977998) (lf 827465) (lf 827465)) (node (lf 3539307) (lf 6789122473134578204686) (lf 3539307) (lf 3539307)))))) (node (node (node (node (node (lf 548869) (lf 3539313) (lf 7674566188674247294990) (lf 548869)) (node (lf 1319057) (lf 102262903357468) (lf 7969930296323065118788) (lf 1319057)) (node (lf 1548473) (lf 837768495193604148) (lf 1548473) (lf 1548473)) (node (lf 893027) (lf 1022424877082640398) (lf 893027) (lf 893027))) (node (node (lf 1646745) (lf 10603642885) (lf 7231952420594004721684) (lf 1646745)) (node (lf 3020251171) (lf 981880386882322478) (lf 3020251171) (lf 3020251171)) (node (lf 1663051) (lf 117655261069366) (lf 1663051) (lf 1663051)) (node (lf 2007267) (lf 1130504672277626912) (lf 2007267) (lf 2007267))) (node (node (lf 11879456909) (lf 918836587491065914) (lf 6494001596149522546714) (lf 11879456909)) (node (lf 8781442908838841073806) (lf 119857371545690) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14295916691) (lf 112158642389068) (lf 14295916691) (lf 14295916691)) (node (lf 3260681) (lf 1022425979681292348) (lf 3260681) (lf 3260681))) (node (node (lf 10805780629) (lf 94568603549724) (lf 7969930276531855818784) (lf 10805780629)) (node (lf 3825655861) (lf 94566456721452) (lf 3825655861) (lf 3825655861)) (node (lf 1794139) (lf 981902374027870294) (lf 1794139) (lf 1794139)) (node (lf 3473723) (lf 7674539165976971395084) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1204359) (lf 3441021) (lf 7674674275065304383502) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 8322138140) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8338874188302428700867) (lf 981883682330198068) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2056431) (lf 1022418280415428628) (lf 2056431) (lf 2056431))) (node (node (lf 11476885643) (lf 10604290172) (lf 6125012669280108625942) (lf 11476885643)) (node (lf 1417261) (lf 102265185058870) (lf 1417261) (lf 1417261)) (node (lf 121509793849541) (lf 8456732726) (lf 121509793849541) (lf 121509793849541)) (node (lf 958565) (lf 1022408385884373028) (lf 958565) (lf 958565))) (node (node (lf 12013756563) (lf 981896877879017548) (lf 990910675612794906) (lf 12013756563)) (node (lf 797232803100295312) (lf 783720901484331052) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 121510599237829) (lf 112158642569292) (lf 121510599237829) (lf 121510599237829)) (node (lf 3277077) (lf 120959433203780) (lf 3277077) (lf 3277077))) (node (node (lf 102815008776331) (lf 837764092583575580) (lf 6936804525309719674918) (lf 102815008776331)) (node (lf 94905178115550791936065562) (lf 7896044228741662457902) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6107619407) (lf 1035947769519194202) (lf 6107619407) (lf 6107619407)) (node (lf 3211591) (lf 6789149493632830849036) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1613957) (lf 95666437472284) (lf 990874391325884436) (lf 1613957)) (node (lf 88859811084653856798556166) (lf 119854284357660) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 963872580610506806) (lf 1630279) (lf 1630279)) (node (lf 7315693613) (lf 1022408384944848918) (lf 7315693613) (lf 7315693613))) (node (node (lf 7527046280383705464964) (lf 810743599364210734) (lf 7305658333195195957270) (lf 7527046280383705464964)) (node (lf 103915460059277) (lf 102265185402938) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707854107422429315212) (lf 102263037739066) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523800663) (lf 1022420480646676518) (lf 8523800663) (lf 8523800663))) (node (node (lf 7822230218758660702340) (lf 8456355847) (lf 990883188224344096) (lf 7822230218758660702340)) (node (lf 31339638464533) (lf 94566456148012) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106587159) (lf 117656200593486) (lf 48934106587159) (lf 48934106587159)) (node (lf 3277089) (lf 6493893502061884063756) (lf 3277089) (lf 3277089))) (node (node (lf 18143888187405) (lf 95665028186140) (lf 7969840213335401267248) (lf 18143888187405)) (node (lf 33539064438813) (lf 8043735274921919152174) (lf 33539064438813) (lf 33539064438813)) (node (lf 1712289) (lf 666609717308719116) (lf 1712289) (lf 1712289)) (node (lf 3424597) (lf 7969840193544191967244) (lf 3424597) (lf 3424597)))) (node (node (node (lf 335897) (lf 8926396444) (lf 7231844334202947633172) (lf 335897)) (node (lf 335911) (lf 837764099294576684) (lf 335911) (lf 335911)) (node (lf 5436416071) (lf 117653516173366) (lf 5436416071) (lf 5436416071)) (node (lf 16040902830) (lf 846761398985261082) (lf 16040902830) (lf 16040902830))) (node (node (lf 1187857) (lf 98964972798004) (lf 990895282181341206) (lf 1187857)) (node (lf 26941189349391) (lf 126454441230414) (lf 26941189349391) (lf 26941189349391)) (node (lf 14027432137) (lf 981886981670387770) (lf 14027432137) (lf 14027432137)) (node (lf 1711436586065756220) (lf 124809335144496) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 963857191810515078) (lf 126450683117573) (lf 7231970441589584003104) (lf 963857191810515078)) (node (lf 9002857885867424759972) (lf 954857687324721196) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108004270019068054) (lf 981901273710936148) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3522861) (lf 7231790286609372577804) (lf 3522861) (lf 3522861))) (node (node (lf 105014031999119) (lf 116553870131228) (lf 990896383974686776) (lf 105014031999119)) (node (lf 69823216705583) (lf 95665028628526) (lf 69823216705583) (lf 69823216705583)) (node (lf 1108016365720846534) (lf 1022431474018287628) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3244383) (lf 6936642382528994508814) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 548871) (lf 3506547) (lf 6936714440123032567822) (lf 548871)) (node (lf 2886000675) (lf 981896874993221660) (lf 2886000675) (lf 2886000675)) (node (lf 12416589985) (lf 963869282075787316) (lf 12416589985) (lf 12416589985)) (node (lf 909387) (lf 124809334865934) (lf 909387) (lf 909387))) (node (node (lf 1006739467) (lf 10603839495) (lf 7010609506107596963860) (lf 1006739467)) (node (lf 3959775267) (lf 95668115832878) (lf 3959775267) (lf 3959775267)) (node (lf 13758980291) (lf 119854284357686) (lf 13758980291) (lf 13758980291)) (node (lf 2023651) (lf 1022421579755667488) (lf 2023651) (lf 2023651))) (node (node (lf 14027202705) (lf 963872583764852794) (lf 7674638252865355120666) (lf 14027202705)) (node (lf 1450033) (lf 10604118116) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 954875279644983372) (lf 14698569923) (lf 14698569923)) (node (lf 3195149) (lf 1022435875286089788) (lf 3195149) (lf 3195149))) (node (node (lf 14563942553) (lf 102265185058844) (lf 6936768495413189017636) (lf 14563942553)) (node (lf 3825639449) (lf 810743598760230958) (lf 3825639449) (lf 3825639449)) (node (lf 121510733439131) (lf 117655261184086) (lf 121510733439131) (lf 121510733439131)) (node (lf 3162431) (lf 6789122472035066576908) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1335443) (lf 3359103) (lf 990896381156114446) (lf 1335443)) (node (lf 95119098552483) (lf 1035944469373550620) (lf 95119098552483) (lf 95119098552483)) (node (lf 55531042086981) (lf 98963563511860) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859755) (lf 1022424877485293588) (lf 1859755) (lf 1859755))) (node (node (lf 42333143932939) (lf 10604306558) (lf 6493974572352735019030) (lf 42333143932939)) (node (lf 26941055082509) (lf 117658348077110) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323589) (lf 918836585276473402) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389566549) (lf 1022420480512458788) (lf 8389566549) (lf 8389566549))) (node (node (lf 29139004497941) (lf 116553870327815) (lf 6936714450018637217824) (lf 29139004497941)) (node (lf 3959873587) (lf 8043591158634331406380) (lf 3959873587) (lf 3959873587)) (node (lf 134704738771093) (lf 112158642667596) (lf 134704738771093) (lf 134704738771093)) (node (lf 3211543) (lf 1022435875957178438) (lf 3211543) (lf 3211543))) (node (node (lf 120409073868939) (lf 981879282806915100) (lf 7674692302657953431590) (lf 120409073868939)) (node (lf 103916399583387) (lf 837765195719196718) (lf 103916399583387) (lf 103916399583387)) (node (lf 192420575363150) (lf 126452159529060) (lf 192420575363150) (lf 192420575363150)) (node (lf 3342663) (lf 6936768482219049484300) (lf 3342663) (lf 3342663)))) (node (node (node (lf 319495) (lf 8925921308) (lf 6493947549655459119124) (lf 319495)) (node (lf 127004935774371) (lf 7517011996) (lf 127004935774371) (lf 127004935774371)) (node (lf 98531217821732469624815622) (lf 102262098051126) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906480301) (lf 1022425977131155478) (lf 15906480301) (lf 15906480301))) (node (node (lf 43433863553039) (lf 954858787440328750) (lf 6936768487716607623190) (lf 43433863553039)) (node (lf 103915728511117) (lf 102265185615930) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436465167) (lf 8486457139288823463994) (lf 5436465167) (lf 5436465167)) (node (lf 16577781975) (lf 1022435873809694758) (lf 16577781975) (lf 16577781975))) (node (node (lf 10256632912558071889926) (lf 116555749425159) (lf 7231916398394055458848) (lf 10256632912558071889926)) (node (lf 93091568025196665124454420) (lf 837764097147093036) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48934106488855) (lf 119855089664078) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227941) (lf 7674485122781442850828) (lf 3227941) (lf 3227941))) (node (node (lf 10478020867438799962132) (lf 837768490630152220) (lf 7674728336952530599984) (lf 10478020867438799962132)) (node (lf 68723570810925) (lf 8043744282121173909550) (lf 68723570810925) (lf 68723570810925)) (node (lf 811075) (lf 720652912837263372) (lf 811075) (lf 811075)) (node (lf 3211609) (lf 7969876222341210996748) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1187975) (lf 8321728519) (lf 990879888884105236) (lf 1187975)) (node (lf 3825606697) (lf 94568604008492) (lf 3825606697) (lf 3825606697)) (node (lf 5973286981) (lf 7516831798) (lf 5973286981) (lf 5973286981)) (node (lf 958563) (lf 1022425977399590938) (lf 958563) (lf 958563))) (node (node (lf 5435957263) (lf 98964972994612) (lf 7969876227838769135638) (lf 5435957263)) (node (lf 34637770711055) (lf 963886879093735508) (lf 34637770711055) (lf 34637770711055)) (node (lf 5839167571) (lf 102262903701562) (lf 5839167571) (lf 5839167571)) (node (lf 14093884496544902529086) (lf 882806688678707256) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3825410071) (lf 8926494820) (lf 7231979448788838760480) (lf 3825410071)) (node (lf 9002857885867424645268) (lf 963864886713696300) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1777753) (lf 981901275455766612) (lf 1777753) (lf 1777753)) (node (lf 3309873) (lf 5903633720499123699724) (lf 3309873) (lf 3309873))) (node (node (lf 855771900802187406) (lf 126450682740764) (lf 990906279579484216) (lf 855771900802187406)) (node (lf 12819325087) (lf 95665834033198) (lf 12819325087) (lf 12819325087)) (node (lf 9076870067985174806694) (lf 124809334849548) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3514795) (lf 990873291411587086) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286739) (lf 3408249) (lf 7305658328797149446158) (lf 286739)) (node (lf 11476983971) (lf 112158508154908) (lf 11476983971) (lf 11476983971)) (node (lf 855787295642878112) (lf 98964368638004) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 614443) (lf 1022405086275698708) (lf 614443) (lf 614443))) (node (node (lf 1812062219) (lf 117658348077063) (lf 990895282047123476) (lf 1812062219)) (node (lf 11611234467) (lf 918833290633904180) (lf 11611234467) (lf 11611234467)) (node (lf 14698504331) (lf 7517012022) (lf 14698504331) (lf 14698504331)) (node (lf 2056403) (lf 936836690067718176) (lf 2056403) (lf 2056403))) (node (node (lf 1812111379) (lf 102262098051077) (lf 990893083426488346) (lf 1812111379)) (node (lf 91882494582086001678942224) (lf 126454441410662) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 48933972369429) (lf 963882478765523020) (lf 48933972369429) (lf 48933972369429)) (node (lf 3211535) (lf 936853182742134846) (lf 3211535) (lf 3211535))) (node (node (lf 50031738724379) (lf 117658348077084) (lf 7674692301558441803812) (lf 50031738724379)) (node (lf 101716906541208) (lf 954858784151748654) (lf 101716906541208) (lf 101716906541208)) (node (lf 1126020867820175514) (lf 1035945570495938646) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3547567) (lf 7674566187574735667212) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3473791) (lf 990900779202691086) (lf 1089541)) (node (lf 6641602578041397330052) (lf 981902372551442460) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681115943860034904068) (lf 1035926878664048692) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9224444023323630321834) (lf 972858890016981012) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 81000833945388945089052676) (lf 837764097616855084) (lf 7674566193072293806102) (lf 81000833945388945089052676)) (node (lf 90673421238059478307651620) (lf 10604118070) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306960629957) (lf 918836587021303866) (lf 130306960629957) (lf 130306960629957)) (node (lf 7852433461) (lf 1022425978070679588) (lf 7852433461) (lf 7852433461))) (node (node (lf 83418980840614172431630340) (lf 117656804573262) (lf 990882088712699936) (lf 83418980840614172431630340)) (node (lf 12148170899) (lf 837764092583657516) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834406084) (lf 116555749425230) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3326231) (lf 120960238510160) (lf 3326231) (lf 3326231))) (node (node (lf 981886983952621706) (lf 94566456066076) (lf 990896382766727206) (lf 981886983952621706)) (node (lf 9224227824150620029082) (lf 918829988206706734) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1810649) (lf 8456732772) (lf 1810649) (lf 1810649)) (node (lf 3457359) (lf 6936804511016068513804) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1368199) (lf 5234720773) (lf 7674539170375017906196) (lf 1368199)) (node (lf 8486285992611741450374) (lf 126452159528988) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023060679) (lf 963882476215304246) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584211023) (lf 120956346195990) (lf 7584211023) (lf 7584211023))) (node (node (lf 9961593105863934074886) (lf 95666438012974) (lf 6936804516513626652694) (lf 9961593105863934074886)) (node (lf 130304812884109) (lf 981896879556739148) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535523156041) (lf 8043744288718243676218) (lf 44535523156041) (lf 44535523156041)) (node (lf 1024123) (lf 846773493613166640) (lf 1024123) (lf 1024123))) (node (node (lf 10256777044238822162438) (lf 117656804687958) (lf 6936804522011184791584) (lf 10256777044238822162438)) (node (lf 99517816152213) (lf 918828890439909420) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441748119) (lf 8322318414) (lf 119311441748119) (lf 119311441748119)) (node (lf 3162407) (lf 5682263784414951669772) (lf 3162407) (lf 3162407))) (node (node (lf 88521357615247) (lf 963869282075574300) (lf 990900781484392496) (lf 88521357615247)) (node (lf 12685107381) (lf 963865986091106350) (lf 12685107381) (lf 12685107381)) (node (lf 1859747) (lf 1022413881831981068) (lf 1859747) (lf 1859747)) (node (lf 3359067) (lf 990900779068473356) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1187973) (lf 94568603549703) (lf 990882087907393556) (lf 1187973)) (node (lf 11879653543) (lf 94568604221484) (lf 11879653543) (lf 11879653543)) (node (lf 729161) (lf 981901273039798326) (lf 729161) (lf 729161)) (node (lf 974931) (lf 120956614631450) (lf 974931) (lf 974931))) (node (node (lf 3288604689) (lf 5234933767) (lf 6493974574551758274586) (lf 3288604689)) (node (lf 97318524477583) (lf 116558836760660) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107619411) (lf 1035930177333149754) (lf 6107619411) (lf 6107619411)) (node (lf 3293443) (lf 972878681226281016) (lf 3293443) (lf 3293443))) (node (node (lf 5972893717) (lf 9060728932) (lf 990896382364074016) (lf 5972893717)) (node (lf 31339772698647) (lf 981879285223211052) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973385241) (lf 116556689080404) (lf 5973385241) (lf 5973385241)) (node (lf 3424567) (lf 7010438364923710062604) (lf 3424567) (lf 3424567))) (node (node (lf 1297054836503805968) (lf 918836583665713180) (lf 7969885255928744820796) (lf 1297054836503805968)) (node (lf 1564861) (lf 1035926877187260468) (lf 1564861) (lf 1564861)) (node (lf 925799) (lf 1022401787338113038) (lf 925799) (lf 925799)) (node (lf 3359083) (lf 6051252710184853962766) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 7305703364793423233038) (lf 1138821)) (node (lf 1351717) (lf 119852807864348) (lf 1351717) (lf 1351717)) (node (lf 13624713411) (lf 954862085371232308) (lf 13624713411) (lf 13624713411)) (node (lf 2056429) (lf 1022408384810631188) (lf 2056429) (lf 2056429))) (node (node (lf 13624254603) (lf 119857371734106) (lf 990899680093700116) (lf 13624254603)) (node (lf 12550791339) (lf 1035926880945750068) (lf 12550791339) (lf 12550791339)) (node (lf 12249124497688531386380) (lf 126452159529014) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1728691) (lf 1130522264463933472) (lf 1728691) (lf 1728691))) (node (node (lf 12013707411) (lf 112155421147141) (lf 990896381961420826) (lf 12013707411)) (node (lf 11879702697) (lf 10604232828) (lf 11879702697) (lf 11879702697)) (node (lf 12544308436063486623764) (lf 981896877409255500) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3326223) (lf 1022425980218163268) (lf 3326223) (lf 3326223))) (node (node (lf 10404369013426366930962) (lf 10604118044) (lf 6789194543922755797030) (lf 10404369013426366930962)) (node (lf 34638576050203) (lf 95665028251694) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853197) (lf 1035947767908565082) (lf 14832853197) (lf 14832853197)) (node (lf 3260741) (lf 6936714439023520940044) (lf 3260741) (lf 3260741)))) (node (node (node (lf 565253) (lf 126452897726469) (lf 6789077440436839301140) (lf 565253)) (node (lf 810742502202318980) (lf 117656066375708) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 918844288368394372) (lf 98964503232564) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7584194637) (lf 138003474448404) (lf 7584194637) (lf 7584194637))) (node (node (lf 112711552835723) (lf 981879285692973100) (lf 6494001593950499291158) (lf 112711552835723)) (node (lf 97318390292645) (lf 102265185222714) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132676) (lf 102261292908602) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1040503) (lf 124809335046180) (lf 1040503) (lf 1040503))) (node (node (lf 117110136283283) (lf 7516831749) (lf 7231871362397781671968) (lf 117110136283283)) (node (lf 1482805) (lf 94564711317548) (lf 1482805) (lf 1482805)) (node (lf 9003002017000365523092) (lf 117654455763022) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3490077) (lf 5460875833932270125068) (lf 3490077) (lf 3490077))) (node (node (lf 33537319477275) (lf 963865983540641820) (lf 7010609521500759752752) (lf 33537319477275)) (node (lf 1548349) (lf 981880382318821422) (lf 1548349) (lf 1548349)) (node (lf 1810593) (lf 8456732784) (lf 1810593) (lf 1810593)) (node (lf 3260753) (lf 990893082486964236) (lf 3260753) (lf 3260753)))) (node (node (node (lf 598023) (lf 117656804573212) (lf 6493974571253223391252) (lf 598023)) (node (lf 1384489) (lf 8456732700) (lf 1384489) (lf 1384489)) (node (lf 8486466154191170060422) (lf 112157702848566) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8523735119) (lf 1022408385213284378) (lf 8523735119) (lf 8523735119))) (node (node (lf 711647915559436422) (lf 98965106835508) (lf 7010609507207108591638) (lf 711647915559436422)) (node (lf 8707709976289488486540) (lf 112160790265932) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62127843418129) (lf 963872583160873018) (lf 62127843418129) (lf 62127843418129)) (node (lf 2056411) (lf 1022424879364341808) (lf 2056411) (lf 2056411))) (node (node (lf 711652314142883974) (lf 117656804900950) (lf 7674674284960909033504) (lf 711652314142883974)) (node (lf 134702591025317) (lf 94566322126892) (lf 134702591025317) (lf 134702591025317)) (node (lf 118211661586583) (lf 8456634446) (lf 118211661586583) (lf 118211661586583)) (node (lf 3309863) (lf 6493920523659648335884) (lf 3309863) (lf 3309863))) (node (node (lf 105014166282383) (lf 98964502642716) (lf 7674692312553558081592) (lf 105014166282383)) (node (lf 103916332548268) (lf 981880383795314734) (lf 103916332548268) (lf 103916332548268)) (node (lf 6912794663) (lf 1022420478901846028) (lf 6912794663) (lf 6912794663)) (node (lf 3490139) (lf 5903624714399380570126) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1253521) (lf 95668115193863) (lf 7010555462912068419604) (lf 1253521)) (node (lf 12416589993) (lf 918829992099020846) (lf 12416589993) (lf 12416589993)) (node (lf 14027399365) (lf 116556688949302) (lf 14027399365) (lf 14027399365)) (node (lf 679987) (lf 1022408385615937568) (lf 679987) (lf 679987))) (node (node (lf 10805715087) (lf 9060515894) (lf 7674566195271317061658) (lf 10805715087)) (node (lf 131403384938639) (lf 117658348290134) (lf 131403384938639) (lf 131403384938639)) (node (lf 6107586579) (lf 963882476215320652) (lf 6107586579) (lf 6107586579)) (node (lf 3383707) (lf 855787289937690684) (lf 3383707) (lf 3383707))) (node (node (lf 10268893333) (lf 8926511216) (lf 990899680899006496) (lf 10268893333)) (node (lf 93696104730989123407855638) (lf 1035922479812231212) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564384921) (lf 116556689178708) (lf 14564384921) (lf 14564384921)) (node (lf 3309881) (lf 6493947545257412608012) (lf 3309881) (lf 3309881))) (node (node (lf 158331889188880) (lf 981886979388424220) (lf 7969876249829001691198) (lf 158331889188880)) (node (lf 1564849) (lf 837768491972378676) (lf 1564849) (lf 1564849)) (node (lf 827433) (lf 1022413881966198798) (lf 827433) (lf 827433)) (node (lf 3285391) (lf 6936696425724523053070) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 90119) (lf 3359091) (lf 7969714093854136991758) (lf 90119)) (node (lf 1335331) (lf 102263037575196) (lf 990906280384790596) (lf 1335331)) (node (lf 12685025441) (lf 8043699249423435006004) (lf 12685025441) (lf 12685025441)) (node (lf 893003) (lf 1022425976594284558) (lf 893003) (lf 893003))) (node (node (lf 1646761) (lf 10604290102) (lf 7674674278363839266836) (lf 1646761)) (node (lf 3959791659) (lf 95668115636270) (lf 3959791659) (lf 3959791659)) (node (lf 5302231115) (lf 117656066375734) (lf 5302231115) (lf 5302231115)) (node (lf 2007251) (lf 846764697520144416) (lf 2007251) (lf 2007251))) (node (node (lf 14026940557) (lf 102263507501114) (lf 7010510430214329516058) (lf 14026940557)) (node (lf 8781505959783715651726) (lf 119857371643994) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14698602707) (lf 954875277900152908) (lf 14698602707) (lf 14698602707)) (node (lf 3293449) (lf 936852083230507068) (lf 3293449) (lf 3293449))) (node (node (lf 12416393365) (lf 95668115193884) (lf 990906277968871456) (lf 12416393365)) (node (lf 3825655849) (lf 6862999539014284247086) (lf 3825655849) (lf 3825655849)) (node (lf 6107586587) (lf 981902374833176662) (lf 6107586587) (lf 6107586587)) (node (lf 3506491) (lf 990876589812301836) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1204363) (lf 3473789) (lf 7674692289463813898254) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 8456355868) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1613893) (lf 981883683135504436) (lf 1613893) (lf 1613893)) (node (lf 1958091) (lf 846758100450377748) (lf 1958091) (lf 1958091))) (node (node (lf 13624369291) (lf 10604306556) (lf 7010456384819777716246) (lf 13624369291)) (node (lf 26941055131661) (lf 112160789856310) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713566560397) (lf 918836583800078394) (lf 112713566560397) (lf 112713566560397)) (node (lf 958549) (lf 1022413883442593828) (lf 958549) (lf 958549))) (node (node (lf 14161240211) (lf 112159112429644) (lf 6125057710773940551712) (lf 14161240211)) (node (lf 1466419) (lf 783720901618548780) (lf 1466419) (lf 1466419)) (node (lf 134705007239381) (lf 1035940071998275660) (lf 134705007239381) (lf 134705007239381)) (node (lf 3293461) (lf 124809335308356) (lf 3293461) (lf 3293461))) (node (node (lf 120407194820747) (lf 94563234840604) (lf 7674674288259443916838) (lf 120407194820747)) (node (lf 94905178124557991190806554) (lf 8043618181331607306286) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8523571287) (lf 119855089844314) (lf 8523571287) (lf 8523571287)) (node (lf 3227975) (lf 7010510422517748121612) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1105927) (lf 95666571690012) (lf 5903651739295679725588) (lf 1105927)) (node (lf 88859811120682653817520134) (lf 119855089664028) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 56630687948871) (lf 981886979388424246) (lf 56630687948871) (lf 56630687948871)) (node (lf 8389501005) (lf 1022418280549646358) (lf 8389501005) (lf 8389501005))) (node (node (lf 918828891447050372) (lf 95666437537838) (lf 7674593214670058078230) (lf 918828891447050372)) (node (lf 103915728511141) (lf 1035930179480633402) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854109071898083468) (lf 7896161328929044070458) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523800631) (lf 1022424878693253158) (lf 8523800631) (lf 8523800631))) (node (node (lf 954862087049461892) (lf 116557158842452) (lf 6789194540624220913696) (lf 954862087049461892)) (node (lf 33538661720085) (lf 837764095402262572) (lf 33538661720085) (lf 33538661720085)) (node (lf 5973401671) (lf 119853479051342) (lf 5973401671) (lf 5973401671)) (node (lf 3326241) (lf 6789041407241773760524) (lf 3326241) (lf 3326241))) (node (node (lf 33537319477269) (lf 95665833492508) (lf 990895283926171696) (lf 33537319477269)) (node (lf 68723570860077) (lf 954858785225736238) (lf 68723570860077) (lf 68723570860077)) (node (lf 120960776274080) (lf 1022398488668962828) (lf 120960776274080) (lf 120960776274080)) (node (lf 3490133) (lf 990895281510252556) (lf 3490133) (lf 3490133)))) (node (node (node (lf 598041) (lf 9060614172) (lf 7305631310497920057364) (lf 598041)) (node (lf 3288670245) (lf 94568603828268) (lf 3288670245) (lf 3288670245)) (node (lf 5973286983) (lf 119852807864374) (lf 5973286983) (lf 5973286983)) (node (lf 7583965233) (lf 1022420479841370138) (lf 7583965233) (lf 7583965233))) (node (node (lf 1140973581) (lf 1035926879268028468) (lf 7674701301061115166742) (lf 1140973581)) (node (lf 34637904994343) (lf 10604118094) (lf 34637904994343) (lf 34637904994343)) (node (lf 14027432081) (lf 981886981804605498) (lf 14027432081) (lf 14027432081)) (node (lf 1711436586065690684) (lf 138003474677808) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1253401) (lf 126452763508836) (lf 7674692299359418548256) (lf 1253401)) (node (lf 9002857885867424759956) (lf 954857687458938924) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076770979996205891734) (lf 8486484175180238897236) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3178801) (lf 7674512144379207122956) (lf 3178801) (lf 3178801))) (node (node (lf 7010483411371519295630) (lf 117653515976732) (lf 7674728341350577111096) (lf 7010483411371519295630)) (node (lf 69823216672815) (lf 95665833934894) (lf 69823216672815) (lf 69823216672815)) (node (lf 1108016365720846502) (lf 972854491970469900) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3277151) (lf 7010429358823966933006) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 155659) (lf 3539315) (lf 6494001589552452780046) (lf 155659)) (node (lf 11208532131) (lf 112156897542172) (lf 11208532131) (lf 11208532131)) (node (lf 1515697) (lf 981883680853704756) (lf 1515697) (lf 1515697)) (node (lf 909355) (lf 675621314609987604) (lf 909355) (lf 909355))) (node (node (lf 1812045835) (lf 10604306510) (lf 7231970434992514236436) (lf 1812045835)) (node (lf 3959775243) (lf 95668115849262) (lf 3959775243) (lf 3959775243)) (node (lf 14698520779) (lf 119855089664054) (lf 14698520779) (lf 14698520779)) (node (lf 2023635) (lf 882793494539173920) (lf 2023635) (lf 2023635))) (node (node (lf 7674638256168252850316) (lf 963872583899070522) (lf 990888685379911706) (lf 7674638256168252850316)) (node (lf 62125695688749) (lf 10604216420) (lf 62125695688749) (lf 62125695688749)) (node (lf 14698569875) (lf 8043744298613848326220) (lf 14698569875) (lf 14698569875)) (node (lf 3244301) (lf 120958896332860) (lf 3244301) (lf 3244301))) (node (node (lf 14564139161) (lf 112160789856284) (lf 7674638258362913259556) (lf 14564139161)) (node (lf 11511025036863824265240) (lf 810743598894448686) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 121510733373595) (lf 117656066490454) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244351) (lf 6936696424625011425292) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1597587) (lf 3383707) (lf 7305793436785970806798) (lf 1597587)) (node (lf 99517145063587) (lf 116555749425180) (lf 99517145063587) (lf 99517145063587)) (node (lf 97926090784102505085681668) (lf 98964368818228) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2056395) (lf 891794096724164628) (lf 2056395) (lf 2056395))) (node (node (lf 42333143965709) (lf 783720902088310828) (lf 6789122477532624715798) (lf 42333143965709)) (node (lf 33538393350157) (lf 119857371365430) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912724033677) (lf 8486421110491804434490) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389566517) (lf 1022421580024102948) (lf 8389566517) (lf 8389566517))) (node (node (lf 46732801187861) (lf 117653516173317) (lf 7010501426313609642016) (lf 46732801187861)) (node (lf 3691405347) (lf 810742498443296812) (lf 3691405347) (lf 3691405347)) (node (lf 134705007206597) (lf 112158642765900) (lf 134705007206597) (lf 134705007206597)) (node (lf 3227927) (lf 124809335324742) (lf 3227927) (lf 3227927))) (node (node (lf 837756402512576650) (lf 1035922479140667420) (lf 7969840207837843128358) (lf 837756402512576650)) (node (lf 105015911276699) (lf 837765196524503086) (lf 105015911276699) (lf 105015911276699)) (node (lf 192422991315030) (lf 126452293746788) (lf 192422991315030) (lf 192422991315030)) (node (lf 3375437) (lf 7010555458514021908492) (lf 3375437) (lf 3375437)))) (node (node (node (lf 581639) (lf 9060139036) (lf 6789095454835348815892) (lf 581639)) (node (lf 127005338443943) (lf 8322318364) (lf 127005338443943) (lf 127005338443943)) (node (lf 98531217821735768226848774) (lf 102262903357494) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15906472108) (lf 1022431474689376278) (lf 15906472108) (lf 15906472108))) (node (node (lf 9961448974183116652550) (lf 981880385204600878) (lf 7231916392896497319958) (lf 9961448974183116652550)) (node (lf 103915460010125) (lf 112160789872716) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302181903) (lf 954865383100809274) (lf 5302181903) (lf 5302181903)) (node (lf 16577773782) (lf 124809335062566) (lf 16577773782) (lf 16577773782))) (node (node (lf 10256777027746147745798) (lf 981902375437156438) (lf 7674638256163890004000) (lf 10256777027746147745798)) (node (lf 101716973740197) (lf 918828888695078956) (lf 101716973740197) (lf 101716973740197)) (node (lf 5839052823) (lf 119855223881806) (lf 5839052823) (lf 5839052823)) (node (lf 3260709) (lf 7969633027961332547596) (lf 3260709) (lf 3260709))) (node (node (lf 10478020867438799962124) (lf 918833285130780700) (lf 7969876242132420296752) (lf 10478020867438799962124)) (node (lf 68723570810909) (lf 963865984480493614) (lf 68723570810909) (lf 68723570810909)) (node (lf 811043) (lf 1022405085738827788) (lf 811043) (lf 811043)) (node (lf 3227993) (lf 990899679556829196) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1253511) (lf 8455946245) (lf 6789140490831622602772) (lf 1253511)) (node (lf 401449) (lf 1035922482899238956) (lf 401449) (lf 401449)) (node (lf 598085) (lf 8322138166) (lf 598085) (lf 598085)) (node (lf 958547) (lf 1022431474957811738) (lf 958547) (lf 958547))) (node (node (lf 2214731789) (lf 102263507337270) (lf 7969930271034297679894) (lf 2214731789)) (node (lf 97318524510375) (lf 981901277603250260) (lf 97318524510375) (lf 97318524510375)) (node (lf 6107603027) (lf 102263037919290) (lf 6107603027) (lf 6107603027)) (node (lf 3162371) (lf 1022424879901212728) (lf 3162371) (lf 3162371))) (node (node (lf 5972893719) (lf 9060712548) (lf 7305766425083811184672) (lf 5972893719)) (node (lf 34638441930803) (lf 981879283478380588) (lf 34638441930803) (lf 34638441930803)) (node (lf 5973401685) (lf 1035944469373681748) (lf 5973401685) (lf 5973401685)) (node (lf 3424565) (lf 6124994649384040972300) (lf 3424565) (lf 3424565))) (node (node (lf 855771900802154638) (lf 7516635164) (lf 7674701321951836094524) (lf 855771900802154638)) (node (lf 12819226783) (lf 95665968250926) (lf 12819226783) (lf 12819226783)) (node (lf 7584145509) (lf 138003474382860) (lf 7584145509) (lf 7584145509)) (node (lf 3424613) (lf 6124994650483552600078) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548883) (lf 3424633) (lf 7969741115451901263886) (lf 548883)) (node (lf 12013854883) (lf 112158642372636) (lf 12013854883) (lf 12013854883)) (node (lf 1597507) (lf 954862083760619572) (lf 1597507) (lf 1597507)) (node (lf 109412288176133264657432618) (lf 738671709393289236) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9597722763) (lf 117658348478550) (lf 7674701299961603538964) (lf 9597722763)) (node (lf 12550774955) (lf 98966650339380) (lf 12550774955) (lf 12550774955)) (node (lf 1679437) (lf 8322318390) (lf 1679437) (lf 1679437)) (node (lf 2056371) (lf 1022431475360464928) (lf 2056371) (lf 2056371))) (node (node (lf 1812127763) (lf 102263507779642) (lf 7674692296060883664922) (lf 1812127763)) (node (lf 11216124826914795094032) (lf 126454441427046) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 46734814781461) (lf 963882478899740748) (lf 46734814781461) (lf 46734814781461)) (node (lf 3244303) (lf 1022431477373730878) (lf 3244303) (lf 3244303))) (node (node (lf 50031738707987) (lf 119857371365404) (lf 990895283120865316) (lf 50031738707987)) (node (lf 1531963) (lf 963865983540707374) (lf 1531963) (lf 1531963)) (node (lf 9224362949183415074970) (lf 117656066588758) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178821) (lf 7969714092754625363980) (lf 3178821) (lf 3178821)))) (node (node (node (lf 106501) (lf 3539327) (lf 990906276760911886) (lf 106501)) (node (lf 774711505958748292) (lf 117654455762972) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 117111747289283) (lf 1035926878798266420) (lf 117111747289283) (lf 117111747289283)) (node (lf 1941613) (lf 1022435872601735188) (lf 1941613) (lf 1941613))) (node (node (lf 81000834017446539126980612) (lf 94566926106668) (lf 7969714098252183502870) (lf 81000834017446539126980612)) (node (lf 90673421238059478307651596) (lf 10604216374) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121509793800333) (lf 954865381221711930) (lf 121509793800333) (lf 121509793800333)) (node (lf 16443416757) (lf 1022431475628900388) (lf 16443416757) (lf 16443416757))) (node (node (lf 83418980840616371656237060) (lf 119855693643854) (lf 6494001599448057430048) (lf 83418980840616371656237060)) (node (lf 12550824099) (lf 94563234922540) (lf 12550824099) (lf 12550824099)) (node (lf 8117540287063797563540) (lf 116556554731598) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3162395) (lf 124809335406672) (lf 3162395) (lf 3162395))) (node (node (lf 981886983751221386) (lf 95661135872028) (lf 6936804530807277813808) (lf 981886983751221386)) (node (lf 9224227824150619963546) (lf 918829989012013102) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832836769) (lf 126452159610982) (lf 14832836769) (lf 14832836769)) (node (lf 3178833) (lf 7231952416195958210572) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1630343) (lf 8926117916) (lf 990876590349172756) (lf 1630343)) (node (lf 1035920284480454790) (lf 126452293746716) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 127008023044291) (lf 981896874993221686) (lf 127008023044291) (lf 127008023044291)) (node (lf 7584210991) (lf 124809334931478) (lf 7584210991) (lf 7584210991))) (node (node (lf 96216999387275) (lf 98964972421172) (lf 7674674279463350894614) (lf 96216999387275)) (node (lf 6936768500368374268044) (lf 1035940075085283404) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62127843434573) (lf 963872581550260282) (lf 62127843434573) (lf 62127843434573)) (node (lf 1040507) (lf 1022420481317765168) (lf 1040507) (lf 1040507))) (node (node (lf 118207768879251) (lf 1035945571099918422) (lf 7010591498306157215776) (lf 118207768879251)) (node (lf 103916265447589) (lf 963864884029276204) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415303) (lf 8456536142) (lf 135804250415303) (lf 135804250415303)) (node (lf 3211559) (lf 5903624713299868942348) (lf 3211559) (lf 3211559))) (node (node (lf 105014166282395) (lf 981883680853491740) (lf 7969930285327948841008) (lf 105014166282395)) (node (lf 12685107373) (lf 963865986225324078) (lf 12685107373) (lf 12685107373)) (node (lf 6778560549) (lf 828739303894351884) (lf 6778560549) (lf 6778560549)) (node (lf 3391835) (lf 7969930265536739541004) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1253509) (lf 94568604295212) (lf 6494001592850987663380) (lf 1253509)) (node (lf 12416524455) (lf 810743601041932334) (lf 12416524455) (lf 12416524455)) (node (lf 13490512069) (lf 116554944118838) (lf 13490512069) (lf 13490512069)) (node (lf 974899) (lf 124809334964250) (lf 974899) (lf 974899))) (node (node (lf 5436088337) (lf 116557158711350) (lf 6789122479731647971354) (lf 5436088337)) (node (lf 105015240155279) (lf 116558836777044) (lf 105015240155279) (lf 105015240155279)) (node (lf 5839151171) (lf 102262903799866) (lf 5839151171) (lf 5839151171)) (node (lf 3326211) (lf 1022435875017654328) (lf 3326211) (lf 3326211))) (node (node (lf 3825475609) (lf 126452159528965) (lf 7305793446681575456800) (lf 3825475609)) (node (lf 34638307680295) (lf 94565517000748) (lf 34638307680295) (lf 34638307680295)) (node (lf 12691760790363645214744) (lf 1035944470044786772) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3178809) (lf 990874390789013516) (lf 3178809) (lf 3178809))) (node (node (lf 1297054836503805968) (lf 102259816349724) (lf 990900782289698876) (lf 1297054836503805968)) (node (lf 12819308721) (lf 98963563135028) (lf 12819308721) (lf 12819308721)) (node (lf 843817) (lf 1022405085873045518) (lf 843817) (lf 843817)) (node (lf 3391851) (lf 6125039686479826386958) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 7674638246268285353998) (lf 1204357)) (node (lf 29140078338083) (lf 6711525404) (lf 29140078338083) (lf 29140078338083)) (node (lf 14161584323) (lf 963869283820683316) (lf 14161584323) (lf 14161584323)) (node (lf 1941707) (lf 792714904921833492) (lf 1941707) (lf 1941707))) (node (node (lf 10403045515) (lf 126454441230343) (lf 990900779605344276) (lf 10403045515)) (node (lf 11745452171) (lf 98966650617908) (lf 11745452171) (lf 11745452171)) (node (lf 12249124496039062568972) (lf 126452293746742) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 9224480056518695862450) (lf 120957017284640) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14161191059) (lf 112159112151116) (lf 990899680496353306) (lf 14161191059)) (node (lf 11879702673) (lf 783720896786710572) (lf 11879702673) (lf 11879702673)) (node (lf 12544308434414017740820) (lf 1035940071327170636) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3178773) (lf 1022431477776384068) (lf 3178773) (lf 3178773))) (node (node (lf 10404369013426366930954) (lf 10604216348) (lf 6936768496512700645414) (lf 10404369013426366930954)) (node (lf 94905178124558541550665770) (lf 95665833558062) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 121510733455565) (lf 119854284439642) (lf 121510733455565) (lf 121510733455565)) (node (lf 3293509) (lf 7231862344203410636812) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1155205) (lf 10604290076) (lf 6936651393026784149524) (lf 1155205)) (node (lf 1368103) (lf 117656200593436) (lf 1368103) (lf 1368103)) (node (lf 954873085387358340) (lf 918836583665713206) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7584194605) (lf 1022401787874983958) (lf 7584194605) (lf 7584194605))) (node (node (lf 112711552868493) (lf 94567060504620) (lf 6789149499130388987926) (lf 112711552868493)) (node (lf 97318390292621) (lf 954865386187817018) (lf 97318390292621) (lf 97318390292621)) (node (lf 8117504253868195217548) (lf 1035930175722340410) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974935) (lf 1022413883576811558) (lf 974935) (lf 974935))) (node (node (lf 117110136316053) (lf 8926396494) (lf 7305658338692754096160) (lf 117110136316053)) (node (lf 31339638579221) (lf 1035922479140749356) (lf 31339638579221) (lf 31339638579221)) (node (lf 9003002018649834291348) (lf 1035945568885194830) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3178785) (lf 5903597691702104670220) (lf 3178785) (lf 3178785))) (node (node (lf 15944730714125) (lf 981880382318559260) (lf 7231970450385677025328) (lf 15944730714125)) (node (lf 33539064504365) (lf 95664223141934) (lf 33539064504365) (lf 33539064504365)) (node (lf 1777873) (lf 138001326563388) (lf 1777873) (lf 1777873)) (node (lf 3342673) (lf 7010609501709550452748) (lf 3342673) (lf 3342673)))) (node (node (node (lf 204817) (lf 119855693643804) (lf 6789122476433113088020) (lf 204817)) (node (lf 2751782949) (lf 783720903766032428) (lf 2751782949) (lf 2751782949)) (node (lf 1035945575395639430) (lf 112158508154934) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8523735087) (lf 1022413882771505178) (lf 8523735087) (lf 8523735087))) (node (node (lf 783705509597364358) (lf 954862085975212084) (lf 7305757412386998288406) (lf 783705509597364358)) (node (lf 8707709974640019669132) (lf 116558836432974) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12396576851988690042896) (lf 981886980059775034) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2056379) (lf 1022431476434206768) (lf 2056379) (lf 2056379))) (node (node (lf 7895918115861830975622) (lf 119855693725786) (lf 7969822190140798730272) (lf 7895918115861830975622)) (node (lf 134702591025301) (lf 94566456344620) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116066455) (lf 8456732750) (lf 135804116066455) (lf 135804116066455)) (node (lf 3244331) (lf 6789068428839538032652) (lf 3244331) (lf 3244331))) (node (node (lf 87421577519247) (lf 102258474139676) (lf 7969840217733447778360) (lf 87421577519247)) (node (lf 1564735) (lf 981880384600621102) (lf 1564735) (lf 1564735)) (node (lf 108203214782563297027211302) (lf 1022421578413490188) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3539291) (lf 6124985643284297842702) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1384593) (lf 95668115922990) (lf 7674638249566820237332) (lf 1384593)) (node (lf 828759099802173604) (lf 95668115456046) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14564270277) (lf 981902372551442486) (lf 14564270277) (lf 14564270277)) (node (lf 111830139851395718072385586) (lf 792721501991600160) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11879456911) (lf 8926396470) (lf 7969714100451206758426) (lf 11879456911)) (node (lf 131404458745999) (lf 117658348388438) (lf 131404458745999) (lf 131404458745999)) (node (lf 14430150867) (lf 981896874993238092) (lf 14430150867) (lf 14430150867)) (node (lf 3178761) (lf 882808887701962812) (lf 3178761) (lf 3178761))) (node (node (lf 10805780631) (lf 8456634375) (lf 7674737335355692335136) (lf 10805780631)) (node (lf 93696104703966975552176150) (lf 1035922480751755308) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14564368585) (lf 116556689277012) (lf 14564368585) (lf 14564368585)) (node (lf 3359035) (lf 6789095450437302304780) (lf 3359035) (lf 3359035))) (node (node (lf 1297054836503805968) (lf 102261292744732) (lf 990910678028714046) (lf 1297054836503805968)) (node (lf 1564833) (lf 8043618184630142189620) (lf 1564833) (lf 1564833)) (node (lf 925769) (lf 1022418280012775438) (lf 925769) (lf 925769)) (node (lf 3408241) (lf 7010483402019495477262) (lf 3408241) (lf 3408241)))))))
set_option maxRecDepth 524288 in
private def p34422 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfc06240c9807e03220a2c04102890576029815c829301040a445eb8ba217aa2f4c5d10bd1179e2e885e68bcb17442f24235808608d211ec043047908e602182388477010c11d443d808a10f221dc045087511060228440887f011421f4443808a110a1d9c6df07650ed636f83b4876f1b7c1db43b98dbe0ee2910c6d524414cae36a932aa4271b7490952ad80aa4ab2377c6ef0035108e22e85d308461a7a285c62d05460a8434f85098a12142c01953338c5a18ac05492a2a663467c8db837521994cbe210845a8147028c06e532d95d216ac57f46458c8a088c15a532b8db21b5c6d5532980ae158a993d17d0bae44d2992c4ff0a754c8e7e59099038a45d2990c47b08fe109298fc1b9038a3e1a833d0691fba132c833516fa2de3ffc2659170a63b008c01281b0a47b1b5491e528387ca197c3bfc6d525051bf637e877ea6371aac32086e38daa1b8a3b1c8030ec54c660df8e58a43b43d482e81bf1f151b9636a86e4a1e70a2c90e4f89a1e63e240df905aa5071b8c376d2830dd91ed640187b4a62f3e047c781bf21f13e060dc81c51f0148f691e877e8aa7154c34f531586761a7a989c6db05160f841cf5301a60201aa988c2f105ee0eea05cc06b260202e23f8c8030fe11c0e408870300d54c3e3df81f70f261d1a986c4e112eb25d403552e380d64b8c112530b8fde206441242f38302022212ac2f304a94c262ac81eea60f1f2c395c81b0e554bbe0c592ee9013208c404867ea60b07dc97ad2f50e5d4c0e3e68721903a1c82980c70d0e014bfe3a181fea5fb1db43f4871aa5f7044c0a752f98306057297bc3e7175d4bae62792eb19491dd640c877490172064405867e8f9f20443e7471390361c4a97ac8110e854b6e97a92db1b0d4bd62d385ab1a994bce1f08ca48f731ee4386c81d0e194bc60c692ef82120222976c3e325d70f945cf52e9878e0f0c45852e782160222972c5a70b5234f23e0c7c10a394b8e3a587008e0b01ac38287d0a5c301ac271897592ea1c0a96fc7cf12eb20443dd474d90221d324b8c97112ea022296ec101011106d60c78088836706d401381b2a5b716a46a1453f8a0e108c22c45378a6e1a1c29f52d98846106c29a52d7821a022291dc6db032a48ea3c4c7950f114a3618d83028fe7200c3f9482d8db60f8c94646ed905a1dfc33bc6d70dda19dc1cf52d5a45a207a969c30d06054b4695186348f6720bc3d952cf81fe0372966c689066e14d421b8032a59702c4216849ea59342640e39174a427123c280859f0b2d484636f92110772484c19b833925551cde40d8736a58f1d14962c70500d5484636f863305420a8c908477b90221dea3bec7e90ef94af62bc92bc8dfb1bf43b047f98ff2185a953c6df0d3a0cdc19c92a70b314b0e286803290431b7c2c9869d07751be637c8820a583135c33452bf8dbe0a741f583b6a57b13fc2b252bb8d121a7429c52b98ada14e23eac82f0fa948a636f81ad092a48a495bc6df054606b41dc52b5824206c2959c12102c91416281850500654a8636f92a0a5271b7c9494569861a19a22b1c5690d1e158a958c65f0dae1b1c1f386ec8dc31b5c3709291255f1b5c36186590dd9177e2e585dea55b17442ea82548feb1bf43fa86168dd31ba43eec617103e20bc3fa46fb8df61f723ebc8230fad4aae24a92a6a553029c0d592a7892600ca248c491091a00ca952c02f03614a8e2e985d500654a861f683baa53f4a6c94ec8270f63200c3d8529b8c7e135c24380b10939496e326925aa533194c94bc6d70dd94a5614e8306a52706a490d5291a50620b2947c6170fb6200c3fc528d865a0e7a945c28b065a0e9a944c63b250f1b5437052858faa4a0e417881ea503094c3318256a4ff0154129866324891c163fe8704a4fb106c22d436d808609cc107823886c70d8c344836ca4f7015413a82f304a5030601f82cd018149e60b88115026207e493bc721103a1d020cfc5070b2506760cf800f033949d607781f4823b047c08e869ea4e70cc41d9527188f213a2937c6910d3a1582934d269230211948c2526d84de09c48a3526b88ea11cc8c2526988ce11c48bf52678082061c04445e18ba2178431a5265841e08da931c27504e60b628bbd17708ca118c8bc5177a2fe11ac8bb52619d26119474b525f88d211bc8bb525d88ee11e425e525b8dbe0a5c31a525984de09ac894525780aa09dc044525582360502929c26d071d494608d81870281493e1679248a49b046c1ad8140a4974924061864d05b1492601f80c08e9720743a5524584e64912923c3f9081a100c8de524580aa083c12b524380aa09d412c52418026001c000806b08921bfc3d1c81b0f4548fe2728088a47b1bf440f86e8a4770e9433e858aa47348e4374881f0dfa1dfc403839f0c2619fa91cc6050c1219fc1cf880b10321e0a91bc1a9246b0fb491352338232051a918c1a3034e00ca917c5070dba1664249845aa45b20bc3bf522b8dae0cb436383a7243e1bb2914c69d0b31483e9078598a44f1b7c14b83d7076d0ae632582b8a44b032c0f6522386620daa910c6af0c920f34371521f90621e064118780857302c415c521d86560e7a3dbc71310361eda90dc5070b311fde30b883110461fda90cc6a30c8e1b8a90bc32d07494856417882ca427165c34e83b8a423165c907c50d0a1e00ca906c42108bd) (ReplayFast.packedGroup 6 0x54400b8448a82b11c407b930ca827141c2b254118d6e141429d540f8c064a5aa06c1170299502e07580e9229d502604a80d0a80f03dc0768ff8a39f11c423591cea80b00e401e803b20e53fa601c803d1fd1500e79685dd1d9950063c98734a7ff14242b2535b8d5e4d6a9fec6910d3a1592879c47721e54fee1048224a7f30b2411b53f787a24fd632486e6a7e706240a453f1852e0eda9f7c3390771058e0bf8162a7db03f407053eb8e421cb29f4c09903614f9e3b7834aa7cb04bc1a553e38d461b929f0c3d127bf1ab498853dd8c864eea9edc7110e494f6614e83baa7af122424f53d5864e0ee23dcc0f309c61ee405b53d38d6e1a7a9e8c12b07020d9a9e7c12f14b54f361e18800a7970f5c9bb53c98d5a1b929e3c3c9078627629e2c29305b94f0e1498306a7830a4c31a53bf84460d225a8c64716a14ef6320864916ed4eee21685d88a170cc42859272a7730eac34f47c38f8620c29dbc50b07714ed61e48a5aa7671b3434f53b1812e00ca9d7c649250d306e35786ad18354eb632f8beaa73b0fac9ce53ab8d464a1a9a8c6af26a14ea694386411b3d4e461969390a74f15bc28d53a58c524da29d1c17d02b92d463248b50a7431b342f3539f85460eda9cec29d26d14e6e1e781658d5e1b92091c1652566048c1da53998e0e207a9cbc6790fdd4b1e96381f4a72b106c29d53938d4649329c8c32918014e3e31982dca71b0cb41d0538b8306058a9c4d38918720f0467b5389879e0f24600538784ee0962597cb2f079e0f2c5c04b2f98720f4459752d1835a06ac1d892d0a70b020421e538389fe14e29c0c4370a694dfe1988366a6fb0b4431a537b82fe0572303c607250d4de6276851aa6ef0a5c1d9537586621a7a19fc7c50fd2202c28e833f0da54dce32086ab250d4dc614b9368a6df026c924536d84620b6291dc48f24754dae414873d039d4da61ea9272a6cf0fac99e53658f2a1eea9b1c02906754d8641886f9250d4d7e2808534a5234a44371535d8cc617929adc12f079e147c37193598f8e20a29abc64f0c694d5620d8458a6a713fc29a40d7853e035c1835351879e1b8a9a7c6ad24994d3621787a100d54d2e04f80daa69304849a3c18102b94d16017845aa6870c1c184829b04ad4d063b68700a67f061c0a0533d853a0eca99dc09f01c54ce608e8140a66f1c043b68316a623192437152fb8de21c52977c72b0ded4b3604f80dca51704840d7431f863e0c74044459f8b3e49e62808590a49b191c943524b8202038291dc59d0b211ba636a828b07921ba291cc32306420222917c12102b948ae380876d0631485e2838590a41f03fc07050f3883611727c0c5250b0520be37786f690470ce496640b9806e02e240ec6d52471206e244923a903306e493c48178dba483a408c03f2495203e02b922e901b0f8c91548078dbe4c42401c1c71f01200636d90f28ffb012c97d425580aa09523fdc27d25dd1fe61f0928a8fdb061c92643a38db60e8a098c039026108ae01d822a844f00ec1134229807608a2112c03b044910c601e8430885f00f42174433807a10ca05bc037016d02ce01b80b2816b00dc05a4151809605420a7c04b029d0556025815482a7012c0a9414d8096053209ac0390269033e02480ce81a7012406940d18092034206ac04901a909160268244848f01341234243809a090a09bc039026d10d601e8434849301341244133807204ca3e4c6db242d112e027844a889b013c2264449809e1122228c04f08a1113e027844e8f87208c3e14707905e1c1a3dec82f0f911bce3fe86f28f3b1ff43ce475b8ffa1d6a3a7c7fd0e9d1c463fe87108ed71ff43b547198ffa1c623d4c7fd0f791e9e3fe87a88f3720443cd475990221d62397c8110e5d1c8e40887228f2b20443d347738f2a1dca3b2c7950ec91f1e3f687c68e7b1fb439e47ef90061fe23f5c80310011fa640c88168edf20643b747c590321f123f0c8190fdd1e4e3c987ea8f431e4c3d047d38f261f4a3dfc7930f7d1eb63c987ac8edb1fa43b6475d8fd21d723a8c7e90ea11bc640e86f08f3320743cc46ef90361bba3c6c81b0fc11d7e40d878c8eab206c3aa467f901e19fa384c80d0cfd1c1e403867e8c2f1fec30b42918ebe0a42035c70900d51c06383806a8dff1c0403546f78dfe01aa00dc6f700351bce379801a8deb1bd400d46f18de2006a99ac42d0c861ac424f80ab05be08742ec439f8db60e7a1d3c6db074d0e8636d83a0874b1b6c1d246e78daa1b9a90cc6d52431162e36c858a8bb317242ec532f80ae4cba051c05101454c862e99320a5f3014c97c52cf80a24b3a29fc0570a7d49fe139927ea503015494040c1820a030293ec05724f94ace02992b2a4371b7490d419f8dba067a939c6df24e549961399264a4a30104928525580824952129c05504a5095e02a825684b7015412d445d80ae117222fc05708bd116e02b845a88b3015c22c520d80ae483212cc05504b108de02182368b2b1b742ca45938dba164a1ddc6df0775166636e85988b231b742c845978dba165a063c03f018d030e01f80c28437175410d44258ba610920a3c041028d050e0208142828301040a040df80a2037a071c05101c517b62e885eca4670104919415f80a6057a0b0c05302c10596029816482c7014c0b140e180a2038206dc05101b5037602880dc818b)) (q (ReplayFast.packedGroup 6 0x107c220545988c202043cb9459092e030aacec54d029d566e08a834502610aee15680b685670acc30482baab330134380877d071d4c0e09993030aed565e1348373071d565601580dea8470624a11559384be082411455918f4e4b140028448ab1f03d4a7f42f181420bc406f527783ee49dc099535588ee4d52ac6c03d08da4b12ac5c47d095614c421d4f55812a033a401c8031eaa06f47b0556daada07240de8dcaab130fc40d85587813e4a8a714ce291d523bac1a38e24ab0b03a470455838cce3a5aac0c5292ab955fe70a81751d3555f62fa8d6eaaf71774608557982d255de089814caaeb174461585f51859005600a8224aae70d1c9fd557182f205c471b556fa58a1c94099556d9cce06ec6ee556b9dd607246ec5569808600fc16f55679dd606f4731556581de558e04780b2aac31754a0c555f81f203ac704555d82fa04640a14e29aaba38a41a08e18aabb0d0c1a28eacaab7020c1198148aab312c4061555784d609947525555807a00ec759555388e611bc78f52e384124b8aaa8d551038e06f470855519c5206e4733554f81de03dc6f2543b8e4250ea508ca110be2283aaa6c40f05b1552e29884b7088154fea9f8ddd038a38a2a9fc1c72a7d5526333922aaa8f008c03680c29a631a3434c85611c2a3a5c7498e9b2a2234c2aa2c35b29ed550e02680491bf5550604b80dea4c7498c12b553f8392371a75fc26f04ca3afaa9ece91037239aaa9dce97037239ba3c2c7ef0f0a0e92a9ccf372a6f199c7724d938ba2362c2fc8d92aa2f1744a8b553582d605c472994e71c6d34c626485471a6154ce0c281489a1334242f88d06aa63053c983d3070aed54be08d8146aa2f545ca96c5f50bf2292aa95cc2d186717c461954e782fa539aa94c713019d53de2ea94f6aa4f3bec3688f3aaa4b009c06155239cc6396c1a28e10aa43175c748551f82d6053aa8ec04f00963932a8dc0c3004e0502a8cc68d0d3217442e9845b0acd545e2e88a5394a617c452655158ba2175412b55138c2a162aa88ce910a323a6a425c5d30a4a10fa424c2e90629211e424884b0111211642288470111543e255950d88fa10f2a85c3751c8153ce02094f2aa13061c0a454f5a9ea274aa83c781074154166f681c51c75540e7508ded038a06ec71d94c71ced540612b8302a9ff1c0ca6c54fda6820c4aa7dc36d060553e60d381a3254553de13d8238a8bf05c4132945ea9eb3a0c73d83451c2953ce08d8099254553c629493f2a9df194c35e92968e0b1c142bb54ed8c32188418354eb8f4e1f42a74c217067550e60c19438a9cf04640a054e58306156423d8582a9c7106c21f405b801a016c02e94e18aee10cca6fc79d0fa153762f18256a9b715742af869ea9b31d0c0fe54d784ee095aa6ac11902fa0582a69c20f046953460829248a99f0db42f354cd866e0a841d954cb8c9a0b7aa64c1ad273d531e0c4925483e3014c02881f0a98b0fb4a5fc1a9254e52fa961c63305424b0c2c854c3a97a0ee2a60c48f0b3a1652a5fc1a9297a0eea953c69d254d52f631982a10546205a4ddc9bb138952ee3639296a9731b3428554b78ba21b349e9c4ff27a552d6942858aa94700b4129548f80fa05724ddc9bb13914a9e2cc8495254d270e2838560937b08c4a4c49bb938e18eca4789bb138e528c42288470dbe16ac2d489bd137e261c2839293035218cc3158495254e0eec34f83df0d9a1b844e1548fa91e52d44df85a9137552d64e38653294618ec943881f242a4a5c1ef8689296a26f4a598986a96b16ac4dd54b3a52606a431983baa96306a41da54af8f1220dc94b54ad891e486aa55d2970c1e0e7aa54c76f0fd2202c1a585150da5529e36685e4a94b0ca438354a38d46271aa50c5650eea052c1be549f850e0e7aa4ec2d905be0c8c061549b8c761b9aa4cc33124460d940c38142a92f18ec9d55495a42a4a5a402c7651009524e17082dd04620a64019549187921b9aa47c6c7136d523635783c30dc5522e31d86af250d142e36f850aa9131ab49435487805a009c0ab93fea90b0d141125483889252063d6871c85370a6ca3fc25128fb198c181547b8a5251baa3cd4630ded51de28c9475822604d2263c6190c4e130225fc4c70c3e12faa39c4bb095218d2987c0f7261e137aa38c33705420ee2a37c185028551b6236834528b20894a35c7510f3d51a617e93c0a8cf177412252ff81ee4bfaa32c18104ee0e52a31c72b0299518601b80f30ded517e07780370096044c37f872128bb0714099545b822a06e409947358f5a1cd2a2cc519083210ba18ac7010eda0c52a23d4470e91515e0a680150485167e247859ea8ab1a043478538a78319349e0545382424be2a28c4690e05513e1c88414896712cc274544d82ea044c2a68150a89712bc083802b018551260928099075606daa23c75504895116092869ea88700bc22c5441822604caa1fc213047150f61398252a87704c400780b2a87315640b054378236050aa1ac115037e04caa19c15b006550c604c80c2a85f02940d8542d848e1d543a447278ea21c9aa15c3750412091aa14c70d0e29509e09893eb029d509604680d2a84714a40a15421812e03ec06e46778db619cc3f78785106a19da339c6730cf6507e94b941da43e0e7aa0dc09b020e030aa0cc2790471505e13d8236802f4b1403587310f5a) (ReplayFast.packedGroup 6 0x4922b1bc02d219a57ec8e295e720f658dc129963b01e6039c8e1901b2bde0bec0c591bd06e646dab1dc04b08ea00e408e9639ac3a1bdab1bd0cd2663467c9988379248d57762ed85dd2bb958c623a8039023a0444017808101ca040c07e94512ade3eb480d870f2887576c046849701690b86866804b2bf64714af3907b288647042a682e12c624522b1ad1c30b76471ab19c4af018558c6afd95d3238958be7d6962dabe2471a170d1c508ea009c0e2962905c23eb48e38483010257c2a21d0cd2bf6471423a95e720f6510c23b91bf0a32152cb165603886a0cf42eb9602ac5b15dc3e5961d8e561ff2a21d0cd009657ec8e284752bce41ec01c811d004a007ca21854105c24524b0e8731258a0394044818b2c4b1b448db561dabce1ff483d42e18072047401781b9038a442c7d691c705c2586c382560581da406aafdd5e720f600e408e8111005e58148a49625238211ecafd91c301ee11ccb0e959f219a012c37b872b2c5753740a7561dabf6470c2399605229258948e0847b2bce41ec01c811d005e116407b85592b724332afdd625238211ec012801f005e587408095fb01115876b0296252382579c8a4901b01d20124017802720f658a423d811d238e58ac23791bf0a4a5872b15c039258d5896b1285bf238558a60e28fad238e589e0839558ac4b0474af3907b007258148a480f728a25362b11c08f2bad579e83d8173236e05c4af356218e7e07dab0fc45923810e0e1c18582a9cb0e0ca72561d895610eaa0dc1070962506c408561b8a32576c25b91be85c3039407b94310962470a16bc2d70c420b82acfc0250242442c0dc81bf22923eb40bf959eac3300e408e80270242442c0df8fad2b56030c80d849701da4d32b0bc5192c2b58148e2561381ee06e40b881110a3249dab08c519238a16cc8e3560fa38a58262ac8458abf715f422c55e580fa0e52a08c027004a007c0169410ab8f03cc8e14ed98962471a2f1c7350899047608e8271236d0476135918d005a097411c825d005a09948cf825704d64634012801f004e0474282851100ca044476b8ed9067a04f41a7907b0bc604d48e087290fa6571c1c191c4ab8f5794866806900ca35862a68576823b57ec19e811d23825794866825d005a00bcae3826b04ca46348cf835b04ae094c940907b0bb61b3411b9609238a58443268d612c1d5846af290cd023a4704afd833d005a571c135918d04ba09948cf825325020d6c83d82570bb61b3411b9609238a0a4c16e95e5219a0194088802f1dae3b64ace872d238e1c84a3994772c1f11048df560d87f24f0cb05c1d528415826149806900ca01840c7858308fe46fc20c960905ba582c0fe914907f2080ca1093c2ac171cfc3d1854f08995826152806500c20b4c7d696052292581e0e281ff28761d02b02c5b7238d35862a685190c023582b00cfad096e471aafdc11d2bf5537ea6f8576abf7579486691c104ba57e48e2806500c204441ca818b229207f439f872b2b3957e60c783948f7b11343de8432ab8f0974132919f04ae4a042f254dd8a82116208ed5fb023a41ecafc95e6823b09740168ed71db2061c08e83952b8e53748cf55f9abf657e48e2825d004e009400f802d1dae3b64b00850904ca467c12b86cd0d3e09ac19a960384724632b00d5e5219a0194030825d03fa1d043909443010a11dc1ca91bf067a51daaffd1c32bfb11e422c55fbabf20974afd8395010a510c34386812bca1592afdc6870d023b5c76c834f04d64632afcd5e5219a0194030825d0222009400f818f08f602242c182050a824524a8f95f7a5ea07f2afac1bf2ba957ce0df8fad020657c625b80c2abdb57b47d655e584ba09c48db81812bc957be012801f08fa4b9aaf6c4972bd7040c06155e5abca0e52af4c0fd01b9579619e811920f60484885811104e246dcaf295e788224522af2c06500c206e4af1c1310e423e02af0c4970932577e0618facabbb095c8cf55db8a22146421d91beabb3106c23b843aabaf03cc24c80b4aba71b44ae955d5811e02d2ae9c411236d57462328448a60b05ac982814eab931df43994f818e8207fa1c1d5c90b8645242bf85790b0214448e385290b663e042cd85a120f6470c8df80f708d657447d68383219a55dc88581b9022a49daabbc12102c10e0e8a4811324ee06e488594310226012c01c914900fe574c09a833d03fa1cfc3a1872b0e0655dc1c18395236d574e390874103f9573e04b95ceaba311ac24c81c5141a4c3c2d28a0aab9f03ec06155cd8a9e1122ae5c11903ca057aae4c5c3229215e42c0817102d641ec866811902c122b62808592915322b44548088ab8f098c12f91b706b64632ae2c0991021570e08d9422a8a3013ca2855c1803e009404455bf84260ceaadec01d004602221aec11d02850d3e1ae834f0d3d56ee23284c909bd50ee386943aab73012c96355b7883a10f29a6c04f08324d321afc34f047105160a2835106be1a7aadac359267d516e0b8945aab670d64928409b8136027431a4009807207fc3a087430e421c0c0048132ab63133406855af85da033aa69c27329a556b626580d0aadf00e4ab755ab83b25082ad4c4190bba112aad3c1e3269556960468499016d568e4c889970b522682ad0c0fb2491567e01f810301111ef63cc87a48aa31afc27686a70da6204c3de8550883f))) (q (q (ReplayFast.packedGroup 6 0x491c1bc81549f03001413d918d04ee467c03f8087004e00bc399872d0ea21e647c091bf0bae578421a95930a220cf4a994f818a5610fa124c04b000a01fc08e8111004e11cc124814f0e621cac0ab94612c5e46fa76cc2c30c690926239800500fe0474088802701e603b47d6901b2492573c1528497029e1ccc39687510f3209248cf8273231a471caf891bf0bae10c43cac019044d092608880ed203603cc7d68133229250840a787330eba07748de8379000a01fc043811d005e550417182490bb6116c3ca413589925742099c04b023a05ac09a910b023641ec01c8133238603dc2399638826704d4885811b20f605ac08880272c52547c396872102661444b0891bf000a021c017944d087504d60b5804b0222547c398872b0e7e04d40b581f88f3b082412147958bba47020abc03d08d64b1209ac00500fe047401381bb1f5a471cb1680c3237e12c401e91c301ee11cc9624005823a04440178135023243340258157229205ac00291c31db2406c074879d238a4d340838fad006e3e048e0854f2a3e1cc496284630f2a46fa7c0c157229204d408d910b000a470c3ce91c5269a041c7d681bb1f023b6480d8119219a044401794dd01d24c123cecf8102ae452476c901b01d200148e18135023243340b5804b023a0444017879d2382471cac591bf2b1a1cc4b15479d82ae452476c901b01d204d408c90cd02d6012c08e81112b3a1cc4ac6879d237d3e060ab91491db2406c0748005238604d408c90cd02d6012c08e811108f2120423e91c1238a46fcace958d0e613b6600291c302023e047d68ed92b9d3e0609a8119219a055c8a4816b0236442c07781bb1f0207da9a6c025003e062424080889f031e748df803d026a04648668157229205ac025811d0e861d14381958d08c247140c495c08f3b00148e18135005e1e56ac591c6800b055c8a481350232433408d910b023a009c239821f1f5a1e7401e91bf000a03ecb1640058f3a001409a847302ae452407b811b221600b480d8f8123820b8426587170f2a57742254f818f3a00f48df8135005e11dc7c0843b0a62471a7c0c79d007a46fc08e81350236442c08c90cd02ae4524239821f2c011e7609a847302ae452407b8119219a05ac025811d29fd1c4623d808885c30254ad6421f837600dc07b816b2b71055eae99614826b04740888027004a007c83d80392bce57ec8e2847505c2048488581571f0205fc09a91c3021657bc04491bf08f214648e0804f269a55bc24b81bf2bbd04d61708f8102fe57ec8e2907b026a14648df821f009e01248e0901b08ee03f4ae0421f804e41ec170812122163e04afd91c5026a14648df91c72be6055c23a95e70072047401786ff0e1a087c04081032bb63eb424b95d4843f41ec088802705c204848858f812bf6471409a8519237e471caf995e708ea04740ab8039258a1c94098833d0dfe1c3437b87550e2605fc012801f005a0224af884771f5a470404780b3054a08d48c68345043e46dcad6901b03b2036c171946728ca467a09acf8102ae0b84090910b2bf6471423a95e720f600e408e8111004e00b4388959f037e02047d691c72bd656acaf88497203646fc02492c50dfe1c943cc960302691c461708f8102fe055cafd91c508ea579c83d811d0222009c012801f2ade04cc0278049000e003439291c120361c443ce80fd011211dc8df95d72bda10ba7c0c15705c2048488595fb238a11d4af3907b023a45240dc8f81237e14640044f818242442c0dc811124ee048488581b908ea00e408e8f8108ee4704998c04f258d3e068e38121221606e401795db2c36125c7d6808f016a1c347c0415781ca0b84afd91c5004a007caff82e12662055c8e082e12bf6471423a907b004e00b423e91bf0832510c7d694590f465834aee844cac1b57ec8e281572c0b151c8e0544381ca03bc07391492036076406e5331a38603dc07980ed266245220abc0e505c2009ca21815702b6570423c91c301ba5812ae3c5110a3246fc8e384772bb2586c25595c71f59510e07282e12bf64714012801f288646fc23b95ff81120604b12544385c2048488595fb238a41ec01794432292584caff544385c203940bf95c108f2470c07980ed26633eb4ad5901a85c357ec8e295e720f6044486682e1266246fc28c854b02661ca43e984750aed4cc617090cd2bf64714af3907b0222510c99891492c1a04ccb0e871eac1b11d4b1b9443009658c4b065637809600e408e847d238603dc9635631a38e11d401c811d005e576cb0d849709563eb48e180ef28c251443d1870f0f7602d427180130bea1132b06d1c708ea012c01c811d005e470423b961b1f5a03bc9635443805e15042a691c108ee1162998c02726623eb4081962ca6634cc48e0847705c2433402595fb238a11d4af3907b00720474088802f0da246dc0c595c101ca03f437f956f20361c34a21544d8956471a998c2e1219a012cafd91c508ea579c83d811d0222009c017963126625134396872b0e4204cc8e395f11f5a51848e1847d0956576a998d07b2bce57ec8e290cd00960b84b1884750072047401695dd2c6e3eb4998901b2c1a470c26580ed089e58ee3d6806aac1b009cb195331a19a4cc483d95e72bf64714866804b05c258c42228027005a4a0412b825305f617948de86910d1e0dcc09491b72c1a) (ReplayFast.packedGroup 6 0x29c04c84c2ac730b74ae78300ac6f13bc2c5563585ba573c9e1563380a601440f74821904218cc2ca53cfa79e30eab18c5a51b3158be18192cf06154be693792f90ad558b631f82b6ac5700bc21f56298db213bc4045625a97a4a9c1dd561f853a0fc41dd47db8912185c3f787890fb6206ab0ec099018d586e198961b0236488ca0b8366ac370cc4a4c8237010609ec0a18366a6db0a549b656198cc6179ab0bc29d24e5530e0d494c282bf04640af56158c1e4a5a955c69d066a4aac2cc450f8b2616542879613892a00cab08c50d09261642b07c48f24b548fe273923eac0b0f241e389a8a8e35814a3847858db61e123b0cccf145e06546b442b98c861724111828307961fd43b082b8ac1b141c91d54198c9a532ca0c82dcac0b00a401681b0ac0700a414a949c9f3b02c41e58f9ca91b0f34141830f244219143b2c76510554a469489296a79b523496a93cca93f0cac1df949eaafb17e4abe400982e20022a36c26928d9005e0258016a76f1b7c9db52d18dbe4b42411c69d10451fde36b87f6abf718ecafd55f38c7657ca9bac46d26e949de0b89276828b061c0a252c385464b0aac8c04f2b2150560bc94148847015c21154af8d8e52baae8c4712ba110be23a842ea6f31ab49bc559782d6565a2a8c56f0aa1521e03b9486a74704649d146738c1619ca40cc03910314abe19692aea977194ca5d54eb82de53aaadcc1732b714b9e02992e6ab3705ccacd42e181da0b8215dc0f1057556b607695acab6303b4ad855a988de56a2acec16f2b39569607695a4aae7097cab9553582f254d2a2ec17128b951de0b79476a8cf0994a33548584d25212259c107096557860c195e0a88b11f4a225411827a50421afc27b06bd572e0be95caa7f7097c9fd556583765592a12c0e728494fe613c93f8a81703b4a05540781f2501a5a8c63b16a14ef631d93bc8ffb05a43fe425584ea09523fcc6db0ff11fb602087ecac0303ac18b95290ecd26e64dd89b8ab43025cad055ff830a50da178c0ff05e1538e23b94e2aa8303ecaa0484b88fe212a997c479265d49fe107927ea4fb11dc93e526580864992a57c3e3295e20b2957c28707c60e7a3fbc5cb0fee4abaafdd3612975513619a944cabe74a44a5d55ef838a420aaf6c6030c12507a0dac27d0369579e13c8234abc3156c0b055df88e203e437b546b820e032221ac46f0bae030c9248497054a10d4a3595d6a9d7153408b81508893151c22494eb0aed11262a384c90891577636685ea802f005cac880030e620542aedc04b02de1c0aaebc2650bae082411355d3899a0352ae8c4cd09bd10be138817b0e05003601e879b0e06003421755c7820a09223dbc7b709bd56e61a28136ab3f041c2589430ab17186431482d8aab31dac3a254ff8202037aa72c0a7014a18d2a6fc4ab0a4a5762a6ec1072c6551660c4835ca89b0ccc0195445895a10f2a1ec20f2879205e40b81ab00655106323848909354b9e0bf92e6a6eb537c217534d8dbe4dd2982c48709354c0e2e985d10d321a342b091c188f2116a8dfcb0115d6169458443098a6e14d435b925486030c243148300a36f0a4c18d94ed05b9467e41387f10bb146362e9843ea19b03f49664f818d021a441b34999830a050ca1b811f0b2d1c8e1e083a08707040c124c099249104ce145880c823b11ac20c84c92b9900660b49440800b00140438083003215049a680192c0a00642a09304803300141c191c5288a26648df944d0706471400c91c11f02092409990cd023241ec01c812122160014043811d005e463498195c72bb6125c8e384b71f5a57d438787230e06566c02691b704ee467a981c999237e51341c191c5003247047c082490266433408c907b02224c0aa26c133219a046483d81212216001403f8027037e58ba4ccc99907064714002944584f658924ccc383238a00144cc82772c492666002827f231a175c09990cd288a056c08c907b0242442c208914903722662a22c02f000a021c00c961e870700641c191c0a83700bcb044f81826643340028087005e11d4b07438382665394866401988d2092409990cd023241ec090910b000a01fc0138383233e09cc00c81b9037e45248e38fad2be6506c8df91c32c2e586200cc133219a046483d80050706467c13b91b704e646341a282490242442c08e959b0e3e1c943d1874f1f02113c22480190be208a27c0c04f000a01fc01384cf1f010e0e027800500fe009c1c18f81a0363e0406e5443854a08ea7c0c2490266433408c907b00720484885811d03b245240dc91c7258e4524002807f004e03dc0778f8123850e0e2678133219a013c124811920f600e408e8383003211243d186f701d203b4b1a914887070e0c2ee844e870704cc8668121221602540278249023241ec01c800500fe047408880270f4a1e8c37886f7083203b407391bf238658cc7d642498266433408c907b0242442c002808300fe021c013806700be05d40b991c5236e09dca72919f238217741c1854102b6037480d8095099e0344a40844e826704cc00280870a82020c124934d87064712982c005005e021c22c5247824e5112124c1330a820014043802f0a9a587a0aac08d049104ce0aa81330b8a45227c0d5591f59092607380b482ab04cc8a480050222470c124806702d205b40b7907b236e471413b919f1f02)) (q (ReplayFast.packedGroup 6 0x1a7434394c12c1a5cd4b41964f0b5604ac1c0836717f95cd64868cd92d8a48c2b99cac10b562af2a2cd60d123327ec48ac5ab13ed1f861f38cf714061a9ca2c8cb1249a20943b7971b1802207c41387b10fe2191c48a89190dae1b04660865d090e1f8467556ad8a0e1b7436693b32d5a15823f0c7e90d4e172421693dd0fc217f42fd87f5093e1b4c1058091015e02c42ba870305215166b068cdb23df16ac66047c38f864e4284cc48709ae12748b881c923dd1f0e3e186a721325162b98c5f919d95c3631485e6ad2701f4b8654598d821a9c67b8cb1249a207c90a92970cba33023e1c7c3272333e48ffc5f919dd1f0e35387c3213317e4b828cec8f8758342ce86dd0d821a9c288891b19ee280c48b8ac919b6080cb4984ed0ade48ec2ea86050d0e1a74347939121320fec1f78367175a04acb8a87c32d0542668f8917523fe071ca2c90988dfb0f2c372c283061e0ada1cdc8310df2181c1cd86e4873f0a2c1e280b1061e0e7c37e962cad1f57b4948568b89de1812416c81f0c1e48b44165513870a04bc1e7968e8fbf1f7cb459512ae371a9cb8d53b38ba24ecaa53c663294d5cbe0e09682ae5b0e14b27549590621be49b9540fa522183c91e41fb8b9a173c0fd8e9ea47b48f41cf4605a81e18143059495250d5cae11f837aabe7194caf957298ede0d22b93c3c30ce517b6b2485ecae4b584401956838d4e5a0ab91c2e723615c8630887d52c6d5c7e03e8324ae3b0cc41b5811b293159d62079674a73317249cc9372ae370e1419483cf27c95c6619c81ab07695c5e029805103cd4f9e9f38824ae2b0f9cb6f5713878219cab56c3332556115c91853b38a0e4eca339c38507c60cb435e86db0f0619ccb565711855e1272b87c3c5255d58d618d9634ae1b056410096d8ae1700b40d741fb8de61d140fcc1f900be07eab59d6b30f915bce1e496f32dd920761e4881cae130f34948570783020582b82c6532bf5544e0ca9513074d5c0ea97814706720ed2b37c6db050e121cb37570183524a9ca59540f8daa20244058831104a503aa72d4e5036d19ee1e282870c7e19eab7fd21f29dd5bf604c95eaadf70cac1a6459583261652a0fc3e50cbe0a2ca0f47c18d4e13b42b787070f814a3e947967cad6f122cb5b56f98de61d12b7bc62905b9147641287c50a395bd64128833281f503c943438d8d4e15d41c686d2ac275844b098590ade7207c90a922d29555a863c083a4a507172cb5045df8cb2177a3ebc3c7050e192494146078fae1be43039636ade30cacb77c28b07495bb61e486e4add74ef4943441facb2107c2cc53d1a7a2593ab74c1a9033d5006a0085aeadcf1f14412924cadcb02c47e256cf8a0e1b742b281e12d9e486ab40c1b921254eee021804106d519de32e84870ced1f861c0842d0d4e1f843e293bb043a1b441b1812b0a41057e0be815e8fef19643fb53358f621fc42e486432d024cd2b71c4ef0cfd5b860d4961e8cff1b5c33f56df8cbe4a5ab6ec81f242a53bab6dc6530c764a42a4ad495103d1e0e3c196da8cff19cc33f880b0f125b6e41994aa8ce7184c33940a981b202a2b6cc1ef03d6027c06f56d7a9522092b4ad4e52d293de60e58f7896fb59242f24b7796ee17c45be54a58d825292b52d6a5029d5a0e2769682adab3e3c8b3849922c95b4e10782daada3172c32d848b0fdd1dce3b9882a8137026c06356cfa5565b36315869e903b0cb4356881cad9706a4a60467b8cf60e92b64c59d2d254aae19992aaad8f513434f481d89da20722a4c54910155b161289618ad87175c21856c1837e3e62b5fc42d26095af60d483b6ad770a741f883b6ad73121c3f756b78cc21fba40ec6cb10395ad60ca967cad6706e428e56b18c660b6a3adc2430eb61cc2b56c6c12d595abe509960d14755ab619494a8ad57137407786690c1a127228fc039007a147ab54c7bb0f3610c23a3c7930e8d1b262e586c88deb1d7437a5315805e00c498a56a789ae4c12b52c6f30e611f1e14382b68e13146c3e38708ad47141c34f56a18cb61fd2b4fc6cd265d5a762c586150745593e353964ea74f13b49d3569b800a06e40e2910b1f5a5a6604c81b6ad2f45940e2908e900b20143345695a48e06dab49d4c12c2248c2b48d07b2cb63d82b47d1e12a124252b46c1b922295a2e3c196898b1618444055687a22a54bc8455635852658e4b1a927f05b11b26364880aad0b1d4437a56838ade1472b40c2810fdd1f7e36d87d90fbe202c3c48613074d52a635394a8acff11fc21d52ff8e064bfab3ec4ef0916162ab3dc043007e0b5ab3cc63d0c72348a33dc67b0fdd1dc63b8873d03a159dead081ec856f02c432582b6818b0414062567586c659ce13c8236ace342547e381c522d559be32587eeacdb08c416f566b839645aab34c187286d599e14b833107b20ee252aca590bea2952960c655258152f6a5e92a7077112e66d885f11b6d129e25384b90c6959962779660acc744548b081bb1f795986244858aacbf026c061565da93a026416f565b820a0322b2cc41d0881594eb299148a54b00ac9525657883a10eab0bc3f12c2d595687a81c31f15594e7d681bb2215594603587bf09bd593e35f856f0da559368a990810372443ab25c5f92c7d592602b84570065591e947858aac8b041c12456438102037ab20c08108b558fe2fa8daeac7b) (q (ReplayFast.packedGroup 6 0xef4353882d065a0f8caf6840b07ea583428b83db10f234ac5c082870cee356a43cc6c10d4e20b432985f9295e0a1c5bc4517ac1a1b041de86a7105a0f8c196867f09d619ccaf687830a2221e460594ef106a20c444187b10f024e340c98c15033e07ac26b85b92466425c28b9304905b0cb41f195ed0dc620b4b474cc38ca652ba60fc6cd2c3128ee03f95e490fb0a1c329830f295e0f144e348098d9a11542b042bd857a0b2c31a460bac2a0e9a091c1230c1620242fc8da107c62804404c3e3065a1b043538da72de62912305c12307c60cb436b86c10d4e21f451d860b0ca653bc41987c50fd2202440984ed2c9e19fc40583850c26344c4ed481398425c4c51e480987c62802305c3e3065a1b5c36086a7183e30e46cb838509da593c40a8813101248543059296983f0f8c19686c10d4e5c9c60f84ed278e19fa51dc12310fa0f8c19686d70d821a9c51d8cc30ca617e4a7788330f8a293c6c784ed0cfe202c3098d13ae5e2032661c87d07c60cb436b86c10d4e365c58c897b12f22964276856f0cfe0f145c08a5f1a5636c4384c5c9085a1c2252fd23b2d921934343869d14bd30260f481eb07de550251dc3e30d4e5c1451d48a5865a1b5c4524a3b865a0f8c36086a7181218142768d131476191c1e4940e98131b04353923b09d6181252fc231052a55341b248a5a476530427581931016184c4064883a9322a8243ec6c110fa220c2fc8d550ca60f8ca7788310f0222942dc85bd106a1ec4b06832d0d822c3c52796791a46297c26b848707de12745f3941f03861fe252fd6792132348a452d60d033e485c0c9861f101a1fe41438b0f114a0fbc5f348a597ce58d45bc48839632356cb068d2b14b2080c1f186d70cba121c94b883510621e04b878b8111060fbc5f687f90326486c30f93351b61220e52c83e30cba4a5c41887812e1e2e044198775065a22045f6941f0ff2064c0de81c303da55047c84881863658d414984150c320c0c1c0972a90fb0f8c19686a710fa183c30186530cba48f41e48a2290fb0cb41f185410d821a9cb479297079220c437c924d2e0a5aba43dc3e32e1e527c4ed4879987219cc1e08a588f8728544d9863d09ae121c9609711255d04ce32f81328247048c9c884db0f8620fe2d487e18bf232f23e1c7c309b50a7e14f80d9060d1f0e2fc8cde865f173c19787068f8333942bac5a91985136e67183118b523302091c7c30fc25bd4188974318120f7cb8c94c9299a1b0428886d707ce048c57f88a5114e267c546856f00664e7499e814715420c9cb08812f0b6a38d43e0412387ce1b5c60483df0246532436086a70c76136c2da859d250e20943b787e90aea20fcb8d8a9909da15bcb27837306de3944405483f93125cb44ca4575a73a4dc453e8a831376031c52f856f07a25b9226dc63b07be5c64a6494cd0d4e136c2ba9287104a1dbcb8d888311025c922bac841107e5c9226dc3e707be5c649ce927310fe21ec9614311adea1f84b9e97310a0e0f7cb8c94c9299a0f9c18888a5114e2a340199613267a16d493784570bea2c52188c65307ce5cc4b0683df0d4e18ec18884db250e209c41287b10f6a1fac3b785f52e362a7454a8a770ece2a5a26dc3e70a0e0f7cb8c94c9299a26ec420883f267a00ccb0986910b6a17d42b0845713350c46b98960d2e325324353939d26e249cc53e887f137621f443d8879018e297c14092c3249a0f4405885bd0b6a16e44138f8f1f863f143b184db0aea0adc188958eadeb1f84b7a973f2e855d162fc8db4ae8717e46048b10ae831a1c91d573f8fc25bd4b9ed7312e7717e45885739aaba1592b99c5f914a15bd6b998c092de95cceb7a973187da3482b7aca012a2717e458754998fd21dd436086a7070a0ca42fc85f50da60df42b6814b0aca1b346d653d18d9a1592500c6a72e091f863f083df14024a4e4c0897d297e2c6a500c3df0a220f9c9498c09163226745458a01273a1674a898a9ea52758346908a01163134860d492930c660eda500c6a7133a2b64545924d273a209454f876f2e351f863f0897d130252f40d48b1a8fc31f845004c0987da06a410196332e3252fc0f5807702c12806500897b12f252f40d48b18940328044338865298a2672500c6c10d4e2804b8d877327352806500924d103e485494b97150cba304c5dbd39d17812806604939d176e5c5441886f926e634823f0d6cb11462c6436086a72dea5b2c4ce960d0b3a123c36086a70a221f143b7971b2452530491d961103561a1c34e93670fc20fec5008bd312b2307cb8a8817293220c411886f92dd52806b418a9f02564dfa3f0d611245253348f893cb102e0f4446047c38f864e443f097310fc24f4432983e707be5ccc10185f5140217e4b9bccbd2e6b16ac66b4a018d4e18ec94388270fd61ed43d88a012a5317e45d44a0194025cd42fc8ce9197a1d9e24384d725364b0424e826f015e02b4a538313088a1d9ca9484d0ae6b58cc4828caf28671b34b6292252462486c0f584952865489636685072c22115c2da8560940358cc42889f51372280436689f72d8a121c26b94a7088a115c268923124495cce2fc8ac4a7a358349e88cdd28b316ac66153d1a8b21674b08960d07ce0f7c353863b250e20943e2876f0fd217d4b8d923b0d0e1a74b9982032c665cd45d28b8727a25a0ab9ad23b0d1e) (ReplayFast.packedGroup 6 0x146cb2785cd1e7211bc2188389070e16fc2e187991e6a3a7c07b89730dfd220694396ed0c76296a2cac1970d4e048c360832d0db628fcb7683c9104a207c405922d0c2616543e4480d90261a9c3608123032e220436d832d2732368c35386c10246065c44086db065a4e644068a50910313bc2768d8890fb544c58c486d8bea2c5a3b9c7732e351c2e32a8766832f21b40cb863d0e161a9c09185f91b6a0f24b768827103e1ec43da87eb245a1f0c5f48d570caa1d9cb1f419790da065cb06812310f717e4692486d832e1c2c35381231b7a0f24b76881f245a1f0c58d8bef04060fbc6d9897d130217c4a198db890d3587406384952435219e990844308491f8e03e84e88e17048c26cd73314b50cbe96a87c2832f065c0918da903f717e46d141978a82204c19686c10d4e203409184ef134221bc43886db2732296c31d9287104a207c40587d5065e18442e696370332065c37886ef0e821f8c38587970b9a144410181f90b6207ec2d185b50b72125c74c8e950ae6136421880b51d1e12dc6e6482d87c22e3a409c1232e8a36f2406c19509de1b6cb768825103e5c8440547df962a17d458c47c3865a4c4a3c5d287249a1e0631d8d2c8e131a9c2fc87091a591c8e08994268cff18f49604673883610f2305c5a91449182631e8b528b130f8cb82424182de54c2091c3e30b12190c09182410b11145e2fc8a4e874f1adc29a853908722d72120c5a90bf23552091c3e30b12190c09185890482064c1e9837b8a02166c2c94241848216241bd83a707a717e46d043a7865a0f8ca77813310661dd428b86c10bf22f9c18d967b12de544c10183ef14be22021bec1c72089090609183e30b1253bc4188781106a1fac3d88241148e14042cd8a250b22123c3e1424187c653bc4188781065a5c3c5b98241074e0e84539859b04060fbc2cf88ad2c3a302a1bdc3e329de20c43c0887b07a61aa41f194ef10661dd419686c1070a0dec1be85f90c02293c41987e90da61dbc1e0941f069219fc1a586730a8a1ccc3fe43d38bf230ba120c59b2131048e1f185890c12048c32182410d4a1a9caa6424184820cf4152860b07c653bc41886530d820cb427787df2c5219fc436886907a6184c2e685cf0f1620340cc81970de509061f186c1065a20b4354832d07c653bc41887810d8220b43918a31070a09044094723832a1c8a409c3e329de20cc3ba832d0d820dec11f87e90fbe593c52a89c7183e204a416cc1d0fbe276a120c58510661fa43ba883107c61b041968133032a309c0cc8197146221b443483852c52593c2e6824082470f8c2c48517072e048c30586438d465c12305c5f91ae518261f1858929de20c432985170d820cb41cb86090d4e048c3ef968b2c52267c43688691366184c2e685cf040620340cc81970dde1cfc0fc8e8b07fa0fbc43e8e7e8c130f8ca7788310f02182435196052be518265b2970f146116263048a2f105a0f24a2386a30a2e0f8c360832d10ce21944d893c70b122714149831b0c8629143058a130c9a0b6416e8231017a14144ce85a10d6e080c1f78b79082a20cc1c0835b0fd24ae2321c51707c61b04511865d252e20cc452899c8b13190c5228a4d0b9219042c446438266064cb8a88350a02166c9098591142612143218a4c8b130cb436d9715026620d42c48832a81f191cb5c46098c1228ba321c5c90c86503a304c6091b4e330e2d48d5a8c1336c436083e3198620c43c08a592e1e2e044198d5b0cba145c3528609163222963ba83e3065a080c1f788a51101182636083e3198620c43c08a592e1e2e0441a87f11ab61974419859b0a2e0cb41cb8bed283e4e2445286088b13202c2c4940ea5734ae4369460ba49a18142c3881f242a48b43054a2f945e57941f186c1065a1a9cb459498abcb145c1cb8123145f35eca578a2eaa9b35cc51594af879220b2a4cc3e30d820cb43ef8a58a88f0f1c416540f8db6197c14587ee9b2f08c4b0142418d820dec1be86d3048205bcb524c158db60a1c31f87ee8fbf06543ef4c0ba2ea07247e547df8db61a9c27787de964b5a1411343a7865a0e9c3fc828716492d7609f80888c131adc280897912f61644456861f0c6612540c9949d074e087411886092c2636c408d86a50bb2109c29e478385260b62339c2091b2d145e1de86c1105a1e0c28b8673077a0f8c5ae865d252e20c43c0938d1816309a339c3bd105a0a1ca5786530ce52d7660a83db16b9145e36083bd0a2e20b41f1832d0b3614041de859303260e843c488371985302e1de92af07b6302c4d953358d9a49f2613cc27032a276a961c4ff0af2158c2b286810d9a49f429d45178a2e0ef4961882d1af6194ca57828707b62d92416c6c110594b0e28b83bd0d821e0c60e882d8d4620b23c1c6a90f0548ce1049447045142660c988ac9b2f1d743a882450be2089a3c1c3bd0d820f8c196867f0f061fa43ba876f0a2e0e141a586d306fa044c0b484750a8a54c2691c1952cc1344e0ca9688998753bc94b86738cba356a28bc3bd0d4e19dc1f186c1065a145c33983db2dc62dcc6d38287198519ce28b83bd0d4e0f8c360832d2dc61a9c33b8673184d302e1f1938d255e06545b94b79a9de220e52288798b52288a33bc6c11059145e35383bd07c61b04196867f0ce613b441685171b2e308432983db295e0a1c5b545178d82))))) (q (q (q (ReplayFast.packedGroup 6 0x2e5435e839b0d6e1a2432f949525624a5c1f28c4298f731cc631839b0d6e2aac5408c77a92a4ac2639c6b70d1231ec0918cd118e635ac4b78af498e71adc2d48d3698c74e74631812307361adc2fc8c7898c70e6c35b85f9199d317e63a85a918c5310e4b78c42982b33940918c8e9747048c64e4b9592de2e8c0918b9497b3048c6394bcf824631aa5e3c12318bd2efe1f3898a976b2b049ce8a8296c732c4b068cda969f197432f8ba096871a1c340856096230f145a14af1824627c2562c123156d2a1e1e883c713f1292e53f939d1579185614387c8855318541544a0f843a02ac1ed831b05ad2706a4a92968943137425080f10cd125be1ea8e8a8f8f18e421687c7269d23f62e483c7182a209c98d48d3821a13a23e3d29d2d4d179636a85c92d6e209c9b9439b87361adc63b85e5178e25bc3508d7502464ac466588310df22bc41f69371275e2d8a3b3c3e72e09179635b839b18ee35d4091939d19950e6e1cd881f242a1d9c58885e513821d9c2f288d111a62c4452586890d020f7c3e38ba907aa0ecca6683b50c520a8c54394bf03422f645be85a7179d17961cd881f242a2c4435e8a4b0cbe4ac494b83df07ca3124344868107aa0ecca6683b5156223f447d862905461794a5f81a12c924b9464449c1a9de2f923e3c7671aed0e6e1cd896f269e1f1c5a793e1141d1f1e4b786a116221f1cba08b6f27c229021cdc76716221af44b786a1158a2ed41cd8a4d1d1d0e6e4ff89c11482197c1f2839b2d152ed64b786a126e2599c1ef8193250e180c31d92971062181c6cf4ac592de2b14b3381a90d424a1c31d8b0c958b25bc5888767269e2b14b069737032e3a52562ccad141e1bb45da47c78b524ebc5ad4767a73a1d9c1f78ac48ecf2c446d087670b52337a3b3ca4b0d0e33bc4b78b110f8e0e04b278bbf1b420b8c91d8cf30c8e4d3c41387b10f6a1fac67a86530ece35c23e3ccf514962c444b786870c7636c441387b10ec61ed43f587c719be16a46c78db499d3064c67447c7958a18ec91d8cf30f8e27fc65e865305c61d9cb9a47c78406065c4f583c90f8e10541ed8b3d253631a23e3c30d06361f1c59e4cdf9cfe337a6d8c96f0d424a1a677c96f0d42205437c928919e92efe66b819719012c466778bbf07da2c421d8c3b125a2597411892a899d35994942934e977f2c44677896f0d424dc45bd93af103e1f5434483d5076a3a2c0c98da32cfa355a376c65f05160f941e486ed1499292e5df896f19d236c45254f35809e01342ef4e95949a27aa6d8cce91b613a3e943863b19d53a2e1f694b099d333a46d785f51b6533a64b78bbf0d4233a41f693712dd6207c90a92b1192617d464a4ce9961617d45864a4b9b5e33a435e865f07ca4a5c41886f9149a292a1cdc39b252d39fe0cb8c889ae70f541da4bbf977e35cc5f4409d813a16626b9cbbf1ae536d62d48cbc9ae327fc0cb89ea977f2efc6b88bbf273a36c62fa8cf49b4332f46c7c19718d1337e9ce8cde958b2b140cb8ab0977f2f8c6c78bd90b522efa6c7c96f0d0e48ec5da86a10c8e1b841ef88d311a22a1ca5f8ba91aef065c5cd4d73a73a33ba6b8cc93032e4e745634cf599d6065c64a496f8d6e35cc67a8b0f1b6a25bc4b686890d020fb41ea9369297e0ed4a668629054636840d085a71b1e36c45be85f51b5933d664b819719d933ce656819718b133be64c819719dd33c632a8657178533866b885f11aed33664f0923b13d133364fe819713d10aa6154849e997f027c9454c4b88f61172563cac7189633d2657c5010b361642625ccbf175616ac66c4bab99e233cc31d8bab07be33c467a8cf31cfe32bcafd8c4a995f1a8c6794bab99e63a2c5d58caf0af233343568e94995f1a8c67a8cf1250e209c3f582031d2a33346578e8f19c132beb06859b195e32fc90b85c7033e19fc3198627265e0c3418381df0ac53a5667a8cf1250e209c3d88e8f19c258346578cbf09ae4c142168ce89d1f16a465f4e8b99e633d474592b118953a2e35193609cff33c43298cf49b9b00a401681b685df09d410a82ef04a5364612f92e28e5f1cbc3ac94569b1302340674d25859a571a617c357185b0b1ca694c2788fe011402880ff036922b62cd88ad0b8e30760c2925481530a740544be7818e587415183b8971f009c03e81408893119c2244b79a4420f3411197291049027604e80c696cb11b4238944096bb1db41894b53a45a1f2258bd3012ac90cbe19786e294bf044cab74a5589121fba527c25f2465293635696ec945f11bcb6149db838a59aa4e3c0ed2ba1271607695d292e701bca4346c38dba4eca358c6b127b9177e36185de86bf084c1af48a5809a51e219fc6a9067d220601d95988f070c6c3c14813855a0d22406c5f11b651f8eb6c80ff03dd1e2e04287e28e1303d4b5543878bea17c46164197832e048c1c384ed0b2b366428fc5f91b210e1e35381230d820cb436d85950e121e2c412881f0f8a1fa4405922d0a3e20342b7964f0a360e241c3846f1102184c2dc85b50b7a3cc44098e989103184c28f8f390b7e170c79a8e9f102703dc4098871258d204e1e496b2901b1b6c19686a70d82048c3849399032e3642384c6db065a1b0409181970b2a366c2b787091b69165640686a702461b0419686db092e123c2ce8813273216542b78881104a1f143f4880b0a3e) (ReplayFast.packedGroup 6 0x245ca2685208d63089448d8917255614863618ac70be233aa279ccf70612166c667859d1962280c6008d5b104a1dbc60084f1ae363132110c12f1ab620a439e81d1015a02bc0e688250f8a209c3f886ad0c8e10b4358935b0a4209ac23a822109e213cc0bc882e937b0c6c16d430999f233042d58ac919b60c245b148ad8af25834a739255115a158c03e92708613067cb068507242e584448d8917137a15e484e92850a6a293418452858af2067cb0685072b6e021423b9255168614e284ec579033e58342839217044a5ab429a95b724fa11f42b181d30b8d26f667585071236245c6679659085a26f474a86cd0be22b1a4decccf14063004a97909c8a1b4a8c36e82250d3e143428089bd006548f69498cf886a30d44a5b471180ae1c426b9ca3b08291f6e1988d728f0f0784a2946eb8cbe19aa301c7870df60f143ed8d230dd6180a3edc287078a1b64691864b0cf21f6a919c6492e11484e32483d10dc54276097909ca19b07147df5099903e1f54b3048058c7a195c1878805056d3f0623c845c9d2b089436e862b092a5b1a745c6dd2d9a16623eec5c90c821f7498d4e7f903e1b9a3bfcc7b103d19ae3bf866b0ce25072335d2970cd61dfa6dac3c7255d36c61f194ba9b4318ec3714d9f8d8e52aa3c3c3c70c920a1c3c38829032a1b8c33883a49b230894a1e825304ee0d92150c33705420eea6c7d36b244135de24984249ae3051ca9793ee9ab7191c9a84cf5813200ca1cdc3d90735183e36e96a28c0719f4337860f0c0648f266cccd90dc533ce0f5809f03dd33be112804300820da2672c22506624eeca5c4cdf9582065c556439b844a0cc49dd839a99b34b541d24c719586065c55746b78d6e321a631cca1032e33da35bc19719b91796104942d27f5146e0268d9087631ffc37c939287370ec4b3342a980fe036a112c39b0bf2089428d85e51a5a1adc6be82a91ab92ed60cb8c909747065c6384b1587aa0ee21d8c3b126e117961cd85f9044a1adc6be85e51706328c0cb8cf926e20fb458d45e5844a0e6c2fc86b71afa2c545f782830bc92e56245928e8bcb08941cd85f90d6e35f458a8bef2e8236a428d86410bca357258ad39d141d293634386810afa05642b24a0f9946065c67c48cf99f6065c652451b873617e41128dbc8937075486642a9890e0e6c21684970c820cf435093730bf2318c41388250fe21ec43e286b1093e5afc10e80f30552126c2b685b50b86146c290932709e607140b895e28937121c112839b085a127c0558a5b2596089435b86870d0236645c1856507b60b5caae840f06c50aa611286b70d0e538cb2c844108864c845a18d9885235a5c7e0422589361a24467896f0736283c11285f919ed0896467868912de0e6c11285f918990896343839b172a233c344896f26e6207c90a882724761b5c19e85f92562293432e8cb104171ec43f886410b9210b4243940f0d62127c10582a90bfa0244112874d05212936467868912de3302507c123119e16145ca86bd07361724343923b17462c5452688270bf21ec43f8839b0c82233c343923b02462e542e48c6d18ba2e7432e842d090e59bc358849f141e2d025d1c123073617e46504a4da69e29344f04b158dae197c1f286ed05164a5c4f18cd9281e20d24e0c20303d518365d18ac68937126c091839b0bf22ad224dc39b09362c544678681138218349ce85f9159127061ef83e7110e2a941ea922926d25c64a66862916fa2ab42d58aa88c1b0e6c2fc8a8a89372ed44678b950736337c67289c10c8215042c286bd0b5a2b3c3f3842d269e17e43d48827103e1ec490a92970bf6183424f849b01e613824e0c39b19ca1af432e89c099cb0e6c2fc8b1899bf5d044674bb5919e1a1c6728cdf19ca2bfc5ca86bd269e207c90a92970cbe2ed2672c8cf172a0e6c343923b19ca17e456c4ce58ade2edc43e4cdfa4762b4a63bd39d15112c5663b8cdf162931de1cd8cdf1566048c563939d18ee2a2266fc5f10735334663381231975318e2b78bb6919f233c1cd8c630b522ba49b9881f242a2aa409192b114952ed65568123176932b655692b11505318e4678b07119e2abc1cd8c63119e31dc5424c63a73a233c56188cf18bf048c55748cf8736233c0918c5f0bf2323262fc39b119e16a409185f918d92ede216934f26b24de2467c39b119e2edc2d48c62976f233c1cd85f919c5233e9ce8c5f176e0e6c3448681119e0f541f68d7326d253340d081a50c5217c45ed8b7d179a2ef62d58bbc976f0e6c2d485f9176d317e62f839b0bf233dc63b8c4c98c717e46604c5f8d7a0e6c35083ed26e2318c2d385f918bd31ee90a92b098bf197c6d38641191a291462f8b7098c731ec1ea83ed0d1253349b883b5032606840d293690c52318c3408cad11f22df464585f5191932b663d839b256220c437c85f926e6369a647c3e7252131ee34086b707aa0fb434494cd26e24da41da81a10c52064c1018c6318f60b8c1cd9675289e094c64788310be24ac42fc85e71935323e2d48b9507361a8430385f91ab531ee34386812aba050c2be856498c70e6c3508c630b522e543508c651a86181c639c8312561318e32f86bd1b0e31fc51a8b690c82317e1f383d12521310e54092b115552e565ca86b718be310c6398c770735310e631839b0d6e17e45e44b9598e6318c35b868918f6)) (q (ReplayFast.packedGroup 6 0x54439085d51e26378401f809927f234947598f01068e103474881710262044408992a300a6392a789c1510e1a50b47898e05011a02cc15293211d660ac4a884f139e2610040a8872100a2027c2068e9102e204c408881132546392c03b81df02b950b607783f89e270cf4a7b8eb3068e5442763c2f72b4d10062008e9102a21c347358ec71bc206fc789840d1db93c4e07894ab2ac510067358ec71bc2054438681712aca50b4a5584011e013b1e735811527ba05443908ec71d2254f40b88131067a53dc759950b04d63c4a9eec04d27b93b1e2068edd1d8e543ca16c11502a21c840e08131067a0d1ca7b8eb29d8f062c58b8107007e05443a5817502d23c8c725848124ae4b9c763827b1d66100c78082ab2ae53c4e735811502a21c84748953d02e204c419e94f71d660d1c7808f130803100476e53dda79e3b1a789c0391d2205c407a87030e8654f40fa4b1782a21d2c09580390d321a6c2ea85d31e3e554c9e78ec7009a4f74a4a8edd04c2104474881712a263c4ca9082e305d238140289531162e00fc07d8097006650b406d4b17aa6210449e78ec7292a3b74130804d2aa600e46f094ab162d54c6a4a8edd279e3b1c01c804d02a21d2c9ee826108223a440b88f1f2aa6544c789952105d2381417181e32675548678f86672aa64cdaa89c261009a0b9c3339336aa1f100c78054ab8baa0a9415694171d6552561fc94ab1c0a543c6f0808d02a21d2c9e78ec727ba0134aa9870d007205c4a4a81c51d66097c963550f880217549fc8eb3279e3b1c0a8874b0e423c041a39573054a534404c8e6b022a0704098817107f152ae0a8874b279e3b1c9ee872100a2543c759840d1d2205c4a55803f012e4a8c08894991e020d1c0e38130a9574f3c76381510e964f74a878eb31bc252aca88c4011e01543e028827d02a21c342ea804329ee08dc9fc8357067a0a946f08f01039650ecab181691cd62eac72554ab856255ca9eecf1f0baa03e407680f31dba38146f0949927f252ac7808eb3054a55ca0a8d3cf02a10fe62068e9082a33b1c9ee8e4b02d2099401c804d0e5a542c37f8c4b022605a40a883791e260fdc1fc8edcaa1717442e9846108d2116c78e54c5804e05721fcc0f507f23a429eecec7081e3b74130804d00724f74a8586ff01ea5312a85c171298b10447484c4b8a8217442e9854b0a9e3c8c6258f1ca973013413286fea7bb11849ee84692967117478e54b18d361a1416383672ac152b616795a0a957025ca685499812e0302a4ac2c726423c0415281c90165521e07480f51bf951e62e885d504ea095aa0ed41d1d05515e02085d50ba6027c08d8032a88f18ec3208db2a86706e4450542d83ca04a27b6c69b0baa1a14677836506ce4fe47b65427a84e0f3c1e08cfaa84f29741e18a06a83f39142ee8e4ca83b542c73e4eeb9dd63a0c0e3956b29e638929f0c62d0d360ff420483b29aff4d444da48cf919e35fa7cbd3e11d2520367cb85d1101a36e2a0dc47508e63cca9f7c5d32a1d4f9e2ee8ecaa7c3177473e519f8c821aac8cf9372a7bb11bc23a8f22a79f17442ea94d6a78f17442e9845aa767544470a537986b254229b5c1a1034a4a8a416c82d180934366308d0d032e32d29b0d351170a26d49adc3c916994d469a88cfb07a2281a9a8c3c7078a2972971d2e3264f07140dd8e10a6431754b3953199d6e374424c8eb2a627373c74082ad1cf54c161748e7ca5f7396c72f82ad1b954be673d8e8306823a22971d3191c293a9e134826d1d4d4b76213853aa5a309b407a8318a59712bc21e445d8ba2174c2ac845ca5833a942eb8ec6a57314ac84e52af8b4210f2949d5211cf54a3e1a28ebaa5170f6c11b52859e523c7424c8de2a47b03ec044519786560f0c1a4509d88fe46327cbc5f90ba258fa7b6c11926650b1e2ea82c72ce53486ac18e80983718ac34c861b0ba61a1423e847f098614e42204b179d22378473580ef02e22c5a5dbc00f28b92eae0909586972b0d0c1a2919696c74f3c6be4b2f986217c461b450b844a4eec285497b94ae17d452d496f8b96196c5ca495989024b724a5c2032db1246e1e683d1108d22869f386e28a1f5844918850e90cf0f3c6d0477388f6506ca1c46e19f263db4a1c8f96875f0cc44b7430986120ebc4bc897b298a2c622efc3851f6913ce02980570ad50ebe433830909e6583458d899d15b22ad41d782250d622a7c57987731ab50ebe55a85df1142228c28383af254e3a2a2efc6c7133a583456c86470daa1a443668b130b961a8c92686e1104a207c1ef921512364f2c3588a9f165e2bcc194838529510ebe45181ab114206b49518ab52c1a2b644ce85070c1e4d3419383af07560cdc3f886b1153e54bc222964918362bcc1e78d5b162604bc8468827104a1fcc3b785df06e24f9248dd2b1115b4e74545486789e6219658d882195fa16ac57347f18d224be2358c37b0b3632bc2bc88ad250a14da279c30909e60fb491e44f3861206a4358882103e252fc2798959295a3484a598927077a0cc432386e711d623fc412859b0ede2194b8d894a89e706a40f884f3297d1ac61f683088a434bec06844f38b5624fa184cac919ee0c242cd8ccf0b3a32c42798cdb0ade2edc67544f389e60c2428382250b36167448d89170d62163c2908ceb0be22eacb56845710cd14860d382251236) (q (ReplayFast.packedGroup 6 0x15da987d55906254b2e07a80ef1ba94abe92c86ff0e1a02d46f6526188d211d4796525982f205ac7294ec9809e01347644c1b98363cba725c1791bc305dc77b4d93807600dc6e84d8d81ee56124a8c4cb261d230e01c803b1c3110062e88d270bf2347a065c0cb0802170c2089526914b279c09189fa8873364c2fa85f11b1910062de80ca86af17442009574831f1b446ff40cb819605446fb8e4b031e39ec135803b00a201142e885d51d2e11cc1ab92b91d3610e4740895101f222943a695db1c82046495180972626535c73e93dd27f522967e08e590e1e3a842e985312a9611046e78497011e0aea21cc3571d2e174c21c80f31b9e552c7504439831e39ec76e8e7d01fe0d5c95c8e9b1d2e11cc135803b00a201142ea85d30872373c04b803302220464720816f114a0de41ba8e8d07f63a0a21cce7d009a3a5c2398e7b04d600ec2e984390e021d742078e83118602ac73e826b0c56186c261853129c655747cb942b1c8110e695c8e9b02f605bc7418e4104fa499c6f084392ab937862e988c3888214c475043579d2e11cc70a83571b9e03cc4618de102e605d47418c271d3537860c78e7b1dba39f4026826b007601142e986ff0e1a1c846f08e592bea4964a1a4de19dba39f407f80510baa174c04f8bab0066390408888a506f23b1c74648c39d2e0d5c6e780f31c2a11cc0c78e7b04d600ec02880450c5a186c7408d2126260b6c4618de1175639040b4922aa4b3144424b84409bc3373c97189b0997b3a3473d8edd1cfa044470a86990c5a1a6c3428e4102520de469294631d120dac1d9871f0e920d1cab98131078a2fca1abccbd2b9d063e750818f1d06212c3688e9a831f392c74b85d504f653dcaa28237067a0d5c70a818f1d3605d47508de1247b12dcae74de180723a2415284730c5a186c6e782dd01e6072ca1d94b91bc239f20c7c051008a18ac30d85d308fe212c0c7843d247a130a793c5d50ba6014404b80330d321a6c0ec81d50251355623b92af29c5032e0a880cb1aaa17440a8927d0b8a30ca791c8530246213a748c3e3101935562e8927d099e3a4a65ec4b71d41297e6aa8b5b078e32f22f7c16914bd032e06585d11442287c2f78a2298373cec2a68e56962b0f1c37141d78d32174c3428441087a11fc29c40cb82a2075c0658e59162a3a846258e9701da01242e9884b2a9612dc74d8e15087a11d40ba80390382020474480c9054a0b3c1668e8124b234849154b159cb2373c97181c325723a847448e9b0a624de44a8c6d11d05032e0eb81511d2216f406580450ba249f44a8807308fe306c99981110232021c20995151d7e2c524a8c62b0c36174c21e84c30b8246342e8927d0d32032c02286850a722544038825d2666044408c8b149ddf05bc2a68704962b01247978ded1e76395c01b80e708ce05bc977959c92a31a648c6861b0c56174c21e84c302163c8c2e8927d0b2e01149738eef0112546473b8f2f1e76395c2a68b1512a206544874f23808a1a642e98085010601bc03e818d231a3c8c21e4e9182a2174493e81d71d213c8e1d38eef8d321a1421c8539030a57040a04b158c5a1a6c58a4e9182a23a4434686990ba63bbc95c954b0ac23cbc79d85d10a8e3c7e69e85f11a7d3bbe2de8e771c7607042058f109d23312c2e98e911cde102c78481c11c66552c79b4e918ba249f42658e6d0ba63a44aa58f2e9d2338c40e0840b1e09312e2e9847d2595075e0a885d118963a44777809929ba49f4619868d1dde33d434c85d102a20264a6e927d0ad639ac02281d70e333cbc2a78e5683af24d471d8f371cae1ff4570873103ae4dac38c8f1b19722714789c3e510193bbe0a8862b0d32186c2e986850b7a306c8c6843d0a7217042614eb39d66151c2a58e4c9d673cb42a78e529d23312c02481510d1a1a642e88e150072392c74b927d01da133474992611d42212c74d856102ea151c69e8d3f0bde17cc9864e6b8ba6026425b93852be133d6029812119e9392e9f78ea09c5b11dc9e34c4b82a2046c70285311d42171408d8e050a62174493e8c33189538168c680850285312e95c86990d1a174493e85610236011430d85d50ba63cec79785471a7e24d4951963d087a021c2ee82571d9d30ce26684cf1e512c5ea1480b282a33c9c74881510b723c7a0a8c1511d6639aa0a8cf1302a238b42da8f23189655742d085b900a60544716804102324a8c045955d0a223c7c7778b1701ee15dc3e587cf0e261d0cad881f71c0a06ec6194c4b9e26392c625872b0e7e16e478f80f703f93c4e0a88f131c5952ae346869900a6015c2b353b180a24ec2a4ac45f090551ae1759600a8af04649514a118ba22842a16c39906f2277a9eec33d29cd4ab6258946a8f271e4c2d64fc180a2515a78ec5d10ba63f02625c1171896053a789c16b02f2392cac08f229ddf17442e985410a8e117c78e4eb381ee054471695c31e4605e423881fd0e861b4477793dd2a8a3accaaa826b0e05054679381511dde16d43688f229d2316f47484cf58baa174c01f8cf49dbb09d46f0c2f5255930ceae78de0962f1184238846529663c8a200c5f9186505460a88edd08223a440b884011e022c5c3a14f0181ea07d258bc1511dba09bc2088e9101ea05c49ee80392a161c0a1fcc26f28a105460a883f90803100458b81c51bc2567c79341518802) (ReplayFast.packedGroup 6 0x10062f980cb02f205449f7883d1c6600e4382415d82a24fbc0658d8d2b9e553a05cc15102764fbc065844f027605449f7941b01664f1c05c85f3019605e41c084011256217449086ff00d61c343df886102ba38c473685312cd105769f7892d0a62061c0ae943709c6199c2078e5e925b132471949218be6032c0bc838110ba01ac3df8920925705449f785d32a9612dc7198e310996573c6f84401827605449f7941b01664f1c2f980cb02f2174c01c806b0e061efc3a1891d124212dc22085110e0a20f427185f5080124860a893ef1bca138c333840f1ba924760658863838a07fa05cc5f3019605e41c0815127de01142e980b90a2246342208073010a12dcaa7885d0dfe01ac38687bf09be3ca46f2886102ba39bc0e280b502aa4904704854d1756393a430c1bb2ba9217601c803b006e28e46e345f3a79e3b2205cc0cb02a24fbc05c85f3107a137c3df81790ba221742d0957d125624b4a0a485d923a2484035483d82a24fbc2a38f288fa306e443145f382a24fbc065844f81ca3634aa780972be102e60bc85770f961e8c05c80f701ea36347948edf089e3b749f340b98aee1f4496f95911e5102ce0a8813b017202cc0658e4b27de506c2e985f30a2214c441e8ef71de6376471280f7096e00e421e84771de2013c38286ff0a9a1c84723945b19ea398a41ec15102764fbc2f9853110c202e405980cb1c96506c42e883c90c70454ab7483d82760544298851127de032c41e80f71b1a1684ae78de490c300e43688e3690bb054409d80b9016601243688de9247a382a41ec13b0196054437f87210da238dc6f4945b1cd639ca2f9c151027602e405985d3088212dc6f486d11bb102e6316861b0ba2175412e826f04e209ac1328ed31d523b0411b82c724c502ce09d80cb02a202cc05c81c50376389473185310236381205cc15102764fbc05980cb01de00dc725941b01724cc477840b3819603bc01b8e4b02a204ec2e980b30da238dc298918d0882538c04284971e5a50dca288e730e1e06ec957415d9c6650dc73740b38196392c0a8813b27de506c05c86d101663cb205cc5d31aa902ce13880cb038a03bc01b81510baa013ca2886ff0e1e1c8405c851128ba04dcadc800f067a3aeca2180b2817300dc37f87210baa174c8c68441010e125c05a80b9001e0a940988237251d04ee0ae86990d0a054441e847d231a14e4065813b0376072479d8e771e2256cc3688efa827704ec6f6423b88ce1c120aec83d027617442ea815d00fe043412b823a82bb032c4d781790ba6054441e847d087a125c34c8685231a14e409d85d10baa17cc965885d04ae09746f68ee502ba546487992612a3a49947e08ee082bb032c09d883d0ba6054423e843d135e1a1442e8ded0ba249146c985d504ae0974041825b0be64b2c0bc84970d32463429c804502324ccc0ae808b01b202d49ee8ecc90bb17cc09d823b9bda3afc065813b259626bc0bc85d302a220f423e843d092e1a64342918d0a7201142e885d5006e4c04a8c90f324c23b2437f80b90e1a0a9405a81550116023c42e92a3027a046c11d92fa90bb014470645f3935e04ec2e894792806014c02b94ab10c6218442e941f0a9a17cca148de2a80751e40a8883d08fa46342e9843d02760114a018ded285351e406589af02f2174c0a8883d08fa10f424b86990d0a463429c85d1006e03bc980951921e6498476486ff0e1a02d40aa808f1c1a3f0473b5301819603bc01b817902a20114999808b016a1c34767847529713b367669300a8071a642ea825d2aae0e9c11c5265806e02e438182a5055a1c3c93295d51cb54f762e8804f009249f47034ee1806e1c0c05c870f054a0ab40aa92651bf13b360a885d124fa49824d7c6990d0a054441e847d231a14e42e9843d092e04ec6f480cb01de4abc38693c7006e3b8493094031d9a26bca5c52af816a05540478e0b1f8239ca4d7cde90c5a186c2e895351c960d64aa282df1e1a3aec15889ae9dc320f409d8de9278e4984796804f019603bc01b85d302a211f421e84970d321a148c68539008a0154a148e0b02023f0476e8e731dc2023c13780b5255e1c3ca7393dd074d50a607780370ba217540aa870f04ae4f7612e82771c9651429e3ce2d02a120f679d80cb1e6e03dc0a885d30c3604ec31584c3087a11dc23084410a22075c0bc883d0aee1f443e787431ac237b47978037037607240278e771e224b14ad982711df5358607b81fe907b05442e9861b027618ac261843d08ee20f251ccdd12a8a376241ec5471e5d04ee0658151189604ec2fbc0f71e6d04ee0a886990d0a04ec29c94e31e5e3cec2a38151027617dc34c86850a72538c34685610ba228e42f88a368bef04ec2fb80ca907739dc0dc8e3a8bef38ec0e38f11080a549a09dc13b02a2312c06593c7286e53cc2889547092e015c67a925928364f742fb87bf0fa6138c7998f291ac2393a2fbc047107a17c42fb883b00d520f602385d112d220f42fe806aa7bb17442fc85f512d14f1e09d81511896549caa293dd0292539c2889517019654d4a0d8151285210149e354298ba239cc72d8e3f007609ac02587050a8215348798e6ca7bb549c06583592a2e39dc9e3c1bd1e214cce02994568277054402286990ba61a14042808300de01f48c6843d074e14e409d933f2a4d4b7e23884df25be)))) (q (q (ReplayFast.packedGroup 6 0x20620ccc5d527f23adca798e332ae60a94ae3418f81ee02d472780471b1a3b7476594991e1218b434d8e6f077206f40ae942d1e2d057617b954082ab03dc05a85d5008e4fe475b8d8d1dba3b2c028803f012e4a8c088949900be1d243a7872502aa393ca3180cb06ea3c5c1fb8ef282ab3c2401f8cf52666554471983470261032e02f837928c502d607480b50196011c207818f1c15032e07480b502a2381c00480470baa4fe46fc85d7007e03942e88481019637cca3c8dfb0bba25a40da8dff06ea324a065c481001203a405a81511c0e106402385d527f237e42eb803f01ca014c0c181b5011237fc13a8dfb0bba03043cf8a2f092e13a2060c20900c21d743a88247070a564a05ac0b5008e025c07280df0636571a05ac051007e025c95180471dba17549fc805901ca1a6c2e880b501be0b8c17b880702a2032c0608ea51cb63ad475785dd158e0e642048eac81970444004862b0d32174471f8e431c8a3934a0f962704121064a338ac70b2e032c3ab41518ba2174c8e040c18012175c04b8047259e014401f92a31dba1a3434c869b0ba21a14999815b1d163c7440680c102a238740aa8e3082a3025c346880d0d361a1434c8e8b0012175c028803f2546044476e85d102a20d1ca4c8ec51e0a055697285dd1b390306060955082a3017c03081310e3e1c9439b874f2b2608a472e801125ca066a09dc1e505ee036a065c009007a174410485d70de206646ce40b5808e025c028803f254617549fc81112c4e011c76e805f00c2039475e8ecf0412037c17182f71e360de4059c75b0299011e07a80f7290e4b2c76f80972c4e3b92004c0cb02ba05c401c804702a202cc42592b903ae125c84e85110012312c9659505278e04ec3a08743016a37541fc8de28277032c0a880b32572212c0048c4b2a0a011c965815d026f05c40ff40b988d21bfa05ac70d0e422edc05a40098276011c05c800904e209bc76940b988e61102004c0b9026e0544059815d213a144400480ca817304dc30d81510166212c95c81d70c56130c065815d02e200e4023849701723cdc67a84731dca54dc72b826f09c6012c4ba413b808e04dc0a880b310964ae40eb80cb02ba05c401c8497213a1744220813b08e615e487995370be64b8209dc0470ba2175412e82571d7d04de02380cb01ee03d476f4047808e0544059884b2572075c24b909d0a22032c0ae8ded01de4f1c797813b026e39da09dc0cb02a202cc42580471bda03bc95c81d702ba05c401c813b092e11a422e8e0d02aa1c3c3869451297209c476793cf1df511760a880b31096011c6f6815d213a1444065804500a23b745d58ecf28be395a09bd45b27b62182023c151189602cc42580cb0bee011c6928151189604ec059884b2572075c24b80cb026e38cc708845d1be217bc38e87130f7e1cfc0fb806709be38b42658e308bdf054405992b90ba20b8493e8e3088bb17549fc815101664ae409b8e19189638cc0238d25118604ec23f80cb008a1a6434d8051012e3b7461392a31c3a3894094804d04be05dc22e8e3108ca4bfa09bc151027602cc84e85110196011409b8051012e4a8c0889276826f011c69281050baa4fe40a88c4b027602cc84e851108fe032c0228137036a17bc39187d11c7e17549fc815101664ae4082804508fe06d40238d252a46312c737869b0d0a0da42e8818308ba022413a8e5d1cda132cabd47d1822a49da391c0cb02e20544059909d0a2211fc6ff8df51c1237e46f9826908ba381c02784650fa117be0a880b3213a14442f780ca826f032c0b8815101664274288805300ae110409b85ef822649da09bc1510166212c95c81d7092e032c7268df308ca2542023c1050baa4fe40a88c4b027602cc23f804502ba04dc6138047036911060a884410165011e02b8055008e014c0658d8d02e2054405992b90d0a1a6c1b5884b0ba23cbc2f78eb71e12393c1a3872311d2111c46e45ef82a202cc84e85111096119475e8e571d9e097c2f7444f88ca4b12220c84b1e6d07e623492c4826f0544059909d0a22057409d80cb02e217549fc92b91c5204dc390874103f105760a880b32572212c71d413b82a202cc42592b90196541405c8d251c760544059884b0196071c78840b982a202cc42592b91076032a059c0b9016604ec0ae44018baa3afc9fc955682bb02e4132815d0166032c032806104ba17549e78e1d1ba6555ca7b8237067a0a94b03421f81fe3b1a09dc13b0baa4fe49e78ebe82bb02e4059954502774f3caab40b98166054409d93ef2836032c2e980b91e660574298954b030e37a4a1b8e73043e5574729415d81724f1c79680cb02a204ec9f78f3301ee174cab88e37007251443a1815d0a22110425b891d1bd1057605c8e37019655c405993c70be6054409d93ef1e6603dca0d87d11ce605747358de882bb02e4065815102764fbcab88e371e6603dc9e380391e5a51443a18862817302cc0a8813b27de506c9e385f3019605e41c085d30172125c22085110a620574200885d0e0a113c2a38e30889f17cc0bc8511070221743829517038a151c6f14401827605449f7941b01664f1c2e980b9092e1104288853102ba100421e80810be6032c0bc8e6b2b9e030c045844f00721f443818e6d1bea1c5cad6444f82f238c47088df109960b8438b871d0e061efc49c85f909c1) (ReplayFast.packedGroup 6 0x11042bc801d07d60eec339856503be102400fc30725020c0200ec29d003e007499e95890771212e41e881908821e4241ec041008a13fc2bc853a907725b42fc89789033010402285010b3614f23adc74f0eb6206445e859b116e100c2d588ba903300fc0218293081a0c6c16d861f195e1d3c488812311f1165e280859b0b2d1d6e3a788190bf21d6a40cc74f0b5224fa3abc041007e01143ab881888bb110422e48198e9e201c2bc89230e9e16ac48f48078082011429b859b124a16a448f47d1844a23b23d6c907024623ca3cac5a911e51e464b085f912bd1d6e2d4893a8eaf168429b85bf097d1d3e4be807700ea01e403d85f912e11ce6194838516f11cde1118f9c8e6b1a0429d4725837e43fa391c2572c5d10361eb840c8e3f44ac1a391548de71a04347853c8ce70a7400f801d03620eea2fbd06d2d8244022f9cf6120c206ec82845ef82ee42222f1c8f3070a236a296c903070a23b2291c08d01ce2c5c6c444c392e216ac49d445d929e16ac49b44418882169c2d289428883256c2d48930886b4b143c8440d863659ea203c5c32249100e02080450af214da1fcc05500a218cc313830a87ef225c2d5888e87e7223c2d4889c802703c415695d70ea61d343d0870f145e004c05b435d8bae1e5451742f7820249c2163d30f03f90afe23b867284ab068419c961e848f040423c959508b50906a4287272b35075e174831283ab199c239933683374a049e1825283334fcc112835c831f020c043815dac56050a066c5230a5a1a7a065c2bf26dd018e5038919044a018c4fc86b113fa16a44fb406393ee281403189fb0d7a08944e686a10d0e1a042d489fd2c1a27d49268825103e1dd43f4921513be0ca41c292b10da626e42b6856502960dfc11f8c1f158e17d45014063844a27343508687140a169c4fe923b13ea493441287e92c9e0e144ef4059899e1334900401b808e006c72080630012109c315861b0b8a393c0768df302ba573a00dc01b0b8a0164209801a80b3016400d8063007e032c793942080b3018c00d8059019a0394013861b0c56002421380c302bb16f425e40cd830a1a6c2ea86850276050406593f9080e0d9202cc01b00c6016409d840d0197557c6fe80ed1dbd0166aa2801b00c60394316802708061034408401b80c6011c07280090d3218b434d85d502ba063c72c811700363a5c07680f91bee3a0404b8edd027656849fc94991cfa04a41528e7b0772032c02c95090a2210d202cce8925f250745f983c91395006e023818f1cb2045c0318199008e396403185d5027637dc07580951d024fe473d947902a200240238e9308320164030803d1cfa3e5c104801b0de21eb43ab95a9019a09120c7c04700c6066c0c78e968337018c023805f01ca17540ea415d80c6011c02f80e50baa05740cd8e9703ab03b407c8df71d0204ec7e093f91d8e32f20cdc06302ba011c0c7d59f1d41057603180470012109c2ea815d033604ec6fb80eb1d024fe49498151031d066e0ae804700c6066601396271d4105760238e5900c618b434d8e9701da03e46fb8e811dba526473e8e890772057474683790732313a065c0471cf63b7473e869b0d0a0cf41b293fb0e92032c1fb8e8c831f17442ea8b0f1b5a079c12a8f96827700fc2ea85d3276102d634686990276159a031c0b5008e018c0c785c10b663a820c7c0f3008e170c74b40638d1a1a642b280b5008e06640c7819b03aa018c72085bb1cad075674d85bb1e75066e00484270c56186c2dc84c480c703c4073804700be018c00485d10b8a37dc7408e931dba10642a68f97089a34446c587a3085a1f2c2bb418f833202d407880e701e6011c00484270c56186c2608e971c9e3ca47048edf1e663b742a6818f1d9618ac34c862d0d3607740ea8f17077639bc2cc8379188a279c0ca8c7e831f018c072818f259a39ba0ccc5d10ba6117a0c7c54b0012045c1208afb085a2b4a09dc4792a3102d605a8de501f2375402384131b9d02d60238dcf0b7637b2023c063001203bc0748047016a553c6e18edd1ba605446f184190bba04ec6e4818f1b96045c0cc844d0e6a547a0ccc1510a9e378a0c7c00902a2378c20c8fc11b8e153c0aac5e30ff904ee07780b5008e553c0748dc31dba374c0a88de30bba05540288bab0275055600485d10086063c4b3413b816a03bc02380e91b863b746e9954f02a2378c2ee805100121a3434c862d0d3617446e5813b008205f40aa8ddd07722b1c1cc8ddf03ca572c2b0895904f22c2c0c7c5d71ba1055609d8041266602d4077804701d2370c76e8dd32a9e05446f185dd00120b1c6e885d707e618b434d85d11bbe0eec5638b0b01b23c4c5f1413b81de02d46e5804701d2370c76e8dd32a9e05446f185dd01ca0024316869b0ba205541638dd10bae063c09d8ddf07762b1c7488c92831f02d4077804701d2370c76e8dd31ba20824004954f1b8e04540dc81511bc6177420c805900c600f4045801b0de61eb439c95a9089a16940cd41559b96371c0dc8edd1ba618b434d86851bba0ee40aa8027031e377c0f2934729620d947148988831f17441cc8ac70bba05446f141559dba374c02885d10276377c1cc8851158e263495185dd02b63c746f140b5808e03dc2ea803f27f202d46c694991d6e014404b8edd1e123b2c0aa81991cde063c9998e33068e)) (q (ReplayFast.packedGroup 6 0xd9e11283668d73089435c467b8db619ea42ec2932c71216e112961a90af099c44048518daa4e62426c6d5281d212e112971c8d6b1ad49f248478d525292422c63d2d4d210e1b08c2c8263044c098483d8592571a227c0f7089d19ce24c867290770f441e689dc8eff1dfc92641d784c24d040eb48399f32461c24c917c8a7f05e40bb86d2870748eca60848f2c1a4d5429f847908f6497425f85c70c9a0e0a40cc121291e4d2a1b4c22506d1201e0dc959a8faf1f5c7eb84671fa11f5e23284711fa51f4604b95ea819b062406681988deb013437a82448f5b11fc20d96088f2b175c28c8c168f2318e431d8c968eb7099c173879c8eaf106423184328e9f126415d4739806e03cc3804737806e039c37b46eba9ba589c29b46d78dbe0cc4a5b46b38b562be2350d4c12b9d19ce07788608cd700e401b8f568c8b57240a9460385d60ba48da45fda0424064173902c8bf70c6c9e1830124fe562a02cc329070a01622f1c02b005e06da2c4c64d053202f416d452d83c24d22293c16f029d14561fd93ca8a273fec89c82e9228d11768ae8ffb0996456a179c01d00a60bca220c0ed09960352201c3732af10dbe30c862905bd0d2e3e182b3a5aa4862111cf45038a3f82105d1290bae453203dc6330981007600e874e80f30f849e64077868a44a203ac1c503723df202cc6b3277d011602c9031099240ba021d07d1f5e07148a5401d803a20ea020c225244500fe2c781b680430f0c15b401d8042011401f8041003a010c4648589118d010e0108440807f1ab435589468043008401f801d069601dc03a88c5079a010a03ac021007e0d2c03b8075004200fc1a582b300ef0114020863b0ca6007445788b3117222c436383e70d5a088c9484075808a010403a93df103e485495888d7291a23ea03ac8df291a251a021c045003a010c46688b911be1abc10540438082007403b807500f201ec3568da1104a207c3b792150086082c46388c52e362112105c0411b42207c90a88270ec64ac4141830f11ae191447d4043803a0dbc457403f807e010c14b83d7299500860228403041611741ef83e711ee23c44438021116648dc9138ce911f100869a788270ec60d2c46b83cd0041130e3b286fc88bb010422e84c311e25b749a744c38d465c14020445d808a1a8c02086532bf623da105c01d04160102201c0450082007422088cb119a23249a7881f242a100a220c0450082110448588ef0d5a1d9a220c0410c760f9415b83c9008a216c02086530d5a57ec426440d825e5a0a15bc3e5056d100e6d888c6808b011440c883d08b9011620180450b42149c4034403a72610343c8859b008b100c020807700ea01e403d85f9008910363ca881f242a010400e92b1041717e44684041841623ac3578041249a207c90a801d11aa4ac447f436fa56222ca020c20b0082249c47588c10c9a25ac320840d0d7a0dba206c01d11aa0f9c47f436f8d5e007446a865f279a4a4448b83bd052e55a215bc28b0dd5082e020820b11fd010600e804111aa25ac35587d70696245a031c3c70cd50106324801d11fe1b1c46a88eb07ce197c357970880430074463828300f200841298041007e213403180b1056e0b9c7ad434b8082010c11283d52445082e11280410086048c1059223122d082e1ed83d51169018e426812f11ad01162618952803b1d3c00e883b0d46018c1a5804511ee048c485939d0e72237a022c045069617e447f404580c620ec03b807500f201ec022891b008a4e7441d806307a21d3c0918850808b1d3c36b883b0d7a018c1a585c9081a048c35182e32636209c412804506de202c27584ef08824e7448889070cba082c91d8904888320ec3a786bd0696172436b85f900c61034475436f87020d2c41d874f0dae1af403185c9081a1924351832706de33bc948865d11b501161a5883b0e9e4c6c41287e90dae1af403185c9081a1a8c00e85f10da6593c022880b064e110467786b911ce238436188e30b52236a220c07700f20e5411284052775011602080450a2a144c8428405211d103691083cd070a0ca4b6b434b80c61d3c41d86a30d7a007436b8077008a01e420688250fd211041ca894711f623941c283cd0da61dbc1c2832929520d2c28c8eec888300749ce894711f6065c489440d9076018c32493aa856701dc03a807900f6246a031c01d0e9e018c45c840d1216048c47b40639076018c9ce840d1162210c9cd88250ede5c6c4594223879e210a031c063122e17e448940638e9e048c47f85f911f500d6058812f1ed500763ad884b003a1f444b68223044a1d5c43580b100ee00fc0218079072a14b47cd401d909608943ad82a50eae00fc021801d07ba00d403189130e6e236201ac0350b36212c112875b0eae1d3c03b807500f201ec15988e30c06211a159c74f006a166c00e875b054a212c11283dd0eae00fc02182b312be1cdc42f42b38b52180c42b40358eb61d5c4258225003a100c3a782a50dae00d432e84870b5624344a9828725d21f7201ac7ad0e9d007600e829d0e9e212c11286a10d121d5c3ad864b0d7a010402283eb26ce0eec1de86e3104e209441487630fd21cf401a859b2dc214dc201856d0da6178c2d58892806b064c01a883911c6257c42f82230162363c2fd85fd03a20acc0b8958e803b0a7442586890d0e1a0401080790b0a) (q (ReplayFast.packedGroup 6 0x363e4688033041e0daa6c6c17502d242da6c5c16b02f2410a0fcc04f03f1362617382eb1fbd240e08b890297330f8c1f28b989aef186c31584c09aab14acaae4355844a0d5434f40c585920312692c04d00923fda688c04f009a44fa678ccf12376099c8c94cf184d209b48c84cef84de09c4132919c99d3083c93d4cbd95e22812628c2f5189709d4129401584d20dccacb87770ef21cac3a58015029930b60b483730806309eae4838e982f4e7c01947f186721fc253ecaa707ce29f25fcc6650c69200e2f981c910052eae05893d6970f53341f6947093ff07040e18f568be74c5c2f9400f85d2003a009cff91fea3fdc00990009233048c52d4915832e28623eec331140a0cc44ef8a070d8e0acc3ee881f242a4a5c32e89f68fbb0cc49b989fe874b10dc01942b386620acc4ef83a513720f9c50343a585660cc41d289fb122a281a1d2c2b30662280c5c3885307be0ccc19a869104060e943ee88fd8bea2b1a3eec66326ba237c06c8b2703d90e961ef85f5158e4d7410188df08aa33cc0ac831e873b05640c84399883649ba1a7c16103cd0ace5d583e307be2e1c10188fd14ba1a8c1f089c914b618ec198869d064e289c32a82b3142e48ec4bb848b07320d3c4da828726a233621a7c69d0d361a4434b82930c9a0c6c16c834f08290e661cc839d0fba2942159cbab07c62e1c1f089c914b6289c32a83df040623f40cb8a3314ba18ec19884d7090e0acc0c98399073a0dec90c8977104e207c48b87d51e1e16e448c42b3892e2974198869d0d361a44193869717f210541a782b3136a17ecae782d685670a1c9a882b307492fe6186831b0cfe26d43ff828726a25a8247ecbab07c6289c5d583e307b626d41438a5b14ba0ef4198869d11fa285c91d897716de294247ec655090e23f45284bab975627ba5f9c3db2c692ede36289e6975717e44f54b87970e26841f1898a930f261c1f0898a970f0cc44c64b7d836e35dc0194b7b8922496a031c28700c52de69169215065a0f8c6cf4b6f891619543ee4b5b82364fa247dc05111f52d1e23295cc967b05d40bc817b20bd0b8626582e12902112a593c09f014a0c1a590c4b728612c7e23596a909bd2c5e089951e962b0e1455a4a7781065c7a4add05321f607147c1495992b2256a10bc21704ad29b64f08a1707c627d252ac3e113e528e6802914105d2453a517c32b065a2fe24adc95b169908060df81bb20c506461008190939703fc04449af99e606da4b6d2470d3e4d8c0db48b3916625b24a9c5a70b52286a49cc9391f22458c0e590629273254c0e3893892fb0f9c4dc497998020f8c5fb4977949227f41f189e885630ac42eb88be92e30204043832492db46541568fc285570aac80682ad1e9125ae54883e714ed256e59083e7166925664ac895a92d300f401d80371f3d259e2eb916c92cb455c897834520c52586ade95c1036d257e62883291809256e5a283e1164d25661f283e3163d254e866908c917f2cf45bd88bf02462d1c4a98b6f120a29b24a9cb7b0b522d6a4a8c333046d253e07180e1005201fc12943a385160f941d14947892623ca4a1c69f0a6a109c004493f867206841da493b9f4a072489c4939a0c607247b14937a0b607247ad4931870a1b04369492d8db2591a402c283100924ae1cb83088cb3196432993ac924f0d64a73482d905a0f8c1f38b86924b09f413d82d692470d941998252924312bc21d491f809653ac23392ee8e5f0dcc0fe92f5115d07561ea850a816709bc0ea400f84c21cbc38b80cf001e0044059491d86e6054a33ec27906c90e8633e83a092371224a5a924c923319e478a8f070732162a48bc6d914a912362468424922700dc01e8fb70da23f32488c037007600f401c90751eb212dc83945d98d5e1762320c6470c81243623e810709d1242e23e84e8920f1e2c2e3490587da2372320c037007a4f5a2ecc03b00720f0cb7d44a7894e25da21ec64126364c2c21e44a7807600f48cf8964887b00ec01e86ab0bb108460188211094e10f2481c16d06e622bcae4925291ff096412d80870062116a00ec01d266523ee00e895891f300745d548f7803a4daa286c01d0a1923ce00e8e948e23007438848f1803a5892287c01d0a1d0e9e00e83a691df00745be45ed803a17b2476c01d2d5923ae00e94bc91d3007491848e7803a584a472c01d2e01238e00e96ce91c30074b6448df803a592246ec01d297d236e00e923e91b3007495548d7803a530a46ac01d25cd234600e944c902f007440b41b5803a06d2466c01d29f1232e00e94929193007495348c7803a4eda462c01d27fd142600e8508863f007418f48c3803a48e2460c01d25e11fee00e87fa9047007441148bd803a484245dc01d2551124600e84908a0b007428248b9803a4a8a45bc01d24ad00ce00e80328113007404448b59f66476424c91d085570abc1558f4091670abc1558fa09163007424092d6915f05b40a6489d879e363a384c63d0e11224e0e3969a889f013c227435d84d60d720ccc1890331142e198850a8fbb1b543ee47f18d3a1fc228dc03b0a3521463558850910f1abc8cb48818c922c52433c6af10cd179635393a684bf097c2f240a9834a02a2303c6ad0c0d04c60b481308f3b097c3ce486b8ca633c2431c0e71b112186112937e90bf08949a64365844a0d921b5c22506d5) (ReplayFast.packedGroup 6 0x1340eb503d8d5e50ca4dec2931379128631e84a0816703e4059496f8db225ba7b6c0531ed9228635788a09f9b1b3447748e3844a238a2f6c6cd0bd923b611288ec9c7b38f47e68ea2a06f28ec124503183de58cc0908032a05f451c0b9905ca05b013c0249034a04355040f6501f81ea03dc8ec451d8dce1ab428e49a5934a048c4d148f380ae155c47940d585d603ac06a92fd06253cb623d845a9c4b389479650198ab607ba80ac6df2771403617580cea00b3e44156912ea003000ca8f4ff586e60dc48654fef85d23e9a7f6c469205d3e7e346868b1f3e492278dc6970d363c6a29ec0570066141420d853c9c6338c48948269228d3f66856914720ba452c791c07718593bde77b909e9b5f3c8c4394a35859e493c03f823692a736bc4a98a1d0b5628d26d7ca3f1492169451340219b5a17e42fa838717c62b1c0108dae9faf0fd4a7381ea9fab55640fe46198c3218841814fd381ee03d48864fd1a1ea199c87e4fcd837239e270cce1922b93f264f4812313f93d467e48f5120da06f482b4f519f92071c7a84fc9a12a45ac0dc911a867750f412d833306c90866adf833b04320b627dcc667221d3ede84a908b068241d27d8c17121153e1660b86671f0a3c2231cc6390c7e22fa7d7c93f0fb605027d6d22726de0eda7d5d52528dd3c9e7939208971b0bb45c64a158c7618f450a4f9b838a3e6a5a3c4c9168d370e0e28faa81cf370c0734fa5a306133c8044f27899e40da76ecf27037606e47af4ecb9dba415476590fc9dbb3b7476581bb1ecd3b7676e90689f43069419bc33700653e0e7c191709f3f193416286349f3b2a8453083c7152501d603a921c9f2f4c146fb4dc381ea370a7b2c1bf03823f1a782c64d05b93776326829505b537466ee8dd09d5b41fc75691b9185a472275ac1bb1fb127fe8cd8eb5214117de4ff85f69c6754ec71945fd9e0a17f47b291ca9db3217c76c4f8ba30e3e1685081c51fb13e0e7e481c5212d3d768e38f8322a53c567c28f151eba072483d4f85a2923e2c0e5905c9e530ab48984f17ac224a92007c16d001d3c560e281c71f5901ee18394ed00f52f9e1988be69b973c546e58fc70376446a6e5c1bd1e2d200e6e588031c39085e922821706d1305e60b915280eb3ca403a81bb1eb93b2e0dc81c51f093aee7658fec982f3ecc0e29080897b186c31584bc86c70d8c1b343a589220e9475d4951a99a24fc60b436392a20d8a7c1c1c91f653de648191c69ecb0bb48d14e438d361a647214f51838244027a6c8d106cd3a4ea668032801f0dd40074e7d8ba23a0c7498e411cfa3e5c2a7837519053d260c494369e8b421c0e28fb89e833ec40e2907e85cb02341724f2d84e209bc135918a93ff4c7c82b81bb1ed5200e0e58f948be7200c2f989ff1ef2411a794c07520993c9e7bf81c5209d372e0e381c91ecd371e9718dcf264e371c0dc8dca9e3703341a98ed89e2f07247c34f15a2d63e640e191009e273ddc0e290449e13454c33391869e0b180c2fe4efb8e061da418982e705d63fda77bc1c51fa93bce30d862d05bd3bc630d862d05b93bbe84881b9222d3b968a4866722cd3b8630f938e9d9b1864b7b49db9d9a276c8364ecdace207240e38f6a93b7276c7cc4d1f8bf217d468f4dfda30e3b348914de39bc637f276fc2c126f93b760df8f949db3062499c4ecd83724282765c1c51ea13b26abb81ee9d8f0a1c3c24ec5a1aa476c1bc91a485a70b4c76c4c2b8c3e5ac21c3c3870bf230aa75eca65078629ca75dc0330a0a1092291c46f08d24802172c0cf05d20bac8d942a7854e0b9429143438686416482f834120c13ade0c195769d6b0d148f64ea59d4a41a203bd05d00ee451a757d005099e45fa756d07f23720d148c746098c7618fc3044dad8bea17e46d64ea5a2ba0d148984e958d5e3682748c04f009a012480a4e6d807200f401b8f649c5b08e4a1f8e2c8027004c79f4dd99bb239b2746c26d04ce41ba6fecdfd207205b482f4e7b884e0024adb93569ce7097412c8cee856345648aa912b05623e32737c04d009642aa6ecc0f51bb139b66ec80f901e23e52735c039007600dc7ac4e6386361f8a72ed293262622fa72dc66722e1395e13d8394961717e42fa8b0a9c9f393c8f190e706ea46ca727ce4f21ae0dc48634e4f86e60de48d34e4d86e60de48d44e4b84da098489c4e43825222e271fc5d3262938360258e0c9c6f03dc23992c69c23012c7084ddd81ea377270ece1d20d137466e88ddc9bc705c46f14e3184ce09b48954dd181f237426fdc4731bf538b62ea869e9c4b0db46774e1d8cce417270cc667228d1cde39b871328493846027804d2189383602680491fdd259e4b3912e8e3f015413a808886871c7c1a183452259381e138826b20dd3816867849921a117be59e85ee9bfb05cc0b88169215d272e02889ca9bf711bc8e64df384660e441b14de584f209f41b14dd99bb203bc07b8fb09bb33e2c079914e81cf37647fc80e71f1503a60748de501e603b479f4de59f2a039c80240e981de03dc0748f4c845f08bc1b441f983f2474a6f1c17702d640f26efc05101f602226eed40b280e407a6ecc0ef01d23d1219ac333066a234446f84249bab198c5934dd38d46246a6c6c1711b19374607590049b93085c922836a9b1f01546c74dc381d603c479f4d9f85d6148a6c9c04b1ddd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x64c9c687891056524432387808a8b1a8c1e493e3065a1b2c1e4881f0bb248b427cc7c317c113de18583df09ee13e41f783df02462d3c362929710621be42a2937319d5184e351877e8a8b0f7c32144f7a3921b148d3834ba53220c41a4c6f9292d0c2e8dc830b069213e467d88cf1abe0d2c1f0c5a51b550d2e6de89831abe0dec2cd8caf0b3e143c30f84850c66189c1a583bd078a2e14118965c869734bc31e81930caa0cb41f08bf104a22fcc1818b852c3a102476380b11bb50d261a4939106920f2419686cb0d4613dc507834b1b5217649f144f7832e32dc365832d0d460f246d085d9103e48b43e186d5104a13dc0cb854503f5176640f87d5104a1b5427a8d128a8b0f243518da1104e1fac3d8863b06f632bc2cf81930c3e12142fc8cd9050e18042ff85450bb2135c422867f093a10cc0578b5d0f3d17665aa8bf3177115165e18bf316bd0d263658e7f23de16ac3f0430ba3720d2427c8d5f19f630f4467895f284e0e142d28dab1b7a260c6af859b195e0dec2cf850f090a18cc31381931a5e0f845f8825106160c0c0ef840f08123b121f0c63d0caa0a2c1f08f190f0913e60919458869346e41a4939123720d241e4895f09f2357450791b306972604351859b195e0dec2cf850f0c66189c0c98d2d0c8e0d2c66c8bef050e09449468b8289f3065c10185db0a3a32dc2d281fb07921a8c6d0881f245a1f0c36586d5104a13dc3f487750ede18ec2cd837b2c66143c0c982070bf2180466c8613051e1c1c61884f90d461b2c1c285d912621bd42a2837e8a3b17e46ab43498b56472c2d3905f233a2ff466089090a3a1abc194838510ce166caf988250a1e0f9c3b78ba106925b14128821d0d223b228e5c6cb1cff0cb41e48b7907c657b473f51c98b5631ba8ddc25125a619fa8dcd1a9234e16ac2fc8c68a35346a465151b38b4a36a28d4c5f91931469e2d58c6ca34b4d64b414d758b723b2a65bc5f91ae914765fe8cb7198218ec276812f0ade14728d1c5ab18cd467e33b87c31795332e35686ab199546761e783c917f92ffe1e783c917fd417e6078d4f19760f3c82f5197a48a30aa8cac1931ec5202e0ca83a187425a7227bc5cd09ee202a8b6c3e522d9464694d87b1104e526a8c7c5032701462e1f6918a8f6f03b43db940887f3125424983f9006546361ef918b835207c446e517187da4dc2647c6af191d43de27a8d2292871a344a143a387ca5bfc1d1505f8d5e19da76ecedd20bd3e4677b91829ec70fb43ed4eb5a30e3ad48914ed98dbe3b624add5511d11093e127947c8403256c1008f9103723d8a466c6990d1a233282fd05f1f1a06fc87b516dadbe487c1d14ec98a1e49e4319821a9b133b240f642e985d207146c448cd8d362334745400f81d6003a06bd28101ad092e1258300a2c70eec1ee448f8dba187c313848f2cbd456e4908d8d20d54566342869925ba00226bbc009084e35da801d16120da0d1489a4f61807200dc7b049438d0a1a6c34c89429f3b09ec11a4f93852653ea39bc47d2cad0efe1df8f9c81a71cdc06992411f250b26173826129f9031606282c90052579a75ec04f0092400a457c373115d0efe75e83bf079a2b2a8a0c505270200ca89fc3eb06364d9c20a835f05ad44e6ac88744a25b29dc20a4925882a24941ca512ba70a50c2857c16f02f642ba86cc17702d6436288bc2eb05ce405a886c68f0a692efe5018a59078e26c24c3c98713722efc4d0409381262c6a4d9cc0b23e118fe31d863f136543fe52e883b13693016a138c05079230f287dd38913b229641e18a028fdf041ca184093956a0f8c5644091812602443f750f39bf61c0a66fccdf15d943560b690b6950f2a1c4d450cf88fa11e42124b2987a22ca2866c3c713492f1e5e38cb29e873d0c5024be982462b1a5d4cbe91736048c5d448bd835222f2865c2ad2259431614a8032941f283c6be509d959a2ae40cb8af6845f0e441174335844a141c19a4a818246065c6be4a7b80ea38c41368edc94f32a0453c819714f52b165628acaa0f318b434d88f725413fbe5f892f319f53f9e1968cd88c5f18bc26396949bdf3a8c0dd8dee845f0ccc1174f139e2642e248cca03123227ba75dcebb20113f5668e8cab0246315a7a5d2d101ea3f527a1caf114b936266c482e705d63d0a6c4cfef1e950ba66c4907905d23f9a847d08f1465425e1f681eaa11f281c0cb89f29fdb11bc7f6508d8c920a1c66c508588ca11ac9015081a102454c0788f98a10303d40778fb2982b30546d5507da0b60b9c8314bc198262f04660807918d941d631588cd24350ae624382b8a00b40148a5507383de0ea40f4506f80525c2a35ac3290d69414e26684c920050556232815485c311941704335866a1b0a317c61d0c5e1302828ca2713ee048c4f1504f8832118c226474783fa1d1c2d64f358372421a702ce051ee122ae3d1844c83eb1cfc0b581f4913f22ac79a889ea08b0c3c5a64f958d464a42794cf951e52453a431c2eb10c5410e4d0898d0246262a066c0cd1e371a2478d433ba70e0cea7d0c1a11f4117be0b885ee945f1b64b68495f945e257a01fc0a7007d24760b5891c870716741c146b38b521aca7d5c16928e937ce0818faa8a4711cc2914d8b87b637ca490c1711b1523e623e89209033077c40c470b80a223e221ec63d0e15088621e822083af) (ReplayFast.packedGroup 6 0xa120fdc40508120ef410183ed2e2e24140fd83a58b4e0e942d28d5c874b169428e434f818e0324ad0802700fa0d3a0fdc61716ba13dc30481fb053a0e24b0f95cf064e16ac6a68c0f10ce319c142c3851f1a40f47bf4035856e0dbc1f68193034206940d48035299a0e9415c85d90066105c14285df0c9e0f442d48b6c8c9f30841e58b6a8bbf350c1e88b568573361c5b483d105710e960c987d906de06a41d285df1b5620ec5ba45dfa5b616ac1e78c0e874b0dbc0d482030c2e06a45ae83a509ef36ac6a78d1d23222dd21d2c3ed2c3a06a436f81fb053a4cf41d286890d3a13dc20785ab181e219c2ef8c6689ef198c20a947d24a209dcafc83950a76021473d43898cc60c1a01ac2b7075a10241de836f0352064c1f6803509ee0ae414284fb0c9e15141e9947f0711193e6cd8dd31a2d0e262fa838889ef1f6430b8b5d28fe07ec261cbe11a9e34744028b7483f71bec5de85ab0c1233fc6078b5909861b9a01ac2b707da080cb1983bd06de58740d481a50342064c0198417050a07eca9785a30fb213dc2d58d1d185235b401a8b7489ef33fc6078d33006a2d62142c2b9050a0a262a28d98850b182414292db1b350a1637388270f620a146a28d1725362db2142c6e7104a1fa441387eb0f621a8c32985a90d7a303467e8933125e2d5c48d80b10cf213f444e89170e1214fc0fe828505125be21e9c60907a6350c5ea8d15100a2daa1e9c6e7104e1d8c1e98bd71a2e1b945b643d38b5213dc67e86e516ad0ae66c38d3b16d2343c8c88d8483f70fb4101963320f206a40d281a106de0ae4428861700660eb436f81fb0d02193c5ae86630c6a10849ae41fb8c12141401983ad077a064c36f901516ba198c364864f0c6a107429d812b07a61b9c414873d03a2219c2d581fa90cf33fc0588b5885730ae4428c1930fb3169c42886a30fb2169c428c5a51abd1f6627a85a50b4e246c68242b9877a06a4995836f0ece21ac37d89832432207c90a87d905722f823eccbbd2562468a3b3cd1917ba369c6d4861319191bee5b98bdf1a9a201468d46f3a9ce495403e96d88d9315fc2da94c71cf61bca1b7c3ed04060a5c9b883d7246a4f2c2a8836f227e0c6c20a835f2b89176649a85a912b915461918d7286df48dc1b785d90a3e17ac2a892da8bd717e46c045d98bb236621d2d7030749154627b86a30b521d9c632436f87da4f2c91a82032c661a6c348832707ae533449f923726e20a5c1b79703074a2dec33294192a821b246c481ef0106052c35f92810bd611142a884f50b4e36f44288db28aa330946b48c8d070a1542364c53d0b4e1afcba284f510a216946ab453d83f616ac2fc8d46874b168c59889da86df0fb49e59235040658cc7d0869d0d361a4434481a507ae533449f836f0b424e041d28ed90a790dbe1f693cb246a1a44193819307ae533491b932b26e22cc41b78b4f0df6185c27a88672cc21f645cb86c90b4e1a8c6de4b979b7216a46ac48678b4a340a30bc6171b511bee5ae84f516f259842d386fb105217d461b88671b752de62fa8d010b5234a25aec5f51a9216ac6d24b4f87ae533c16b832104a6179a1b7cecd06de0c84a1f4b31ab9e50c403e8d889307346c68e8c071766315c31d86c5079e323a4c0c0f32ca1257e69a819718d9243e0918c749213048c64643a3832a0e8a402c4d710090ae66a78c2916ea0ae46d146b78d6e358a25ccdad097123869768fee903b07b40f5955d0d4208023f0c3c1078a2cc23e3c4090b72276a185c3e506151e160918b9e8f03048c62946cb8d7a5b7a33bcba31a71196e9ac85e487c32f0c0918b92865f4a7442242b7856e0cbc1f08d990bea36521f0c32f056e0f84223c8fd19b50f861f085f50246320a1c4cd830b5234fa197c2b7065e0e246dd85f51b790e2619782b72c9635748d982b7065e592c6ae8db9088e33e450783c91aba36e432d85cb0b3632bc2cf920d1a5a48648fb8827080a1024b37820323d64754651918307123d2a338d1f50a96437a2cac7b110890cbe15b832f0b2a169c30bc5ab1a9516562d385ab0bea3522197c2b7065e23f4184432f865e16ac1cf432f8b5617d45e7430b87c62e7215bc30b056e0cbc2ca44858caa135c2fc88450eae1342197c485065e17666c285458b523502197c32f19aa16a465c432f865e16a4a578c7e865f0f246328d3b07c61b1c0ca832e89ef2eec2d48bcc856f165415b848599ba048c64342b7856e336c1f0c12319090ade15b8cb9121e1a8c62283e1198e28041f38ba509ee121465444f7998e1f1c66b43e1921e166c657859f0a1e18cc3138ca9249a1dfcb828827174a0f7c3f591ba856f0f2415b8bd90d5a19dc1f04485a476238434796c487c317e464042b78c760f2415b865306f632bc2cf81930346121431983e12432209c40f922d16f219ec5cb8b3907de0fe418d947e87c3048c62a439f824631b2197c63b0ca64a6494888310ce2541a185c30b09ee0cbc6af8cfb1b7a151446783e1194a0cb41f78bf113060f7c2cf859b195e34bc287861f073e2e141ed8d968a8b13dc1978cfb06160fbc5f8828b1b7a21ac36d8ca51abe0f7c61e942710021e242d28dab119e0e142cf8caf1a5e12141fa83fb0c7a3ba430b432f89ee4e4427b830b23520f7c40e83c907de15142ec8a0f179618ec351832e8bb30f241ef859f06f6)) (q (ReplayFast.packedGroup 6 0x25d25e7c5bd181200123dbc005006a16f42da856300ae1c241fd840f147633cc0f594310c3a178c6e684bb0d9a1edc149845b05b2021c11c47b7806a16f42da83fb0f6d001601a85bd0b6a158c02b8709000a10241fa8cf303d618742f18dcd0d9a1edc1498bcd24fa116c2d184c7010e54023dbc1eb19e6158c02b861d0d9a178cb20894a800b16d401a85630e121edc1fe8ee1000a178c5e685a30c9a538c26040058f6e0fec1fe83ef006a16f42da85630e1217cc0f48b2d0d9a00145aed389078217d456383c9186900162f98035000a2d72596d2bd121100165eb82d7287a37641528541165a051c088800519de2f4c0fe873f0e8a1cac3b5814f0632199c8704b2d8a8214442988bd5028200bc013964308b51ede2de87090aa21edc48bc31b2db11ede2a88ecd05ae3e4cb6c47098b6a16f401a854107ba2cb40ad94e70d9205d438495a12d3207b45bd83ef07fa0feca03892d165e11c45e785a3092e1edc0fe87450f52245c26f4bcfab42501c28885a10192031c03f8029046a094c5c58b9f126238c4134826d112641c2597cb2f22d12e7e01c803b20e11c262de83dd165a539c36485f31b9a078401a815903be056c0db808b0e12147c2da86d112d91c26a738939081e51947ce83951e2a0c0412e8959055622cc333946a8d931b243368708965b16d42de80350ac6015c59695a103d209242f18bc301022d3e366845a965b2d3c1fd83fd0b6a16f45cf8b4f07f60ff41f785b5006a0f742de85a3092e2cb43668909172e1b246028bff0b5246725cbcbcb12d92cb66ec80350ac60f745e78bd11b9a078ca97825b172e3c546f1896d1ec2147c599826d08e25944ac78b2c97a317cc0a48147010a4d125cfcdd9006a0f742a08511257a1b345e78bd103c617cc2988b5d173e2f5e0bc90ae97ab37640b38b9e96bb45a45ae9118973f2f4c0fe87430f9e15dc2388b9e97a71b448aa402d806200b422d808502812f462b181e90bc62f325e7c6c907821c225e6d2bd0d9a4b0c22d808524a92d3e2da80350ac6015c1ee85bd03de33cc0f595a10c3a178c6e681b70d9a046c49c845b010a021c11b8395097225e41a183cf169e2f2e368851e8cef19dc662407b898e01ea5e4cfd11c3a07047724bc38132187249dc27104ca24ec28f4bbd9766457a5ddd2c529fa1d140fe91509773199c7fc4bb382e605dc8354b899e9e2e248034baf975e013c0249032975f1c0cb2887bb2b7613348194ba5a87a49fc94a4ba38ffa3dc40e290ac96d32da48e249c7938e138c333901a973f11b48f9496d969e45a230ecdcd118a056c0db415192da158430e8150972f012c0248ff0971307147f547b79ffa43e426687b682eb2e24830817522d12e2e026804920252e260bc8171212518be317906096f73bbc8b34b2fad0244624bccb2f070e25e25bad4310aa258725b9d56d1d112cce8ee90e123862ccc8134b6d8d9a1992212c0330a1210921a0c343038e07247af83411eb12dae81f81c51ee52da68ef90e32052003c8d74b5d83763f125acd4fd05920bac8094761a0d242d48bc87fd230a1d843964b57838241723b0c72128ed18be8b291690a3243e4772876082a3178c22d847924fa18bc0a88d76969f424c0e28fc49667003c8d64b31966206f40e39054966343f40e09068965b13347fe44c3898630e2278c98316524e6c412881f0ede48b4b7884f1199d2ca66318d7a93072eb45e48197173925ce2fa85f917c52576a7394f10ac9253693e926e9293013c02490229267457c84481c51f7524c62388704925f01340249010925b444484181b922a9245e2668fe503723fca484c149028e4fcc4b948d7a99a3732464cc130bea3042065c105019651ca424c1bf212915268a58fff227609bc42445438a86152218ac94d12920c5244ecc19158e065c5fa46db850e1b6c94148679ace065c6454851a14646240e28fda89874e246008b8b09862fda402c6a30c7617d45fa8b89158e0a2c1e48fe689871f0c96a93e2888f4e6c40f922d088e0cacb7784c2878343ec1e088fc8fc350f4921938705ae5bf420a47d98d5224c23c2c90919c51c261e48b288df71e145d746e5879245b2364c66d0fc2300a336c3cb07820f3c5a54289851220ec1e78b328c9f151c2a790e289f3339c27c8c908c2f40ac87291e1238e003c8d840799b7a511c67c8dbd18762fbc03c8ca28bd702c4097856f1ed1177e8a9910f03763eca2ecd1612d1a422a2a2d08b22c207147de453dacaa06f40e48f7c8a3f3ed4af79154875317dc1d493228a3b2f6c2fa8bdc89ef42646ad44c397a617d45e843d38cda24b21d2c64711410dbe0d488c911ad0d3e6ba85f685730ae42d49630857335042d38d5c851330f41e58b8483f70f441e78b330b522caa01ac2b7006a5b2c0fd83a505120ae42d4851e857317e469e428587a20f3c59641fb83f617ac6c241fb8a7a185a01ac2b706de00d49ce8f63075e064c0fd82b905120f4c2ef85a91b360f445b641fb8fb207ec14285ab1b560f445ba42859a9a0f445ac41fb8c2e130c37d8bbd0b56182467f8b590dce1d943724035856e0dbc1f68203006a0d3c0fd96bb0be63ebc0c3912c83f7080c1f6836f069e5c5c48283bd080a07ec1428d9b1a8a36646118d1716da4a7c74a42858572151430483d32c3e0c9c2d48d43181a33f45ab8c650162) (q (ReplayFast.packedGroup 6 0x563c024891720490a8e0ef96332062142424682538d72536a01fc5bd1bb200141f69633006a0e5c2da81eb054207b40ad94e70be63b2c1008075080a135476e8a7b0a3600fc12985a309fe0a8c12d894d2c3d0a8e36682bf0ac1094e83c85a1092212d4129403f872e37641f681eb29ce3b2c10080750a3600d40ad82a1007e168c27f853b0d021a242b0961f0776096c15188de807f168401f451b9cd60fa47c4804d06e203443c7875f0eb2577c3ad913287d307f428d873f0ebe0342129c6df04a60a7417e863484a7094c043807f01be00ac21f40d185ce0dc41f4403f87da07ac24b94e700ea3b2c7358dd9098e0b4401f904720b23d5c70e808f01a1131e0fe87450f52131a28dc51b1eb606ec825451b838a06e47bd44c788e609fe33384e282a314642bb40d1855a1ee201fcdd90cce2d8c27187bb0e0625042d48962800b16f401a8709000a056c01f969901a20ff418d902081a300d4002815b007e5a64a7381590e1216d42de854101a213540a882cf082a0fbc0f2943d1ba2109413f85a30a2233bc25d81fd0e7e1d0c23987130f9e13042bb8039000256c47f544bb97924e2459786d1125909fe16784d5092e12dc2d0827e808b011401c803d20c912a65ab90f4884b2cc45bd4045975e594449890670a32011213fcdd104fe07f4212874508e61ea426f84e30cce13344498fe084ff2f249c4862e82a300d42de8709000a056c0ac803f2d320344a7385b502a20fbc1fa81e504fe12dc2d18511095212ec01c803b173e06f4824427f8e1216f42da8005006a056c0ac94e7007e5a64068815107ea07941f7940504fe168c28884ba89831f3c3818577009a012480b44bb9ba2135401a85411c4a12a40fe84250e861f3c23987030aee012481481c71fd512a61a18bc9098509feac5803502b2056c02984bb017a02fc16c82950a1200cc7e6825b091a114c13f8088884b2cc4777415183da03ec04b95cf027657c425485a112220544810435da30a45e4834851926e90b46168918508da45e2168c47108d645ea0a8ce2506ba0b440a88a3901ea3f4c0dc907e86bb0b8c26a82a506ba0b1c0fe8dfb0e861c0c026842528d244140dc9076884b39840dc8e2086bb0b8c24b84d5054a49ac212946906ba44dc89480770a350d7618994fd0ed201343a6879b224e0d7489e44259d0a1b4474e42c3858a04ec04b926f0586086c21242c3ab9e025c07d82fd28d23e7c16142df88e6137a168c0f901ee454482e912900ee1e548a642c1a30a45fc8bc913128da41a20a8d1131e6a4572068c3fb080a28ec1ca81ed04f6025c40880798526550201fc00529ce00d40ac815b00a61c2415285b50b7a150403c840508120fd46ec82c103be06dc01f808b09aa0b7c1688589287a054467784c10b46144415f8e6d0d0617bc26380d08d0739b46fd8b32898f17bc692926b2a911306263927d098116269e1927f06010546a1e95dd0cca05442d184ff22b2158434594e482a335dca7286830d161a540a842df89aa0294045810f1b9a376415280350a8239ac16f858905b6168ca7685110dc21b342b08455057e258412e897511dd0346692918522f211b40684b3381a20134024900e92eb39ac6ec89751f0628e40fe873f0e861c4c48b80cf00920bac8794a398da246124bacdd912ea37ec4e381fd0e7e1d0c38987cf2b6215dc5c449c78da245424bac6671e9639ac93595490092245e3688b8891df1354499872500921c14498846d23cd1c967a38fe3038a3fea370ce6b09aa043c6ec80350a82096c712827f01121184068804d0092349480785ef85d20b1a26ac5ef167a2ef2068cdd90dee1c0c38287130e862e245dd81fd01a2133451c42c19bb2539c01a815b0296014c0f682011dba01d44e387250d9a135416095bf0dc20364a3f866311dd1b8676582a5287a577426385a30d9a371c2f3862529b614bc164ce6d059225d47c444c78d9a16842f394e3098d13563668075054a0b7c2b084450dc10b2602682e706e20b245c984d517211c96a7380751d9607b401a815b02961c9448b49bd845a0222392c44500ea0a94370cecb12ea1b44370872520d5245e6ec89bd248a0a9448b866b094e17d47a549bd84da376415285411cd62ccc17189bd058e0c4c32692690ed2168ca7e87cf0a22013c2bb918096670a943b38916938f2cf45d9491784da245c4bac6671e95245e9358d112a911d9e12d8259005201fc06f42df89fe168c2c48ddd0a1101e600294e7006a056402987090b7a17cc0f081df1b9a46dc49283211186094c03c84552bb901e60028709006a05642de94e70be60784492832102b606dc05281df236e373411c807885871a542b04079a9960b7c31b802109721d9c03c85a91781001638482a50b6a16f401a85410ac6015c00287b7122e0b0c20283f5059e07bc67981eb01f6573c30e81b70bc62c84254868b0d1a044408d94051bc6550422d8e2505c651a42308975138e1d8407a8ead21a11d867528760938f03e407b8fd892eb25d4026804b1cde0b1c85e49758dee53f4381872b0e86053c0fe90ac922f0ff408289168f6f158c02b86cd17863022161c5bd0f6e10541f78005006a16d42b180570e122f3c2f18dcd1786078cb4c825b0d161a3408d8b5d1bc637442b18b69166611c47068bcd0cca49f42d19473092e0b0c67789c7280a) (ReplayFast.packedGroup 6 0x7e43814003807200dc001814f1ea507e6026804b217e1b44864419197464172069c06920fa0b9c3fe90b080d342ac3fe905a80bb01740ab847123d243b448e91fc807f004c00283ed006a16f40ac803f082a2e1c4928f9c807f00141f68035002616f42da803f03be2e946ec963320f21b7c2a08405075613540348e9119de01ec335926b091a1c0c38b81910da23fec289845d01a501ee6778e9109aa37640fe873f0e861d14389807b0e0611cc3eb81f905ca1a0a03dc039006e000479e95b11ecd01a626a80351bb21504a6d8cef00f639b40348d2524d601ac37b848d0f7e1f4c38981910aee14442d1849704fe1b448ae4191971245cc8c29117138901a603d8e6d19de1354034407b8a5e1ae2034cdd903fa1d0c01a85410d7214442608dfb05d2137a01fcdd907da0e5c91a82a100ea08047ce94d3046a135476e825d07d219ac9358f89009a10d40684013800a0fb401a8013081224fc01f94e7165a0504348808300fa4cf49bb8324807f00141f68013081224fc5c3840f0b7a58cc2da80350be60694019803f0ac60644229831f0fc500fe01a85b5000a0fb40098409170e24fc2de85f3034a01a4207893b007d01a613a82ef04ae0ecc46f926e807f16f400984090be600d400283ed2c662e1c0d28509081e16d401f926f0ac24ddc36684b903f62e5a01fc5bd002610242f981df01d200d40ac800507da24fc5c39633034a00cc2848939081e16d426a8e6b20f21b7c2a088df0836114c18f88c3007e3494935806b0f7e01a412585a30a2212e438281fb12d901a693583430d1214ec2d182b1092e28e41c384e2807f135473581fd0e8600fc1a081c7039207ec49b8b8d1e7900fe4b6851f171610ba009c0050b7a0fb401a85b50a82376401f801329ce54bc9289255165a158c28885310106059c36689691c4a1bcc5e6802d05c6105c12b80691cde49ac03587050f4245ec89985d7086501a64b481fd0e861f3c0348dfb0e0615dc02590d280d307f43a2876b0e821c344b4807b062e17fcac74013800a00fc0d285bd07da58cc01a85b500d2101451d8b87002607bc4628691267a037a009c005007e06840d285bd07da16d40348405170e00d449c8f1505ae39ac6ec815903be51941ca825d00260ecc31485ed0436349493584b903f605d47c790cb16b1086e2de85b5000a00fc034840507da004c1d9862903be00d45c381a5034251942f68159072a0974180963300663c5416b8dd905d2086c20d8e91097214741d682e91cd617bc05988b2843716f42da8005007e01a4a3284051e2a077c1f682e900260ecc3148035170e06940d085ed02b20e5412e82d71cd63764b1990790dbe150412585a30972144426f817503f707ec14240138b7a16d4002803f00d2101401a8159072a09740ef83ed28ca0c040d081a52c662e1c01984170a1224e478a82d71cd637642a0868924de237c20d853b0b4612e424b821b1a4a004c175851d075a02cc1ae421b85d2147410d83ad83f605d210dc4c7116617ba034c1a503420fb4b199079006a1b7c20a83ad07ae0eac03485630c5e106c019821b083a129696185a2883b12d4252841c8c5f13547358dd90a82146c2d18497054649b43b082d108ee1eec2718e1d1c3209fc0218f23215911de3e78703009642dc81c815121650a8e26a8e6b1bb207f439f87430e8a1cac3d48477054618bc5d18e068547376438182a300962e8c81d451b89fe1cd495e447788e63e0c160891d0ffa421a160c47521dd0a8e3e78703009609fc877904102a243aa129c4e31c3a199c5d1407b809a012c00390bb1ede431c3a790c280d313547358dd9006a15040ef80691c62094c160926b091a11dc2d185110a5e01eca6d87170ed23af43828933171245cc8c282eb054511de24b84b5094a11da246c9c7228d11de7188e6b1bb2107475e806b0f7e09fc7948ea51d5e2caa20ec41b08ee178422d42c18436146c818841d0c6a12d424642539c62077c26a8e6b1bb200d42a082d104a6168c288807b11de1c5c3b487bb14720a8c4e3866709c60c6480280b105d63cfa151c2a3062e271a151c9c51771094e0ef8541092e1684125820704a60b4471884d51bb23af40228f2905824572125c5a1054501a60ef803509aa39ac6ec854103fa1cfc3a187450e2601a412585a30a2214bca6d8e2509aa376403d805d08e61f5c7c181f910c61a0a246c51b26ad092e0ef84b5094a18d428d824b04e2381c3178dc28497077c26a8dd903fa1d0c735824b0446012438184731e81092e0ef810f02b2125c6ec8e6b2c661a5424684610112092c12686648d072e242178724891b13540fe87450f52123434184e28d2b13540fe87450ed639acb1990310a12106c2b086cd04b60b8c18b85ff0d07199c246451bac660c0410d90310a12106c5b6856080d313546ec81fd0e86077c01a8e6b0a8201a42d185111c4a23bc03d8dfb08e63e0c26f82eb122d01ee3e7807b0e05137e0fe87450ed61d0c3e783170bfe563c03dc57700922e22034c4d51bb207f43a287a903be043c0ac9633092e168403d82a30436146c12e80690112096422a862f1e82137cadd84cd203918be1338e8d04da3e6a28dc4d51bb207f43a1810f1cd6146c6fd87030092088a28dc4d503fa1cfc3898e6b098e3e0c24684610112093447f8fed0fae0234806448d89aa)))) (q (q (ReplayFast.packedGroup 6 0x7f42468021245500460ef810f1ba2539c26a803502b258ccaec88ff280a00447c18043044609742f782d11ffe075c89d4223808602242308e730bde199c69285488023077c6e894e709aa00d40ac82c504ba0b2c2f781fd05de088c39f80110e2656bcad891a0859750146e884d505a23494172870100ee451c3be882d071d0b16a02810f1ba21354b19808908c2114c73982c111d2081c177425f858a0b5431a424d8812080c2dc81df1ba200142c784050b6a539c26a803502b20fd4b19918b07ba0a94b0686b10a0e1b742ed86cd244a158447495d908aa081c14a82cb021e39b4044825d049a08b417782d11a4a097c37f9063225e455c3a5948485df39b42f781fd0586473c8e6846d23ad097e6e884d505a20b9403b9137225220b412f42e59a4a3bea165cdd109aa0a9416782d5280a17847128069058607f4692848d0582396c2a442c38e821d0c3a58703009a0124497900b290a3f7a160cd251df61232123c3b50732254210dc6810d0e15920fdcfc71092446a002c2030009034690590a10a32481a05ac56300ae1b34a3f88c4805b0a4c2c482da800b00b40098005006a16fc0688dcb1ea2539c59680b503d607a42b1868b0d9a5684ae7932f048e0bfc9e040d1805a3f5c0028035005a17dc00985bf081210141fa839d03d65c5c0f6815b2b42025cae79227058a0b3ca6e84e511b6128ca7f824f0586157c2ae845b01a238f471f40d18bee025c37586b8805b00b492a80352a5e531ca738005149a158c96c8bcc805b00d4002802d0026276c3f784a32c8a16fc98180d107da07ea068c0d10fdd07eeb198099170e24fc0fd93cb24b600cc0ef926f08ae17ec332402d87ea004c00280350b7e58cc10d94e7165a54bc08d8cf30ac61a0436692d9005a00ca10dc0350026086c2df8005054310142a286d110a1086e3f7964507ae0346b4c85e302b616fc27285630f6e116a03cd17503763f2a00bcfdb03764622009c005006a171c2bc93f30026276c20480131bb200d400285c70af24fcc60b85f713b610141fa8545264609b400b82a507ae03446798de3036e1ae4088812500f21cbc78940798b8e15e49f985f70bc6305c1368dd92a063e2c2bd866b1d460ac410d843b107201e210dc66b0582305a068cf8b0bee056ca1c81df0436035475d4017806a171c2bc93f3182e15141368dd92a063e2c2fb89db0a820f7436f83ab01a2077c6f186b90562005c1508ef6802f00d42e395030af24fcc4ed83dd0dbe17dc1d58545264603440ef8de30d720ac460b826d1bb23e2c2a091831e2611942648373002d0b061368dd91f16125c03c42b18aae154a068d3f3182e15141368dd91f1600d42a0930901a23bdc0bb82a183fa11942649138802700d400285c70af24fcc00982a108123d42150c5c70af615f4ae3828587fa58cc461425380961cfc3a1872b20021c0a125c21b1e4d004e01a80050b8e15e49f980131ea237f4b26840507ea03e42ec81eb03da056ca1c95a12b9e0b3c24b824b02ee07f43a287a92b76427c0dc91208497125cb2685d904da37f407c828500f341b48c18173009e11942649650802700d400285c70af24fcc2a0824b00260fb41fd81e103c65a646f18dd10222094c0fe873f0e56547c02ec37d21c9003e80491452172458400791528027092c01a80050b8e15f42bd8415206e017400980fb1bbe09ec03c95c484a745ac784938880bb395c02e424b806a00142e3857d0af615e49f9840507ea092cb4c85e307ba004c0ad82a5058a0b3c07d95cf04a6377a142c03900764162129c25d0b8e15ec4a582e3049e116c6f182531222407c0fe82c70e8a476422791d484a742e4801916120da30b48ba424b806a58cc2e3857911ee0f5cad090732032155435c901481a340b40688f091f4a40248b0906d230e454ca69893d0c0605cc059423da80a40b4678823503fa1d043a1874b0e0642144ff8229233508d60bb81712d0d086e26484cd206908068298eae81a33c247d29003182500162dc8004808b36348ad816f2071004e0f781ed02b65a62002c5bd006a16d400283ed2c66004c0fd815b02b201142048105170e3eb412480992796230c019845324dd0116068804483f70fb4b1981ef19e656841eb93cb170e1a4446240d187da03441eb93cb06be1052068d5a103da092403f823c80d311cc23a846f240901161f685b500ba10541eb95a103de539c022405d880a28ec7d68249052e5712022c3ed2c6641e436f8541082a13541eb95a11ba207b4a24961d092e12dc2d089110d723894a6d803f0a461c0c3a181fd008a28e48ae403f809e01244a486d12065004e00285bd07da58cc83c86df0b6a00d4009803f081209e45c38235244e4f2c14b831b05963e84937842108ae2fe201fc013000a0fb41cb85b50b7a00d42a08dd903f610541eb94d3007e539c84b952f24aa1444298816719de244c02e8e6f24d61bdc382875f22be450c8b980d122a1017667781fd0e7e1d14395875f03f201746fd8e4f02a6435c86380d121cd00fe002801303f616d42de803f00d107ee202827b170e08e2034c3ed006a37641cb8541082a13541eb94d319de000c3358e6f24d601ac37b87bf0e561d7c03481fb0402125c25242019bb2094a0fdcf83229e03448ae400389aa07f439f872b000607e42398e4f02a60b020fcc1fd0e86) (ReplayFast.packedGroup 6 0xb1e1e783d114c1010e3338042858b1194225936509c1038e0428087072903860718b8f01c10b0e58a8a9e81a3199c06842c1978e34ba15ec2bd095206f40e3904c857b452483d81b922150ac65eb90d921aa457a155c07f0106546a151ca6514ea048c5314285a4ba116a13fcf9329a5097e56e82599576048c553425394f242741f383e515490946585824d956a2c6c0918ac8847b25440d2803283230bac173819080f7539ca9793f30292021403d420f841e3b1486e8375235508d68488fc3038a459a10dc4ff04364e542b1402da9da00b2111d045176108667cb8e80842b13c4261421387c22e82065c105019501de03b895c84233a4c0db420f9d8a0dcc1b890c08197032cb2f420b842a5b4a103d2c923e108067268ff521b5075e202841113b5069e0d381771f61069e8b0817320d9068e27f85630436159499a853483230ba47fb40df8df62fc206ad1e1222a070c7de40d387ea372a04dc0f5058d01ee28385630aca1b34407407789fe242202ec4cd163d01161fa9162807f158c5a785648023248402240038c56123a000c035000a583435885070dba080c8c58001242e067cb08861f0c4e18ac0d1952f00220a94001803f0af615f42df967f050a01744ed8f8b1cda30ac60b8dd9080a0fd42a28de32c6609b4adf850f041e1ae415884731c22552202ec203006a001436e960d2316000490b861f0c4e18ac358819f2a5e00442838003007e15f42bd82852c2259fc2df81a30c661504ae7954703de374428783f507f60b6410c8de3041e1ae41588e250a46003c02e825303f900fe2e380218aca5a7c2b14003800a1b7401a960d0406462c00092170c3e189c31586b1033e54bc00881a32c22014c0ac81df03c2143c10380030af616fca1c967f2bc2230c0108c2b021e26f2010c035242e189c36e960d0406462c30f862b0d62067ca978011054a068c0c9848f16ea28ec16780210d72183c71294e9007e50146e8807703fa1d14161876b1bf617fc18c40779ba245dc4b382e5041500861528035033e54bc0c98021007f08d4032902f007e419c7ee80d520c500fe0b99160804300d40cf952f280a37440c985850a8208f46e891771d7a38c496287e7040216b2008c3dd0136276a001c005006a0004029850f033e07840ef86b12a5e485c31586270c66462c101960d0dba171c39b87ef13b61f1c9918e6d080a0f7460b80e7060e151426a82a5185650f413682130bde1ae417294db24bd000600280350d62141c2da80010aca158c36680032a5e0524042880e800700d42a080050d62583410185b50b72000428385650d1a1b342b195d90022000c01f802107fa398a010c2030b6a16e40018001006a0014b0686b10ac657642a085070aca1a343668011231600849c483c10bea227201fc035000a462c2a086c912da00842078bca80433c546ec896d052211b40ba826f004207f41298b6a804309bc0ba8e6d2daa11dc8b387bb04fd004636e95cf03d207bc2c7952f286258741f783fd07f601fc07282a504b239cc008866505a50046706806909aa50140fc848d2a921d82000c003000a00d42da85b92316080cb0686b10dba014c0ad94e720ea004490d84250be6187c319862709261254350848f01365274019808101ca0c8c51d820f0426084426a86b919de12ec03494db03fa3a4439f87430e8a1c4c3818157007200047f495ad21350046002803500a641d4a738159000616d42dc918b0406583435886dd0b1e077c0f08b75127203a400885fb124a103c46184d508c200fcaec89c30d9a1f843328e9112760af4735870312f21d0c010403f8406539c26a8053006a05640f0960d16ea249446181df01d239b42418053006a056410181e12c1a2dd449288c308c2077c2fd82a529ce24e483a918b0dba115422987e10cca23a415e8207127625e4161802183fa0d0a008c1df040616e401a80052c1a16d400181e116ea539c0ac918b0d9205d4008840f172d0046a738f6101d224e420a8f1528ca0e5413d8301171609744ac88b3055611cc33384cd2619000e00280350b6a16e48c582032c1a1ac42838409080a0fd41ee82a5002207ac0f785650ac654bcae786cd2bb2080c6ec84d5006a150401082e3000649140348e25007e0a8c0fe82c704a6381201fce6d09aa11dc3b48313008642b403b905d185a451a001c2e31cda376426a8cef00d2000c73786f729fa1cac0c840219cda080c6ec84d50a821d9c7398069000639bc37b872b0322034ca7e4011a9ce00d40ad800523160f741fa8405081216d42dc82032c1a1ac400882930042486c0f6862707f21a841818251232d008614982e309aa0a940ef8dd129da0c041c493c30b1200b4a18808100fe4a04018843b08b65014034803f1c4a53f438194d90919004610184050b6a539c26a8035000a462c1ee82a507ea10242dc960d0d62004440e921b03da187c3198493092a1a8406f82db1bb20d3c03a8edd01020db421d82c88023539c002803504060fd4b19907523160f741528405081216d42dc960d0d621b742c781df049a199476f825f002239ac010807b034e45bc4b288c880f7075c12c807a834f374426a82a51c6249a40d381d7810e110a0d3c25905810086a738e6b03be374400281a709aa00d40ad963320ea0a9428386dd16fa0a54712863500d200fc31b87030e86)) (q (ReplayFast.packedGroup 6 0x166c00e81390e1603a4a8b81c90176103caae851129ce046400484272a8a14b49e7837d006a150472e8ebf02f2003200ecef32a8a04e405d95168037002c6bb80050012109c34686990ba2174c1e08565002604e47e0845f1d66006c5058a1b146e4a146198429085a382c2248e088037174c2e886990d1a159400980050016007409c845f1d660f0400d941b0d36072402d9321081e3bac1b2947904e254bc288800c80b7174c2e886990d1a159422f8009084e120c0e48eb30782016c7e0810f0baa174c08d80330116506c00484272a8a061cb3492671cba22dc288825d07c104e61d59516803b1a6434685650782006ca0d8009007a18b430d85d10baa174c779954524c60eb425487030e86007422f8e7d03fe02ee0e4805b8da23baa00ec5d10c5a186c2ea926309520eb400d83ab08b9004e00580050592545a005c005001653cc009955d003a539c2d0809700b6103c7b6405b803a025ca73869b0baa016c1b280bb046e01fc06440bbaa2e539c34d8365046605f408c80bb054a105c246801d01165574288941b0012109c2e885d50ba606f4241826f08be150412b9543086a0f8410c405b82321a3434c862d0c3617442e9954505b20324040845b0ac25c1a009c00b29e60014a0d8009007a1a3434c862d0d361a4c30d85d10baa1a1400d83c10aca016c09c93f9081e0d9493183ad09521bdc009872b0b4205240a380850222108c7598e7d2a3e394c3688e468273001400594f300b6545c316861b05b204ec11986990d1a159400d94f30012109c2e885d3037a09bc00980bd017e22e409c94952b8104ee2ea823905561684aad405b8d321a342b2869b0d0a3a2c31683b90ba2174cad081e908be3acc534899515f22b041a781951ccd002e002800b19ea0704a8b400b800a1a6c2ea800b27f20dac207805a80171a6434680050aca006c22991592836002401e84270d361a4c2e885d50d0a002c1b38e25027608e41b68087075a108c38194d91a6104ee34d836700b738a41ab400b800a002c34c868d0aca026400d84532836002401e869b0ba2175402d836b091e0a941fd93cb29ae0eb420087030e8604ec0d9803503fa348448c413b88a6006c1d6941b001200f420087030e861674ae781fd02bd016e31694f700b504a62e88ce080b728ec408400b800a1a3434c869b0ba2174c0e08129027615940f4845f08ed0016002824103f2249c204800a801b002401e84270e0a0134960805a801718b4a738361067a105caae85112836002401e84270c36123416d83f91cba07f43a087430e961c0c006800b2632175c11441f98482506c004803d0d1a188c34c862d0ba217542e9801b0782159420283f5081208547e0830708be39cc12d81f91cf909060028d770d1a18ac34c85d10ba61a148ac85a3119a166412092b31386116c042922e82bf08640af4241881210141fa8241013e188c31685d10baa4b3499d807f0e45090634c868d0aca006c22991592836002401e84270c4618b42e885d50ba60c1c22f8e7304b607e4698415f88a64564a0d8d21089e0c547404005800a53cc34686990ba2174c120955d003a539c2d0809707ea0f6c0f680c902be020422d856084830fd410ac62d0d360eec0f585d104a1004e34c868d0aca0f0434d86851d16506c004803d0ba2174cae785a303d2144422f951d1d661c145708c331c15001620491590d1a1a6434d8685080a004c67a8e8b0b46125c10a94ad06d250840029516842b0fd467a85d503da08542518a350106531210ac48d0c5a1a6c1b483f9008a0a9410a8049001610746ff8df11bf209046fa421588a6506c004803d00d61c0c3df8743042a07fc24942159c66107426682de8027101425a82150b3a175404c8a350d360da41fa880d07d256841eb81b30026545a1f4c6990d1a15942e885d303de117c75986b31e3d085620285d5096a026451a83f90d360da40c986990d1a1594246845322b20ef4a0d8009007a109c311862d0ba2174cae785a307d2117ca8e8d311d660fd496386b7060e08542238804896b18b434d85d11c860fd467983bb04a112a613882651d8102ee77882332a8e022405d88b8894b05c496342cf859e4ab2251c68d0d321a4c2ea8685251638b224ac11102c1124e34d836922b2113ca7a448f8baa505a246c0471d2e03e474044779d66265222ec009007a1bfc963870d1d2e3964b118dce87f30fe475382671d510f0692c83c0882f105c6f08e9a88a755c4abf444f8012109c9d941bd9dae397c0de8e8088870f2466593731d1d07260e48e9a886b002401e94fd1c9609b4ab3442fa5d6238497b441d9bea37dc0dc8df0882f05ec0bc8e8287f33a9c76943e98c5617542e981ad102d0f86aa18009007a011c26087050e2e3cccad88e0a87833a6c0b78e40875b01340258e44839337a40e48f0c8383256caa88e59038238521d5d56d16e6373c0e18e5887330d6c20a4395804a01bc0a1431986322aa21bec1b3285e49ca1aec5dd12ad0d3e1e283d115950b3616692ac86874fac7d54341958a2c7218ccabd02462baa18bcf4522b90bfe0dd8fa885df191492942e98a0a14e2172c3cb15410b563488f1a85a30b441b983711ede42940dd90aa85a30b441ba8fa7227606ec88342d38a7a594a168d0b11eea06ec85342cb8d821af455c42c9aa7e373c74481cb1c29) (q (ReplayFast.packedGroup 6 0x88436689c320a2111426b84870cfe12742688d9f054e0a94157884d07ba3c1a110c0cb13d9073e45281ad8b56414204ed043013a168c16d81ab035a267ca4b881f242a53bc4c383170169066e2fa89ec816b17d44cd409d933e525c41287e9132a26244c9972d131500b62d1802d013a0d745078b290d460aac01a88ed016a066c0e78e6d12720c2409183c906160f944808c5d18f20a444b68175046a011c24c851901665a420e7c6bd2b9e21a40f685fb0326260c3728c4d0efe32c20cdc8ed077a0f6c9f18b51103e0c240918c6d18ba326c5a084870db502762d1802d00020aaa03ac001156a2c645798ad9153e0b0c1a7402d8b4616140168075120a000415b8541119e343404e819b0b5e1e3439f81cf079247fa0e7c2352daa05d426e81fc8337343447683bd07b6526c41386770f624a6c2fa8b7e813b18ec68680ab0cee121c26b849d0f62209c04e40b587f60fd47c088e280eb00b4021835d2139010e5518af715722c7406b83cf025e0ca431d88a0805b168c2c282210a82141c0168905000223b405a83ef00ea064c02388690086066c0e781c98bea32720cdc1c90336073e1f188fc8337066c1e483148337526c0ba82351052066c39e80f701e6073a0e4c3bd080a1024a4d84d51bb2207c90a80cb0337526c414873d104e1ec40cd81b301624a6c3a381ce836717d462d419b8bea2cfa023c31b07b6362c6e48046816b168c47680b4819736c447e40b5816a10bc2fa8ac72afa1bb44b940b59b5a53bc41886f9013b110ca4d40758dba16641a5861f0c4e0fd4065406987fa0fd478a8667100608d2016c2210b460b2c0e482df158a00b403a858f013a0a8cb0e83d127ea209c40f87b10fe6485494c83df06ae39b42a080690b0a101420484d51bb202d46ea8334816b227c12985ad0fca1e34381873f03fa49b204ec3db1b160c6c0d983df0bf6011c04f83351b9101d6112850711b201d404e859906961b0cae78d8b05260c6c31383fb042e0c12016cac50596168c2839497103e485494c83df069600b41df83dd2c3a0d5a016d06f05260c6c0cd802d013e06bc09080b51615066eae79431060201fc0cd434b80ea02742cc95cf0636189c9e142df839208842d1939d05b6064c0af82df156e2a8457a8adb14e60e1409783cb01621dc435a42df835606b418b815f05bd0c5e36696c511be529a16fd39d292e20943b788270f620af612882538bea2b5c94d8a6e83930b2c12982cb0b46088428382db06ba072455b8aa1151a0e1419483e725621f7c41986cd294107262d181ab0596141c0349497104e209440f87b10fd61dbc90a929907be25ac53e83cf0392587473682df0d9a1594128929b09ae19fc3008875268e135418b958f147107261eb8b75039208d2110c03504420b8c10c8cdf057a16ac52581231551031e064965b00fe031a0d9d299036620c437c844324310af666f8ac5292e20943b785ab04a108662d1939d05b6057cb0e82bd0432525a0afc3eb273a0f5c5ba815e84431af41108253958a094c1a542218b460b6c110835d87aa0cc4020836704f60fec28a94cd046d088635e8241253225ac0c985f9161e0f3c1104241906620c43e286f9292e090204ec09d00e90d5e11a8b970cce103c78a42df8ec617d454e8a6f15ae1bf454440758be63b2c2048074857b29cc57f8aa115ea17ac56d4219904a1f1441387b104320b7c54b8adf081a2b82021c9391f06102402140cb800a17cc21280cb0cce0af2164c65329760b2494b422186ae16ac4468adf159e2a5c1108ae286af2a64569889515da088457d40758cce01d21a7c329025e0f3c1d2431587a22cd216fc5ab25362b4a16dc8eb07ea23c2164c6c515590b1653694ee81af2a8c1c28ab8818f573c06380c9060200a406b41c989ae09440e442ab956a0a16540830884af16ac574425195522a5cb8d8ade84832a8457f840d15e9086653485ab14cd085656e84d715d507feb338be683f3197c94b92b1176d072657484d715b50706329865d144506f609788a083672b4456c8adb14022a9a0bec5790a3500560b5801482bf0f5c89f40138a0e004a09dc2e3087904e6198850c825340c40f640e982de247a05dc4671b25018e1e7903c808f186442e4013884223ca004c64900c50016002862b0c3617442e9812900120a1405d40098012011c00280131bda03a409c80050d26250c02395ff1cee28440e18f1126f2549a074c0051e761a4c4a18047001238ec28c80e9027312642e28f3680271a4c0028943008e37cc00941298b86011a02dc8ab0ded011e023805b0b7e52ac02b805500a600142e88ecf1e5e306c1ae405b808e014402b8053000a1a3434c8719049613cc49a404780b616fc002805b0ba2174c75080471e5a001479780051e6e13240048427097a174409495391a3e04e4abe842d0bea354209cc0050b0215fc20493e1118617e452f8f108253002420c82c50be2354a074c5d11a11016e0098693000a250c346869900b602ecb9c8f1c8177001479d868d0d32158479785470871016e00285c680271a4c002894300123cec71d85190025001600280570d321a3427980530ba216d475989550be2255a00ec3ff0765006e0868481036900162dc85b50009004e2e8957d025100360ec93a2800b16f4002400b82b600d2002d41b000a002c00d80132aba) (ReplayFast.packedGroup 6 0x2a6c19487d901621a8c2a18611093d08de01685310b360f541ae8b8700820e4411b43a596362b7458e8a7516121824a4d80b1253a4f5a10ac21516350df60a38149005e0df21c6c8451abd0df6042843a830335f4696934f104a1f143b785e51b32158c9178181156a0d74b8d8c3a86bb0f544304357800a57641ea8331273a217c367836b06ce50f41fd93a50bd10c164228d4e847b16ac4c841cfa99a08f209fcb01163a2c2427a81ce818f0f449ad40af955e0f9c5424077955a0f9c541402d80ee00b42cd80af060a2912057c077018e00b42cd8001006a0894992812b015e369c6958dbd194212240918cf707da1b5c9ce936926e236dc5f6828117020f9c32587f6815f166c09f828f015e34b418acc5d024632c2147c7851b5102be351924d10521cf440f922d0faa20943f488270f62190418883c9032a348c40d81d1039a13f427d828d051e02bc33a853f03fa1cfc377897f0b522502188c31119f104fe351800107da1b5c3ed936926e2064c1408b51250e209c414873d16ee0f440e880b11a32349c5178d0280ef01dc28b8077018e00b42cd8035027e0c5460a433f82460d3a18ac315067e32941a7c5a918dd0cfe0919744862b15d467d429f8c1a36ea09fc0010dae36b203bc13f018e00b42cd829f141a29243519289103e4854a77895309fe17d44f4897714861dfc36686d7137e1584b62807704aa587c0d288de853f04fc063802d067e0a7c03b831507da4f2c1ab848b0b520d3c50b43578bf2287a1a7c6a3251220943b788270fd61ec431d8a2713ba27cc4da84d70cfe0e14194883b1026127214fc29f062b41442d49732853f0c5414f42c5858a285a19fc02d0b36254c09fc13f005a031c000859b006a0cfc7ea834f0d464a2440f922d242a209c3f587b50f620d2c1e485f90bea367409d84f9173253ba1a7ccd11a9d0d2e3519289104e1fac3da87b1188e339c19a8cbb0efe04ec5d3433f8dae17d42fc8d9c866b1a8c944881f242a311c0658ce6827f00b40638001044a00d4992812b0d464a24414873d027e0a7c19a83c9032a07440e6803701de0cfc2d48780867f1a8c944881f245a1f5441287e912523414630848b0d821f242c5853f051a0a3c27e84fb2df207f219accb50b52329a14fc6d716f104fe351928910521cf440f922d0faa20943f488270f6a1ec40008225264a04ac2888489062a19042fa813f07920654691881b03a2073433a84fd09f60a2c146828f015e14fc0fe873f0e821c4c3778799019e12144a2812311e904fe3519289103e48540008225264a04fc27f9411158e1b342b0845708aa47fc2d494ef18820f7c1f38ba10cc60c7cb62829f006508461f68f6307aa06941084315891218ec1f6939d1ec64da40c9828110d60c2c33783d28617122431d86d52512246c9cb8826860b21e452d40c7818e00b42cd8b05018e2c6c16fc5a915cd031e01680c70b36568a063c02d0b36031c169cb07163a0abe2d48ae8818f00b4063859b02f907fe62f8ac282fb17e458140c7805a166c063973b0b522b3c2d4817d036316a418c417d8d7a1a8c944881f242a4a641ef859b055e01dc0ff829d267a0eec204817d0362027c1c485f515c905f608d812102f907fe3518a7f0efe2aa203bc6890d2201dc99240c7a6561a8c9448827103e1d8c06385a701af17e457d40c78faa1a8c5808add09ea43dc48d8acd0326018c1579227154629d405886fd151e4afc0638ab901ae10146eb884680c7064c31d83fb07fa0fd41f58a8f157207fc55180d7079e0ca4031915483ff599c0ff8a7505870c3c169407b80f62c72157d41107aa0df43ed42a795b2356c54f41cf96122b7427b8aa280f72c1c2d38afe805b168c0e7802d133a241448c402d839e168c01682a7120a423a016c1cf005a168c153918b055e01ec4768221997a525c40f921504410abe8c5812b197a525c41287c5114a5a0c155c9e5024627e2153c02d2aba073c2d182a70a0e159436680b4854f04ac4cf899513264694a4b41cf805a168c0e782a71636241450742a78b460a44000803511da0a161428c9b0be23252151cc791502333a148c12b16322bcc56c86a3269e20943e2968315fa01ec55a824d0efe22b20e7c5a3039e0a444828001056e23b42fa8c9f158e065c6bc4291839e00b4aae85a30522141c2b286cd10d90a460e78b1d039e00b4095825395ba2c0457b91a5269d073e2d181cf120a000401a88ed0393094c0e4812311f9094ea4b881f242a17d406585f91925073e016955d0b46073c283807b0aca1b343ef86a32512207c90a85f515ae2acc065877f18ed073e016932d0256168c129952f013b073c9ce86a32512207c04e92151959094e09582db039d08d655f81231555073ea4b8cdf013b20943e296830b562b7a016c02d013a073c1ae8918839f027401681cf06ba423a0e7c02d013a08942d1835d039e32f4a4b881f242a53bc15986c3044317d411041cf86ba073a04ec02d0b4602744958918813b00b42d1809d14ba285c51989dd292e209c41287b10fd208d428389f3211e0e143ec890505b625ec0d586cd0aca289c9a384d7108a1464843423594ba525c41287e90daa28cc4378871147e180435f84ed0ade0e3419f8f311c6e3a6204ec5a3005a2854329809d120a32f4a4b8827103e1ec43da87eb242a53bc16281cf0bea))))) (q (q (q (ReplayFast.packedGroup 6 0x16742d08b1d016a0002021c02d0b4201042ce80431ada36a45848001176a339c05ac3d5018e0fb46724043805a1684020859d016a00040218b1a816b1a8c05a881f0faa03cc58d8d7d1aba59f48ca8a0e81e71a8c05a881f245a1f5441380f3025a04fc09686772d6a47fa005c6cd07de5b140f681eb01b2002c28488df0ac104fe3668af719a634e41e481950742122c32a8c7d07be19ec2c5919f16ce13ac32683db06364f142fd85650ac2586404b955d0016115c6c7412d800a1b34112833107aa217c4638ce509d6064c1f6858b09162baa079c0c701e619dcb5a88fc81e717d46bc40c786620f544368b871ec60fb49e5885a816b511c9434041805a00d42ce8041008f011c058c17d1609011e2d485a715c1010601a91be805b011c0168427008202c48478cbd1232525c413881f0f624854162884520a102c601680412bb2168c02380b113861b3448283970b4602d418440b1818e01042d18047005a109c05888dd06de0f7c1f883bd137607e441988310f8a1be49f18a3d0bca28c2058c047133e00b40238041018e0e5c2d1842701624eac41387b1061208f450588451435031e01680412bb2168c02384271466285c0638a3f13861b344bd40c78d4e2974b7385e4816318ec3238a128083011c0168427008202c42cd8fc9013b16a4828407582462782034c3e312f9010601685310b36011c213804112a602c40488427016215041cb932b2b463d8c1f6923500d2091c03a84050812209c26a87b1013a2834522819d108a1e4c39d409d9ec648d403a881f104e1ec435e85a90b0e288c90a92991412215442c89e313a251041f38385108e02cc7684041805a011c04e81930a62166c21383ed0082254c05880690123182c523406981624cac0488a0d148a275ca458069104d02462d48a230d461af450a865325124b0c504885513c627444138825029617d4244891b06161dfc1c283290f621dd41bf867909fa13ec106849f04ca024437a40b194b6297450b86a325120cbc513409d8b36011cad1407596a24eaa020c3d5008101a62ca8a1c80834dc4020886111ae505a031c07d01b9011e01680470b46018c0348035000201d44768b290bea0a7a03ac1a9083d01a60318b1d158a011c01695d900c6168c58e825715fe2d0c3f886c30fbd018e02385a3005a018c034803500ea000447684270d460274413881f242a0a143d880cb03662114056c5f518d5027694493e3249a0f246584075884e34345079497104e1ec4422867680d3018c01680472bb2168c2138069168649bc361909d049a525c413881f0f62485412c80cb108a2aa2034c02d008e109c03a86a3013a209c41287b10f8a01a42d58821108a2b4a04ed289249a2b6203acadd15ee2c0432d934e80c7011c2d18905008e168c031858d05b501a656f85e515c1018e04e802d008e57642d189c30d9a158c3f8806305b606ac917934700fa0d74a1886a300ea4a240348827104a4f2c3d8876f0579027601680470b46018c04e82cb06ae1a8c03a92890ca6090410c8825252e310c4b587c50ede1034b8d8aac813b576421382db0302010c436822506621b0c1ab4063abb204acaae837d0ac6094c09585a3013a0a42023c02d0b3614c403180b1015a166c01a8c150a62011c19f87c0808f0b04000842719f636f465281950c7a031c5c280f3245a1fe406f83ef008e0afca5340f39b7a109c3d7838c818f06549a88bab050e2d4c3d740ad806a144421380ad01e61a8c1479289018e209c09187b118ae211463340f38d7a03cc1e48195024645b42d48c6d0bf217d415f8ba9294e324a079c83f0621031e1a58caa815b031c0568da91a3a1a8c94488270f620c12056c0010d4602b41e48cf9025a4a7494440ad87b615049f188270f6204b4056887b1a5902b69f1881f0faa48b441387b50f6205d432384890c8251049eb8d23103602ac07980ad09fa13ec145828d12da2d942bb87cb0f9a1c4c3c686ef0f32033c2d8848512fd04b667c8cb5108a3312063cb51018e1b9c41387b1025a36a41828d1c825b031c5a886e7104e1ec4096819516a2031c37388270f6204b440f922d027e318430a8b54827f031c5a886e7104e1ec45d594411706135c5af412d969a2eac65a40b1868202c41e48acd03622b0a058c42727c6209c3d8813f036207fa03dcac102462ab2031c02d0a62166c03d8063000200d4198966726e20f641b581a1034a0784118821b0065018e058806302be0b4c1e78a9f15462a444b5864280c70b4c0af82cb0162109c0968827103e1ec490a8063027e08dc56c8a9f156a2a2c354877e846f4a641ef93cb057e49ba09fcadd16120854a20406382be0b2c031813f0591057e1eb815f257d04fe1ef922702be0eb403b412da9360a9a031c3d7163604fc0c9806327e102c6198937107b20fec1b3407b805a166c2888427046e000403d80b105ca29ca058c001058d01ee00083a500f602c41578b06816315040008b5127c6209c41287b10fd61fa4058865307562abc44d8ad511322a6c1c283290fb2128430085ff114204b438243aba7c6209c3d880010b52299c5d58ace81632b645388bab160901ee00083a5265601ec5a893e3104e1ec405883aa875b0b242d380ae85930b24b6f8a8a87572be45698bab14d102c60008b5127c6209c41287b10fd2169c5578ad514d6) (ReplayFast.packedGroup 6 0x275c3ec89e88303291c5228349102901a6305804309de1af435381750ada16a409283ed13c6288c0349289273a20944e887e90fb101a610d806925621814b828831064e1be49e593af136105d62bc908f02ea010c03a90512c1a16a466641758af23d0c0ba8579211e010c9a7881f242a16a40c081c10d9a1af494b8125034225dcb6283430649060602182310302280a118c8fd0af217d411840438af2010c51942ab8d521af491940438af20494155918b008628a211fc183066904964cf8125103e48544d0834b047e15b44d0899f069e2614092881f245a20943f4898b1b6a26349ce87d9131108fe4d0823f047a265211fc9a1133a267c092881f242a53bc1ef86bd06aa266c41287750d9a0d5c10d898b208607544c4961906520e1411f837f0296504cad1435786aa266c366899f133a0d3c4c28125104e1fac18789912b4619fc4e18383131d0d562fa899c869f410c4cf8125103e48544d083d713164ac410d83eb273a0c6c2fd942105210d2e10d92b113150d0e2dc85bd0b6a08da092d4971339008e011812485bf008c16f41d58046075211bc023046d07e601181f88017008c00541b1804606c20e7c023039d006e011801a8423008c10842e980460ba21a0c02311790cfe0119140866f008c7a64335804622c209cc02302710cce0118946865f008c47843258046143a18fc02319c90c76011839a8617008c1d34305804623b2161c02311cd094601188e483e3008c46d41b5804623420d7c023102d057e01181b48267008c28540898046232a039c023063d01c601188c280df008c460406d80461fea02bc0231045015601188ba80a7008c248405180461412019c023006500960448023804604cc037806d00e201cc01a80248047015c029856300aa223c011805700a216d412540558406014402981e92c6604cc0d7839500ae0004037806d00e201cc1f689610a0e15ac34883fb07ea0d9a011c06d00e6008c0f880548047008c037807100da01cc1f988a880ab01bc038806d00e6008c012c3f71151008e01185c52c65008e02a813300da0094011807302be0fb40db82b703e35834274415f80de01c4036807300aa22a444488a3263a0f7c4538a011122167c274405587fe01bc0128055028207c202ac05100a607a4128888b0266057c1ed88a707920fec1fe85b900a9057e0f883f5004a04cc03680232492094402880531b96508c0f48133111621dc1e2805700a6158c0af889684a304cc037806d004a008c028805300e207a445183eb10fe07c40a0966707aa492443b8325058507c61fa81330be63d44258954680ab015402880530c2d04ce4208133040658ca099c1f1032604cc43941f19b5e0fb40f8413387da0fbc429821b0266213a0d7c57904a104960928337035d0b9e4d781ea85cb00044f742df844a234402c42db8fba02a2169cfcb1f660b9c7d442cb8932260205ac119016a0582164c6812219054e9838152858f11c4a3042c586b6534a15ed48328110ad61a98058855f0dd40b5940c854f000410d429f8002296a148c2d71d9a3e4a05ac55b0aaa02d20e9c12103a64dea146c29b11bd0a2e4d289b4850b198c93e425992e2234a10cc2750431095e1a187fc84a719249888765056909460299328848f122c32486db103e2202120c6a30d7a5b6a11bc00b0b8d08c64f681971459086e4dc89c9024626da0cec33303390866a1e8922836706cc58d420d8caa1fd20ffc1ff0be217e45f541ff92e62f920fcc299218906ce57e85a7160906c62da800a834b06844e48a55140d068603489df07ca26da023c047237d067611883648333243c664407580ea27d20c0c19713dd05f604f94fe82eb278c48a89f682bf193c338400b8b72002a002c00506a9033600280cc828b0014a72413f800a0662096c0052c1d032e002885e816b00140a240af800a536a054c00527a50166002869e805b109ca20400b805a16740058059148e16745248fc9000a167452486df148a1af4a4b881f242a4a644cb80af053a09544a985f50152290a057c06913d1016602c800b005a168404e908e815b0aac5194059801601643058a5c80b3001436f800b005a16742d080ad0d5a01644a995a30b52288c4f1970500d217d414e8255144202a636696c50cc61244a3980a9062d016605686ad1342296c9448825103e1dbc3ea89f3144e59f40c98f63246a43fc4ee89b500b22942056ca33008716a450c404195520ca454b400b805a16742d0800b00822c1c0af8c148083002c021802d0b4201042ba85a91a6e065c1a740418016010c016859d0b42057c157400b80860104016859d0b4202b435180cb015e02d4000828f29de0f7c2fa812d0016219c19a412d9732311c9588ba6816b31c457740af8d4602d40af8825160a2bbc3b794ef155e02bcb8d939d1535032e41886f9016902b601685a10b3a0104021813f025a02b42d4895f198102b62d48175000205f410983ef015a002e366800b0cc618746798b272aba1024207831d06360d8a056c0cb015905f69588c4107920e8a0bac5a9157a2b7c0cb8aa8827f057c09f88310df2525c16f413f827e0b7a0afc00107da3d8c1ea937111ae216a09fc5a9292e20943b780c7273a0942096c8310df2110c9f140f395164ac455a40c795524ac453f40b5a5124ea2021c043005a168402088cf1b7a)) (q (ReplayFast.packedGroup 6 0x1c77f805f0b96058c2a080eb0f4a1f348278f030ab23c2c236815081d701bc0e98e65022a001c77f803d0b9e17342e4879902d23c2c2ac8f03009e118c3788431012a023c24b8e010fa2376a037c1b11e1d01962da8f0e800f001c01dc5bd1e1d001e0758e65000e4e8c713803b1daa017c74381b900ca1d147804065800e019478385cd0f4e01bc9c585410ab204d478140eb800e074ca29806e800f019478380071e1611c401d8ed501f203ac0ed81d91dfa380417584cd138a1c743df866709c103ae0328007046d02d62a09354800f03ac7328007016903ae0328f0700763b542e681210f0e3adc0ef94391dfa15047008f0305d604d4a408440800f00e40758e8708fe060c01d8ed500ca3c1c07c805f037204340038095011e38046ed8ddf04ba4b1c23287ad1e05043608a80eb1d0e06e401c80651e0e017c2e785cd1ac21cfc377804f0ee63c0a075c0651e0e00ec76a85cf0b9a172c0e981db03b2399477e8e0105c20bac02480951e062714a1c87150222046437880391c4d01960758f0b00ca1704743406580ca4e8c7138167024901960758f0b00ca02d66aa8e2680cb0434781804f00763b5407a80eb1e16060c02f803902ce07dc39f87a302fe144403281612aee02d40178e6511f2023c6ed417f80be07dc3a087210e7e1e8c0c185cd0b9649dca2d81111cca05840ef85411c02133c228410d81d63c2ca6f8f0e80b717342e5846700b503ae13a847d00763b5402f85cf0b9a05fc46a81d302160974732810d26f64e8c01381111c4e00e43688ee9116e3b0c23a804d01ba38040758095105d04360e98e6504ba00ec76a85cf0b96076c0ec8efd1c0203ac1758f550e2e1d641228ec304ee068201dc03b02e63ba40868e870b821b44785410d807605cc774810d29aa389c0b3823d1e1608fc75b825d04f23994755959b0e4e05c2086c03b02e63ba423e81c1021a060c11f871f04ba09e476182211d5505ce13e817284eb15b4037423d8ada07060f9806e82cf07140dc8ddb1cca567c787406f80163c3a01dc06f007608da05ac5cf0b9a058408886ef2c4100ee0378e87081e3ba4783847f030603dc02f85cf0b9a09c4239803b1d5609e401289cb020a38046ed8049006e518404680b5092a1bba01dc271007602d475b94d51cca389c0b88727100d01be2078ee90b9617240e08f0b08fe01bc0b3827104f23b0c7558221271653540ed81d91c4e3bf4700834505da293a110c03b0b96172403280b501821eaa0e0c40f03431b44774417388fa0434179416988da05a20b8c5cf0b920d1411441698b9a172428c843282cf09d403740b58ab23c0c027805f00ca11a4b1d406781ee03d47838ed504ea0cd2032c5cd0b9615042ac8f0308d2113202fc05f1d0e05ac72481711c4e04640bb8ee902f23c2c03381671b7e17342e585c929aa02d4a1c85410a2214ac78187bd1dfd017e03380650b9a172402f81d31c9205a40b68e271dd257fc0d085110ea61e840e0405f80be019c2e68e6508223ba40bd817302da3c2c7138e49274653540ec85410ab2380478184cf0579082e0c78024838305bc2198f0b0a563bfa0d0c5cf0b9230743f6833d04523aaa0c0c0ab1365010e1ab80432e6616a402cc5f91481010e0218a5d030232f2021c357047a5ccc021805910621be42fc934f1455016602c86bd0caa125ca7785ab024a0d3c18e83df00d2080c00582370342485c0cf83250fde0a4c18d861f0c4e082c181405980b216ac0c088a480b3141c02c88310df24d3c90c85f5135228b41e68a870d9a032c4e94059a9de0f7c092825100b2209c9a78a872431016609294ef07be09440d0863d0caa1fac334830d024a53bc1ef825100d2080c005822105360c92021c36700865ccc1ab865500b207040c082208337048c0cd41c18dba1504112833d0a221b3436186d705b60acc00489a480b30d8cb994043ae660d5c1b380430b560d2a021c6dd0a0201641de8497044a1444092859b008632bc1bd9611064a4d4c30f912b038101661128241056616ac02c834b0d9a54b21b3d7330d620d8e1ab85ab12a60dec45281a902490d5e512823d0c7a289c32989e320a2184c1d8821b0cd20fac14e85f5061a28841c481252316095406c831712a508f626b823d144d0d561a1819e847b135c11e8a1b00d2134c11b8203024908f626b85a7143a08f48c59050869f463494b415388e2152c0a9431d914a28fa096c12d0639073e49f81ce82734adc09c434b8bf228da1a4c5bb0015083636c848b0419090e121875d0e710ca6a73855b28a90c9e0008a4485b727344fd82db13f10a56a948bac84632a4c0918a90811302f404441c1852a59b20cccd0b0bf2341a0bac199145235b40e08bc518ea0f9c6b586a30d9605d44188b610df2484a0e0ca2915de4e740004199833235b20bacd6d02ea28a40008aee82eb35ac63a93711aca1aac1ef97051ad101a6021856d02ea01a452d8a5d03821a9cb068a492512209440f87e90faa289cb3e89f32b46064c3ec83ed0fb627720e0c06902ea1b7c021857914b621bc4388a5d142e18ec9a785f5104e295c3d887eb0d9a04fc51384d7108a19fc243849d0856180407885bf0b860d0c8c384a5214101a60ba80690303462c092406980d21af402186a702ea1b7c2bc856d148a060436983810bea290c366813f06ba) (q (ReplayFast.packedGroup 6 0x642df8f2080331b442028eec8023001c00c8011003615b4205800b1bd5006e00c85bf1bcd004600380190812004401c801b005e249c2df8ef4805f249c2b6840b00163be200dc01b005e016c030402f80360124298800b031e00ba024cf391df214ac9bc401b806e15b4205800b21023a7c77c8ee31caa05e4ad9826f08ea012c73a801b0ded00e600380190022017401c805f0ada102c024406188fa042c0c2820a8073001c02f856d070207cc005803880bf016c030817701de00dc23e818f005e3944138804b00be54bc03281bb1ce1017e2e785c9067a0d8421f8eb9083608a402f8f2a805f06240a181f1005e59fa032c0ef1ca239c400d81f480c311f42058e99031214ac0ae405d8da2557402dc52b0a623ce2024c6d11d3100eeaae94e70a660d4c05794d480731b4477c401b809600dc2e785cd021900467158dc508fa00dc01d805d2bb210ec717802f00c2388c02d8e1f003601b40b98e351c26383c00880ef00920994135803880b711a402780370b9e17342e585c901e209bc02d8e13021617040c580251c6a09ec70b82ad044e1d243a587a30dfe15c4226405b84de013c2df8e3502f2012402d8e0f0a825c1a030c5bf0da238d202fc74b017101762558e388093012c2a6805a8073385c6178e1a8033001c01c803d003100ee71c85250691006600c8e2b1e4a14a4b138f21004e56d43688eec8033017400c8dc11c5601242e585c9090203340c4803b1add0176288801900ba16cc792405d8a22006471580499e4a12c403040398072041c00385cf0b9a172401e8f2509620b34acf80c9059e589cae78edb1cd20a94758808b1c0604541338049164900f6257890c8033512c47c400780ca00f400c8eff1b7e172c0358f0b08fe001c01c84a71c4e0624295813f00771b342c140079e0e00ec74380f700323bfc0038e4900be173402e8ddb00de389c08981c503ee1cfc3d1872b168e019ca8f406f812e025202ec09500ba006477f80fb16423c3a02ec0951e0e001c7248e01012e389c089805d011a376c787806b1e163c1c00c8eff000e392429284b72bb23c0c2a7806e812f01ac07c8f0a812b3c1c0038e491cca045c04b8e01012a017204bce65012e022c0478ddb01f600640608efe812f00ec74380071c92045c00c8eff0096017c2e785cd0de21d0405a8ddb01f6025c060d5f11e1d02d60dd927480df17342e5815480d708f401d8e8680bb03b400c8eff000e3924025805f0b9e1734378805d0e5a132c0a78067816a3c0a02ec5cf0b9a148200cc5cd0b9200640328f0b08da05a421884331c4e125c2888f0f00ba3c1c24c8ddb00c337cc005405d80ca00f61a48f0e803300642358f0708da3c2c2d98f0e8033006474387970e561e7c3a880071c9201bc78580611c4e062401e80e501ea03dc03380c11daa3c1c7618e6500360abc774403d807a1e840038e490096017c035805d04de3b5202ec0071c92012c02f87a1007a01ac12e806f1e16018471381890f320cd4783805d1c0252e4075405d80de3c2c0308e2703120064743879b0e1e1e5c3d1803d018a3c0c02e81051bb619cc73280f9ab863c3a062c5cd0b960422030c03d0f420064743806f1e161e643a087970e561e8c0038e490096017c2e785cd0b96044c377806100d603e41378e011daa02346ed8105018a3ba400d815f1e0e11ec78181098996112a062c0071c9209a413184031d563b0c6748efc80c3006474387a10e521e7c3a880071c92018407a80ef01ee3b546ed8f0702ce006c0988ee9067a3c3c0b884b1018a3aaa07cc0071c92012c02f806b04de3b5407c8efd043e39940dc813681f3001c724957906f203ae76182f5287a09ac75540c18b9e172403080f501de3b546ed8249107a0a941138eaa80df09d400cc03d08de0064288806f1e1614647138185286e54cc08c8e6480df11bc3cd870f0f421e5c01e80071c92012c02f85cf0b9a1704783806f01ca042407e810300d63b547008ddb04ca09b413395a5011a3b0c7748eab054a1bbc16281131c4d01be2e08f07031a11bc3cb87a3007a001c724805d023a3c0a02ec7a10f3e001c724804b00be172c2e4847b0e22097403580f91daa1c7c0af82791d863ba40608eaa80331e843948797007a001c724804b0b9e17340758e27022600647d586ef067a00040908e6500ba376c046849b1c01017607587a10e52001c7248e270032173401e87970096173c08986ef1f560cf400087990f9a048473296fd092e582c70085cd0b9201bc78585c11e0e03b402e41219c4e06fc04a8ddb28423802075c7970e5600f40038e490096017c2e785cd030a03ac088811b0dde399404a808f1c02376c07e942103ba053c0a68efd0a9e0dcc1bc854b1e063ba47618f0b04ee1c42075c0eb1e1651ec7874119867a1e5c395879f0ea2001c724804b00be173c2e685c9022e1bbc04a808f1c02376cad09421054a0774115814d1dfa3aac1b9835b1dd1043604781170ddd03ae3cc87cd00df001c724805f0a9615da003c05f0b9a17240038eff01d6389c08c94d50a82048478194391e1611b4a7080eb1c4e0464086806e824301bc0758e2729aa150408c80071dfe172c2e4904f0f4a1e643ab810d8a2251ba075c06f03a639940038eff007a173c2e6811501d607647008049012a1bbc3cb81691e1616dc78740eb80de) (ReplayFast.packedGroup 6 0xd0c1ff804d024900be18481b280533b3416b80290bce0db49ce943c805300a4032937107da00ba033d229035e1634b08402f96162c4c2f88b0c80530a5c25c802902560b7431b82d7043a3b8419e86af00d635c41e78caf0dc62e1c41282390ede020c1a6925527a900a616b8ecd00ce21841b685e700da0ffc10193f126ee00a41a18f170d3a170c0178565008d01b6033841506860f7c026806baa5a294a033c29705ae0d7c1fd83b280cb0e1ca954063936a0164030c5a9134d01662cf805914890146112918f0c9a08949b68051053207e409e82e880a319349b682d905ba08cc05e80bf00a20c2a02fc05f13ae27442d489dc80bf27744e889d90086273cb0685ab13a901762178fee808b00e4022405b851243fa027c30909b501361d489da802b00545df404b83be32fa024c5c50f8d01164ef89f1078e268a01cc03907922c4201ccb3507a2313a014c1d3005100de100806a805f4ddc91394c9004500a61da833926f5009e7a190cd1afd006e0218074803322fc1e283d119d9005600a83c9078a2e0200acb4907a233da006c00d28420034ad0801507b6000200ac019001a005400089c12b42573c32695ab1ea2550418d83990f050066a10800c802b0034a1081dd03ca3022006c00d0036440401780150002372c1ac911502ee0d8488182691f0e03bc19e8019071e1deca6c40198036372c00a8001001a44040178359222a0d84881826906a63e1c0778225006e00641fa911c803305dc73c837321525574a6a80af003214442a09121224a013c11d401b8406005200bc5790345005600a83ff001a00bc00a8017003601249d1911d0072009c01580a127da51f40498fb9224617048e08563008d009eaf480148037104c00a401781fa009c7c38407006e4e8c85485c5009605bc891910f01660b8c9f64015801a00bc9d190a91f0e44046e58017067a0d841ac9103222a006c01485df055a005488e82fb129d00a617a920e804f0bd406d802918a1006e006802f1b96005c1ac911506c2440c19e8f871cf24e8c8848027224a033410490a906ea09a488080ef02d6012c2df9123003611942359121223e155c9aa4027a15244241ba82691f0e4404077816b009600dc01391230202492c171879d0eaa1bdc230857301ba492c015804c804f082413484710037090c42b82e3241e443a00bc00d1f0e44040778dcb005e00dc00b802b004e4cfc0a08147222a02140c48511224a006c02293a3215205ac02580e1009a448c49880bb0a821164890404d81764484afe8c1f08b50116017800d1b96005c013933f222a006c0148f8722024e8c854816b18a2177c07082e305f60bf413f9103055a026a00dc26304d209b488491031086443a00bc02f002e018c0a04017805e047c088800d1f0e440407793a30b26005c006802f27e614ac9d190a9220205ac025801b223e3e1c01b85790b7e448c25f846b09320b2c56a85a515a5006e6e5802f001a4fcc295911f03123e1c12e88fb224612fc24c8a950716011200bd0a9220205ac892854b2bee149a006c00d01a60ffc006c00d081600bc006801729ce0d4c6f7801b0033539caae801929a9006e00b802f001a539c1ac8066802f00342058061022e01e400d801702de1014b31805b115e3e64395873f03fa10248404045880a598a00dc04d001a102c01784052cc6006c026800d081600bc0308079081242042ef82d50312045cb3188af12061ccc19e876d0002050402e82e305f20c4c152804480bb009c15494a280b70034204804d001a102c01780610096598c0b6811700f222bc398872d0e1a006c04781bb0e560b1c75a805b00ca00dc1b985df21020aec074849705ee460a02dc10106c2210ca699081054a563405b917d092e242a00dc26904da019442185de801b00bc6e580fd030a017406a800d00b601b40b680012a66050401c8511004e17142e1841301b6017c00d82910cda47c48fc837302a501b619e805d009a006c17a821880bb10446e5404d80ba1044017804d00ba0034036833d0826006e06a805b0036070c7bc91f080d701ac8da406d88160172035c20121d20dd48f2405d809a00bc6e5806b06b2598c02e837100f1017602e806b005e01346e5836100ca0d64b31826906a637bc19e806d00c255740378019002e05ec1c787770ef21d543a5879d27f610242ef82ad05a501bea6a802e80db052c0f5405d805e01346e583592cc60d840328269067a4e8c03082d100ba01b2026c02f00de01340c4818700cf005c3689662809b00bca73806f00c2045c035804d1b9600040a48141011a039408080ff1d6a177c13084052cc605b4168814d110a1cc439581572bbe005c2958066811b009c00080dc80df00bca73800101fa0614a998039028214442e285c30816104c208802700be016c06d816f0c324f1436491f9041e054a036c02f1f9606ec8ba800d21d2070c8f8835923ca05b41b0919904d20cf408b838f28c61dda035c2ff2289019e8be81bb1f9d019689a81bb1f4501867bb81bb2171017e7ed81c323f5016e02d8f7680bb045c1b9816d184e22ba02dc1c321c9012607e80a30b2e266201cc0fd030a1f6c0a0802706724f6406d402f8bee00bc20581fb1eca070c7b5402fa0ae3e1c09580ab039607ec20585f680373ddc7d98f871f96240c7de40198ab602a2008c0070022)))) (q (q (ReplayFast.packedGroup 6 0x36a46dc8b830c9225bc6ae40538072014c1e88b711646181c639405380721ab436a93c9000e207c1a1921523e246c4958837717ba13bc383404f8072328c0358b9d0cb219241e8825325220d0cb91404d814e14441478a0f0b5231b42888a0f0246013a01cc0391b4e330c6de403980922c6401a8a58804f302c01c93610172023200ec01d006e0134029809b00c60a1c02c89191e86009c8288b6f01422942029c01b009b013402a8413003a00dc1fe81cf127e014c03b8503299a103c034823700ae106c93785610ac659cc1b2832880af140c3c5807080a700aca6883fd299a16840298437098a18840348057076501c616485370196050202ac04d12a500de00e807106860c6c10d8323064200dc044809b034a24647a184ff0c764f3402f830b003500de00e807106860c6c20783fd299a073c02693cb22e2312c28186890d224aeca7392d90ace00da026c3fd04a2013200ec40f003901361fe893f0826013200ec3430039013691b96bd03520bc414e81e714ee058201bc0370041007600e80890682254a010c9e713d2169c4f9401d87fa104c010801d2aba07ac0f78cf32a5e046c1789273036d00760348021082608dc1ce801d03e2013402385a900a9007613c8de5003a017a05cc05d078e256200cc0150bf20062054c1df015102de1e3908c816302c458280b58b522c6a058d73b0b5202c2059cae70bf22b8a057c3e70c8502a604f92b4814f012401a40a3806a022618e81ad09b100ce326936d011200ca050c12300dd026e04d89f50086280a04dca0713ee026c2d5831c813758342d489fc8123267c5788a0507da026c51e82510121026e2d58a24812f041c3f784e500d902561a182c2812746f40c095c71f7d023e331825507e24a5406c8316811b0f9c14a40858b36168401a820300ed01ee198813880ef168c2bc800a803b00747db40718b0215fc038402d8af208dc00584d3005a4d4a035cb4500ee2ce4024806b167501de5a285ab166d01ae2d48b3680ab28240218a228097276c1fa932280832ad4564819715e5004eb9d801301620124351863b250e207c90a94ef0082031c2d5807680831a8c31d9287103e4854a7783df065e4acc09288250fd21b549ce80d70b562aa40208a970fb20f3c2a1854b011a166c72a40138d4618ec943881f242a012c18c85ab002601ea025cac31b622aba001c41300050126009892b0042004c12640218a0e008402480690ab600041998054809300848c582030026583428386dd001601ac11b8919033e58441928627014e1fbc000804b03c20b7c182855f009100861018507010a01ac0108236810b004c8c5891900020cf4101960d0a8215b42bc82a3141e2ca435683150d7a4934412881f0fd24854369808503d607bc7a495cf06863c4c4ed932300ea102460b40858d7a0f7c1f796df1305004e009861f00ab0d0c90b401386aa583400996fd010a141c1a185c30b8a4f442b181a32bb257fc68f8413116a0344abe401386aa0214b0685410686584400b808f1e9216fc00983430b0a01540498d0d03520852049c4d70cee06a45754055a1e2461c8509401162d004e1a180852c22023c03492172c1a005c2df83551e9215f42bd80a70a82024c02a8095046a0c6426b8f8b2142573c097824b002608c204ac001044a06d436181c880ab029c31383430352015404a8aa909ae026a04ac1a90686025c353809b09ae2ba4500877f0bea0f7c53f809515c9026e7c59187214258740e383d723f1025e0d4834315be135c7c590f1214258740618257025a28ec1c291ec8127583404283432c22023c03483550afa15ec049809703522a9a04bd60d010a0d0c00b8c3f0d7a06643538653058218ec2fa83c90dda4a4412f8c5b17220f7c192809580e60a6a049d60d010a0d0c00b9611011e0d547a4856d242e029c0918093070a02545fd8225036a1b0c47e4095870206a41ae8a948127066435381230d7a1b4c40a86f925122b6c0d48cb2811f141c9e88563238208da046cae915522a5c56f80410c760e140de4085811a0d0c042408dac1a0d0cb74801b0686067c0f092170c4e077c0e983252dd258440ad960d0a0e000419986cd2bc2157c11b87ef00930234aae8ebb1f22133c991822f0092075c10b9343182e0644109408d844a54349af4085ac1a067c0e99453120e48ba041c225056901e6ad18953040601a411b4047941a010c522401b9232006c023407586e605b4177406f992a3264558806f156201e440f807513d501e690a94ef0f6627ac01a80792316583464b8c4918b21a8c1f2924d1736209c3d887eb18d217d409d8c9280f332242d48c6880eb325c3c8949127ee31248b888be80df00044f5406d87260e44012406b8016485a033c27d0cf901962bc8f488037006c48c404d83e2296c023c043142d008e000805e803b2e548c9834723c1000e14b80470052040c14b95c5009a08b401496fd0132040c14b820300064a94011801c8007000c033923a809b00a408182972b8a0ffc9b8943f26ed011e1ff83b68053013414b80290d220ecc1f6939d1e0a01943478ee1008e0d0c2c8404796161b340234065956a2a2c586806b15b1013614b80290d220ecc16e83ed009a0d0c032406b96362c64352877e80cb1a441dc8c1d1ae2531c78b82c9288a08da026c29700521a441d983ed07be) (ReplayFast.packedGroup 6 0x1504204804b080a305c0878545015201d478940218686040c0108f510036004a010c08100fe01f46ef81030132004c000802d0006178c6e6812907ea00761fd833680070d0c00383ed0006081a00cc01907fa0094019401b804a0064b3b40038026000c003c3d50041000e00e803900060f7ca6681cf127e002400080350fb64dc4003800b10b6000411280350af2021496c8562801700ac00480010676089410188192bc2056411b800b2c8a276c0a1833f00c5000e1ef800300260024000831f0069000e202800307aa006a001c003006f080c0094003802200dc020833100260004001404180220f7c1d9970d0d9a004c01a8002806f0f7c00e8415299a312a017d39d00430004004401da73a006e004800100250026008801300075ccc004808900064e7410d83af008202bc01080098092136400e8009013a25da004c0690026136400186bd003a026c3298343008218ec0049297051620c401280370df2006c02894890159007626c8013000601241018069046e0f541f68007003a49cc0e7868f082a18cc867806d09ce010c02385a91411001e1f681d48007001c001802f00be010474a881f242a011410d804f256201ac022821b0cae017c01780411d2a209c3f5863f0099013e022821b0cae017c01780411d2a209c3f5863f136a0136187866909a600b403c404580be00bc0208e95104e1fac31f8007009a0d0c51386550bea011452b404d8ca6017c01780410c7e001c1a1802d009a17d452185a91441013674a88270fd6011601689532b46080c03485c709a615a4047404181222972017c045009a016c020802e809b000c0034045800e017c017804900060f344d6806100b5010602f83cd077a001c00183431356169c4d68341002500be00380030122016a016c0490026029c8c5808880530d0c006400380060fb40094003802600949e59227005a0a5c0008003006e154420a80292b8a09eca188025005a0a5c326943f05b100b6198851507b200bcb3381ab033a00b43478094805f45c414b83d924e60ff419896670a2a21845ad802e804b0f6c1eb80068047013c02040078026000404480070406008c1de83dd01360044022821b05260c6c1f7801b009201a411b84e509ce00fc0ac8025049e066c4bd404581360b8c0d288010f1220ac41b80111d2a2974a5d89f0800f011400380010136008c044801d040601240088f431d2a18ec40f8055082a038c026828b00a64142026c09b0112080c02480691e86004431d80551d2a20943b78237003a026c1018f43082a0e04443821d05ae12cc026405587be0fbc9e6821a809b02241018f430d5e007404d832b082a0e04443821d007e056c02681ed05ae1e0caa04053a45a026c143949f041a25da026cf430136064cb4c80b705ae0a2a01fc1eb05ce178c093803e808b0004011809b07863d0a00cc01307da0fbc1ef801909b24d840538045044601043518da1103e1f54916880b09f101161fe83f50686471a00cc3ed07de0ff41ef820306860fd4029804501be32f47ae80ab009a0a0ca7788350ec60064b164053809e011635182412e0a0112027c0df061e01360358123169501065c2830f17e1004e008973b10fa0044029801280730a9c1f6803907aa53343ed9369014a0cc4314893f1b2217b40ff4039806a086a017c3d5005100b61ec807a802b0ebc108400387ae000a008c015002231b200ac011008234d400a804d000200d401686df066200e435194b7005e4e748b8804f250e207c63d81fe805f00446ae402d80aa00540168541002200bc01c80590af2080c00580570d462464000819507924f8c112882510524e0c3f4873d025607440e680ef0a7e07f439f878d073e16c202cc041054500b6051801581660046008802f002a02d40168b8322e20a7a00ac011005e02d400a802d8b5200ba00acb8319f20164038801525aa00b2038d3b50071016615b8a5a805b005441387b1040601046be8343005e00e42bc8ca30f862fbc18d829f044a0f6c028802d1a59005601c931b1b650046008802f002a02d401785a90406010401c8d7d1b322fbc2bc800b0346328c0ac815b0d46016467c939d053d01661f780411afa13fc0178039065a02dc12381931b7207b436688090ac20364039828c802b1694017401180220ae40174011805e16140588011005e01042d48d7c802315e427f8661040608dc005801702b2056c038805900721a8c2bc86610c920a94017848b044a4e0c9a98919002a04ac21380110dd20152038c2e3054a00bc2c283ed00e201643ed833107aa084446b817d1b2210dc031c2590bf90166000803914b6008c4f783e70555015e35e86c119450156188802e80a716a4059404fa77a00e2017c055051e0e5c027802f00aa013c02940559256013c051804f10c9014e01a8a44809f01245828053008201240ba804f007236a4363805516e2192402b86d7273a291432c8bdd07a20f9c7ca405780920c9a02ac053009245c4193405380920a3a027c04f00923232027cc8d156a0b941d780a280830104026c1251232296c8c58882808314440268041009a00e40278a9f079e0594412876f2e362ad2027cb1b00724e7407988310df24dcc586404d80721ab42888001006a029c026917107aa0fb47b183312c2e53341d98133063e064c425825b05021aec10e804f00a6)) (q (ReplayFast.packedGroup 4 0xc007955d00ca18a431294e7274607849b4800524de52dc2fc806f0bea2fa4b2540058006003c9d181e129ce18a49b4834300ca0894aae935303a608dc25784e709fe0c2c328862509a6157c01d8285000a513ca65830d0c72009c049866900ba1ffc37c949a801f000c032804902360d0c01b82370ac611e40098001001e18a400b81430f1600649b4803e801f00dc0018065046e158c23c804902360d0c000800f002e050c00c9693005e00fa00cc3ed0bc60062007c001006e0d0c11b856327fa1fbc17b81ef07ea0fbc1fe83fb1eba0d94a1e82b1057e4e8470689131ce617fcac7800e800700dc009834300063d4400d85f68007000c1a18035003a077c0f1854100020cf401680210bc6007c78989db2646075c204854500ea305a00fc09f2b42009419b809700da15ec11b401d805a0004010801f0006008c04c82490bc6373409480250039008e00f834300363d4200fc34313b6001c01683430bee37342f181931d76276c01a80010812012c01283f5080a305c07382eb0252151404580a504da033c38b871b0ef61db418980230602007c1c4808704e6116c7c283690b7e49ba011c26d00020cf41a18023052a1a8c05b832d034e0e3a010c343004217142df81070542276a010c20500420d0c2fb89db002600040168035067a) (q (ReplayFast.packedGroup 3 0x1c0f4955d0af24d4c01e8236800f00a4002c005006a004a002c0050006019400781d3046e55741a194e7044a4d4c9d181e103be012400386df0bc6543434b86310dbe08dc1a184ff09ce0c2c0058409004a0c1c77385f9117e0c3c5d4400b80ce513a003c0050006019400781d3046e0d0ca7382252aba4d4c9d180490236001c8c784ad002a0512003c00300ca003c0e982370686539c112955d26a611f427f93a303c2012408d8017057e54342b080310bc6001c0179171001600e200bc4ff0d9a0d444698083082900160018065001e074c11b834329ce0894aae9353274607840248629000a4da42f1950c800b) (ReplayFast.packedGroup 1 0x1200441a18005001a004c00083f5006e00140f64001806e0d0c0028dcb0006004c0008035044a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34422 : (runProg 6 (evenMask 217) (s34422,get4 s34422 0) p34422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6113 := (m.poolC false [9, 17] [48] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6117 := (m.poolC false [9, 18] [48] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6137 := (m.poolC false [9, 33] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6141 := (m.poolC false [9, 34] [48] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 33] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 33] [48] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6613 := (m.poolC false [33, 45] [48] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 43] [48] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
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
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  intro h15 h46 h47 h52 h60 h64 h78 h91 h96 h103 h112 h114 h124 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u48 := (R u112 Z2454 112)
  have u116 := (R u52 Z2666 52)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u128 (R u112 (R u96 Z3300 96) 112) 128)
  have u126 := (R u128 (R u112 (R u96 Z3306 96) 112) 128)
  have u120 := (R u128 (R u112 (R u96 Z3310 96) 112) 128)
  have good : Claims4 f s34422 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3829,Z6938,(R u1 Z4 1)⟩,⟨(R u96 Z790 96),(R Z4821 u78 78),Z7797,(R u96 Z790 96)⟩,⟨(R u96 Z1643 96),(R Z5336 u120 120),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u60 (R u52 Z2684 52) 60),Z6061,(R u60 (R u52 Z2684 52) 60),(R u60 (R u52 Z2684 52) 60)⟩⟩,⟨⟨(R u68 Z170 68),(R Z4058 u15 15),(R Z7114 u46 46),(R u68 Z170 68)⟩,⟨Z1023,(R Z4927 u15 15),Z1023,Z1023⟩,⟨(R u68 Z1862 68),(R (R Z5475 u91 91) u114 114),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u121 Z2930 121),Z6302,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4355 u91 91) u120 120),(R Z7303 u46 46),(R u68 Z367 68)⟩,⟨Z1176,(R (R Z5028 u15 15) u127 127),Z1176,Z1176⟩,⟨(R u121 Z2115 121),(R Z5658 u103 103),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3352,Z6538,Z3352,Z3352⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4720 u120 120) u127 127),Z7469,(R u68 Z580 68)⟩,⟨Z1394,(R (R Z5188 u120 120) u126 126),Z1394,Z1394⟩,⟨(R u112 Z2281 112),(R Z5790 u114 114),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3591,Z6769,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3874,(R Z6978 u46 46),(R u65 Z22 65)⟩,⟨Z873,(R (R Z4854 u78 78) u103 103),Z873,Z873⟩,⟨(R u65 Z1698 65),(R Z5388 u126 126),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2741 117),Z6124,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4106 u15 15) u120 120),(R Z7159 u46 46),(R u65 Z213 65)⟩,⟨(R u117 Z1067 117),(R (R Z4950 u15 15) u126 126),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1950 u46 46),(R (R (R Z5504 u91 91) u120 120) u126 126),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2946,(R Z6334 u46 46),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z424 65),(R Z4471 u103 103),(R Z7379 u46 46),(R u65 Z424 65)⟩,⟨(R u96 Z1219 96),Z5059,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R Z2162 u46 46),(R (R Z5694 u114 114) u120 120),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3413,Z6609,Z3413,Z3413⟩⟩,⟨⟨Z637,(R (R (R Z4750 u15 15) u78 78) u127 127),Z7572,Z637⟩,⟨Z1470,(R Z5224 u103 103),Z1470,Z1470⟩,⟨(R u112 Z2385 112),(R (R Z5826 u114 114) u126 126),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3641,Z6800,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z3976 u15 15) u78 78),Z7047,(R u68 (R u65 Z63 65) 68)⟩,⟨Z928,(R (R Z4877 u78 78) u114 114),Z928,Z928⟩,⟨(R Z1763 u114 114),(R (R Z5420 u91 91) u103 103),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u53 Z2758 53),Z6174,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4174 u120 120),Z7217,(R Z275 u78 78)⟩,⟨Z1107,(R Z4970 u15 15),Z1107,Z1107⟩,⟨Z1973,(R (R Z5538 u103 103) u120 120),Z1973,Z1973⟩,⟨(R u60 (R u57 Z3003 57) 60),Z6406,(R u60 (R u57 Z3003 57) 60),(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4539 u103 103) u120 120),Z7417,(R Z487 u78 78)⟩,⟨Z1299,(R (R Z5098 u91 91) u120 120),Z1299,Z1299⟩,⟨Z2189,(R (R Z5721 u103 103) u120 120),Z2189,Z2189⟩,⟨Z3470,Z6717,Z3470,Z3470⟩⟩,⟨⟨Z658,(R (R Z4778 u78 78) u114 114),Z7645,Z658⟩,⟨Z1506,(R (R Z5264 u103 103) u120 120),Z1506,Z1506⟩,⟨(R u112 Z2498 112),Z5922,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3707,Z6840,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4028 u78 78) u114 114),Z7072,(R u4 Z153 4)⟩,⟨(R u4 Z976 4),(R Z4905 u15 15),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1818,(R (R Z5453 u91 91) u127 127),Z1818,Z1818⟩,⟨(R u53 Z2822 53),Z6248,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z332 u103 103),Z4278,Z7251,(R Z332 u103 103)⟩,⟨Z1128,(R (R Z5003 u15 15) u103 103),Z1128,Z1128⟩,⟨(R Z2055 u48 48),Z5561,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R (R Z3179 u46 46) u64 64),Z6474,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4634 u120 120),(R Z7440 u46 46),(R Z543 u91 91)⟩,⟨Z1331,Z5149,Z1331,Z1331⟩,⟨(R Z2236 u111 111),(R Z5757 u120 120),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3527,Z6738,Z3527,Z3527⟩⟩,⟨⟨Z743,(R (R Z4801 u78 78) u91 91),(R Z7693 u46 46),Z743⟩,⟨Z1564,(R Z5291 u127 127),Z1564,Z1564⟩,⟨Z2658,Z5998,Z2658,Z2658⟩,⟨Z3750,Z6889,Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3835,(R Z6942 u46 46),(R u1 Z9 1)⟩,⟨(R u1 Z814 1),(R (R Z4838 u78 78) u103 103),(R Z7819 u46 46),(R u1 Z814 1)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z5359 u120 120),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u53 Z2725 53),Z6078,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4064 u15 15) u91 91),Z7123,(R u68 Z174 68)⟩,⟨(R u53 Z1033 53),(R Z4932 u15 15),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u53 Z1879 53),(R (R Z5482 u91 91) u114 114),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u121 Z2934 121),Z6310,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4380 u103 103),(R Z7328 u46 46),(R u68 Z377 68)⟩,⟨Z1180,(R (R Z5035 u15 15) u127 127),Z1180,Z1180⟩,⟨(R u121 Z2123 121),Z5667,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3359,Z6546,Z3359,Z3359⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4735 u15 15) u78 78),(R Z7479 u46 46),(R u68 Z587 68)⟩,⟨(R u60 Z1404 60),Z5203,(R u60 Z1404 60),(R u60 Z1404 60)⟩,⟨Z2313,(R Z5795 u127 127),Z2313,Z2313⟩,⟨Z3596,Z6780,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3878,Z6996,(R u65 Z29 65)⟩,⟨Z888,(R Z4860 u78 78),Z888,Z888⟩,⟨Z1718,(R Z5396 u127 127),Z1718,Z1718⟩,⟨(R u117 Z2745 117),Z6130,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z225,(R (R Z4118 u15 15) u127 127),(R Z7184 u46 46),Z225⟩,⟨Z1082,(R (R (R Z4955 u15 15) u91 91) u103 103),Z1082,Z1082⟩,⟨Z1959,Z5523,Z1959,Z1959⟩,⟨(R u60 (R u57 Z2950 57) 60),Z6358,(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨Z436,(R Z4511 u127 127),Z7399,Z436⟩,⟨(R u57 Z1239 57),Z5074,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2175,(R Z5701 u127 127),Z2175,Z2175⟩,⟨Z3420,Z6630,Z3420,Z3420⟩⟩,⟨⟨Z641,(R Z4758 u78 78),(R Z7584 u46 46),Z641⟩,⟨Z1476,(R Z5229 u114 114),Z1476,Z1476⟩,⟨(R u47 Z2415 47),(R (R Z5834 u120 120) u127 127),(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3647,(R Z6814 u46 46),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z3986 u78 78),Z7054,(R u4 (R u1 Z89 1) 4)⟩,⟨Z942,(R (R Z4882 u78 78) u127 127),Z942,Z942⟩,⟨Z1787,(R (R Z5425 u91 91) u114 114),Z1787,Z1787⟩,⟨(R u53 Z2762 53),Z6193,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z280 u78 78),Z4198,Z7222,(R Z280 u78 78)⟩,⟨Z1114,(R (R Z4975 u15 15) u120 120),Z1114,Z1114⟩,⟨(R u47 Z1982 47),Z5543,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u57 Z3013 57),Z6422,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4573 u120 120),Z7424,(R Z492 u78 78)⟩,⟨Z1310,(R Z5111 u120 120),Z1310,Z1310⟩,⟨(R u47 Z2195 47),(R Z5727 u103 103),(R u47 Z2195 47),(R u47 Z2195 47)⟩,⟨Z3488,Z6721,Z3488,Z3488⟩⟩,⟨⟨Z666,(R (R Z4783 u78 78) u127 127),Z7654,Z666⟩,⟨Z1510,(R Z5273 u120 120),Z1510,Z1510⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5962,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3716,Z6850,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4041 u78 78) u126 126),Z7076,(R u4 Z157 4)⟩,⟨(R u4 Z984 4),(R Z4912 u15 15),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u52 (R u4 Z1828 4) 52),(R (R (R Z5458 u91 91) u103 103) u114 114),(R u52 (R u4 Z1828 4) 52),(R u52 (R u4 Z1828 4) 52)⟩,⟨(R Z2883 u64 64),Z6261,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z339 4),Z4296,(R Z7261 u46 46),(R u4 Z339 4)⟩,⟨Z1135,(R (R (R Z5010 u15 15) u103 103) u126 126),Z1135,Z1135⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z5572 u114 114),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R Z3183 u46 46),Z6493,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4676 u114 114),Z7448,(R u4 Z548 4)⟩,⟨Z1338,Z5157,Z1338,Z1338⟩,⟨(R Z2240 u111 111),(R Z5764 u120 120),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3547,Z6743,Z3547,Z3547⟩⟩,⟨⟨(R Z753 u111 111),(R (R Z4805 u78 78) u91 91),Z7707,(R Z753 u111 111)⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R Z5302 u114 114) u127 127),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R Z2662 u116 116),Z6010,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3756,Z6893,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3854,Z6960,(R u1 Z13 1)⟩,⟨(R u65 Z843 65),(R Z4844 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5368 u103 103),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u53 Z2731 53),Z6106,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4084 u15 15),Z7131,(R u1 Z181 1)⟩,⟨Z1044,(R (R Z4937 u15 15) u91 91),Z1044,Z1044⟩,⟨(R u117 Z1907 117),(R (R Z5487 u91 91) u127 127),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u121 Z2938 121),Z6318,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z387,Z4390,Z7343,Z387⟩,⟨Z1195,(R (R (R Z5046 u15 15) u114 114) u127 127),Z1195,Z1195⟩,⟨Z2136,Z5675,Z2136,Z2136⟩,⟨Z3376,(R Z6554 u46 46),Z3376,Z3376⟩⟩,⟨⟨Z595,(R (R (R Z4740 u15 15) u78 78) u103 103),(R Z7508 u46 46),Z595⟩,⟨(R u96 Z1431 96),(R Z5210 u91 91),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2342 u111 111),(R (R Z5806 u114 114) u127 127),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3610,Z6784,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3882,Z7010,(R u65 Z33 65)⟩,⟨Z895,(R (R Z4866 u78 78) u126 126),Z895,Z895⟩,⟨Z1735,(R (R Z5407 u114 114) u127 127),Z1735,Z1735⟩,⟨(R u117 Z2750 117),Z6142,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z248,Z4126,Z7193,Z248⟩,⟨Z1093,(R (R (R Z4960 u15 15) u91 91) u114 114),Z1093,Z1093⟩,⟨Z1965,(R Z5528 u120 120),Z1965,Z1965⟩,⟨(R u57 Z2954 57),Z6369,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z461,(R Z4518 u103 103),Z7405,Z461⟩,⟨(R u121 Z1268 121),(R Z5086 u126 126),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2180,(R Z5708 u103 103),Z2180,Z2180⟩,⟨Z3427,Z6653,Z3427,Z3427⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4764 u78 78) u120 120),(R Z7593 u46 46),(R Z647 u78 78)⟩,⟨Z1487,(R Z5234 u127 127),Z1487,Z1487⟩,⟨(R (R u47 (R Z2426 u15 15) 47) u48 48),(R (R (R Z5858 u114 114) u120 120) u126 126),(R (R u47 (R Z2426 u15 15) 47) u48 48),(R (R u47 (R Z2426 u15 15) 47) u48 48)⟩,⟨Z3675,Z6823,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z3994 u78 78),Z7058,(R u68 (R u65 Z115 65) 68)⟩,⟨Z956,(R (R (R Z4893 u78 78) u114 114) u127 127),Z956,Z956⟩,⟨Z1791,(R (R Z5430 u91 91) u127 127),Z1791,Z1791⟩,⟨Z2806,Z6213,Z2806,Z2806⟩⟩,⟨⟨(R Z303 u15 15),(R Z4230 u114 114),Z7232,(R Z303 u15 15)⟩,⟨Z1120,(R Z4992 u15 15),Z1120,Z1120⟩,⟨Z2000,(R Z5549 u126 126),Z2000,Z2000⟩,⟨(R u60 (R u52 Z3072 52) 60),Z6449,(R u60 (R u52 Z3072 52) 60),(R u60 (R u52 Z3072 52) 60)⟩⟩,⟨⟨Z517,Z4592,Z7429,Z517⟩,⟨Z1317,(R Z5134 u120 120),Z1317,Z1317⟩,⟨Z2213,(R (R Z5738 u103 103) u114 114),Z2213,Z2213⟩,⟨Z3495,(R Z6727 u46 46),Z3495,Z3495⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4788 u78 78) u103 103),(R Z7663 u46 46),(R Z677 u46 46)⟩,⟨Z1520,Z5280,Z1520,Z1520⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5974,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3729,Z6863,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4047 u78 78) u127 127),Z7085,(R u68 Z162 68)⟩,⟨(R u52 (R u4 Z990 4) 52),(R (R Z4917 u15 15) u120 120),(R u52 (R u4 Z990 4) 52),(R u52 (R u4 Z990 4) 52)⟩,⟨(R u4 Z1836 4),(R (R (R Z5463 u91 91) u103 103) u127 127),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u57 Z2918 57),Z6273,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4322 u91 91),(R Z7279 u46 46),(R u4 Z346 4)⟩,⟨Z1158,(R (R Z5015 u15 15) u114 114),Z1158,Z1158⟩,⟨(R u57 Z2091 57),(R Z5577 u120 120),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3319,Z6506,Z3319,Z3319⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4690 u114 114) u127 127),Z7455,(R u4 Z557 4)⟩,⟨Z1346,(R Z5168 u120 120),Z1346,Z1346⟩,⟨(R u60 Z2252 60),(R (R Z5775 u114 114) u120 120),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3569,Z6752,Z3569,Z3569⟩⟩,⟨⟨(R Z757 u111 111),(R (R (R Z4811 u78 78) u91 91) u126 126),(R Z7737 u46 46),(R Z757 u111 111)⟩,⟨Z1593,(R (R Z5312 u126 126) u127 127),Z1593,Z1593⟩,⟨(R u60 (R u52 Z2668 52) 60),Z6030,(R u60 (R u52 Z2668 52) 60),(R u60 (R u52 Z2668 52) 60)⟩,⟨Z3780,Z6907,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3861,(R Z6967 u46 46),(R u1 Z17 1)⟩,⟨(R u65 Z854 65),(R (R Z4849 u78 78) u103 103),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1663 1),Z5377,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2737 117),Z6114,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4089 u15 15),(R Z7141 u46 46),(R u65 Z206 65)⟩,⟨(R u117 Z1059 117),(R Z4943 u15 15),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1937,(R (R (R Z5498 u91 91) u114 114) u127 127),Z1937,Z1937⟩,⟨(R u121 Z2942 121),Z6329,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4407 u120 120),Z7357,(R u65 Z415 65)⟩,⟨(R Z1208 u32 32),(R (R (R Z5052 u15 15) u120 120) u126 126),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2151,(R Z5683 u120 120),Z2151,Z2151⟩,⟨Z3386,(R Z6585 u46 46),Z3386,Z3386⟩⟩,⟨⟨Z619,(R (R (R Z4745 u15 15) u78 78) u114 114),(R Z7535 u46 46),Z619⟩,⟨Z1450,(R Z5214 u91 91),Z1450,Z1450⟩,⟨(R Z2347 u111 111),(R (R Z5813 u120 120) u127 127),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3633,(R Z6789 u46 46),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3943,Z7038,(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z914 u114 114),(R Z4871 u78 78),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1749,(R (R Z5413 u120 120) u126 126),Z1749,Z1749⟩,⟨(R u53 Z2754 53),(R Z6153 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z254,Z4150,(R Z7198 u46 46),Z254⟩,⟨Z1101,(R (R (R Z4965 u15 15) u91 91) u127 127),Z1101,Z1101⟩,⟨Z1969,(R Z5533 u103 103),Z1969,Z1969⟩,⟨(R (R (R Z2998 u114 114) u124 124) u126 126),Z6381,(R (R (R Z2998 u114 114) u124 124) u126 126),(R (R (R Z2998 u114 114) u124 124) u126 126)⟩⟩,⟨⟨Z469,(R (R Z4529 u103 103) u114 114),Z7412,Z469⟩,⟨(R u121 Z1280 121),(R Z5093 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2185,(R (R Z5716 u103 103) u127 127),Z2185,Z2185⟩,⟨Z3446,(R Z6673 u46 46),Z3446,Z3446⟩⟩,⟨⟨Z653,(R Z4770 u78 78),Z7637,Z653⟩,⟨Z1498,(R Z5257 u127 127),Z1498,Z1498⟩,⟨(R u128 (R u112 Z2494 112) 128),(R (R Z5865 u120 120) u127 127),(R u128 (R u112 Z2494 112) 128),(R u128 (R u112 Z2494 112) 128)⟩,⟨Z3690,Z6833,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4007 u78 78) u103 103),Z7068,(R u4 Z144 4)⟩,⟨(R Z968 u91 91),(R (R (R Z4899 u78 78) u120 120) u126 126),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z1813 u103 103),(R (R Z5448 u91 91) u114 114),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2817 53),Z6234,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z321,Z4258,Z7243,Z321⟩,⟨Z1124,(R (R Z4998 u15 15) u120 120),Z1124,Z1124⟩,⟨Z2040,Z5554,Z2040,Z2040⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6456,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z526,(R Z4606 u120 120),Z7436,Z526⟩,⟨Z1326,(R Z5140 u103 103),Z1326,Z1326⟩,⟨Z2224,(R (R Z5743 u103 103) u120 120),Z2224,Z2224⟩,⟨Z3501,Z6734,Z3501,Z3501⟩⟩,⟨⟨Z736,(R (R Z4795 u78 78) u120 120),(R Z7674 u46 46),Z736⟩,⟨Z1531,(R Z5286 u114 114),Z1531,Z1531⟩,⟨Z2585,Z5986,Z2585,Z2585⟩,⟨Z3737,(R Z6870 u46 46),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4053 u15 15),Z7098,(R u68 Z166 68)⟩,⟨(R u68 Z1008 68),(R (R Z4922 u15 15) u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1851 68),(R (R Z5469 u91 91) u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u57 Z2926 57),(R Z6280 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4338 u91 91),Z7297,(R u4 Z353 4)⟩,⟨Z1167,(R Z5021 u15 15),Z1167,Z1167⟩,⟨(R u57 Z2099 57),(R (R Z5583 u120 120) u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3331,(R Z6517 u46 46),Z3331,Z3331⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4714 u120 120) u126 126),Z7462,(R u4 Z564 4)⟩,⟨Z1358,(R (R Z5181 u114 114) u126 126),Z1358,Z1358⟩,⟨(R u112 Z2269 112),(R Z5782 u127 127),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3582,Z6764,Z3582,Z3582⟩⟩,⟨⟨(R (R (R Z781 u15 15) u32 32) u48 48),(R Z4816 u78 78),(R Z7755 u46 46),(R (R (R Z781 u15 15) u32 32) u48 48)⟩,⟨(R u96 Z1638 96),(R (R Z5326 u91 91) u127 127),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u60 (R u52 Z2677 52) 60),Z6046,(R u60 (R u52 Z2677 52) 60),(R u60 (R u52 Z2677 52) 60)⟩,⟨Z3806,Z6934,Z3806,Z3806⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3830,Z6939,(R u1 Z5 1)⟩,⟨(R u112 (R u96 Z794 96) 112),(R (R Z4822 u78 78) u120 120),(R Z7799 u46 46),(R u112 (R u96 Z794 96) 112)⟩,⟨(R u96 Z1644 96),(R Z5338 u126 126),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u53 Z2721 53),Z6069,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4060 u15 15),Z7118,(R u68 Z171 68)⟩,⟨(R u53 Z1027 53),(R Z4928 u15 15),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1865 u116 116),(R Z5476 u91 91),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u121 Z2931 121),Z6306,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4362 u91 91) u126 126),(R Z7316 u46 46),(R u68 Z371 68)⟩,⟨Z1177,(R (R Z5030 u15 15) u114 114),Z1177,Z1177⟩,⟨(R u121 Z2117 121),(R (R Z5659 u103 103) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3353,Z6541,Z3353,Z3353⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4732 u126 126) u127 127),(R Z7470 u46 46),(R u68 Z581 68)⟩,⟨Z1396,(R (R Z5189 u120 120) u127 127),Z1396,Z1396⟩,⟨(R Z2292 u124 124),Z5791,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3593,Z6770,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3875,Z6985,(R u65 Z24 65)⟩,⟨Z882,(R (R (R Z4855 u78 78) u103 103) u120 120),Z882,Z882⟩,⟨(R u65 Z1700 65),(R Z5389 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2742 117),Z6125,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4108 u15 15) u120 120),(R Z7163 u46 46),(R u65 Z214 65)⟩,⟨(R u117 Z1069 117),(R (R Z4951 u15 15) u127 127),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1954,(R (R (R Z5505 u91 91) u120 120) u127 127),Z1954,Z1954⟩,⟨(R u60 (R u57 Z2947 57) 60),(R Z6336 u46 46),(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨(R u65 Z427 65),Z4478,(R Z7384 u46 46),(R u65 Z427 65)⟩,⟨(R u96 Z1222 96),(R Z5069 u120 120),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2166,(R (R Z5696 u114 114) u126 126),Z2166,Z2166⟩,⟨Z3415,Z6610,Z3415,Z3415⟩⟩,⟨⟨Z638,(R (R Z4753 u78 78) u91 91),(R Z7574 u46 46),Z638⟩,⟨Z1471,Z5225,Z1471,Z1471⟩,⟨(R (R Z2399 u78 78) u126 126),(R (R Z5827 u114 114) u127 127),(R (R Z2399 u78 78) u126 126),(R (R Z2399 u78 78) u126 126)⟩,⟨Z3642,(R Z6802 u46 46),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z3978 u78 78),Z7048,(R u68 (R u65 Z64 65) 68)⟩,⟨Z938,(R Z4878 u78 78),Z938,Z938⟩,⟨(R Z1764 u114 114),(R Z5421 u91 91),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u53 Z2759 53),Z6178,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4175 u120 120),Z7219,(R Z276 u78 78)⟩,⟨Z1108,(R Z4971 u15 15),Z1108,Z1108⟩,⟨Z1974,(R (R Z5540 u103 103) u126 126),Z1974,Z1974⟩,⟨(R u57 Z3010 57),Z6409,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4550 u103 103) u127 127),Z7418,(R Z488 u78 78)⟩,⟨Z1300,(R (R Z5100 u91 91) u126 126),Z1300,Z1300⟩,⟨(R u47 Z2190 47),(R (R Z5723 u103 103) u126 126),(R u47 Z2190 47),(R u47 Z2190 47)⟩,⟨Z3471,Z6718,Z3471,Z3471⟩⟩,⟨⟨Z660,(R Z4779 u78 78),Z7646,Z660⟩,⟨Z1507,(R (R Z5267 u103 103) u127 127),Z1507,Z1507⟩,⟨(R u128 (R u112 Z2499 112) 128),Z5954,(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩,⟨Z3708,Z6842,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4032 u78 78),Z7073,(R u4 Z154 4)⟩,⟨(R u4 Z978 4),(R (R Z4906 u15 15) u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1822 4),(R (R Z5454 u91 91) u103 103),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2845 117),Z6250,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z333 u103 103),Z4282,Z7252,(R Z333 u103 103)⟩,⟨Z1129,(R (R (R Z5006 u15 15) u103 103) u114 114),Z1129,Z1129⟩,⟨(R Z2056 u48 48),(R Z5562 u120 120),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R Z3180 u64 64),(R Z6477 u46 46),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4635 u120 120),Z7444,(R Z544 u91 91)⟩,⟨Z1335,(R Z5151 u114 114),Z1335,Z1335⟩,⟨(R Z2237 u111 111),(R Z5759 u126 126),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3531,Z6739,Z3531,Z3531⟩⟩,⟨⟨Z745,(R (R (R Z4802 u78 78) u91 91) u103 103),Z7699,Z745⟩,⟨Z1566,(R Z5298 u114 114),Z1566,Z1566⟩,⟨Z2659,Z6002,Z2659,Z2659⟩,⟨Z3752,Z6890,Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3837,Z6946,(R u1 Z10 1)⟩,⟨(R u1 Z817 1),(R Z4840 u78 78),(R Z7833 u46 46),(R u1 Z817 1)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z5361 u126 126),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R u53 Z2726 53),Z6082,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z175,(R Z4068 u15 15),(R Z7124 u46 46),Z175⟩,⟨(R u53 Z1038 53),(R (R Z4933 u15 15) u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1885 53),(R Z5483 u91 91),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u121 Z2935 121),Z6313,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4382,Z7333,(R u68 Z378 68)⟩,⟨Z1181,(R (R Z5042 u15 15) u114 114),Z1181,Z1181⟩,⟨(R u121 Z2125 121),(R Z5668 u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3372,Z6549,Z3372,Z3372⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4736 u15 15) u78 78) u91 91),Z7501,(R u68 Z589 68)⟩,⟨(R u60 Z1409 60),(R Z5204 u120 120),(R u60 Z1409 60),(R u60 Z1409 60)⟩,⟨(R Z2320 u46 46),(R Z5802 u114 114),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3602,Z6781,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3879,(R Z6997 u46 46),(R u65 Z30 65)⟩,⟨Z889,(R (R Z4862 u78 78) u114 114),Z889,Z889⟩,⟨Z1723,(R Z5403 u114 114),Z1723,Z1723⟩,⟨(R u117 Z2747 117),Z6137,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z228,(R (R Z4119 u15 15) u127 127),Z7189,Z228⟩,⟨Z1087,(R (R Z4956 u15 15) u91 91),Z1087,Z1087⟩,⟨Z1961,Z5524,Z1961,Z1961⟩,⟨(R u57 Z2951 57),Z6361,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z440,(R Z4513 u103 103),Z7400,Z440⟩,⟨(R u57 Z1242 57),(R Z5077 u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2177,(R (R Z5703 u120 120) u126 126),Z2177,Z2177⟩,⟨Z3422,Z6633,Z3422,Z3422⟩⟩,⟨⟨Z644,(R Z4759 u78 78),Z7588,Z644⟩,⟨Z1479,Z5230,Z1479,Z1479⟩,⟨(R u47 Z2418 47),(R (R Z5837 u126 126) u127 127),(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3649,Z6818,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z3988 u78 78),Z7055,(R u4 (R u1 Z90 1) 4)⟩,⟨Z944,(R (R Z4889 u78 78) u114 114),Z944,Z944⟩,⟨Z1788,(R Z5426 u91 91),Z1788,Z1788⟩,⟨(R u53 Z2763 53),Z6202,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z281,Z4206,(R Z7223 u46 46),Z281⟩,⟨Z1115,(R (R Z4977 u15 15) u126 126),Z1115,Z1115⟩,⟨Z1984,(R Z5545 u114 114),Z1984,Z1984⟩,⟨(R u57 Z3015 57),Z6426,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z493,(R Z4574 u120 120),Z7425,Z493⟩,⟨Z1311,(R Z5113 u126 126),Z1311,Z1311⟩,⟨(R u47 Z2196 47),(R (R Z5728 u103 103) u120 120),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3489,Z6722,Z3489,Z3489⟩⟩,⟨⟨Z669,(R (R Z4784 u78 78) u91 91),(R Z7656 u46 46),Z669⟩,⟨Z1517,(R Z5276 u127 127),Z1517,Z1517⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5966,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3725,(R Z6852 u46 46),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4042 u78 78) u126 126),Z7077,(R u4 Z158 4)⟩,⟨(R u52 (R u4 Z986 4) 52),(R Z4913 u15 15),(R u52 (R u4 Z986 4) 52),(R u52 (R u4 Z986 4) 52)⟩,⟨(R u4 Z1831 4),(R (R Z5459 u91 91) u103 103),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u57 Z2914 57),Z6262,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4298 u120 120),Z7266,(R u4 Z340 4)⟩,⟨Z1137,(R (R (R Z5011 u15 15) u103 103) u127 127),Z1137,Z1137⟩,⟨Z2083,(R (R Z5573 u114 114) u120 120),Z2083,Z2083⟩,⟨(R u47 Z3231 47),Z6494,(R u47 Z3231 47),(R u47 Z3231 47)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4678 u114 114) u120 120),(R Z7449 u46 46),(R u4 Z551 4)⟩,⟨Z1339,(R Z5163 u126 126),Z1339,Z1339⟩,⟨(R Z2241 u111 111),(R Z5766 u126 126),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3548,(R Z6744 u46 46),Z3548,Z3548⟩⟩,⟨⟨(R Z754 u111 111),(R (R (R Z4807 u78 78) u91 91) u114 114),(R Z7714 u46 46),(R Z754 u111 111)⟩,⟨(R u96 Z1581 96),(R Z5303 u120 120),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2663 u116 116),(R Z6013 u46 46),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3757,Z6896,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3858,Z6961,(R u1 Z14 1)⟩,⟨(R u65 Z845 65),(R (R Z4845 u78 78) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z5369 u103 103) u120 120),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u53 Z2732 53),Z6109,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4086 u15 15),Z7132,(R u1 Z182 1)⟩,⟨(R u117 Z1053 117),(R Z4938 u15 15),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1914 117),(R (R Z5494 u91 91) u114 114),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2939 121),Z6322,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4398 u114 114),Z7347,(R u1 Z389 1)⟩,⟨(R Z1203 u32 32),(R (R Z5047 u15 15) u120 120),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2138,(R Z5676 u120 120),Z2138,Z2138⟩,⟨Z3382,Z6570,Z3382,Z3382⟩⟩,⟨⟨Z599,(R (R Z4741 u15 15) u78 78),(R Z7518 u46 46),Z599⟩,⟨(R u96 Z1432 96),(R (R Z5211 u91 91) u103 103),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R Z2344 u111 111),(R Z5807 u120 120),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3613,Z6786,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3883,Z7017,(R u65 Z34 65)⟩,⟨Z901,(R (R Z4867 u78 78) u127 127),Z901,Z901⟩,⟨Z1736,(R Z5408 u120 120),Z1736,Z1736⟩,⟨(R u117 Z2751 117),Z6146,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z249,(R Z4130 u91 91),Z7194,Z249⟩,⟨Z1097,(R (R Z4961 u15 15) u91 91),Z1097,Z1097⟩,⟨Z1966,(R Z5530 u126 126),Z1966,Z1966⟩,⟨(R u57 Z2955 57),Z6370,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z462,(R Z4519 u103 103),Z7406,Z462⟩,⟨(R u121 Z1270 121),(R Z5087 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2182,(R Z5709 u103 103),Z2182,Z2182⟩,⟨Z3428,Z6654,Z3428,Z3428⟩⟩,⟨⟨(R Z648 u78 78),(R (R Z4766 u78 78) u126 126),Z7599,(R Z648 u78 78)⟩,⟨Z1495,Z5250,Z1495,Z1495⟩,⟨(R u112 Z2491 112),(R (R (R Z5859 u114 114) u120 120) u127 127),(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3680,(R Z6825 u46 46),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z3996 u78 78),Z7059,(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z964 u91 91),(R (R Z4894 u78 78) u120 120),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1793,(R (R Z5443 u91 91) u103 103),Z1793,Z1793⟩,⟨(R u53 Z2808 53),Z6214,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z304,(R Z4232 u114 114),Z7233,Z304⟩,⟨Z1121,(R Z4993 u15 15),Z1121,Z1121⟩,⟨Z2030,(R Z5550 u127 127),Z2030,Z2030⟩,⟨(R (R u60 Z3075 60) u64 64),Z6450,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4598 u114 114),(R Z7430 u46 46),(R Z518 u15 15)⟩,⟨Z1320,(R Z5136 u126 126),Z1320,Z1320⟩,⟨Z2217,(R (R (R Z5739 u103 103) u114 114) u120 120),Z2217,Z2217⟩,⟨Z3496,Z6731,Z3496,Z3496⟩⟩,⟨⟨Z732,(R Z4789 u78 78),Z7667,Z732⟩,⟨(R Z1526 u32 32),(R Z5281 u120 120),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5978,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3732,Z6864,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4048 u78 78) u127 127),Z7087,(R u68 Z163 68)⟩,⟨(R u68 Z999 68),(R (R Z4919 u15 15) u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u52 (R u4 Z1837 4) 52),(R Z5464 u91 91),(R u52 (R u4 Z1837 4) 52),(R u52 (R u4 Z1837 4) 52)⟩,⟨(R u57 Z2920 57),Z6274,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4326 u91 91) u103 103),Z7294,(R u4 Z347 4)⟩,⟨Z1160,(R (R Z5017 u15 15) u120 120),Z1160,Z1160⟩,⟨(R u57 Z2093 57),(R Z5579 u126 126),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3323,Z6510,Z3323,Z3323⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4691 u114 114) u127 127),Z7456,(R u4 Z560 4)⟩,⟨Z1347,(R Z5170 u126 126),Z1347,Z1347⟩,⟨(R u60 Z2256 60),(R (R Z5777 u114 114) u126 126),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3570,Z6754,Z3570,Z3570⟩⟩,⟨⟨Z758,(R (R (R Z4812 u78 78) u91 91) u127 127),Z7742,Z758⟩,⟨(R u96 Z1634 96),(R Z5313 u91 91),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u52 Z2670 52),Z6034,(R u52 Z2670 52),(R u52 Z2670 52)⟩,⟨Z3789,Z6922,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,Z6972,(R u1 Z18 1)⟩,⟨Z859,(R (R Z4850 u78 78) u103 103),Z859,Z859⟩,⟨(R u65 Z1689 65),(R Z5378 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2738 117),Z6117,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4091 u15 15),Z7145,(R u65 Z207 65)⟩,⟨(R u117 Z1062 117),(R Z4944 u15 15),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1945 u46 46),(R (R Z5499 u91 91) u120 120),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2943 121),Z6330,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4408 u120 120),(R Z7358 u46 46),(R u65 Z418 65)⟩,⟨(R u96 Z1210 96),(R (R (R Z5053 u15 15) u120 120) u127 127),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2157 u46 46),(R Z5685 u126 126),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3388,(R Z6586 u46 46),Z3388,Z3388⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z4746 u15 15) u78 78),(R Z7553 u46 46),(R Z621 u15 15)⟩,⟨Z1453,(R (R Z5216 u91 91) u114 114),Z1453,Z1453⟩,⟨(R u112 Z2375 112),(R (R Z5816 u126 126) u127 127),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3635,Z6795,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z3950 u114 114),Z7041,(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z915 u114 114),(R (R Z4872 u78 78) u120 120),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1760,(R (R Z5414 u120 120) u127 127),Z1760,Z1760⟩,⟨(R u53 Z2755 53),(R Z6154 u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z257,Z4154,Z7202,Z257⟩,⟨Z1102,(R Z4967 u15 15),Z1102,Z1102⟩,⟨Z1970,(R Z5534 u103 103),Z1970,Z1970⟩,⟨Z2999,Z6382,Z2999,Z2999⟩⟩,⟨⟨Z470,(R (R Z4530 u103 103) u114 114),Z7414,Z470⟩,⟨(R Z1282 u91 91),(R Z5094 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2186,(R Z5717 u103 103),Z2186,Z2186⟩,⟨Z3449,(R Z6674 u46 46),Z3449,Z3449⟩⟩,⟨⟨Z654,(R (R Z4773 u78 78) u103 103),(R Z7639 u46 46),Z654⟩,⟨Z1499,(R Z5259 u103 103),Z1499,Z1499⟩,⟨(R u112 Z2495 112),(R (R Z5868 u126 126) u127 127),(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3691,Z6834,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4010 u78 78),Z7069,(R u4 Z145 4)⟩,⟨(R Z969 u91 91),(R (R (R Z4900 u78 78) u120 120) u127 127),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1814 u103 103),(R Z5449 u91 91),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2818 53),Z6238,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z328,(R Z4270 u103 103),(R Z7244 u46 46),Z328⟩,⟨Z1125,(R (R Z5000 u15 15) u126 126),Z1125,Z1125⟩,⟨Z2042,(R Z5555 u120 120),Z2042,Z2042⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6461,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z532,(R Z4618 u127 127),Z7437,Z532⟩,⟨Z1328,(R (R Z5142 u103 103) u114 114),Z1328,Z1328⟩,⟨Z2225,(R (R (R Z5748 u103 103) u120 120) u126 126),Z2225,Z2225⟩,⟨Z3503,Z6735,Z3503,Z3503⟩⟩,⟨⟨Z737,(R (R Z4797 u78 78) u126 126),Z7688,Z737⟩,⟨(R u96 Z1537 96),Z5287,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2613,Z5989,Z2613,Z2613⟩,⟨Z3738,(R Z6874 u46 46),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4054 u15 15),Z7108,(R u68 Z167 68)⟩,⟨(R u68 Z1010 68),(R Z4923 u15 15),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1853 68),(R (R Z5471 u91 91) u126 126),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 Z2927 57),Z6294,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4346 u91 91) u114 114),Z7298,(R u68 Z361 68)⟩,⟨Z1172,(R (R Z5023 u15 15) u114 114),Z1172,Z1172⟩,⟨(R u57 Z2100 57),(R (R Z5586 u126 126) u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3337,(R Z6518 u46 46),Z3337,Z3337⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4716 u120 120) u126 126),Z7463,(R u4 Z566 4)⟩,⟨Z1363,(R (R Z5182 u114 114) u127 127),Z1363,Z1363⟩,⟨(R u112 Z2273 112),(R (R Z5784 u120 120) u126 126),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3583,Z6766,Z3583,Z3583⟩⟩,⟨⟨(R (R (R Z782 u15 15) u32 32) u48 48),(R Z4817 u78 78),(R Z7759 u46 46),(R (R (R Z782 u15 15) u32 32) u48 48)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5328,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u60 (R u52 Z2680 52) 60),Z6050,(R u60 (R u52 Z2680 52) 60),(R u60 (R u52 Z2680 52) 60)⟩,⟨Z3809,Z6935,Z3809,Z3809⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3832,Z6940,(R u1 Z7 1)⟩,⟨(R u112 (R u96 Z804 96) 112),(R (R Z4824 u78 78) u126 126),Z7803,(R u112 (R u96 Z804 96) 112)⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z5339 u127 127),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u53 Z2722 53),Z6070,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z4061 u15 15) u91 91),Z7120,(R u68 Z172 68)⟩,⟨(R u53 Z1030 53),(R Z4929 u15 15),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1871,(R (R Z5477 u91 91) u120 120),Z1871,Z1871⟩,⟨(R u121 Z2932 121),Z6308,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4374,Z7320,(R u68 Z372 68)⟩,⟨Z1178,(R (R Z5032 u15 15) u120 120),Z1178,Z1178⟩,⟨(R u121 Z2119 121),(R (R Z5662 u103 103) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3355,Z6542,Z3355,Z3355⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4733 u15 15) u78 78),Z7474,(R u68 Z583 68)⟩,⟨(R u60 Z1398 60),(R (R Z5192 u126 126) u127 127),(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨Z2295,(R Z5792 u120 120),Z2295,Z2295⟩,⟨Z3594,Z6773,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3876,Z6986,(R u65 Z25 65)⟩,⟨Z885,(R (R (R Z4857 u78 78) u103 103) u126 126),Z885,Z885⟩,⟨Z1706,(R Z5393 u120 120),Z1706,Z1706⟩,⟨(R u117 Z2743 117),Z6126,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4114 u15 15) u126 126),Z7175,(R u65 Z218 65)⟩,⟨Z1076,(R (R Z4952 u15 15) u91 91),Z1076,Z1076⟩,⟨Z1955,(R (R (R Z5508 u91 91) u126 126) u127 127),Z1955,Z1955⟩,⟨(R u60 (R u57 Z2948 57) 60),Z6350,(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨(R u65 Z430 65),Z4482,(R Z7388 u46 46),(R u65 Z430 65)⟩,⟨(R Z1231 u120 120),(R Z5071 u126 126),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2173,(R (R Z5697 u114 114) u127 127),Z2173,Z2173⟩,⟨Z3417,(R Z6613 u46 46),Z3417,Z3417⟩⟩,⟨⟨Z639,(R Z4754 u78 78),Z7578,Z639⟩,⟨Z1472,Z5226,Z1472,Z1472⟩,⟨(R u47 Z2412 47),(R Z5831 u127 127),(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3644,Z6807,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z3982 u78 78),(R Z7049 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨Z940,(R (R Z4879 u78 78) u120 120),Z940,Z940⟩,⟨Z1765,(R Z5422 u91 91),Z1765,Z1765⟩,⟨(R u53 Z2760 53),Z6182,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z277,Z4190,Z7220,Z277⟩,⟨Z1110,(R (R Z4973 u15 15) u114 114),Z1110,Z1110⟩,⟨Z1975,(R (R Z5541 u103 103) u127 127),Z1975,Z1975⟩,⟨(R u57 Z3011 57),Z6410,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z490,(R (R Z4551 u103 103) u127 127),(R Z7419 u46 46),Z490⟩,⟨Z1302,(R (R Z5101 u91 91) u127 127),Z1302,Z1302⟩,⟨Z2193,(R (R Z5724 u103 103) u127 127),Z2193,Z2193⟩,⟨Z3472,Z6719,Z3472,Z3472⟩⟩,⟨⟨Z663,(R (R Z4780 u78 78) u120 120),Z7647,Z663⟩,⟨Z1508,Z5269,Z1508,Z1508⟩,⟨(R u128 (R u112 Z2500 112) 128),Z5957,(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩,⟨Z3710,Z6843,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4034 u78 78) u120 120),Z7074,(R u4 Z155 4)⟩,⟨(R u52 (R u4 Z980 4) 52),(R Z4907 u15 15),(R u52 (R u4 Z980 4) 52),(R u52 (R u4 Z980 4) 52)⟩,⟨(R u4 Z1825 4),(R (R Z5455 u91 91) u103 103),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R (R (R Z2857 u103 103) u120 120) u127 127),Z6253,(R (R (R Z2857 u103 103) u120 120) u127 127),(R (R (R Z2857 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z334,(R Z4290 u114 114),(R Z7253 u46 46),Z334⟩,⟨Z1132,(R (R Z5007 u15 15) u103 103),Z1132,Z1132⟩,⟨(R u112 Z2067 112),(R Z5564 u126 126),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6478 u46 46),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4673 u114 114),Z7445,(R Z545 u91 91)⟩,⟨Z1336,(R Z5155 u126 126),Z1336,Z1336⟩,⟨(R Z2238 u111 111),(R Z5762 u114 114),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3534,Z6740,Z3534,Z3534⟩⟩,⟨⟨Z748,(R (R Z4803 u78 78) u91 91),(R Z7701 u46 46),Z748⟩,⟨Z1568,(R (R Z5299 u114 114) u120 120),Z1568,Z1568⟩,⟨(R Z2660 u116 116),Z6006,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3753,Z6891,Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3840,Z6949,(R u1 Z11 1)⟩,⟨(R u1 Z823 1),(R Z4841 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u96 Z1649 96),(R Z5364 u103 103),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u53 Z2728 53),(R Z6086 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4079 u15 15) u103 103),Z7128,(R u1 Z176 1)⟩,⟨(R u53 Z1041 53),(R (R Z4935 u15 15) u126 126),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1903 117),(R (R Z5484 u91 91) u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2936 121),Z6314,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4386,Z7337,(R u68 Z379 68)⟩,⟨Z1182,(R (R (R Z5043 u15 15) u114 114) u120 120),Z1182,Z1182⟩,⟨(R u121 Z2126 121),(R Z5671 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3373,Z6550,Z3373,Z3373⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4737 u15 15) u78 78),Z7502,(R u68 Z590 68)⟩,⟨(R u60 Z1410 60),(R Z5206 u126 126),(R u60 Z1410 60),(R u60 Z1410 60)⟩,⟨Z2328,(R (R Z5803 u114 114) u120 120),Z2328,Z2328⟩,⟨Z3606,Z6782,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3880,(R Z7005 u46 46),(R u65 Z31 65)⟩,⟨Z891,(R Z4863 u78 78),Z891,Z891⟩,⟨Z1729,(R (R Z5404 u114 114) u120 120),Z1729,Z1729⟩,⟨(R u117 Z2748 117),Z6138,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z237,(R (R Z4120 u15 15) u127 127),Z7190,Z237⟩,⟨Z1088,(R (R Z4957 u15 15) u91 91),Z1088,Z1088⟩,⟨Z1962,(R Z5526 u114 114),Z1962,Z1962⟩,⟨(R u57 Z2952 57),Z6362,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z452,(R Z4515 u103 103),Z7401,Z452⟩,⟨(R u57 Z1248 57),Z5080,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2178,(R (R Z5704 u120 120) u127 127),Z2178,Z2178⟩,⟨Z3424,Z6634,Z3424,Z3424⟩⟩,⟨⟨Z645,(R Z4760 u78 78),Z7591,Z645⟩,⟨Z1481,(R Z5231 u120 120),Z1481,Z1481⟩,⟨(R (R u47 (R Z2423 u15 15) 47) u48 48),(R (R Z5855 u114 114) u126 126),(R (R u47 (R Z2423 u15 15) 47) u48 48),(R (R u47 (R Z2423 u15 15) 47) u48 48)⟩,⟨Z3651,Z6819,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z3990 u78 78) u91 91),Z7056,(R u4 (R u1 Z91 1) 4)⟩,⟨Z947,(R (R (R Z4890 u78 78) u114 114) u120 120),Z947,Z947⟩,⟨Z1789,(R (R Z5427 u91 91) u120 120),Z1789,Z1789⟩,⟨(R u117 Z2789 117),Z6206,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z291,Z4214,Z7228,Z291⟩,⟨Z1116,(R (R Z4978 u15 15) u127 127),Z1116,Z1116⟩,⟨(R u47 Z1986 47),Z5546,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u121 Z3039 121),Z6430,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4575 u120 120),Z7426,(R Z514 u15 15)⟩,⟨Z1313,(R Z5114 u127 127),Z1313,Z1313⟩,⟨Z2198,(R (R Z5730 u103 103) u126 126),Z2198,Z2198⟩,⟨Z3491,Z6725,Z3491,Z3491⟩⟩,⟨⟨(R Z675 u46 46),(R Z4785 u78 78),Z7661,(R Z675 u46 46)⟩,⟨Z1518,Z5277,Z1518,Z1518⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5969,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3726,Z6858,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4043 u78 78) u126 126),(R Z7078 u46 46),(R u68 Z160 68)⟩,⟨(R u4 Z987 4),(R (R Z4915 u15 15) u114 114),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1833 4),(R (R (R Z5460 u91 91) u103 103) u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u57 Z2916 57),Z6266,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4306 u126 126),Z7267,(R u4 Z341 4)⟩,⟨Z1146,(R Z5012 u15 15),Z1146,Z1146⟩,⟨(R u57 Z2086 57),(R (R Z5575 u114 114) u126 126),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3233 u64 64),Z6501,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4686 u114 114) u126 126),Z7453,(R u4 Z554 4)⟩,⟨Z1340,(R Z5164 u127 127),Z1340,Z1340⟩,⟨Z2242,(R Z5767 u127 127),Z2242,Z2242⟩,⟨Z3550,Z6749,Z3550,Z3550⟩⟩,⟨⟨(R Z755 u111 111),(R (R Z4808 u78 78) u91 91),(R Z7719 u46 46),(R Z755 u111 111)⟩,⟨(R u96 Z1582 96),(R (R Z5308 u120 120) u126 126),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2665,(R Z6014 u46 46),Z2665,Z2665⟩,⟨Z3763,(R Z6897 u46 46),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3859,Z6964,(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R (R Z4847 u78 78) u126 126),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 Z1653 96),(R (R Z5371 u103 103) u126 126),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u53 Z2735 53),Z6110,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4087 u15 15),(R Z7133 u46 46),(R u1 Z186 1)⟩,⟨(R u117 Z1056 117),(R Z4940 u15 15),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1917 117),(R (R (R Z5495 u91 91) u114 114) u120 120),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 Z2940 121),Z6325,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4405 u120 120),(R Z7349 u46 46),(R u1 Z392 1)⟩,⟨Z1205,(R (R Z5049 u15 15) u126 126),Z1205,Z1205⟩,⟨Z2140,(R Z5678 u126 126),Z2140,Z2140⟩,⟨Z3384,Z6577,Z3384,Z3384⟩⟩,⟨⟨Z609,(R (R Z4742 u15 15) u78 78),Z7525,Z609⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5212 u91 91),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R Z2345 u111 111),(R Z5810 u127 127),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3620,Z6787,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z35,Z3884,(R Z7018 u46 46),Z35⟩,⟨Z911,(R Z4868 u78 78),Z911,Z911⟩,⟨Z1738,(R Z5410 u126 126),Z1738,Z1738⟩,⟨(R u117 Z2752 117),Z6149,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z250,Z4134,Z7196,Z250⟩,⟨Z1098,(R (R (R Z4962 u15 15) u91 91) u120 120),Z1098,Z1098⟩,⟨Z1967,(R Z5531 u127 127),Z1967,Z1967⟩,⟨(R u57 Z2956 57),Z6374,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z464,(R Z4520 u103 103),(R Z7407 u46 46),Z464⟩,⟨(R u121 Z1271 121),(R Z5088 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2183,(R (R Z5713 u103 103) u120 120),Z2183,Z2183⟩,⟨Z3430,(R Z6657 u46 46),Z3430,Z3430⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z4767 u78 78) u127 127),(R Z7601 u46 46),(R Z649 u78 78)⟩,⟨Z1496,(R Z5252 u114 114),Z1496,Z1496⟩,⟨(R u128 (R u112 Z2492 112) 128),(R (R (R Z5862 u114 114) u126 126) u127 127),(R u128 (R u112 Z2492 112) 128),(R u128 (R u112 Z2492 112) 128)⟩,⟨Z3684,Z6829,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4005 u78 78) u103 103),Z7062,(R u68 (R u65 Z117 65) 68)⟩,⟨Z966,(R (R Z4896 u78 78) u126 126),Z966,Z966⟩,⟨Z1799,(R Z5445 u91 91),Z1799,Z1799⟩,⟨(R u53 Z2809 53),(R Z6217 u46 46),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4238 u120 120),Z7238,(R Z306 u15 15)⟩,⟨Z1122,(R Z4994 u15 15),Z1122,Z1122⟩,⟨Z2031,Z5551,Z2031,Z2031⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6453,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z519 u15 15),(R Z4600 u114 114),Z7434,(R Z519 u15 15)⟩,⟨Z1322,(R Z5137 u127 127),Z1322,Z1322⟩,⟨Z2219,(R (R (R Z5741 u103 103) u114 114) u126 126),Z2219,Z2219⟩,⟨Z3498,Z6732,Z3498,Z3498⟩⟩,⟨⟨Z733,(R Z4790 u78 78),(R Z7669 u46 46),Z733⟩,⟨(R u96 Z1527 96),(R Z5283 u126 126),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5982,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3733,(R Z6865 u46 46),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4051 u15 15),(R Z7091 u46 46),(R u68 Z164 68)⟩,⟨(R u68 Z1002 68),(R (R Z4920 u15 15) u127 127),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u52 (R u4 Z1838 4) 52),(R Z5465 u91 91),(R u52 (R u4 Z1838 4) 52),(R u52 (R u4 Z1838 4) 52)⟩,⟨(R u57 Z2921 57),(R Z6277 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4327 u91 91) u103 103),Z7295,(R u4 Z351 4)⟩,⟨Z1161,(R (R Z5019 u15 15) u126 126),Z1161,Z1161⟩,⟨(R u57 Z2095 57),(R Z5580 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3325,Z6513,Z3325,Z3325⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4692 u114 114) u127 127),(R Z7457 u46 46),(R u4 Z561 4)⟩,⟨Z1349,(R Z5171 u127 127),Z1349,Z1349⟩,⟨(R u60 Z2258 60),(R (R Z5778 u114 114) u127 127),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3575,Z6755,Z3575,Z3575⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4814 u78 78),Z7749,(R (R Z779 u15 15) u32 32)⟩,⟨(R u128 (R u96 Z1636 96) 128),(R Z5322 u91 91),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨(R u60 (R u52 Z2671 52) 60),Z6038,(R u60 (R u52 Z2671 52) 60),(R u60 (R u52 Z2671 52) 60)⟩,⟨Z3801,Z6932,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,Z6975,(R u65 Z20 65)⟩,⟨Z864,(R (R Z4851 u78 78) u103 103),Z864,Z864⟩,⟨(R u65 Z1692 65),(R Z5380 u126 126),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2739 117),Z6118,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4092 u15 15),(R Z7148 u46 46),(R u65 Z208 65)⟩,⟨(R u117 Z1064 117),(R Z4947 u15 15),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1948 u46 46),(R (R Z5501 u91 91) u126 126),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2944 121),Z6332,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4469 u103 103),(R Z7366 u46 46),(R u65 Z421 65)⟩,⟨(R u96 Z1213 96),(R (R (R Z5056 u15 15) u126 126) u127 127),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z2159 u46 46),(R Z5686 u127 127),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3390,Z6602,Z3390,Z3390⟩⟩,⟨⟨(R Z622 u15 15),(R (R (R Z4747 u15 15) u78 78) u120 120),Z7567,(R Z622 u15 15)⟩,⟨Z1461,(R (R Z5218 u91 91) u120 120),Z1461,Z1461⟩,⟨(R u112 Z2376 112),(R Z5823 u114 114),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3637,Z6796,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3954,Z7042,(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z916 u114 114),(R (R Z4874 u78 78) u126 126),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R Z1761 u114 114),(R (R Z5417 u126 126) u127 127),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u53 Z2756 53),(R Z6156 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z264,Z4158,Z7215,Z264⟩,⟨Z1103,(R (R Z4968 u15 15) u103 103),Z1103,Z1103⟩,⟨Z1971,(R (R Z5536 u103 103) u114 114),Z1971,Z1971⟩,⟨(R u60 (R u57 Z3000 57) 60),(R Z6386 u46 46),(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨Z476,(R (R Z4537 u103 103) u120 120),Z7415,Z476⟩,⟨Z1288,(R (R Z5096 u91 91) u114 114),Z1288,Z1288⟩,⟨Z2187,(R (R Z5719 u103 103) u114 114),Z2187,Z2187⟩,⟨Z3456,Z6713,Z3456,Z3456⟩⟩,⟨⟨Z655,(R Z4775 u78 78),Z7643,Z655⟩,⟨Z1500,(R Z5260 u103 103),Z1500,Z1500⟩,⟨(R u128 (R u112 Z2496 112) 128),(R (R (R Z5871 u120 120) u126 126) u127 127),(R u128 (R u112 Z2496 112) 128),(R u128 (R u112 Z2496 112) 128)⟩,⟨Z3692,(R Z6835 u46 46),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4016 u78 78),Z7070,(R u4 Z147 4)⟩,⟨Z970,(R (R (R Z4903 u78 78) u126 126) u127 127),Z970,Z970⟩,⟨Z1815,(R (R Z5450 u91 91) u120 120),Z1815,Z1815⟩,⟨(R u53 Z2820 53),Z6242,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z329 u103 103),(R Z4272 u103 103),Z7248,(R Z329 u103 103)⟩,⟨Z1126,(R (R Z5001 u15 15) u127 127),Z1126,Z1126⟩,⟨Z2046,(R Z5557 u126 126),Z2046,Z2046⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6462,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4620 u127 127),Z7438,(R Z540 u91 91)⟩,⟨Z1329,(R (R Z5146 u103 103) u126 126),Z1329,Z1329⟩,⟨Z2230,(R (R (R Z5749 u103 103) u120 120) u127 127),Z2230,Z2230⟩,⟨Z3505,Z6736,Z3505,Z3505⟩⟩,⟨⟨Z739,(R (R Z4798 u78 78) u127 127),Z7691,Z739⟩,⟨(R (R Z1551 u78 78) u126 126),(R Z5288 u120 120),(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨(R u52 Z2623 52),Z5990,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3739,Z6886,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4055 u15 15),Z7109,(R u68 Z168 68)⟩,⟨(R u68 Z1013 68),(R Z4925 u15 15),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1857 68),(R (R Z5472 u91 91) u127 127),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u57 Z2928 57),Z6298,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4348 u91 91) u114 114),Z7301,(R u68 Z365 68)⟩,⟨Z1174,(R (R Z5025 u15 15) u120 120),Z1174,Z1174⟩,⟨(R u57 Z2102 57),(R Z5654 u103 103),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3341,Z6533,Z3341,Z3341⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4718 u120 120) u127 127),(R Z7464 u46 46),(R u68 Z574 68)⟩,⟨Z1364,(R Z5183 u120 120),Z1364,Z1364⟩,⟨(R u112 Z2275 112),(R (R Z5785 u120 120) u127 127),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3586,Z6767,Z3586,Z3586⟩⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),(R Z4818 u78 78),Z7771,(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5329 u103 103),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u60 (R u52 Z2681 52) 60),Z6054,(R u60 (R u52 Z2681 52) 60),(R u60 (R u52 Z2681 52) 60)⟩,⟨Z3823,Z6936,Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3833,Z6941,(R u1 Z8 1)⟩,⟨Z811,(R (R Z4825 u78 78) u127 127),(R Z7804 u46 46),Z811⟩,⟨(R u96 Z1646 96),Z5355,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u53 Z2724 53),Z6074,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z4062 u15 15) u91 91),Z7122,(R u68 Z173 68)⟩,⟨(R u53 Z1032 53),(R (R Z4931 u15 15) u114 114),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1874 53),(R (R Z5479 u91 91) u126 126),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u121 Z2933 121),Z6309,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4378 u103 103),Z7323,(R u68 Z373 68)⟩,⟨Z1179,(R (R Z5034 u15 15) u126 126),Z1179,Z1179⟩,⟨(R u121 Z2121 121),(R Z5666 u114 114),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3357,Z6545,Z3357,Z3357⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4734 u15 15) u78 78),(R Z7475 u46 46),(R u68 Z586 68)⟩,⟨(R u60 Z1403 60),Z5194,(R u60 Z1403 60),(R u60 Z1403 60)⟩,⟨(R u47 Z2308 47),(R Z5794 u126 126),(R u47 Z2308 47),(R u47 Z2308 47)⟩,⟨Z3595,(R Z6775 u46 46),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3877,Z6995,(R u65 Z28 65)⟩,⟨Z887,(R (R (R Z4858 u78 78) u103 103) u127 127),Z887,Z887⟩,⟨Z1712,(R Z5395 u126 126),Z1712,Z1712⟩,⟨(R u117 Z2744 117),Z6129,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4116 u15 15) u126 126),Z7179,(R u65 Z219 65)⟩,⟨Z1079,(R (R Z4954 u15 15) u91 91),Z1079,Z1079⟩,⟨Z1957,(R Z5521 u103 103),Z1957,Z1957⟩,⟨(R u60 (R u57 Z2949 57) 60),Z6354,(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4498 u120 120),Z7398,(R u65 Z431 65)⟩,⟨Z1235,(R Z5072 u127 127),Z1235,Z1235⟩,⟨Z2174,(R Z5698 u120 120),Z2174,Z2174⟩,⟨Z3418,(R Z6614 u46 46),Z3418,Z3418⟩⟩,⟨⟨Z640,(R (R Z4757 u78 78) u103 103),Z7582,Z640⟩,⟨Z1473,Z5227,Z1473,Z1473⟩,⟨(R u47 Z2413 47),(R (R Z5833 u120 120) u126 126),(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3645,Z6809,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z88,(R Z3984 u78 78),Z7053,Z88⟩,⟨Z941,(R (R Z4881 u78 78) u126 126),Z941,Z941⟩,⟨Z1782,(R Z5423 u91 91),Z1782,Z1782⟩,⟨(R u53 Z2761 53),Z6190,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4194 u91 91),Z7221,(R Z279 u78 78)⟩,⟨Z1113,(R Z4974 u15 15),Z1113,Z1113⟩,⟨Z1976,Z5542,Z1976,Z1976⟩,⟨(R u57 Z3012 57),Z6418,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4566 u114 114),Z7423,(R Z491 u78 78)⟩,⟨Z1305,(R Z5109 u114 114),Z1305,Z1305⟩,⟨(R u47 Z2194 47),(R (R Z5726 u103 103) u114 114),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z3475,Z6720,Z3475,Z3475⟩⟩,⟨⟨Z664,(R (R Z4782 u78 78) u126 126),(R Z7648 u46 46),Z664⟩,⟨Z1509,(R Z5271 u114 114),Z1509,Z1509⟩,⟨(R u112 (R Z2502 u111 111) 112),Z5958,(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,⟨Z3713,(R Z6844 u46 46),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4036 u78 78) u120 120),Z7075,(R u4 Z156 4)⟩,⟨(R u4 Z982 4),(R (R Z4910 u15 15) u103 103),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1827 4),(R (R Z5456 u91 91) u103 103),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u52 Z2878 52),Z6254,(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨(R u4 Z335 4),Z4294,Z7259,(R u4 Z335 4)⟩,⟨Z1134,(R (R (R Z5008 u15 15) u103 103) u120 120),Z1134,Z1134⟩,⟨(R u112 Z2071 112),(R Z5565 u127 127),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6480 u46 46),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z546,(R Z4674 u114 114),Z7447,Z546⟩,⟨Z1337,(R Z5156 u127 127),Z1337,Z1337⟩,⟨Z2239,Z5763,Z2239,Z2239⟩,⟨Z3545,Z6742,Z3545,Z3545⟩⟩,⟨⟨Z752,(R (R Z4804 u78 78) u91 91),Z7706,Z752⟩,⟨Z1571,(R (R Z5301 u114 114) u126 126),Z1571,Z1571⟩,⟨(R Z2661 u116 116),Z6009,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3754,Z6892,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3841,Z6959,(R u1 Z12 1)⟩,⟨(R u65 Z840 65),(R (R Z4843 u78 78) u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5365 u103 103),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u53 Z2729 53),Z6101,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4080 u15 15) u103 103),Z7129,(R u1 Z180 1)⟩,⟨(R u53 Z1043 53),(R (R Z4936 u15 15) u127 127),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1905 117),(R (R Z5486 u91 91) u126 126),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2937 121),Z6317,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z384,Z4388,(R Z7339 u46 46),Z384⟩,⟨Z1186,(R (R (R Z5045 u15 15) u114 114) u126 126),Z1186,Z1186⟩,⟨(R u121 Z2128 121),Z5672,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3375,(R Z6553 u46 46),Z3375,Z3375⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4739 u15 15) u78 78),Z7506,(R u68 Z592 68)⟩,⟨(R Z1415 u32 32),(R Z5207 u127 127),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2330,(R (R Z5805 u114 114) u126 126),Z2330,Z2330⟩,⟨Z3609,Z6783,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,Z7009,(R u65 Z32 65)⟩,⟨Z892,(R (R Z4864 u78 78) u120 120),Z892,Z892⟩,⟨Z1734,(R (R Z5406 u114 114) u126 126),Z1734,Z1734⟩,⟨(R u117 Z2749 117),Z6141,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z243,Z4122,Z7191,Z243⟩,⟨Z1090,(R (R Z4958 u15 15) u91 91),Z1090,Z1090⟩,⟨Z1963,Z5527,Z1963,Z1963⟩,⟨(R u57 Z2953 57),Z6366,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z459,(R Z4517 u103 103),Z7402,Z459⟩,⟨(R u57 Z1250 57),(R Z5084 u120 120),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2179,(R (R Z5707 u126 126) u127 127),Z2179,Z2179⟩,⟨Z3425,(R Z6638 u46 46),Z3425,Z3425⟩⟩,⟨⟨(R Z646 u78 78),(R Z4763 u78 78),Z7592,(R Z646 u78 78)⟩,⟨Z1485,(R Z5233 u126 126),Z1485,Z1485⟩,⟨(R (R u47 (R Z2424 u15 15) 47) u48 48),(R (R Z5856 u114 114) u127 127),(R (R u47 (R Z2424 u15 15) 47) u48 48),(R (R u47 (R Z2424 u15 15) 47) u48 48)⟩,⟨Z3671,Z6820,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z3992 u78 78) u91 91),Z7057,(R u4 (R u1 Z92 1) 4)⟩,⟨Z950,(R (R (R Z4892 u78 78) u114 114) u126 126),Z950,Z950⟩,⟨Z1790,(R (R Z5429 u91 91) u126 126),Z1790,Z1790⟩,⟨(R (R (R Z2805 u114 114) u120 120) u126 126),Z6210,(R (R (R Z2805 u114 114) u120 120) u126 126),(R (R (R Z2805 u114 114) u120 120) u126 126)⟩⟩,⟨⟨(R Z302 u15 15),Z4222,Z7230,(R Z302 u15 15)⟩,⟨Z1119,(R (R Z4991 u15 15) u103 103),Z1119,Z1119⟩,⟨(R u47 Z1995 47),(R Z5547 u120 120),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),(R Z6434 u46 46),(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R Z515 u15 15),Z4590,Z7428,(R Z515 u15 15)⟩,⟨Z1316,(R Z5132 u114 114),Z1316,Z1316⟩,⟨(R u47 Z2207 47),(R (R Z5731 u103 103) u127 127),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3493,Z6726,Z3493,Z3493⟩⟩,⟨⟨(R Z676 u46 46),(R Z4787 u78 78),Z7662,(R Z676 u46 46)⟩,⟨Z1519,(R Z5279 u114 114),Z1519,Z1519⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5970,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3727,(R Z6859 u46 46),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4045 u78 78) u127 127),Z7084,(R u68 Z161 68)⟩,⟨(R u52 (R u4 Z989 4) 52),(R Z4916 u15 15),(R u52 (R u4 Z989 4) 52),(R u52 (R u4 Z989 4) 52)⟩,⟨(R u52 (R u4 Z1834 4) 52),(R (R (R Z5462 u91 91) u103 103) u126 126),(R u52 (R u4 Z1834 4) 52),(R u52 (R u4 Z1834 4) 52)⟩,⟨(R u57 Z2917 57),Z6270,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4314 u91 91),Z7278,(R u4 Z345 4)⟩,⟨Z1156,(R Z5013 u15 15),Z1156,Z1156⟩,⟨(R u57 Z2089 57),(R (R Z5576 u114 114) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3317,Z6502,Z3317,Z3317⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4688 u114 114) u126 126),Z7454,(R u4 Z555 4)⟩,⟨Z1342,(R Z5166 u114 114),Z1342,Z1342⟩,⟨(R u60 Z2245 60),(R Z5774 u114 114),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3566,Z6751,Z3566,Z3566⟩⟩,⟨⟨(R Z756 u111 111),(R (R (R Z4809 u78 78) u91 91) u120 120),Z7735,(R Z756 u111 111)⟩,⟨(R u96 Z1587 96),(R (R Z5309 u120 120) u127 127),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨(R u52 Z2667 52),(R Z6016 u46 46),(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3778,Z6904,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3860,Z6966,(R u1 Z16 1)⟩,⟨(R u65 Z851 65),(R (R Z4848 u78 78) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1659,(R Z5376 u114 114),Z1659,Z1659⟩,⟨(R u53 Z2736 53),Z6113,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4088 u15 15),Z7139,(R u65 Z202 65)⟩,⟨(R u117 Z1058 117),(R (R Z4941 u15 15) u103 103),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1924,(R (R (R Z5497 u91 91) u114 114) u126 126),Z1924,Z1924⟩,⟨(R u121 Z2941 121),Z6326,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4406 u120 120),Z7356,(R u1 Z398 1)⟩,⟨(R Z1207 u32 32),(R (R Z5050 u15 15) u127 127),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2145,(R Z5679 u127 127),Z2145,Z2145⟩,⟨Z3385,Z6578,Z3385,Z3385⟩⟩,⟨⟨Z618,(R (R Z4743 u15 15) u78 78),(R Z7527 u46 46),Z618⟩,⟨Z1447,(R Z5213 u91 91),Z1447,Z1447⟩,⟨Z2346,(R (R Z5812 u120 120) u126 126),Z2346,Z2346⟩,⟨Z3632,Z6788,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3886,(R Z7023 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z913 u114 114),(R (R Z4870 u78 78) u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1743,(R Z5411 u127 127),Z1743,Z1743⟩,⟨Z2753,Z6150,Z2753,Z2753⟩⟩,⟨⟨Z251,(R Z4146 u103 103),Z7197,Z251⟩,⟨Z1100,(R (R (R Z4964 u15 15) u91 91) u126 126),Z1100,Z1100⟩,⟨Z1968,(R Z5532 u103 103),Z1968,Z1968⟩,⟨(R u121 Z2982 121),Z6378,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z466,(R Z4522 u103 103),Z7411,Z466⟩,⟨(R u121 Z1279 121),(R (R Z5091 u91 91) u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2184,(R (R Z5715 u103 103) u126 126),Z2184,Z2184⟩,⟨Z3441,(R Z6658 u46 46),Z3441,Z3441⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4769 u78 78) u91 91),Z7633,(R Z650 u78 78)⟩,⟨Z1497,(R Z5254 u120 120),Z1497,Z1497⟩,⟨(R u112 Z2493 112),(R (R Z5864 u120 120) u126 126),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3689,Z6831,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4006 u78 78) u103 103),(R Z7064 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z967 u91 91),(R (R Z4897 u78 78) u127 127),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1805,(R Z5446 u91 91),Z1805,Z1805⟩,⟨(R u53 Z2810 53),(R Z6218 u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z310,(R Z4254 u91 91),Z7242,Z310⟩,⟨Z1123,(R Z4997 u15 15),Z1123,Z1123⟩,⟨Z2033,(R Z5553 u114 114),Z2033,Z2033⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6454,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z523,Z4604,Z7435,Z523⟩,⟨Z1325,(R Z5139 u103 103),Z1325,Z1325⟩,⟨Z2223,(R (R (R Z5742 u103 103) u114 114) u127 127),Z2223,Z2223⟩,⟨Z3500,Z6733,Z3500,Z3500⟩⟩,⟨⟨Z734,(R Z4791 u78 78),Z7673,Z734⟩,⟨(R u96 Z1528 96),(R Z5284 u127 127),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u52 Z2576 52),Z5985,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3735,Z6869,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4052 u15 15),Z7095,(R u68 Z165 68)⟩,⟨(R u68 Z1004 68),(R Z4921 u15 15),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1848 68),(R (R Z5467 u91 91) u114 114),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 Z2922 57),(R Z6278 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4330 u91 91),Z7296,(R u4 Z352 4)⟩,⟨Z1163,(R (R Z5020 u15 15) u127 127),Z1163,Z1163⟩,⟨(R u57 Z2097 57),(R (R Z5582 u120 120) u126 126),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3327,Z6514,Z3327,Z3327⟩⟩,⟨⟨(R u4 Z563 4),(R Z4701 u126 126),Z7461,(R u4 Z563 4)⟩,⟨Z1352,(R (R Z5179 u114 114) u120 120),Z1352,Z1352⟩,⟨(R Z2264 u48 48),(R Z5779 u120 120),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3581,(R Z6760 u46 46),Z3581,Z3581⟩⟩,⟨⟨(R (R Z780 u15 15) u48 48),(R (R Z4815 u78 78) u103 103),(R Z7750 u46 46),(R (R Z780 u15 15) u48 48)⟩,⟨(R u96 Z1637 96),(R (R Z5323 u91 91) u120 120),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u60 (R u52 Z2675 52) 60),Z6042,(R u60 (R u52 Z2675 52) 60),(R u60 (R u52 Z2675 52) 60)⟩,⟨Z3803,Z6933,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,Z6976,(R u65 Z21 65)⟩,⟨Z869,(R (R (R Z4853 u78 78) u103 103) u114 114),Z869,Z869⟩,⟨(R u65 Z1694 65),(R Z5386 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2740 117),Z6121,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4103 u15 15),(R Z7154 u46 46),(R u65 Z212 65)⟩,⟨(R u117 Z1065 117),(R (R Z4948 u15 15) u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1949 u46 46),(R (R Z5502 u91 91) u127 127),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2945 121),(R Z6333 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4470 u103 103),(R Z7373 u46 46),(R u65 Z422 65)⟩,⟨(R u96 Z1216 96),(R Z5058 u91 91),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2161 u46 46),(R Z5693 u114 114),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3412,Z6606,Z3412,Z3412⟩⟩,⟨⟨(R Z623 u15 15),(R (R (R Z4749 u15 15) u78 78) u126 126),Z7568,(R Z623 u15 15)⟩,⟨Z1469,(R (R Z5220 u91 91) u126 126),Z1469,Z1469⟩,⟨Z2379,(R (R Z5824 u114 114) u120 120),Z2379,Z2379⟩,⟨Z3639,Z6798,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z3974 u15 15) u78 78),Z7043,(R u68 (R u65 Z62 65) 68)⟩,⟨Z917,(R (R Z4875 u78 78) u127 127),Z917,Z917⟩,⟨(R Z1762 u114 114),(R Z5419 u91 91),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u53 Z2757 53),Z6170,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z270,(R Z4168 u114 114),Z7216,Z270⟩,⟨Z1105,(R Z4969 u15 15),Z1105,Z1105⟩,⟨Z1972,(R Z5537 u103 103),Z1972,Z1972⟩,⟨(R u60 (R u57 Z3002 57) 60),Z6402,(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨Z482,(R (R Z4538 u103 103) u120 120),Z7416,Z482⟩,⟨Z1291,(R Z5097 u91 91),Z1291,Z1291⟩,⟨Z2188,(R Z5720 u103 103),Z2188,Z2188⟩,⟨Z3469,Z6716,Z3469,Z3469⟩⟩,⟨⟨Z657,(R Z4776 u78 78),Z7644,Z657⟩,⟨Z1505,(R (R Z5262 u103 103) u114 114),Z1505,Z1505⟩,⟨(R u128 (R u112 Z2497 112) 128),Z5914,(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩,⟨Z3696,Z6839,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4018 u78 78),Z7071,(R u4 Z152 4)⟩,⟨(R u4 Z973 4),(R Z4904 u15 15),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1817 u103 103),(R (R Z5452 u91 91) u126 126),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2821 53),Z6246,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z330 u103 103),Z4274,Z7250,(R Z330 u103 103)⟩,⟨Z1127,(R (R Z5002 u15 15) u103 103),Z1127,Z1127⟩,⟨(R Z2052 u48 48),(R Z5560 u114 114),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6470,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z541,(R Z4626 u114 114),Z7439,Z541⟩,⟨Z1330,(R (R Z5147 u103 103) u127 127),Z1330,Z1330⟩,⟨Z2235,(R (R (R Z5752 u103 103) u126 126) u127 127),Z2235,Z2235⟩,⟨Z3521,Z6737,Z3521,Z3521⟩⟩,⟨⟨Z742,(R (R Z4799 u78 78) u91 91),Z7692,Z742⟩,⟨Z1553,(R Z5290 u126 126),Z1553,Z1553⟩,⟨Z2639,Z5994,Z2639,Z2639⟩,⟨Z3741,Z6888,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4056 u15 15),Z7112,(R u68 Z169 68)⟩,⟨(R Z1018 u116 116),(R (R Z4926 u15 15) u103 103),(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨(R u68 Z1859 68),(R Z5473 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 Z2929 57),Z6301,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4354 u91 91) u120 120),Z7302,(R u68 Z366 68)⟩,⟨Z1175,(R (R Z5027 u15 15) u126 126),Z1175,Z1175⟩,⟨(R u121 Z2112 121),(R Z5655 u103 103),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3351,Z6537,Z3351,Z3351⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4719 u120 120) u127 127),Z7468,(R u68 Z577 68)⟩,⟨Z1365,(R Z5186 u127 127),Z1365,Z1365⟩,⟨(R u112 Z2279 112),(R (R Z5788 u126 126) u127 127),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3589,Z6768,Z3589,Z3589⟩⟩,⟨⟨(R (R Z784 u32 32) u48 48),(R (R Z4820 u78 78) u114 114),(R Z7787 u46 46),(R (R Z784 u32 32) u48 48)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z5332,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u60 (R u52 Z2683 52) 60),Z6058,(R u60 (R u52 Z2683 52) 60),(R u60 (R u52 Z2683 52) 60)⟩,⟨Z3827,Z6937,Z3827,Z3827⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34422 ok34422)
