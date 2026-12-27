import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s23736 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 116557159055444) (lf 90119) (lf 90119)) (node (lf 3154485291) (lf 963872582355566650) (lf 3154485291) (lf 3154485291)) (node (lf 14698569875) (lf 1044959922616074328) (lf 14698569875) (lf 14698569875)) (node (lf 16577781975) (lf 7674701319752812838968) (lf 16577781975) (lf 16577781975))) (node (node (lf 1812045835) (lf 94566053494828) (lf 1812045835) (lf 1812045835)) (node (lf 797232803100295312) (lf 116556286427220) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 119311374549144) (lf 8117423154432903200782) (lf 119311374549144) (lf 119311374549144)) (lf 3522863)) (node (node (lf 7822230218758660702340) (lf 954858784957300782) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 104466155389082) (lf 1022425976460066828) (lf 104466155389082) (lf 104466155389082)) (node (lf 843875) (lf 8560009908611962896406) (lf 843875) (lf 843875)) (lf 3375457)) (node (node (lf 4228046863) (lf 98964100481076) (lf 4228046863) (lf 4228046863)) (node (lf 7047159881) (lf 1044959918857977888) (lf 7047159881) (lf 7047159881)) (node (lf 925805) (lf 8560172043696106668064) (lf 925805) (lf 925805)) (lf 94566926286892))) (node (node (node (lf 1335443) (lf 6711672839) (lf 1335443) (lf 1335443)) (node (lf 33538124898341) (lf 102263037919290) (lf 33538124898341) (lf 33538124898341)) (node (lf 121510599237781) (lf 7674566187574735667212) (lf 121510599237781) (lf 121510599237781)) (node (lf 115457101795695841518534718) (lf 990899676335603772) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 5301739535) (lf 8043744281021662281772) (lf 5301739535) (lf 5301739535)) (node (lf 33538930286613) (lf 117656200708182) (lf 33538930286613) (lf 33538930286613)) (node (lf 1810525) (lf 7674539170375017906196) (lf 1810525) (lf 1810525)) (lf 3359035)) (node (node (lf 5972959257) (lf 95665565499438) (lf 5972959257) (lf 5972959257)) (node (lf 8523341879) (lf 1022431474152505358) (lf 8523341879) (lf 8523341879)) (node (lf 9076870068535266394310) (lf 882787994900594710) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3211625)) (node (node (lf 12013854883) (lf 981901273039798326) (lf 12013854883) (lf 12013854883)) (node (lf 6107521035) (lf 1022431475763118118) (lf 6107521035) (lf 6107521035)) (node (lf 16040911023) (lf 792723698397610020) (lf 16040911023) (lf 16040911023)) (lf 95666438012974))) (node (node (node (lf 581639) (lf 9060679780) (lf 581639) (lf 581639)) (node (lf 1433647) (lf 117656200593486) (lf 1433647) (lf 1433647)) (node (lf 135804653084887) (lf 7674701295563557027852) (lf 135804653084887) (lf 135804653084887)) (node (lf 3293449) (lf 8560226103384309628990) (lf 3293449) (lf 3293449))) (node (node (lf 5436219409) (lf 94566053871660) (lf 5436219409) (lf 5436219409)) (node (lf 9002839869819446395028) (lf 119855224127578) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510338135) (lf 8560036929110215540756) (lf 6510338135) (lf 6510338135)) (lf 3162439)) (node (node (lf 14698111115) (lf 837768494254080052) (lf 14698111115) (lf 14698111115)) (node (lf 13624713411) (lf 1022439171136667668) (lf 13624713411) (lf 13624713411)) (node (lf 66528037642281) (lf 8560226081394077073430) (lf 66528037642281) (lf 66528037642281)) (lf 3359091)) (node (node (lf 88859811084653856798556166) (lf 119855223881782) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 52232238784583) (lf 124807320944700) (lf 52232238784583) (lf 52232238784583)) (node (lf 2023669) (lf 8560172045895129923620) (lf 2023669) (lf 2023669)) (lf 8926265398))) (node (node (node (lf 1253511) (lf 783720900679024684) (lf 1253511) (lf 1253511)) (node (lf 8781505959783715651726) (lf 963886874932985940) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 9076798001593970114710) (lf 8191029986742780477454) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3277089) (lf 8191327260602071187536) (lf 3277089) (lf 3277089))) (node (node (lf 1812127763) (lf 95664222945326) (lf 1812127763) (lf 1812127763)) (node (lf 11511025036863824265240) (lf 126452293828710) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332690051161) (lf 8191291198819703324692) (lf 53332690051161) (lf 53332690051161)) (lf 3473749)) (node (node (lf 120957017735308) (lf 981883681256456244) (lf 120957017735308) (lf 120957017735308)) (node (lf 118210990497987) (lf 1022424877887946778) (lf 118210990497987) (lf 118210990497987)) (node (lf 811051) (lf 7674593220167616217120) (lf 811051) (lf 811051)) (lf 3359103)) (node (node (lf 3825541157) (lf 102261024473146) (lf 3825541157) (lf 3825541157)) (node (lf 14027391120) (lf 972881979761164350) (lf 14027391120) (lf 14027391120)) (node (lf 7852564533) (lf 7674674293757002055728) (lf 7852564533) (lf 7852564533)) (lf 119855827861582)))) (node (node (node (node (lf 155659) (lf 117656804687958) (lf 155659) (lf 155659)) (node (lf 3959775243) (lf 981886980059775034) (lf 3959775243) (lf 3959775243)) (node (lf 48933972369429) (lf 6493893502061884063756) (lf 48933972369429) (lf 48933972369429)) (node (lf 13872496543863466033208) (lf 8117450199120411656248) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10403029131) (lf 837764095402262572) (lf 10403029131) (lf 10403029131)) (node (lf 3557187619) (lf 1035944470984310868) (lf 3557187619) (lf 3557187619)) (node (lf 51133398278219) (lf 8117459183229922230286) (lf 51133398278219) (lf 51133398278219)) (lf 3309873)) (node (node (lf 83573018345606) (lf 954858786970566702) (lf 83573018345606) (lf 83573018345606)) (node (lf 1423171021246464044) (lf 1044959917515800588) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1859779) (lf 8117315072439892623382) (lf 1859779) (lf 1859779)) (lf 3514795)) (node (node (lf 6509830169) (lf 102261024309302) (lf 6509830169) (lf 6509830169)) (node (lf 15638012103) (lf 90166597746724) (lf 15638012103) (lf 15638012103)) (node (lf 892973) (lf 8560181050895361425440) (lf 892973) (lf 892973)) (lf 94565516541959))) (node (node (node (lf 106501) (lf 9060614240) (lf 106501) (lf 106501)) (node (lf 33538124849165) (lf 102262635364410) (lf 33538124849165) (lf 33538124849165)) (node (lf 9003002018649834406084) (lf 8191093036038052151308) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3260675) (lf 999913472794427452) (lf 3260675) (lf 3260675))) (node (node (lf 95667176464518) (lf 963864886713696300) (lf 95667176464518) (lf 95667176464518)) (node (lf 93091568025198314593337364) (lf 119853479100506) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510321749) (lf 6789122476433113088020) (lf 6510321749) (lf 6510321749)) (lf 3522875)) (node (node (lf 12416393367) (lf 95665565597742) (lf 12416393367) (lf 12416393367)) (node (lf 12819308721) (lf 1022405086275698708) (lf 12819308721) (lf 12819308721)) (node (lf 1908841) (lf 999881586957058070) (lf 1908841) (lf 1908841)) (lf 3359083)) (node (node (lf 88255274378863047984037892) (lf 116556688949302) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6241738821) (lf 124806381404208) (lf 6241738821) (lf 6241738821)) (node (lf 13577312605488510992432) (lf 828752495416639524) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 837768495663366196))) (node (node (node (lf 1630343) (lf 126452897808486) (lf 1630343) (lf 1630343)) (node (lf 91277957943850287122169894) (lf 119854821228622) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 135804250415255) (lf 8191291194421656813580) (lf 135804250415255) (lf 135804250415255)) (node (lf 3260685) (lf 7969930296323065118788) (lf 3260685) (lf 3260685))) (node (node (lf 14026940559) (lf 1035922480751755308) (lf 14026940559) (lf 14026940559)) (node (lf 31339772796967) (lf 8456536160) (lf 31339772796967) (lf 31339772796967)) (node (lf 52232909938767) (lf 7231952420594004721684) (lf 52232909938767) (lf 52232909938767)) (lf 3342663)) (node (node (lf 10805797005) (lf 98964100202548) (lf 10805797005) (lf 10805797005)) (node (lf 6778593349) (lf 82470016352278) (lf 6778593349) (lf 6778593349)) (node (lf 15638249640) (lf 8560289131788860375062) (lf 15638249640) (lf 15638249640)) (lf 3506547)) (node (node (lf 127005338443943) (lf 8456503350) (lf 127005338443943) (lf 127005338443943)) (node (lf 100949364644900102929465414) (lf 114355853721660) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2023651) (lf 8560081975002093977638) (lf 2023651) (lf 2023651)) (lf 8926462006))) (node (node (node (lf 1253509) (lf 810742497369554988) (lf 1253509) (lf 1253509)) (node (lf 62125695688749) (lf 981901273442500692) (lf 62125695688749) (lf 62125695688749)) (node (lf 66526963769431) (lf 6493974567954688507918) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260709) (lf 8560289163674697580624) (lf 3260709) (lf 3260709))) (node (node (lf 12013723795) (lf 837765193437495342) (lf 12013723795) (lf 12013723795)) (node (lf 101716906541208) (lf 1022395190134030348) (lf 101716906541208) (lf 101716906541208)) (node (lf 53332690018337) (lf 8560289130689348747284) (lf 53332690018337) (lf 53332690018337)) (lf 3178841)) (node (node (lf 2214813711) (lf 981883683269722164) (lf 2214813711) (lf 2214813711)) (node (lf 1035937878814244998) (lf 1022407286104293408) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941731) (lf 8191147090228696973344) (lf 1941731) (lf 1941731)) (lf 3473791)) (node (node (lf 7046897705) (lf 102263037739066) (lf 7046897705) (lf 7046897705)) (node (lf 6107603027) (lf 1022431477776384068) (lf 6107603027) (lf 6107603027)) (node (lf 16443416757) (lf 882802288551755824) (lf 16443416757) (lf 16443416757)) (lf 9060614222)))) (node (node (node (node (lf 1138821) (lf 119855827910746) (lf 1138821) (lf 1138821)) (node (lf 11611234443) (lf 102261293056058) (lf 11611234443) (lf 11611234443)) (node (lf 51133264076821) (lf 6051198665889813790732) (lf 51133264076821) (lf 51133264076821)) (node (lf 1007675) (lf 8117540271112959230008) (lf 1007675) (lf 1007675))) (node (node (lf 11476885643) (lf 837764097147093036) (lf 11476885643) (lf 11476885643)) (node (lf 12148170915) (lf 981902372954128470) (lf 12148170915) (lf 12148170915)) (node (lf 104576584816600607743361050) (lf 8191327224318187470862) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3522869)) (node (node (lf 1253401) (lf 981880384332185646) (lf 1253401) (lf 1253401)) (node (lf 34638576148527) (lf 1022408384407977998) (lf 34638576148527) (lf 34638576148527)) (node (lf 107598678076773038304280612) (lf 7010555464011580047382) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3457381)) (node (node (lf 1319057) (lf 102263037575222) (lf 1319057) (lf 1319057)) (node (lf 14564335817) (lf 1022435873675477028) (lf 14564335817) (lf 14564335817)) (node (lf 8523751535) (lf 8560226086891635212320) (lf 8523751535) (lf 8523751535)) (lf 810743599364210734))) (node (node (node (lf 1155205) (lf 9060728928) (lf 1155205) (lf 1155205)) (node (lf 97318390243469) (lf 116554675683406) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002017000365523092) (lf 8191147079233580695564) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3482023) (lf 7674728344649111994430) (lf 3482023) (lf 3482023))) (node (node (lf 2214731791) (lf 981879284820557868) (lf 2214731791) (lf 2214731791)) (node (lf 101716973740181) (lf 1035947767908565082) (lf 101716973740181) (lf 101716973740181)) (node (lf 1810645) (lf 7969714097152671875092) (lf 1810645) (lf 1810645)) (lf 3309885)) (node (node (lf 12416458905) (lf 981883680853508148) (lf 12416458905) (lf 12416458905)) (node (lf 1564833) (lf 1022418280415428628) (lf 1564833) (lf 1564833)) (node (lf 62129454243913) (lf 8560145016600784257046) (lf 62129454243913) (lf 62129454243913)) (lf 3506539)) (node (node (lf 6641602578041397330052) (lf 1035945568885194806) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7315628101) (lf 101161714024504) (lf 7315628101) (lf 7315628101)) (node (lf 958515) (lf 936838887815741476) (lf 958515) (lf 958515)) (lf 98964972798004))) (node (node (node (lf 204817) (lf 8926462064) (lf 204817) (lf 204817)) (node (lf 105015240155303) (lf 8053850190) (lf 105015240155303) (lf 105015240155303)) (node (lf 122609976533143) (lf 6493920524759159963662) (lf 122609976533143) (lf 122609976533143)) (node (lf 3227925) (lf 8560262135479863541828) (lf 3227925) (lf 3227925))) (node (node (lf 11879587985) (lf 810743596881182766) (lf 11879587985) (lf 11879587985)) (node (lf 34638307581975) (lf 8456700000) (lf 34638307581975) (lf 34638307581975)) (node (lf 8523604059) (lf 8191183112428646236180) (lf 8523604059) (lf 8523604059)) (lf 3457357)) (node (node (lf 14832328845) (lf 954862083760619572) (lf 14832328845) (lf 14832328845)) (node (lf 109964384813188) (lf 1044959918186889238) (lf 109964384813188) (lf 109964384813188)) (node (lf 15638003880) (lf 6789140494130157486106) (lf 15638003880) (lf 15638003880)) (lf 3408249)) (node (node (lf 1035920284480454790) (lf 126451354222646) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 62128917192783) (lf 120952923586620) (lf 62128917192783) (lf 62128917192783)) (node (lf 1859763) (lf 1044926379994873894) (lf 1859763) (lf 1859763)) (lf 954865384510095418))) (node (node (node (lf 1384593) (lf 810742498980167724) (lf 1384593) (lf 1384593)) (node (lf 11215841098488869093392) (lf 981901275455766612) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526426865737) (lf 6789140487533087719438) (lf 66526426865737) (lf 66526426865737)) (lf 3227943)) (node (node (lf 1220629) (lf 837765195719196718) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550665770) (lf 1022407284762116108) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332555735073) (lf 7674539171474529533974) (lf 53332555735073) (lf 53332555735073)) (lf 3293529)) (node (node (lf 4228128791) (lf 98964503003188) (lf 4228128791) (lf 4228128791)) (node (lf 5436416071) (lf 87967574491168) (lf 5436416071) (lf 5436416071)) (node (lf 1958091) (lf 8191183119025716002848) (lf 1958091) (lf 1958091)) (lf 810742499852582956)) (node (node (lf 15637749927) (lf 954865382295502906) (lf 15637749927) (lf 15637749927)) (node (lf 14430150867) (lf 1044959921273897028) (lf 14430150867) (lf 14430150867)) (node (lf 8121147479) (lf 8117504237917893689392) (lf 8121147479) (lf 8121147479)) (lf 963886877550231636)))) (node (node (node (node (lf 1597575) (lf 119854821228549) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 102263037886522) (lf 1417261) (lf 1417261)) (node (lf 102762974726248130400632852) (lf 6124994649384040972300) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 14093884496544902529118) (lf 8560289150480558047288) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 11610988683) (lf 954857685714108460) (lf 11610988683) (lf 11610988683)) (node (lf 1482805) (lf 981902374967394390) (lf 1482805) (lf 1482805)) (node (lf 999920078253867162) (lf 675621311992741908) (lf 999920078253867162) (lf 999920078253867162)) (lf 3211577)) (node (node (lf 2214797333) (lf 95665028595758) (lf 2214797333) (lf 2214797333)) (node (lf 69823216705583) (lf 1022421578547707918) (lf 69823216705583) (lf 69823216705583)) (node (lf 108203214782563847118798886) (lf 7674674279463350894614) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3408231)) (node (node (lf 2886000675) (lf 6711525430) (lf 2886000675) (lf 2886000675)) (node (lf 647243) (lf 1022418281623388198) (lf 647243) (lf 647243)) (node (lf 7449927727) (lf 8191345248612301635616) (lf 7449927727) (lf 7449927727)) (lf 954858787440328750))) (node (node (node (lf 1105927) (lf 9060614244) (lf 1105927) (lf 1105927)) (node (lf 8707655931444491223180) (lf 116556688949326) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 103367511432038939215151126) (lf 8560117989505461846028) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3178761) (lf 8191246185913173721150) (lf 3178761) (lf 3178761))) (node (node (lf 3288473613) (lf 94566053838892) (lf 3288473613) (lf 3288473613)) (node (lf 134702591025301) (lf 1035947768579670106) (lf 134702591025301) (lf 134702591025301)) (node (lf 69825498701915) (lf 7674584206371291693076) (lf 69825498701915) (lf 69825498701915)) (lf 3195205)) (node (node (lf 6107389979) (lf 98964100005940) (lf 6107389979) (lf 6107389979)) (node (lf 1450145) (lf 1022424877485293588) (lf 1450145) (lf 1450145)) (node (lf 62129454227497) (lf 8191246163922941165590) (lf 62129454227497) (lf 62129454227497)) (lf 3408241)) (node (node (lf 810742502202318980) (lf 119853479051318) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 12249052440094292082700) (lf 1022431476971077688) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 811091) (lf 8117423166527531106340) (lf 811091) (lf 811091)) (lf 98964973010996))) (node (node (node (lf 598041) (lf 8926511224) (lf 598041) (lf 598041)) (node (lf 105015105872015) (lf 126451354222670) (lf 105015105872015) (lf 105015105872015)) (node (lf 8191327264458147414166) (lf 8559955861018387841038) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3162391) (lf 8191327255104513048646) (lf 3162391) (lf 3162391))) (node (node (lf 1543675923) (lf 837765192095285294) (lf 1543675923) (lf 1543675923)) (node (lf 1515577) (lf 8053981284) (lf 1515577) (lf 1515577)) (node (lf 14967062742) (lf 7674701299961603538964) (lf 14967062742) (lf 14967062742)) (lf 3490127)) (node (node (lf 14832279693) (lf 8043744285419708792884) (lf 14832279693) (lf 14832279693)) (node (lf 1630279) (lf 1022418280818081818) (lf 1630279) (lf 1630279)) (node (lf 1007727) (lf 8560117997202043240474) (lf 1007727) (lf 1007727)) (lf 3506553)) (node (node (lf 3288670247) (lf 8456634422) (lf 3288670247) (lf 3288670247)) (node (lf 1712328) (lf 127558583386172) (lf 1712328) (lf 1712328)) (node (lf 8121131109) (lf 8560181054193896308774) (lf 8121131109) (lf 8121131109)) (lf 102263507779642))) (node (node (node (lf 1646761) (lf 981879282806997036) (lf 1646761) (lf 1646761)) (node (lf 11879702701) (lf 116556286394452) (lf 11879702701) (lf 11879702701)) (node (lf 119311441764553) (lf 7674638246268285353998) (lf 119311441764553) (lf 119311441764553)) (lf 3457325)) (node (node (lf 10182981059645284720644) (lf 95665565319214) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 94905178124557991190806554) (lf 76972458213388) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12986944728738600452128) (lf 720658407778156566) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3473755)) (node (node (lf 1812127759) (lf 98964503035956) (lf 1812127759) (lf 1812127759)) (node (lf 5973286981) (lf 1022425977802244128) (lf 5973286981) (lf 5973286981)) (node (lf 1663147) (lf 999887084515196960) (lf 1663147) (lf 1663147)) (lf 837764097616855084)) (node (node (lf 12416589993) (lf 954865384040333370) (lf 12416589993) (lf 12416589993)) (node (lf 14698602707) (lf 1022439175163199568) (lf 14698602707) (lf 14698602707)) (node (lf 8523800631) (lf 8560289146082511536176) (lf 8523800631) (lf 8523800631)) (lf 116557158940756))))) (node (node (node (node (node (lf 155655) (lf 116556688949255) (lf 155655) (lf 155655)) (node (lf 3959791659) (lf 963872582892437562) (lf 3959791659) (lf 3959791659)) (node (lf 1744981) (lf 1044959923018727518) (lf 1744981) (lf 1744981)) (node (lf 66527500640313) (lf 8117423177522647384120) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 2885787659) (lf 94566456148012) (lf 2885787659) (lf 2885787659)) (node (lf 1466419) (lf 116556689080404) (lf 1466419) (lf 1466419)) (node (lf 119311240331416) (lf 8191210130727875624974) (lf 119311240331416) (lf 119311240331416)) (lf 3211569)) (node (node (lf 1237015) (lf 954858785225736238) (lf 1237015) (lf 1237015)) (node (lf 102816283967642) (lf 1022431474018287628) (lf 102816283967642) (lf 102816283967642)) (node (lf 811075) (lf 738672806287671318) (lf 811075) (lf 811075)) (lf 3408225)) (node (node (lf 6375530511) (lf 98964503134260) (lf 6375530511) (lf 6375530511)) (node (lf 13490512069) (lf 1022408385884373028) (lf 13490512069) (lf 13490512069)) (node (lf 7584194605) (lf 7674737335355692335136) (lf 7584194605) (lf 7584194605)) (lf 94567060504620))) (node (node (node (lf 1597587) (lf 9060515936) (lf 1597587) (lf 1597587)) (node (lf 33538393350181) (lf 1035930176393625658) (lf 33538393350181) (lf 33538393350181)) (node (lf 134704738771141) (lf 6789140486433576091660) (lf 134704738771141) (lf 134704738771141)) (node (lf 3162371) (lf 1044942872669356092) (lf 3162371) (lf 3162371))) (node (node (lf 5301985295) (lf 963864884700430380) (lf 5301985295) (lf 5301985295)) (node (lf 31339638464533) (lf 1035945569556414550) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332555817045) (lf 8559982885914686996500) (lf 53332555817045) (lf 53332555817045)) (lf 3391803)) (node (node (lf 5973155865) (lf 95665968152622) (lf 5973155865) (lf 5973155865)) (node (lf 8523341871) (lf 1022435872199081998) (lf 8523341871) (lf 8523341871)) (node (lf 9076870068535266394278) (lf 891795194289553430) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3260777)) (node (node (lf 1351717) (lf 116554675683382) (lf 1351717) (lf 1351717)) (node (lf 14698504387) (lf 1044959919260631078) (lf 14698504387) (lf 14698504387)) (node (lf 62129856913489) (lf 7010555471708161441828) (lf 62129856913489) (lf 62129856913489)) (lf 95666438078510))) (node (node (node (lf 1171591) (lf 8926511204) (lf 1171591) (lf 1171591)) (node (lf 34637904994347) (lf 119853210615886) (lf 34637904994347) (lf 34637904994347)) (node (lf 122610110881943) (lf 7674728317161321299980) (lf 122610110881943) (lf 122610110881943)) (node (lf 3326217) (lf 8560262132181328658494) (lf 3326217) (lf 3326217))) (node (node (lf 9731956877) (lf 94566456524844) (lf 9731956877) (lf 9731956877)) (node (lf 1098977826827436180) (lf 126450683117664) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 69825498701903) (lf 7674638249566820237332) (lf 69825498701903) (lf 69825498701903)) (lf 3211591)) (node (node (lf 14698373275) (lf 837768494790950964) (lf 14698373275) (lf 14698373275)) (node (lf 14161584323) (lf 1044959918052671508) (lf 14161584323) (lf 14161584323)) (node (lf 108807456308923179341512744) (lf 8560262110191096102934) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3391859)) (node (node (lf 88859811120682653817520134) (lf 6711672886) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535523106831) (lf 107758783856700) (lf 44535523106831) (lf 44535523106831)) (node (lf 2007267) (lf 8117504231320823922724) (lf 2007267) (lf 2007267)) (lf 9060483126))) (node (node (node (lf 1384583) (lf 783720901215895596) (lf 1384583) (lf 1384583)) (node (lf 8781505959783715618958) (lf 963886875201421396) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1777753) (lf 5903651735997144842254) (lf 1777753) (lf 1777753)) (node (lf 3178789) (lf 8560262142076933308496) (lf 3178789) (lf 3178789))) (node (node (lf 10134659219) (lf 95665028251694) (lf 10134659219) (lf 10134659219)) (node (lf 11511308765289616048152) (lf 126452293894246) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 53332690051153) (lf 8560226080294565445652) (lf 53332690051153) (lf 53332690051153)) (lf 3490133)) (node (node (lf 120956615032972) (lf 981883681524891700) (lf 120956615032972) (lf 120956615032972)) (node (lf 127007083520195) (lf 1022431474957811738) (lf 127007083520195) (lf 127007083520195)) (node (lf 614443) (lf 8560036935707285307424) (lf 614443) (lf 614443)) (lf 3383707)) (node (node (lf 7046766629) (lf 1035930175722340410) (lf 7046766629) (lf 7046766629)) (node (lf 14027391120) (lf 1022439173955239998) (lf 14027391120) (lf 14027391120)) (node (lf 7852433461) (lf 8117396151526836600880) (lf 7852433461) (lf 7852433461)) (lf 9060483150)))) (node (node (node (node (lf 286731) (lf 117656804786262) (lf 286731) (lf 286731)) (node (lf 11745468587) (lf 981886980865081402) (lf 11745468587) (lf 11745468587)) (node (lf 51132995625029) (lf 7674485122781442850828) (lf 51132995625029) (lf 51132995625029)) (node (lf 113643491687329514818043960) (lf 7674737348549831868472) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10403045515) (lf 8486340038001930223660) (lf 10403045515) (lf 10403045515)) (node (lf 3557187603) (lf 116556286525524) (lf 3557187603) (lf 3557187603)) (node (lf 104576584825608357357961290) (lf 7969930266636251168782) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3375413)) (node (node (lf 963853893275631750) (lf 963865984212058158) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 173726931304500) (lf 1022399588314824718) (lf 173726931304500) (lf 173726931304500)) (node (lf 1859747) (lf 8560036930209727168534) (lf 1859747) (lf 1859747)) (lf 3375461)) (node (node (lf 6509830161) (lf 102261292744758) (lf 6509830161) (lf 6509830161)) (node (lf 14027399365) (lf 124805576097828) (lf 14027399365) (lf 14027399365)) (node (lf 1941677) (lf 7969930276531855818784) (lf 1941677) (lf 1941677)) (lf 94566926450732))) (node (node (node (lf 172037) (lf 8926462048) (lf 172037) (lf 172037)) (node (lf 90673421238059478307651620) (lf 102263038017594) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8117540287063797563540) (lf 8560036924712169029644) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3293443) (lf 999917870841004092) (lf 3293443) (lf 3293443))) (node (node (lf 95667109314694) (lf 981879283209945132) (lf 95667109314694) (lf 95667109314694)) (node (lf 93091568007182266614972436) (lf 119854284406874) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14832853205) (lf 720657308266528788) (lf 14832853205) (lf 14832853205)) (lf 3195197)) (node (node (lf 14563877015) (lf 95665968250926) (lf 14563877015) (lf 14563877015)) (node (lf 12819308705) (lf 1022407285298987028) (lf 12819308705) (lf 12819308705)) (node (lf 62129454243941) (lf 1044917583901851670) (lf 62129454243941) (lf 62129454243941)) (lf 3391851)) (node (node (lf 88255274414891845003001860) (lf 981902372551442486) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6241787973) (lf 855780692867924016) (lf 6241787973) (lf 6241787973)) (node (lf 13577312605488510795824) (lf 7231952429390097743908) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 98965106835508))) (node (node (node (lf 57349) (lf 126452763656294) (lf 57349) (lf 57349)) (node (lf 91277957943850287122169870) (lf 119855223881806) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122609976631495) (lf 8560226075896518934540) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293453) (lf 8117504248913009967172) (lf 3293453) (lf 3293453))) (node (node (lf 10805715085) (lf 94566053969964) (lf 10805715085) (lf 10805715085)) (node (lf 34638441930791) (lf 126451354222688) (lf 34638441930791) (lf 34638441930791)) (node (lf 69825364451415) (lf 7674674278363839266836) (lf 69825364451415) (lf 69825364451415)) (lf 3375437)) (node (node (lf 14832378011) (lf 98964502855732) (lf 14832378011) (lf 14832378011)) (node (lf 55531042054213) (lf 1022424877619511318) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108541313192) (lf 6789122479731647971354) (lf 128108541313192) (lf 128108541313192)) (lf 3539315)) (node (node (lf 127005338427555) (lf 7517012022) (lf 127005338427555) (lf 127005338427555)) (node (lf 100949364644900102929465358) (lf 124808529051708) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2023635) (lf 7674674288259443916838) (lf 2023635) (lf 2023635)) (lf 8053506055))) (node (node (node (lf 1384581) (lf 810742497637990444) (lf 1384581) (lf 1384581)) (node (lf 62125695688721) (lf 981901273710936148) (lf 62125695688721) (lf 62125695688721)) (node (lf 53332287332425) (lf 7674566188674247294990) (lf 53332287332425) (lf 53332287332425)) (node (lf 3309861) (lf 8191345279398627213400) (lf 3309861) (lf 3309861))) (node (node (lf 14161207443) (lf 8043618181331607306286) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 1022399588180606988) (lf 1531963) (lf 1531963)) (node (lf 53332689952801) (lf 5903651740395191353366) (lf 53332689952801) (lf 53332689952801)) (lf 3211609)) (node (node (lf 4228128795) (lf 98962758172724) (lf 4228128795) (lf 4228128795)) (node (lf 8486466154191170060422) (lf 1022408385615937568) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941707) (lf 7674674284960909033504) (lf 1941707) (lf 1941707)) (lf 3506559)) (node (node (lf 11342766245) (lf 7896161328929044070458) (lf 11342766245) (lf 11342766245)) (node (lf 5704933443) (lf 1022435875822960708) (lf 5704933443) (lf 5704933443)) (node (lf 2023543) (lf 999895880608219184) (lf 2023543) (lf 2023543)) (lf 8926462030)))) (node (node (node (node (lf 1138823) (lf 119855693725786) (lf 1138823) (lf 1138823)) (node (lf 12550791339) (lf 1035930175722487866) (lf 12550791339) (lf 12550791339)) (node (lf 48933972254741) (lf 6493920523659648335884) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007277) (lf 8560262128882793775160) (lf 2007277) (lf 2007277))) (node (node (lf 7453250302387237781643) (lf 94566053691436) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12148170899) (lf 981902373222563926) (lf 12148170899) (lf 12148170899)) (node (lf 104576584825607806998102042) (lf 8191345238716696985614) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3424567)) (node (node (lf 1677910037) (lf 981880384734838830) (lf 1677910037) (lf 1677910037)) (node (lf 4228341815) (lf 1022413881966198798) (lf 4228341815) (lf 4228341815)) (node (lf 107598678076771388835266596) (lf 7674638250666331865110) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3506533)) (node (node (lf 1335331) (lf 116553870327862) (lf 1335331) (lf 1335331)) (node (lf 15638077641) (lf 1022439172210409508) (lf 15638077641) (lf 15638077641)) (node (lf 7584211023) (lf 8117540257918819696672) (lf 7584211023) (lf 7584211023)) (lf 95666437537838))) (node (node (node (lf 1220741) (lf 126452763508836) (lf 1220741) (lf 1220741)) (node (lf 130303739076749) (lf 116554944118862) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002018649834291348) (lf 8560081960708442816524) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3514795) (lf 8117450202418946539582) (lf 3514795) (lf 3514795))) (node (node (lf 3288473615) (lf 981879285223211052) (lf 3288473615) (lf 3288473615)) (node (lf 99517816152213) (lf 119854284439642) (lf 99517816152213) (lf 99517816152213)) (node (lf 1826911) (lf 8560009907512451268628) (lf 1826911) (lf 1826911)) (lf 3350935)) (node (node (lf 14563942553) (lf 98962489393204) (lf 14563942553) (lf 14563942553)) (node (lf 12416589985) (lf 81370504724500) (lf 12416589985) (lf 12416589985)) (node (lf 62129454243881) (lf 7674728322658879438870) (lf 62129454243881) (lf 62129454243881)) (lf 3539307)) (node (node (lf 774711505958748292) (lf 117655797940278) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 6241689613) (lf 124806918275128) (lf 6241689613) (lf 6241689613)) (node (lf 974947) (lf 990882084149493796) (lf 974947) (lf 974947)) (lf 98964972896308))) (node (node (node (lf 335889) (lf 9060679792) (lf 335889) (lf 335889)) (node (lf 97318524477583) (lf 8456503374) (lf 97318524477583) (lf 97318524477583)) (node (lf 135804653068439) (lf 666610814203101198) (lf 135804653068439) (lf 135804653068439)) (node (lf 3277077) (lf 8191345268403510935620) (lf 3277077) (lf 3277077))) (node (node (lf 14027071633) (lf 810743597149618222) (lf 14027071633) (lf 14027071633)) (node (lf 93696104730989123407855654) (lf 126451354222692) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 69825364418639) (lf 8560117993903508357140) (lf 69825364418639) (lf 69825364418639)) (lf 3490125)) (node (node (lf 10805747853) (lf 954862084565925940) (lf 10805747853) (lf 10805747853)) (node (lf 954873085387358340) (lf 1022405086678351898) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 893003) (lf 8560036932408750424090) (lf 893003) (lf 893003)) (lf 3424633)) (node (node (lf 1035923583015338118) (lf 126451891093558) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7583965257) (lf 122052435230780) (lf 7583965257) (lf 7583965257)) (node (lf 1728691) (lf 7674701309857208188966) (lf 1728691) (lf 1728691)) (lf 102261024309253))) (node (node (node (lf 1646737) (lf 810742499382820908) (lf 1646737) (lf 1646737)) (node (lf 91882494582086001678942224) (lf 116554944217172) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 103971162662587912732344344) (lf 7674593210272011567118) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3309863)) (node (node (lf 10182836929063844724740) (lf 837765196256067630) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 94905178124558541550665754) (lf 1022408384273760268) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332287299617) (lf 8191048005539336503318) (lf 53332287299617) (lf 53332287299617)) (lf 3359067)) (node (node (lf 6375612439) (lf 1035926877187637300) (lf 6375612439) (lf 6375612439)) (node (lf 5973286983) (lf 124805307662368) (lf 5973286983) (lf 5973286983)) (node (lf 1958059) (lf 8560118000500578123808) (lf 1958059) (lf 1958059)) (lf 810742494416699399)) (node (node (lf 11879653541) (lf 8486457139288823463994) (lf 11879653541) (lf 11879653541)) (node (lf 14698586323) (lf 1022431477910601798) (lf 14698586323) (lf 14698586323)) (node (lf 8121147447) (lf 8191291214212866113584) (lf 8121147447) (lf 8121147447)) (lf 116554675683335)))) (node (node (node (node (lf 1204363) (lf 119854821228551) (lf 1204363) (lf 1204363)) (node (lf 26941055131685) (lf 1035930175722520634) (lf 26941055131685) (lf 26941055131685)) (node (lf 102762974726246480931749908) (lf 6493929530858903093260) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 14093884496544902529086) (lf 882809985133166652) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11611021453) (lf 954857686519414828) (lf 11611021453) (lf 11611021453)) (node (lf 31339638579237) (lf 117654455844950) (lf 31339638579237) (lf 31339638579237)) (node (lf 999920078253801626) (lf 7010438369321756573716) (lf 999920078253801626) (lf 999920078253801626)) (lf 3227961)) (node (node (lf 3825410069) (lf 95665565466670) (lf 3825410069) (lf 3825410069)) (node (lf 8523341883) (lf 1022424877082640398) (lf 8523341883) (lf 8523341883)) (node (lf 128108608413863) (lf 8117396137233185439766) (lf 128108608413863) (lf 128108608413863)) (lf 3424615)) (node (node (lf 11208532131) (lf 7516831798) (lf 11208532131) (lf 11208532131)) (node (lf 745547) (lf 91266109374502) (lf 745547) (lf 745547)) (node (lf 8523735119) (lf 8560280130087163756576) (lf 8523735119) (lf 8523735119)) (lf 95666437881902))) (node (node (node (lf 122887) (lf 8053882885) (lf 122887) (lf 122887)) (node (lf 1062946280693907596) (lf 981902372551442510) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 122610110882003) (lf 882782497342455820) (lf 122610110882003) (lf 122610110882003)) (node (lf 3211529) (lf 7969930293024530235454) (lf 3211529) (lf 3211529))) (node (node (lf 5435957261) (lf 94566456492076) (lf 5435957261) (lf 5435957261)) (node (lf 828761849185206420) (lf 1035947769116541018) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 6510338139) (lf 8560027921910960783380) (lf 6510338139) (lf 6510338139)) (lf 3260741)) (node (node (lf 12550627475) (lf 98964502659124) (lf 12550627475) (lf 12550627475)) (node (lf 104465954111648) (lf 1022425976996937748) (lf 104465954111648) (lf 104465954111648)) (node (lf 66527500738633) (lf 8560181045397803286550) (lf 66527500738633) (lf 66527500738633)) (lf 3441009)) (node (node (lf 1368103) (lf 1035947767908483126) (lf 1368103) (lf 1368103)) (node (lf 12249124504285802479628) (lf 1022435875017654328) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 811059) (lf 8191210142822503530532) (lf 811059) (lf 811059)) (lf 102263641554998))) (node (node (node (lf 598057) (lf 9060728952) (lf 598057) (lf 598057)) (node (lf 7010555477762724118670) (lf 8053981262) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 9076798002144061571222) (lf 5682272792713718054926) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3490079) (lf 8191345269503022563398) (lf 3490079) (lf 3490079))) (node (node (lf 1812111379) (lf 95662746550318) (lf 1812111379) (lf 1812111379)) (node (lf 66524279136309) (lf 8456634468) (lf 66524279136309) (lf 66524279136309)) (node (lf 14967062742) (lf 8560145015501272629268) (lf 14967062742) (lf 14967062742)) (lf 3375445)) (node (node (lf 87971266199692) (lf 963869282746941492) (lf 87971266199692) (lf 87971266199692)) (node (lf 56630687948871) (lf 84669039607834) (lf 56630687948871) (lf 56630687948871)) (node (lf 909387) (lf 7674701303260138422298) (lf 909387) (lf 909387)) (lf 3187075)) (node (node (lf 3825541159) (lf 8456699958) (lf 3825541159) (lf 3825541159)) (node (lf 14027391120) (lf 1022424880303865918) (lf 14027391120) (lf 14027391120)) (node (lf 8121131093) (lf 8560226090190170095654) (lf 8121131093) (lf 8121131093)) (lf 102263507845178))) (node (node (node (lf 7379454317793767374980) (lf 94564442882092) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11879702697) (lf 116556689047636) (lf 11879702697) (lf 11879702697)) (node (lf 119311374647496) (lf 8117360104038119899150) (lf 119311374647496) (lf 119311374647496)) (lf 3522861)) (node (node (lf 12147925139) (lf 95665967972398) (lf 12147925139) (lf 12147925139)) (node (lf 105015911276699) (lf 124803965485068) (lf 105015911276699) (lf 105015911276699)) (node (lf 12986944728738332016672) (lf 7674566193072293806102) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3490139)) (node (node (lf 4228079639) (lf 1035926877858742324) (lf 4228079639) (lf 4228079639)) (node (lf 7047028805) (lf 1022431475360464928) (lf 7047028805) (lf 7047028805)) (node (lf 1071986468854513834) (lf 7674701306558673305632) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 94567060324396)) (node (node (lf 15637815465) (lf 8043744288718243676218) (lf 15637815465) (lf 15637815465)) (node (lf 14430134467) (lf 1044959922079203408) (lf 14430134467) (lf 14430134467)) (node (lf 7986798679) (lf 882806686598266936) (lf 7986798679) (lf 7986798679)) (lf 116555749425159))))) (node (node (node (node (node (lf 286727) (lf 116557293273172) (lf 286727) (lf 286727)) (node (lf 3959808043) (lf 963872583295090746) (lf 3959808043) (lf 3959808043)) (node (lf 51133264076883) (lf 5460875833932270125068) (lf 51133264076883) (lf 51133264076883)) (node (lf 13872496543863466164312) (lf 8560145035292481929272) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1812062219) (lf 7822257251347178405932) (lf 1812062219) (lf 1812062219)) (node (lf 3691421747) (lf 1035944470044786772) (lf 3691421747) (lf 3691421747)) (node (lf 1794139) (lf 7674728318260832927758) (lf 1794139) (lf 1794139)) (lf 3244337)) (node (node (lf 5838921751) (lf 954858786031042606) (lf 5838921751) (lf 5838921751)) (node (lf 855786745484361882) (lf 1022435872064864268) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 811043) (lf 747680005542428694) (lf 811043) (lf 811043)) (lf 3473761)) (node (node (lf 10551960982613441822734) (lf 98964503199796) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 14027399367) (lf 1022413883442593828) (lf 14027399367) (lf 14027399367)) (node (lf 893029) (lf 8117459193125526880288) (lf 893029) (lf 893029)) (lf 94565516541957))) (node (node (node (lf 1597603) (lf 126450683084807) (lf 1597603) (lf 1597603)) (node (lf 26941055082509) (lf 1035930176930496570) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307415701) (lf 738667308729532428) (lf 119311307415701) (lf 119311307415701)) (node (lf 3195139) (lf 972891874627551292) (lf 3195139) (lf 3195139))) (node (node (lf 783705509597364358) (lf 963864884968865836) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 33538661720085) (lf 117656200806486) (lf 33538661720085) (lf 33538661720085)) (node (lf 6510321755) (lf 6125039689778361270292) (lf 6510321755) (lf 6510321755)) (lf 3440955)) (node (node (lf 10268893333) (lf 1035923579323858990) (lf 10268893333) (lf 10268893333)) (node (lf 12819325103) (lf 1044959917650018318) (lf 12819325103) (lf 12819325103)) (node (lf 9076843046387410583718) (lf 936831191234347030) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3309929)) (node (node (lf 55528894341157) (lf 116554944118838) (lf 55528894341157) (lf 55528894341157)) (node (lf 14698504331) (lf 1022418282294476848) (lf 14698504331) (lf 14698504331)) (node (lf 62129454063665) (lf 8191147092427720228900) (lf 62129454063665) (lf 62129454063665)) (lf 95666438127662))) (node (node (node (lf 1237127) (lf 9060728932) (lf 1237127) (lf 1237127)) (node (lf 34637904994343) (lf 119853479051342) (lf 34637904994343) (lf 34637904994343)) (node (lf 135804250415303) (lf 8191237151226128269324) (lf 135804250415303) (lf 135804250415303)) (node (lf 3195149) (lf 8191345265104976052286) (lf 3195149) (lf 3195149))) (node (node (lf 10805715087) (lf 1035922479812231212) (lf 10805715087) (lf 10805715087)) (node (lf 1098979476296204436) (lf 7517012064) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 6510338127) (lf 8117360107336654782484) (lf 6510338127) (lf 6510338127)) (lf 3260743)) (node (node (lf 981886983751221386) (lf 837768495193604148) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 8338874188302428700867) (lf 1022401787874983958) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108807751456828358694338600) (lf 8191345243114743496726) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3424627)) (node (node (lf 88859811120685952419553286) (lf 7516979254) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 52232238784527) (lf 124807723647036) (lf 52232238784527) (lf 52232238784527)) (node (lf 2007251) (lf 8191345250811324891172) (lf 2007251) (lf 2007251)) (lf 8926298166))) (node (node (node (lf 1646727) (lf 7822230229749414133804) (lf 1646727) (lf 1646727)) (node (lf 8781505959233624260750) (lf 963886876543598676) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53332287348821) (lf 8191048001141289992206) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195173) (lf 8191345275000580702288) (lf 3195173) (lf 3195173))) (node (node (lf 10403094675) (lf 95665565122606) (lf 10403094675) (lf 10403094675)) (node (lf 12416622761) (lf 8456700016) (lf 12416622761) (lf 12416622761)) (node (lf 53332690051105) (lf 8560262109091584475156) (lf 53332690051105) (lf 53332690051105)) (lf 3408215)) (node (node (lf 120957017686156) (lf 981883682330198068) (lf 120957017686156) (lf 120957017686156)) (node (lf 127008023044291) (lf 1022439171539320858) (lf 127008023044291) (lf 127008023044291)) (node (lf 109412288176133264657432618) (lf 7010555469509138186272) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3408255)) (node (node (lf 3825606697) (lf 102262098214970) (lf 3825606697) (lf 3825606697)) (node (lf 1728595) (lf 1044959920871243838) (lf 1728595) (lf 1728595)) (node (lf 2007253) (lf 8191183127821809025072) (lf 2007253) (lf 2007253)) (lf 9060515918)))) (node (node (node (node (lf 286739) (lf 117656670634070) (lf 286739) (lf 286739)) (node (lf 11611234467) (lf 981886981401952314) (lf 11611234467) (lf 11611234467)) (node (lf 46734814781461) (lf 8190993956846249820172) (lf 46734814781461) (lf 46734814781461)) (node (lf 1040507) (lf 8191291218610912624696) (lf 1040507) (lf 1040507))) (node (node (lf 11476787339) (lf 837764096207568940) (lf 11476787339) (lf 11476787339)) (node (lf 3959873587) (lf 116556689178708) (lf 3959873587) (lf 3959873587)) (node (lf 104576584825608357357961242) (lf 8117504219226196017166) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3424565)) (node (node (lf 117657945956486) (lf 981880382721572910) (lf 117657945956486) (lf 117657945956486)) (node (lf 173726931255340) (lf 1022401787338113038) (lf 173726931255340) (lf 173726931255340)) (node (lf 57731139018789) (lf 6789194535126662774806) (lf 57731139018789) (lf 57731139018789)) (lf 3391845)) (node (node (lf 1297089471455625232) (lf 102262098051126) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14564270277) (lf 1022424878559035428) (lf 14564270277) (lf 14564270277)) (node (lf 1957999) (lf 8117504229121800667168) (lf 1957999) (lf 1957999)) (lf 94566053412871))) (node (node (node (lf 303109) (lf 9060679776) (lf 303109) (lf 303109)) (node (lf 90673421238057828838834188) (lf 102263038083130) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 9003002018649834406036) (lf 6789194529629104635916) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3416479) (lf 999920069864292412) (lf 3416479) (lf 3416479))) (node (node (lf 1187857) (lf 981879283478380588) (lf 1187857) (lf 1187857)) (node (lf 93091568025196665124454420) (lf 119854821277786) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14832853205) (lf 7231844334202947633172) (lf 14832853205) (lf 14832853205)) (lf 3244349)) (node (node (lf 12416393365) (lf 95665968316462) (lf 12416393365) (lf 12416393365)) (node (lf 1564857) (lf 1022408384810631188) (lf 1564857) (lf 1564857)) (node (lf 66527500755045) (lf 7674701301061115166742) (lf 66527500755045) (lf 66527500755045)) (lf 3441003)) (node (node (lf 99517413499043) (lf 117654187327542) (lf 99517413499043) (lf 99517413499043)) (node (lf 5436383245) (lf 1022424879364341808) (lf 5436383245) (lf 5436383245)) (node (lf 13577312604388730732592) (lf 8560118002699601379364) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 954862085975212084))) (node (node (node (lf 139271) (lf 126451891093511) (lf 139271) (lf 139271)) (node (lf 91277957943850287122137102) (lf 6711672910) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 118211661586583) (lf 8191345237617185357836) (lf 118211661586583) (lf 118211661586583)) (node (lf 3178773) (lf 8191291225207982391364) (lf 3178773) (lf 3178773))) (node (node (lf 11879456909) (lf 94566456623148) (lf 11879456909) (lf 11879456909)) (node (lf 34638441930775) (lf 8053981280) (lf 34638441930775) (lf 34638441930775)) (node (lf 69825364451407) (lf 7969822183543728963604) (lf 69825364451407) (lf 69825364451407)) (lf 3391821)) (node (node (lf 10403094669) (lf 8043735278220454035508) (lf 10403094669) (lf 10403094669)) (node (lf 6778691653) (lf 1022425977131155478) (lf 6778691653) (lf 6778691653)) (node (lf 128108541313192) (lf 7674566195271317061658) (lf 128108541313192) (lf 128108541313192)) (lf 3252619)) (node (node (lf 783718705347707014) (lf 8053882934) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 6510223439) (lf 118753900298300) (lf 6510223439) (lf 6510223439)) (node (lf 2023603) (lf 8117396146029278461990) (lf 2023603) (lf 2023603)) (lf 8926511158))) (node (node (node (lf 1646725) (lf 8486313016404165951532) (lf 1646725) (lf 1646725)) (node (lf 62125695672361) (lf 981901274516242516) (lf 62125695672361) (lf 62125695672361)) (node (lf 66526963769429) (lf 8191075022739054264334) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162407) (lf 8560289170271767347292) (lf 3162407) (lf 3162407))) (node (node (lf 14161240211) (lf 837765194645454894) (lf 14161240211) (lf 14161240211)) (node (lf 34638710399003) (lf 1022401787203895308) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332555800657) (lf 6789095455934860443670) (lf 53332555800657) (lf 53332555800657)) (lf 3227993)) (node (node (lf 6375612443) (lf 98963563479092) (lf 6375612443) (lf 6375612443)) (node (lf 1646665) (lf 1022413883174158368) (lf 1646665) (lf 1646665)) (node (lf 1941675) (lf 7969822190140798730272) (lf 1941675) (lf 1941675)) (lf 3539327)) (node (node (lf 11879653543) (lf 8043735281518988918842) (lf 11879653543) (lf 11879653543)) (node (lf 5704933395) (lf 1022438074846249028) (lf 5704933395) (lf 5704933395)) (node (lf 8523817079) (lf 1044931877553012784) (lf 8523817079) (lf 8523817079)) (lf 9060679758)))) (node (node (node (node (lf 1204359) (lf 119855827943514) (lf 1204359) (lf 1204359)) (node (lf 12550758563) (lf 102262098362426) (lf 12550758563) (lf 12550758563)) (node (lf 51132995510293) (lf 7674512144379207122956) (lf 51132995510293) (lf 51132995510293)) (node (lf 1941725) (lf 8191345261806441168952) (lf 1941725) (lf 1941725))) (node (node (lf 1155085) (lf 94566456344620) (lf 1155085) (lf 1155085)) (node (lf 12550824099) (lf 981902374027870294) (lf 12550824099) (lf 12550824099)) (node (lf 122610379350171) (lf 8560289127390813863950) (lf 122610379350171) (lf 122610379350171)) (lf 3506487)) (node (node (lf 2214797335) (lf 95664223289390) (lf 2214797335) (lf 2214797335)) (node (lf 69823216705591) (lf 1022418280012775438) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731273252903) (lf 8117360108436166410262) (lf 57731273252903) (lf 57731273252903)) (lf 3539301)) (node (node (lf 2617548835) (lf 119852807864374) (lf 2617548835) (lf 2617548835)) (node (lf 15638143177) (lf 1044959919126413348) (lf 15638143177) (lf 15638143177)) (node (lf 7584210991) (lf 8191327234213792120864) (lf 7584210991) (lf 7584210991)) (lf 95666571755566))) (node (node (node (lf 1351813) (lf 126452897726564) (lf 1351813) (lf 1351813)) (node (lf 792728653582860428) (lf 116555749425230) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1761367) (lf 7231952416195958210572) (lf 1761367) (lf 1761367)) (node (lf 3547567) (lf 7674737351848366751806) (lf 3547567) (lf 3547567))) (node (node (lf 5435957263) (lf 94564711661612) (lf 5435957263) (lf 5435957263)) (node (lf 101716973625493) (lf 119854821310554) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332690034775) (lf 6493992585651732906004) (lf 53332690034775) (lf 53332690034775)) (lf 3547567)) (node (node (lf 14564139161) (lf 98962757828660) (lf 14564139161) (lf 14564139161)) (node (lf 1515697) (lf 124804502355988) (lf 1515697) (lf 1515697)) (node (lf 66528037642341) (lf 7674737329858134196246) (lf 66528037642341) (lf 66528037642341)) (lf 3285391)) (node (node (lf 810740302977712260) (lf 117656200593462) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 7315431437) (lf 1022421581366280248) (lf 7315431437) (lf 7315431437)) (node (lf 974931) (lf 999889283538452516) (lf 974931) (lf 974931)) (lf 98964972961844))) (node (node (node (lf 598033) (lf 8926511216) (lf 598033) (lf 598033)) (node (lf 105015240155279) (lf 8053882958) (lf 105015240155279) (lf 105015240155279)) (node (lf 135804116066455) (lf 7674512145478718750734) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293461) (lf 7969930297422576746566) (lf 3293461) (lf 3293461))) (node (node (lf 14027202705) (lf 810743597954924590) (lf 14027202705) (lf 14027202705)) (node (lf 93696104730989123407855638) (lf 126451891093604) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8523604055) (lf 936830091722719252) (lf 8523604055) (lf 8523604055)) (lf 3408207)) (node (node (lf 14832378005) (lf 954862085102796852) (lf 14832378005) (lf 14832378005)) (node (lf 116561454579844) (lf 1022407285701640218) (lf 116561454579844) (lf 116561454579844)) (node (lf 892971) (lf 7674674281662374150170) (lf 892971) (lf 892971)) (lf 3449251)) (node (node (lf 1384489) (lf 126452293746742) (lf 1384489) (lf 1384489)) (node (lf 7584096337) (lf 124809468690492) (lf 7584096337) (lf 7584096337)) (node (lf 1108019663920054450) (lf 8117423167627042734118) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 102261024309255))) (node (node (node (lf 1384601) (lf 837764092583657516) (lf 1384601) (lf 1384601)) (node (lf 11216124826914795094032) (lf 1035944469373648980) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 103972048106303450790821912) (lf 7969741115451901263886) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3326247)) (node (node (lf 10182981044251920580612) (lf 837765196658720814) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 94905178124558541550600218) (lf 1022413881831981068) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12986944728738600517712) (lf 6493974572352735019030) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3391835)) (node (node (lf 4228128783) (lf 98963563511860) (lf 4228128783) (lf 4228128783)) (node (lf 7047028807) (lf 1022421579755667488) (lf 7047028807) (lf 7047028807)) (node (lf 1859787) (lf 936836688792485920) (lf 1859787) (lf 1859787)) (lf 810742499986800684)) (node (node (lf 12416524453) (lf 954865383100809274) (lf 12416524453) (lf 12416524453)) (node (lf 14295916739) (lf 1044959921408114758) (lf 14295916739) (lf 14295916739)) (node (lf 8523800679) (lf 8560226095687728234544) (lf 8523800679) (lf 8523800679)) (lf 116557293027412)))) (node (node (node (node (lf 1335435) (lf 119855693938778) (lf 1335435) (lf 1335435)) (node (lf 33538393350187) (lf 102262098395194) (lf 33538393350187) (lf 33538393350187)) (node (lf 102762974726248130400518164) (lf 675616913946230796) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 14093884496544902398014) (lf 936853181466918972) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 774698310208405636) (lf 954857687056285740) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 31339638579221) (lf 117655261151318) (lf 31339638579221) (lf 31339638579221)) (node (lf 990912328639266970) (lf 7674521155976508391444) (lf 990912328639266970) (lf 990912328639266970)) (lf 3277113)) (node (node (lf 5972893717) (lf 95665968119854) (lf 5972893717) (lf 5972893717)) (node (lf 4228309039) (lf 1022425976594284558) (lf 4228309039) (lf 4228309039)) (node (lf 135805726941351) (lf 8191183113528157863958) (lf 135805726941351) (lf 135805726941351)) (lf 3457383)) (node (node (lf 11476967587) (lf 8053702710) (lf 11476967587) (lf 11476967587)) (node (lf 6107553867) (lf 124805710315558) (lf 6107553867) (lf 6107553867)) (node (lf 8523735087) (lf 8560289137286418513952) (lf 8523735087) (lf 8523735087)) (lf 95666572099630))) (node (node (node (lf 188423) (lf 8926462052) (lf 188423) (lf 188423)) (node (lf 1062944631225090188) (lf 117654187327566) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311441748119) (lf 936825693676208140) (lf 119311441748119) (lf 119311441748119)) (node (lf 3227913) (lf 8117504245614475083838) (lf 3227913) (lf 3227913))) (node (node (lf 3288604689) (lf 1035922479141126188) (lf 3288604689) (lf 3288604689)) (node (lf 1098979476296319140) (lf 119854821408858) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 53332690001999) (lf 7010510426915794632724) (lf 53332690001999) (lf 53332690001999)) (lf 3293509)) (node (node (lf 14698111123) (lf 837768493180338228) (lf 14698111123) (lf 14698111123)) (node (lf 4765294659) (lf 1022431474555158548) (lf 4765294659) (lf 4765294659)) (node (lf 66527500738601) (lf 8117504223624242528278) (lf 66527500738601) (lf 66527500738601)) (lf 3457393)) (node (node (lf 56628540203047) (lf 119854284357686) (lf 56628540203047) (lf 56628540203047)) (node (lf 12249124504285399777292) (lf 1044959920468590648) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 679987) (lf 8560145024297365651492) (lf 679987) (lf 679987)) (lf 9060335670))) (node (node (node (lf 79791760605869320014184452) (lf 783720899605282860) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8781505959783715651750) (lf 8456634446) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9076770979996205891734) (lf 5903633721598635327502) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3211553) (lf 8560289158177139441734) (lf 3211553) (lf 3211553))) (node (node (lf 3422724115) (lf 981880382318624814) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136297) (lf 8456700004) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827034) (lf 8117450179329202356244) (lf 1827034) (lf 1827034)) (lf 3391829)) (node (node (lf 990879889287708812) (lf 963869284357554228) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 98530627489893313900199942) (lf 124804905009178) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909355) (lf 8560289133987883630618) (lf 909355) (lf 909355)) (lf 3219847)) (node (node (lf 7046766631) (lf 954865381221711930) (lf 7046766631) (lf 7046766631)) (node (lf 14027391120) (lf 936853182742134846) (lf 14027391120) (lf 14027391120)) (node (lf 8121131061) (lf 828759092486406192) (lf 8121131061) (lf 8121131061)) (lf 102263507894330))) (node (node (node (lf 1138699) (lf 94564711317548) (lf 1138699) (lf 1138699)) (node (lf 11879686313) (lf 1035944469373681748) (lf 11879686313) (lf 11879686313)) (node (lf 119311374647448) (lf 7674674275065304383502) (lf 119311374647448) (lf 119311374647448)) (lf 3359023)) (node (node (lf 12147957909) (lf 7896161322331974303790) (lf 12147957909) (lf 12147957909)) (node (lf 104466155454634) (lf 1022421578413490188) (lf 104466155454634) (lf 104466155454634)) (node (lf 1859683) (lf 7969714098252183502870) (lf 1859683) (lf 1859683)) (lf 3539291)) (node (node (lf 6375563287) (lf 1035926878395613236) (lf 6375563287) (lf 6375563287)) (node (lf 5973352521) (lf 1022435873407041568) (lf 5973352521) (lf 5973352521)) (node (lf 1941613) (lf 8560145022098342395936) (lf 1941613) (lf 1941613)) (lf 954857687928700972)) (node (node (lf 15637881001) (lf 963872581281824826) (lf 15637881001) (lf 15637881001)) (node (lf 14430134419) (lf 990910671921840216) (lf 14430134419) (lf 14430134419)) (node (lf 7986798647) (lf 936849882932019256) (lf 7986798647) (lf 7986798647)) (lf 116557159006292))))) (node (node (node (node (node (lf 548871) (lf 117656804655190) (lf 548871) (lf 548871)) (node (lf 3959775267) (lf 981886979791339578) (lf 3959775267) (lf 3959775267)) (node (lf 48933972369477) (lf 5903597691702104670220) (lf 48933972369477) (lf 48933972369477)) (node (lf 13872496543863466164280) (lf 7969876246530466807864) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 9597722763) (lf 837764095133827116) (lf 9597722763) (lf 9597722763)) (node (lf 3959857203) (lf 1035944470581657684) (lf 3959857203) (lf 3959857203)) (node (lf 52233044189259) (lf 7674737325460087685134) (lf 52233044189259) (lf 52233044189259)) (lf 3260721)) (node (node (lf 84023517546404981246148614) (lf 954858786567913518) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 33539064504365) (lf 1022439170599796748) (lf 33539064504365) (lf 33539064504365)) (node (lf 1892579) (lf 7674593214670058078230) (lf 1892579) (lf 1892579)) (lf 3490145)) (node (node (lf 1318945) (lf 981886979388424246) (lf 1318945) (lf 1318945)) (node (lf 14564270279) (lf 1022418281489170468) (lf 14564270279) (lf 14564270279)) (node (lf 7315693613) (lf 8191246169420499304480) (lf 7315693613) (lf 7315693613)) (lf 94566926385196))) (node (node (node (lf 7158066364012550996100) (lf 7516979207) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538393350157) (lf 1035930177333149754) (lf 33538393350157) (lf 33538393350157)) (node (lf 134705007206597) (lf 7674584201973245181964) (lf 134705007206597) (lf 134705007206597)) (node (lf 3227907) (lf 990906273405468732) (lf 3227907) (lf 3227907))) (node (node (lf 79174434898054) (lf 963864885774172204) (lf 79174434898054) (lf 79174434898054)) (node (lf 93091568025198314593337380) (lf 117656200872022) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6241869909) (lf 6493974571253223391252) (lf 6241869909) (lf 6241869909)) (lf 3473723)) (node (node (lf 10805780631) (lf 1035923580263383086) (lf 10805780631) (lf 10805780631)) (node (lf 12819316910) (lf 1022399588717477908) (lf 12819316910) (lf 12819316910)) (node (lf 9076870067985174806694) (lf 972859988790181910) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342697)) (node (node (lf 88253503491431971867082756) (lf 116555749425206) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436432453) (lf 96763667513392) (lf 5436432453) (lf 5436432453)) (node (lf 13577312605488510992464) (lf 8560081973902582349860) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 95666572345390))) (node (node (node (lf 1368199) (lf 126452763590758) (lf 1368199) (lf 1368199)) (node (lf 26941189316623) (lf 119854284357710) (lf 26941189316623) (lf 26941189316623)) (node (lf 119311441649815) (lf 8560172032700990390284) (lf 119311441649815) (lf 119311441649815)) (node (lf 3244301) (lf 8560280146579838173246) (lf 3244301) (lf 3244301))) (node (node (lf 11879456911) (lf 1035922480349102124) (lf 11879456911) (lf 11879456911)) (node (lf 34638441930803) (lf 8053882976) (lf 34638441930803) (lf 34638441930803)) (node (lf 8523620447) (lf 8191147083631627206676) (lf 8523620447) (lf 8523620447)) (lf 3293511)) (node (node (lf 10805797013) (lf 98963563331636) (lf 10805797013) (lf 10805797013)) (node (lf 1613893) (lf 1022408384944848918) (lf 1613893) (lf 1613893)) (node (lf 15638249672) (lf 8560280124589605617686) (lf 15638249672) (lf 15638249672)) (lf 3473779)) (node (node (lf 88859811120685952352403462) (lf 8053850166) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 52232104501263) (lf 108858295500860) (lf 52232104501263) (lf 52232104501263)) (node (lf 2007219) (lf 6789194543922755797030) (lf 2007219) (lf 2007219)) (lf 8926396470))) (node (node (node (lf 1187973) (lf 8043591158634331406380) (lf 1187973) (lf 1187973)) (node (lf 1450033) (lf 963886876946251860) (lf 1450033) (lf 1450033)) (node (lf 66526426882133) (lf 6125039686479826386958) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227941) (lf 8560280156475442823248) (lf 3227941) (lf 3227941))) (node (node (lf 10403111059) (lf 95665967775790) (lf 10403111059) (lf 10403111059)) (node (lf 12416622745) (lf 124807724097604) (lf 12416622745) (lf 12416622745)) (node (lf 53332690018385) (lf 8560280123490093989908) (lf 53332690018385) (lf 53332690018385)) (lf 3424599)) (node (node (lf 2214813719) (lf 981883682867068980) (lf 2214813719) (lf 2214813719)) (node (lf 963880284776317062) (lf 1044959918455324698) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1958125) (lf 7674638256163890004000) (lf 1958125) (lf 1958125)) (lf 3441023)) (node (node (lf 7046832169) (lf 102262635085882) (lf 7046832169) (lf 7046832169)) (node (lf 5839167571) (lf 1022425980218163268) (lf 5839167571) (lf 5839167571)) (node (lf 2007221) (lf 8560118009296671146032) (lf 2007221) (lf 2007221)) (lf 8926396494)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117656804851798) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550774955) (lf 981886981804605498) (lf 12550774955) (lf 12550774955)) (node (lf 51133264076869) (lf 5903624713299868942348) (lf 51133264076869) (lf 51133264076869)) (node (lf 1007707) (lf 8560226100085774745656) (lf 1007707) (lf 1007707))) (node (node (lf 13624270987) (lf 837764096744439852) (lf 13624270987) (lf 13624270987)) (node (lf 12550840499) (lf 116556689244244) (lf 12550840499) (lf 12550840499)) (node (lf 104576584825608357357895706) (lf 8191291195521168441358) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3473717)) (node (node (lf 117657878806662) (lf 981880383795314734) (lf 117657878806662) (lf 117657878806662)) (node (lf 1564735) (lf 1022407284896333838) (lf 1564735) (lf 1564735)) (node (lf 107598678076773038304280644) (lf 792716001816215574) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3424613)) (node (node (lf 1319065) (lf 102262634922038) (lf 1319065) (lf 1319065)) (node (lf 15638012101) (lf 1022431475628900388) (lf 15638012101) (lf 15638012101)) (node (lf 7584211047) (lf 8191291205416773091360) (lf 7584211047) (lf 7584211047)) (lf 94566926499884))) (node (node (node (lf 565253) (lf 8926511200) (lf 565253) (lf 565253)) (node (lf 95119232770189) (lf 963886874261880910) (lf 95119232770189) (lf 95119232770189)) (node (lf 9002984002601856041108) (lf 7674638245168773726220) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3449251) (lf 1044957166320730172) (lf 3449251) (lf 3449251))) (node (node (lf 1140973581) (lf 981879284283686956) (lf 1140973581) (lf 1140973581)) (node (lf 101716973740197) (lf 119855223930970) (lf 101716973740197) (lf 101716973740197)) (node (lf 1810651) (lf 7674566191972782178324) (lf 1810651) (lf 1810651)) (lf 3277117)) (node (node (lf 14563877013) (lf 837768490630168628) (lf 14563877013) (lf 14563877013)) (node (lf 1564849) (lf 1022413882368851988) (lf 1564849) (lf 1564849)) (node (lf 66528037642343) (lf 8117423158830949711894) (lf 66528037642343) (lf 66528037642343)) (lf 3457387)) (node (node (lf 99517413531813) (lf 117654455762998) (lf 99517413531813) (lf 99517413531813)) (node (lf 6241787917) (lf 1044959919931719728) (lf 6241787917) (lf 6241787917)) (node (lf 958547) (lf 882795691481989156) (lf 958547) (lf 958547)) (lf 98962757812229))) (node (node (node (lf 204807) (lf 126452897923174) (lf 204807) (lf 204807)) (node (lf 91277957943849737030778894) (lf 7516979278) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 135804653068487) (lf 5903624714399380570126) (lf 135804653068487) (lf 135804653068487)) (node (lf 3195157) (lf 8560226106682844512324) (lf 3195157) (lf 3195157))) (node (node (lf 14026940557) (lf 94566456688684) (lf 14026940557) (lf 14026940557)) (node (lf 31339772698647) (lf 8456634464) (lf 31339772698647) (lf 31339772698647)) (node (lf 6376087631) (lf 8117396136133673811988) (lf 6376087631) (lf 6376087631)) (lf 3440973)) (node (node (lf 14832328853) (lf 954862083492184116) (lf 14832328853) (lf 14832328853)) (node (lf 97926681115941660810297348) (lf 1022431474689376278) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108541313192) (lf 8191075029336124031002) (lf 128108541313192) (lf 128108541313192)) (lf 3375481)) (node (node (lf 8486285992611741450374) (lf 8456536118) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7583965263) (lf 124809065988156) (lf 7583965263) (lf 7583965263)) (node (lf 1859795) (lf 8560118003799113007142) (lf 1859795) (lf 1859795)) (lf 9060728886))) (node (node (node (lf 1253521) (lf 810742498443296812) (lf 1253521) (lf 1253521)) (node (lf 62125695672337) (lf 981901275053113428) (lf 62125695672337) (lf 62125695672337)) (node (lf 53332287332377) (lf 8560009904213916385294) (lf 53332287332377) (lf 53332287332377)) (lf 3211559)) (node (node (lf 7748434236364146507923) (lf 837765194913890350) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33539064487963) (lf 1022405085738827788) (lf 33539064487963) (lf 33539064487963)) (node (lf 53332555800609) (lf 693636810013884438) (lf 53332555800609) (lf 53332555800609)) (lf 3277145)) (node (node (lf 2214780943) (lf 98964100350004) (lf 2214780943) (lf 2214780943)) (node (lf 4899528773) (lf 1022418281220735008) (lf 4899528773) (lf 4899528773)) (node (lf 1958115) (lf 8117396142730743578656) (lf 1958115) (lf 1958115)) (lf 783720902088310828)) (node (node (lf 12416524455) (lf 954865382027067450) (lf 12416524455) (lf 12416524455)) (node (lf 6107619411) (lf 1022439174357893188) (lf 6107619411) (lf 6107619411)) (node (lf 8121147495) (lf 7674737344151785357360) (lf 8121147495) (lf 8121147495)) (lf 9060728910)))) (node (node (node (node (lf 1335431) (lf 119855693824090) (lf 1335431) (lf 1335431)) (node (lf 12550758539) (lf 102262635233338) (lf 12550758539) (lf 12550758539)) (node (lf 102762974726248130400632900) (lf 8559955859918876213260) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16376496348) (lf 8560280143281303289912) (lf 16376496348) (lf 16376496348))) (node (node (lf 9887652990688889487364) (lf 954857685445673004) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12550824083) (lf 981902374564741206) (lf 12550824083) (lf 12550824083)) (node (lf 999920078253867210) (lf 5903633724897170210836) (lf 999920078253867210) (lf 999920078253867210)) (lf 3178809)) (node (node (lf 3825410071) (lf 1035923578652721198) (lf 3825410071) (lf 3825410071)) (node (lf 4228341807) (lf 78071969841166) (lf 4228341807) (lf 4228341807)) (node (lf 108203214782563847118798918) (lf 828744798835245078) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3359079)) (node (node (lf 2885984291) (lf 6443089974) (lf 2885984291) (lf 2885984291)) (node (lf 1663051) (lf 1022413883576811558) (lf 1663051) (lf 1663051)) (node (lf 8523735143) (lf 8560262115688654241824) (lf 8523735143) (lf 8523735143)) (lf 837765197128482862))) (node (node (node (lf 1613957) (lf 8926396516) (lf 1613957) (lf 1613957)) (node (lf 1062946280693907620) (lf 116556286296142) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 48934106488855) (lf 7674674273965792755724) (lf 48934106488855) (lf 48934106488855)) (node (lf 3383707) (lf 8117459209618201296958) (lf 3383707) (lf 3383707))) (node (node (lf 2214731789) (lf 94565516967980) (lf 2214731789) (lf 2214731789)) (node (lf 134702591025317) (lf 119855223963738) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332690034767) (lf 7231862348601457147924) (lf 53332690034767) (lf 53332690034767)) (lf 3178821)) (node (node (lf 1269787) (lf 98963563135028) (lf 1269787) (lf 1269787)) (node (lf 1515681) (lf 1022421578950361108) (lf 1515681) (lf 1515681)) (node (lf 62129454227529) (lf 8117459187627968741398) (lf 62129454227529) (lf 62129454227529)) (lf 3375473)) (node (node (lf 810742502000967812) (lf 119853210615862) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12249124504285802479684) (lf 1022424879901212728) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 974899) (lf 7674701308757696561188) (lf 974899) (lf 974899)) (lf 98965107179572))) (node (node (node (lf 335897) (lf 9060728944) (lf 335897) (lf 335897)) (node (lf 105015105904783) (lf 8456536142) (lf 105015105904783) (lf 105015105904783)) (node (lf 9076798002144061571270) (lf 8191020979543525720078) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3326229) (lf 8117504250012521594950) (lf 3326229) (lf 3326229))) (node (node (lf 1204243) (lf 810743598491795502) (lf 1204243) (lf 1204243)) (node (lf 93696104730988573316399126) (lf 126452293746788) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8523604047) (lf 1044916484390223892) (lf 8523604047) (lf 8523604047)) (lf 3457359)) (node (node (lf 14832377997) (lf 954862085505450036) (lf 14832377997) (lf 14832377997)) (node (lf 116561655931012) (lf 1022408385213284378) (lf 116561655931012) (lf 116561655931012)) (node (lf 909411) (lf 8191183115727181119514) (lf 909411) (lf 909411)) (lf 3473785)) (node (node (lf 2751782949) (lf 8053981238) (lf 2751782949) (lf 2751782949)) (node (lf 62128917192777) (lf 127550328954940) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007157) (lf 8560145025396877279270) (lf 2007157) (lf 2007157)) (lf 102263507681338))) (node (node (node (lf 1646745) (lf 954857684640120876) (lf 1646745) (lf 1646745)) (node (lf 11216124826914660876304) (lf 116555749523540) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 103972048137830297584074776) (lf 8191102044336818536462) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3440941)) (node (node (lf 10182981059645083369476) (lf 954858784151945262) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 94905178115550791936065562) (lf 1022418279878557708) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12986944728738600517664) (lf 6789122477532624715798) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3440987)) (node (node (lf 6375612431) (lf 98964100382772) (lf 6375612431) (lf 6375612431)) (node (lf 5436416069) (lf 1022424878290599968) (lf 5436416069) (lf 5436416069)) (node (lf 1859755) (lf 972865486348320800) (lf 1859755) (lf 1859755)) (lf 94566925910060)) (node (node (lf 15637749925) (lf 954865383637680186) (lf 15637749925) (lf 15637749925)) (node (lf 14295916691) (lf 1022435876628267088) (lf 14295916691) (lf 14295916691)) (node (lf 8523800663) (lf 8191345257408394657840) (lf 8523800663) (lf 8523800663)) (lf 116557158842452)))) (node (node (node (node (lf 1597579) (lf 119855828156506) (lf 1597579) (lf 1597579)) (node (lf 26941055131661) (lf 102262635266106) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510599237829) (lf 7674521151578461880332) (lf 121510599237829) (lf 121510599237829)) (node (lf 14093884496544365527102) (lf 1044939574134423612) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1171471) (lf 954857687458938924) (lf 1171471) (lf 1171471)) (node (lf 33538930286629) (lf 117656200675414) (lf 33538930286629) (lf 33538930286629)) (node (lf 999919527894007962) (lf 8559964871516177481748) (lf 999919527894007962) (lf 999919527894007962)) (lf 3309881)) (node (node (lf 3825475609) (lf 95665028628526) (lf 3825475609) (lf 3825475609)) (node (lf 69823216672815) (lf 936826794463068174) (lf 69823216672815) (lf 69823216672815)) (node (lf 131407143297191) (lf 8560117995003019984918) (lf 131407143297191) (lf 131407143297191)) (lf 3178857)) (node (node (lf 12013838499) (lf 8456355894) (lf 12013838499) (lf 12013838499)) (node (lf 6107521091) (lf 1022424878693253158) (lf 6107521091) (lf 6107521091)) (node (lf 7449731119) (lf 6789194542823244169252) (lf 7449731119) (lf 7449731119)) (lf 95666437914670))) (node (node (node (lf 319495) (lf 8053882887) (lf 319495) (lf 319495)) (node (lf 1062946280693858444) (lf 117655797940302) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 122610110881991) (lf 999876089398919180) (lf 122610110881991) (lf 122610110881991)) (node (lf 3260681) (lf 8191291221909447508030) (lf 3260681) (lf 3260681))) (node (node (lf 5436088337) (lf 94565517000748) (lf 5436088337) (lf 5436088337)) (node (lf 1098979476296319124) (lf 119855224062042) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 69825498701911) (lf 7674593213570546450452) (lf 69825498701911) (lf 69825498701911)) (lf 3342661)) (node (node (lf 12550627467) (lf 837768493448773684) (lf 12550627467) (lf 12550627467)) (node (lf 13356277955) (lf 1022435872601735188) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642313) (lf 8191291199919214952470) (lf 66528037642313) (lf 66528037642313)) (lf 3482023)) (node (node (lf 88858040197222780681601030) (lf 119854821228598) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12249124504285802430476) (lf 104460248924220) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 111830139851395718072385586) (lf 7674728330355460833316) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 116557158711350))) (node (node (node (lf 1187975) (lf 783720899873718316) (lf 1187975) (lf 1187975)) (node (lf 8781442908838841073806) (lf 8456699982) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 9076798002144061472918) (lf 675618013457858574) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3244321) (lf 8117540284307098763344) (lf 3244321) (lf 3244321))) (node (node (lf 5570207763) (lf 95663954509870) (lf 5570207763) (lf 5570207763)) (node (lf 66524279136281) (lf 126451891175526) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827030) (lf 8191246162823429537812) (lf 1827030) (lf 1827030)) (lf 3424597)) (node (node (lf 120957017735316) (lf 963869284760207412) (lf 120957017735316) (lf 120957017735316)) (node (lf 98531217821732469624815622) (lf 1022421579353014298) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 811083) (lf 6789140497428692369440) (lf 811083) (lf 811083)) (lf 3416479)) (node (node (lf 3288670245) (lf 981886979388588090) (lf 3288670245) (lf 3288670245)) (node (lf 1712272) (lf 1022431477373730878) (lf 1712272) (lf 1712272)) (node (lf 7852564565) (lf 7231952435987167510576) (lf 7852564565) (lf 7852564565)) (lf 116557292929102))) (node (node (node (lf 1006739467) (lf 94565516623916) (lf 1006739467) (lf 1006739467)) (node (lf 11879686289) (lf 116555749556308) (lf 11879686289) (lf 11879686289)) (node (lf 977398781112287384) (lf 8560117990604973473806) (lf 977398781112287384) (lf 977398781112287384)) (lf 3457327)) (node (node (lf 14295670933) (lf 8043735274921919152174) (lf 14295670933) (lf 14295670933)) (node (lf 104466155454618) (lf 1022424876948422668) (lf 104466155454618) (lf 104466155454618)) (node (lf 827491) (lf 8191075027137100775446) (lf 827491) (lf 827491)) (lf 3318163)) (node (node (lf 6375563279) (lf 1035926878798266420) (lf 6375563279) (lf 6375563279)) (node (lf 7047094345) (lf 1022439171941974048) (lf 7047094345) (lf 7047094345)) (node (lf 7584194661) (lf 7674728328156437577760) (lf 7584194661) (lf 7584194661)) (lf 94564711235589)) (node (node (lf 1400875) (lf 963872581550260282) (lf 1400875) (lf 1400875)) (node (lf 14698569923) (lf 1022439175700070488) (lf 14698569923) (lf 14698569923)) (node (lf 7986667575) (lf 1044936275599523896) (lf 7986667575) (lf 7986667575)) (lf 116557293224020))))))
set_option maxRecDepth 524288 in
private def p23736 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b5c2fc86310ed21862762ce810e6d1c6e3b187368d030fa4253848a8c6b1644317c60d0c350c162498137060916361ce8948849b18d434041a1834214744c241a1930a3aec49c83210c1a06844bb84ff0b1a06ec31087670ed218bc318871b0cfe093446b81c91d9225f2126c24d13013ae63aa871a849b06842c685730ace06ec0e58ea310e1072e1008269049106862c681bb1d7206844b3824d11ae072c4be89491302261428085f5099a3b1475fcebf0a313b363b386189d8b14ac4bb4e838ae60bf2126c24d13091c5e7418564849b06844b3824d0a3f13344a4424d92923ae428e819b0b1a06ec4c08939063e147c051824c8a3f15cc2b3826704d23b1228ec5f91271093e2b286f90e7e1cba0d0ceb9034200842c681bb0e2e25f428f851d0b42235c4c08949130a24e4191860d0bf23b3425986210ed218c433f86d7049d3b4614682f0849f12cc4b780a307a2093c2b183ca9d9b3b34261896e9d9b24e42fc860d064616342b986210eca1dac31686330e86196c76683e507f20fcc4ae895512ee177c27f85bf051a250c18181371da13b3649c8571093e04dc766895d1da3028c08281849d9f081414682f89d9b1edc22b84611d9704ac08447178e2e17f449c47178a0216340dd87171d9314644bb8ec78a562602762c23710e11c5e38b871b0c6e18bc3b38ec712aa3b144c04ec78b1a15c41f985490966261430cc60d0c313b164bb870b0a02177c295857f069a143a75cc7b71d713afe3068ebe9d87122c1dd8ec18de61d8c3654ebf8e3618bc3b386189d77135c4a4424d8c1a188475d824c9d7b1cfc33f4ebb8cfe1cfc3b44eb9839a16840e84eb781c6040275ac047039a168474b4eb38e6a18fa162c03503d6066c0da42bb8576171c1624eb18c9e1d7432e4eaf87f21262756c28f05f93aae2e685d308ad10ee21d84410ba93aa67548d9706fe362a754c38106fa3642753c033025a01ea752c19b03653a8e0f681eb046d3a86107857a9d37082c74d4e9f83b2079c6b14e9d808e07bc03d444f83ca0b82225c44f0896175274dc5a104bd3a66024838900f5359619683351ac9153e1c9854e8ccb1d743324e9783d6011c0cd81d08d831d6c3604e958c1a17e419086209d270e4c03d4e918e8a1d543524e8f8da6159431987308d431d8c3504e8d8c1a0a342fc82f9108e186a745c9d109e939fe3b1870087bf18b43b243d987b201cc1ef4e6f9cde127a73dc58b0475102e27f85e10b0e102a6b7c28f05852b7e17f83010b8e2b4e2b68616957303fc0af4aa382720be24e8ce810e01040e0818ade908f1d94177c75f0d45040e08185d915a5040e570810306422742081c2ef1446211c4bd828f0bce2ae42b682fd0606040c5514ab98c2e35bc2578ab8908f2b8426385ed0c1a18743b086370e9e211c30482db13a12a8e0a18ab8908f1d8431b870b08c611b42348a85154617941f884b10c2e10a42be858b068e2b4c46284ff0817069428942ef95c2131c2f6860d063618743b2862d0d460bbc205813705ea0bcc1018287118a25ec2c585e70c2e128473f440b95c2131c2f6860d063618743b2862d0d461d8431b8701081639ec179440b908e04e455c84af1d16185c2b5849d15a60fcc1ff8a8506aa12a41a68e2085df2b8426385ed0c1a0c6c30e87650c5a1d0c3b086370e02102c09b82ef02722ae42578e8b0c2e15ac24e8ad307ca13fc2df4e8b8bca2a142368a59095215561e684f488172b8426385ed0c1a0c6c30e87650c5a1a8c3b086370e16102c73f8e8b12f60a1c18382f9118a07fc2aa8561040a162c492861704f2179411b8ad3150a068c7464e7f8eca18b437a84af1cfe2ae2745c5e715c218347454e8d869a144a205cae1098e17b4306831b0c3a1d9431687430d461d8431b874f0e1612842058e8b8c2e162c462820305f239ee14689d08817179c2f2897b15a62a1414384ff08da16fc17c86090816155414f85129cf3083c180410395c2131c2f6860d061e18743b2862d0dea12941cd848f0272288c1928ae10c1a17b4187861d0eca18b437a839b091e04e4511848b07de2a8c09b85bd0b5e0f943b3862f0d261d8431b874f090a249474488c5041e0c0c2e6828f13a225ec16d860905aa118c08184dd08b535be5658ae10bda131c3068e791cf60c3c192861d0eca18b437a8d6f060604dc2528e7e9adf2b8426385ed1cf239ec18789250ada083c4628d6f12f6179c30b84a11d13183430e87650c5a1bd41cd85891d0e16e42454d6f95c2131c2f6860d061e18743b3862f0d261d9431686f50ec218dc3a789d10bba0b6c142860908da2a142f28617094235bc73f4e7b9cf60bf2743c60d0b3a080430d8e858aca1d94741c75f0e553a063b187609cf715b473d84a1094639f45424e7b85fe04dc3078e7b1cff0e6c2474e7d8bca185a73dc213124a1bd4316876515c2167430c85ed15bd39e657084b9073612943078e790eca18b437a872b091e122c09b85b91cf60c040ff8213041e2494462859d0b12159273dc60f15c212e4252839b1cf21d9431686f509160fa4542848f0ece18bc349828f12f60a0c6b7c30f15c227442fc832d066212c456f82db05aa059c6b74e7993a217e430c859b14b139de2fc86fb0c3a39d6319876a9ce712742e983029ce31274737c3ff0802009a2a4c4ab092d151e2a380790a91) (q (ReplayFast.packedGroup 6 0xd9e0248366836700d40d943458a120d12055c0430155149e283852682170114085410f808a043a086c045021902a602180a8814b010c05240a78086029a04ec0310139040601981008213011408445258a0e1492291c5070a4514862838520836300d40d841b9806a06e20dac035036906de01a81b686a300dc1a84355806e0d521a9c03706a50d5e01b83569e0b010c7824cdf806a337a76dc0471db5188e311800e811f02f40608d6a811b0294046808f0af53c2e2bb8217042a1754784c3fb07fa009a049c5770aea024c7694f0782ca057c044809c9ceb165c28c46d98c1a166c1e586211cea1b62782c0c9011e029a781c587034a08aa11cc50b0aee06d411c4f0187320f341e54e39870e0e341a24cdf80c6005c0da4c5799c2315c1e18cde9907320c71f83c31c711a3e740870a8bfb14042cc85fd037a146233cc68f0e7e19e236bc73f0dad3bfe26586189dfb0fcc2184ed1806200d47684ef9806600d46b742a7854e1c46388873f0d1d19de38787550ced1d163aa83e50e893a4674885be8cfb1d8c33e4ee9834a2e2a76ac1d717452906520805c9da3083c11e46f38de61d8c38084f49d7f3b041db4ebb8e7e1c4228bc5970a2d18f63a6863d00b9094612881ce8cb31d6c32c47438ebe1d0c2df4e7f882618fe31f805c9cef1bac327c75d0c9d2a4602e80971483191431d46ed8dda1d3451ec65f0319132626484b5096e12e452044c9947a294c2648a9e947b132c2668a3c89a7290c2698a90897b2a6425e8a4a947712fc2618a3a8d271d54349495d8bc224e63aa87458e8a16fa322c75d0c89235e09980d100f52056069807a902712e45494761902a204c03d472f8db6106231fc63f01ea1cd432946678e9a199a395c843108a01ea394c13500f510ce2588e7c885710ac2e284328d531aa435a86fc8e3b184418a87068e3739fc37946e78406081c0d346a38eaa1b9a2a4c3f30a91187e2b285a70e361ca22d8c6b50d51147e39f871c8753184418a8ed0834326044c281a10752147a0d0c9850b2206844a1860d0b620c6c30f45b18ed21cfc39789850b220ea44b381a1128618342be839b0b1625dc43884ff040615921d4c9850342250c2be83a90b1618544bb898110e213fc2c882030b621d8c3658737130225241cc83cf077616ac11383d91c4d16c630687290aca0e644a443a987520fcc4aa84a912dd0ea64c0896f094215ac24e8137092e12cc4c281a1128618342be85910b1625dc43884ff07aa080c18d861f0ec21da43b287630e7e1d7c38587370e5e1a8c2d5856505ea0be41d482230b62144a37ac3ef096a122a366c611027212ec24746318d9a1d7c381462d82863bc223ec1431cf109962fa85970c31086e2ba85cf0939068623e88d70426183475d81a104360c0418185c70c2e12c4257895512ce0e6c7748680843711f446b82130c62050c4b381a10c1a3aec2e38617127212841908e771df1068623e88d704261edc2b385690ad6162c4c0887112ee068431b896707361cac09f821b04ca097406380a6843704dc27f81a10b2211f446b82130c1a3aec17d89391d2a1d9410d862d0a5214ac37a895c8e5711f477888d68c6f050c2578e7288fb11f431b847d026e16743068ebb1d7e3b5431686f50e563be42468efd1cfa0fa44aa4ed5864616743068ebb1da93afe75f83230b3a183475d8efd0e5618b476ac7650c3d3afe2508efe88fb3afc4b3847d09423b5477fce7d12aa128c4b74ed588fa128456f8ebf12ce167475d858b10e225dc1cd8ed49df70e3c03d447d9df63aec191859d0c1a187c3b2862d0e561bd475f89671dfa39f44aa83e908f93bf62be858b10e225dc1cd820109fe159277dcebb06461674306861f0eca18b437a8ebf12ce3be623e83e90962255275fc7b50f6e12bc738ce71060639cc14a82971d7d3ace759805c9ce315e410a82171ce13bde32f869b8e9a1a6a34fc6ff0d3d3bd62c886189de71cbc2b2467f8ba60a5414b867f093d3bc6109832506013bbe2e385d308592576249897d07de148c300895c9ddb1d8c3794eeb8c1a187a774c6f50c5a1d941878ebb130a1c1c49c4ee78b36187a383c5f90c3918ce31987069dcb039c0874ee38bca10b2770c46508711636212815e88fb1634245447b88f601dc23e4edf87ea0fdc0134ebb9d76261231bc14312cd117e37986370e6e16aa22cc45f0b96116230dc59d0c1a17e418f861a8a3f147c4b34edd8c1a17d42cb861a9db7141c28581ce9db33a1430c4ec387763b0c36585b91daf18dc39485649dab161c27f860d064a235c49c82011d0a3a5237dc6330df53b263af86f49d7f0e9433fc3a3004d18c619282fc83430b140d0451d8c320f7e1ef86f4834306ec4a481a1041e084c43888d70b22135c75f87690c6219fc28e4ebf8b221834191861e8a3b0c8c0e543058b1608da0d0c94909ae0c1443881a103763afc28e858b1d4114762c08949079e0c1443885910ad614743b086370e6e16ac1338236860b3b244a4421b8eca18b439585830aca080446b86f50ec218dc39b870b0b52086c28883250b5e0c1275fc59109fa141c4bb897d0bea14ac75f4eb99d721d9a769c5090a16009a764c1a11d911b4639f86d09d93135c1e785830b223b242d587370c6e1d8428ec51d0c313b261cc83cf0b22099c13488d7064a098404f83cb1272) (ReplayFast.packedGroup 6 0x17644aa4d779c5638942758d769f9f12fc2658aa89f9b183c3068ac09f971c243a74fc9816602c46b34c69817e02d463441c583b207127e3c41101e93f162ed85dd12ad3f0e38787669f8306540d34fbf846206ca7decb43054a2e52409caa110262a6a7ddceeb13a213e27dcc4af09b93ede2e383029f6b049c0864fb384ce025411d443987ce10e27d8c5851f113ebe32486529f5b0e6c1de44759d6611d27d5c5ed0c393ea63b58f9688eb1bbc23a4fa781ce042a7d2c28505a93e8e1008f6a9f430f344f24f9f8bd217522dbc6fd0df616c43b585b69f3b068c2884f9b872a15427ccc1a50bc214427cbc3210e0d3e5614289388b6f0c6c775861d0aba16dc17c4f93864616747754f91841608ea7c7c267030e0cea7c6c13905ed3e2e1f4848c9f130d342894f0b851e3c2c7564f6581fe3d922b2c3df091d093612685649f0f3c2c1814f858abe122a492c59d12493dc61928f709d2b166c74a4439820a119c21c4f83824a04227c0c5f90dee1bec49c876b0aae3a5275cceb90bf93dfe30085229efb0a3c17f4f7b8bd203fc2174f79820a11a421c4f778a52148a7bac313051a04e417c85630d993dce1008ed69ee3084c7564f6f85b63db638786089ed7028c2cf824a9ed3082c13c823a9ea31ab432880f29e2b01e403a84829dc3028c2cf8f009d870b3c3044e45820a17fc1f38ee09b8b0e74051859f07950bce14682f290ff04ac08642f585ea3c544e242f59d860bd443f89378a9212ac471c56b1cf921fe4ec89d70bda271476182f5137a3d4473e856d0b1612941cd887f131a1b3418d8f4c90ff21fc4e588e3061e3ab417e8937052a06940db8dc491c73914744832511c53d462588ec3934e271425489d713b211b476187011d023d427b3c5e901fe10b27b2c5e9057d3d8e19782fc9ec3085417e4f5f81fe05923acc6330eb13d7603783e29eb70a3c15f4f59824e04227abc64f0c713d26037848285eb271417a85e5134e12a417a89c513ae17944d3846d13b212cc7a44637850e0bda17ac9c509ba12cc31b84a10952269c1f982f513b13d562c586168c6f137425989d91eaa269c1f984ab05eb275c2f684330ad615b42c5849d0c6e272c43f8137131a1764101831b0c3a1d9c3b2870f05de0bd417c8307050624dc07f842d057e118c16c86089eab27644e284b313ae11b47a4cf491d873b0c27a4f498bda12cc3808e811e913d4e10782fc9ea317b47a44f4f8dbe1c3c49c8419053a18227a6c6fb0ed618727a5c20f1d593d2630c859b13353d1e1928f1e9e8b3a04245855b0c313d0e29483590a413d0637d848c9e7f0fcc2144f3d828639c279dc33f06cd3ce61f884289e6f07c40e64f359d92122a799c60d06360a1c31087430ec93cc616c82bc9e5f1bec3994aa3869a2a8a796c08b01493cae073812902113ca62ec852d0c0d3c9e10783029c871a2431d4d439b2e350c0b88e428157022c0554f258c761a2413a4f238a5a1d6e2c2875a9547129c55186809e431d9476486809e3f084c17e4f1d8116029a1eec0d307b91bd6252839b0de93b3e2528ece9e370a1c17c4f19882e3c5e37187129e2b13144cd4f13819202a2788c6d70df13bce23684a309e93b3e1cd848a9d870f344cd4e8d87d239d61ce848a9acb09fc13e807a9547105c36f86f68ec7039c084475f8bb611b4302475d8736123a13bc63b0d1209da3adc34d0a1d1d5610282f88e331c5c38c47538a5a18123a6c6230c511d2e23386048d030e6c34047498c1e3b0a046c04301191d1e3088aa28e830c54746473f8a0239d228bc5010a2d094602382508dcf00b437346f58c1e1bd20e5c59503951cd61888ece8e0f183438346818c1e1a02396c39107b51c8e19b8d6485eb184417a450f89fe143a079c02b01e506a601681a8835700b40d541a7805a069a1a7c02f069d025e0148096820f00f408341c1807e07020e1c03f038506fe01f81be838f00fc0e340f9805603e20e2c03f038903de01580f681eb00ac07a435f80820d7a1aec04106b91876306861c8a33140428c46dd8ebe1b72386c75f0e191c263b1872c801f1cd400746bb8e6a1aea334c7350cd1192639a86488d8b1cd439146878e6a1a1a35ac7350d89189e3a686268ce31d3433846518e9a1942348c6b50d2119ee35a867a8dc71c2437146d38e121b4a32dc7090cb51cf639f8ef28e4f1cfc39e470f8eaa1d4a346c7550d191b7e3aa86de8d7f1d5438746b38d661afa392c6b30e4d1b2635986c88dff1bfc39246b18dfe1ac2344c6ff0d1119ce37f86728cd71bfc33546258eba189235cc75d0d711aae3ae86aa8c471d6c311466d8eb619b22dfc74b0b7d1cce3a485be8e631d1c2df472d8e8216fa2b2c7330ac9190e39885648c831cb42b2405d8c86017231dc64100b918e631d805c8c5318e402e400f8c52003a315c62b001d189e313800e8c4b18940074f0f869a16142ef83bd012a08f40d185129dcf183477342f18c220bc217cc61105f10bce30882f285ef184417b46218c1a1882247c60f091d124e30784928917183c245448d8c1e1232248c60f0921144627f85108a2713fc2894e398a1238e2765c0451d953ad60f58eb49d6f00cc75b4305841e0c12772c0451dc93a960f58ea49e1b07f42a741cd808e07320e7c047039d074602381d083a7011c0e9436b80920daa1b4c04906d1))) (q (ReplayFast.packedGroup 6 0x2d5a57bcaf715fa2bcc596c11f03d20b2c1704b2ba1322d9a22fc5d10b860cd415f43b5950a141c8428ad5156a2b64206858f073612441d683b508bd2a162838a85069a4212542c5350a5a0d3454248258a0e162c2e182770a8e185c28484b106aa17440a8815904623c9c4128b2a94b3141c4b989770a5e25d2412c5c30ba20b0c283850b04320cd413c827d065e073c52c8b2d17662ef45ac8b87104a2ed415282ed127d2cb608c9093166a2cb45c58b2f16a92cd65ce8b57165f036c84e4b2d9f82199433386990d5a0b8418682cb17812cae2e185d10586141c2a3850906aa142c5958b431672143419a827904fa0cbc59881cf166e424c59682cb12692c9e8468bf106ee2fea52ccb831daa2e5222ac2a51f8109de2c585c30c2e142425883550aee427c2838219047608dc0a8809902b2337c2a38277166a2e5c22a8b2f177a2d0c0fa8f5088ab0444090811502322cfc593848308f611541c8844314b12cbe5a08ba516622ce45968b2f20e60dec01f80bd053218f4356830c974b2d047a8807900c601d40fa8ed309062e945db8b9901ae39fc5dd4f518a1606d414c90a31ea2036c06c8b44a147011476980d71ea13a8e32a86b10619337e2bb85070a163a8c0e84b359682141c2858bd917522ecc5ae8b35178a079c05e81f520e6046406d837b053203cc3298eb3007e07445ce42779682174428585c305b2047c15f81b519be0b1403c807503aa3b4c24180d704ee2f645d48b35178a2e745e78e7f817a0dec01f8e7e9d8f194c07a4277823e0b6485190a51d8e402413b50a5861a1ab434d865105c603cc3018b3ea147047c5a08baf17e22d0c5d18c01017a0a84079803f06f23d5a850c0c317f1427e01a80310479427608c90931ea33d44186509b9d66180c34e82e2a1332f642e8850b0b860a6415e830d1f7e1abc5848649212f02dc84ac081012d3f5e2858fd6a12304bc210848284ef2d0428385470246424401f9095167a2d0c597837f0182169413b50958a0e151c1508bd9178a180c20990849d8f2eec5e782a1167d25f6763897ca127424c59a829f1655424e15082a3171542465ce82a11659423e5e584f3179d2e0e0f181dd170542361bf837b17d1422e32886aca11302dc05f8b02a10f18f431c86471fdf193c7f74b41805600bc59c4a5994b22d02826c2b520e52ffe5fd84f318012fe604380a497ef41342d442738b4a09ca5cbcb97175e07645d14b9783ce07745cb4821807e20845d14b3b96762df45bf84e716f52cee59d8bf709d22fe259dc4f309d62ffa52cc50716862cf45978b2d0b4a2cec1e0851514b140ce2bf9032a10b141c5459083950214ac543497b8a5a25ea839c50b20e542068408ac30a6a2b2a840c52d0a5e2b12345c6a10d1541fe2868b76a0fb142c83dc1f7036941e65bb841316f908e60338071019e035411c4273848e09ca83bc38b06a141c60199070904f0e2c8044825970e14345db48218a0e2084412852b104d41d67218270a0e707d40da44d38992134a838c0e501123b4a837c50700ee01d42a541418726402a09ec141027a009a836c5910bda18ba835c4cb097227f2503c9fb097e281a815c5670ada09827f6c12b1fd911560958447070e11fa226c44d08aa17520f7c1ef03a13ade0928eb68363066c0d84f61852a3d82737c5271e6e14826dac5d9205530fe61f8db5044a37aa33fc5d30cfd08562bc8215042e39ba834c3ef09253db67b68766a03b17e4317474fa03a1d3a833c6011e15419628386011f3f0fc47cf50638e9e1822830c71b1de5417e094810c8cff127c1d2867e9dff17dc77f4a3d8c7a28f282ec3990791416e29a8604a0b312ac73e50578b621db43175055817209c404b86450d05414e8148604a0a318bc2ae82f088131a34387893905521024304504f8c0e4136387873aa097180429050498e7a1cc2823cebb0df10ef682183bca08b143c1db90438da61c4a820c29d0e1140fe0fb81b8a07b0e3c1a8503b8b2216041ea85a6a073080c178503784ce16a281ac19b039940ce2c885ed0a6a406c3174f318ed21d9c75d870f0a22181c0d18f30a063173415e501fa03e1da2386c70d0e7138ae7158766a05f14d428890290c0d40b61f88480a05714d428750298e1a1d427cecebb1f39409e14980fb057d409611f823b035a0844013502387e612b47b350218a56143a80fc7270b51407674086189d8b3b1430c501b9d8a169a80cc103159503ae07580e90ba9405e2d0825ca02b0a5410a8302a0270b84808c69f0ca919d63648674a01f19b40df824101491a2601480bb0c5109ce31d868904e53fd67fa8662a01b01d4240500b81aa0f8a804c0cf07c1401e80280f48b9717042e5842ca00b1acc32b500382661202800c07900e20f827ffc3750c793ff62b58579046d3fee2c58ff98bce185a7fbc1fd1f353fd633681c09fa3030c7e84ff381b203d27f8c19f0369192e02c805500b6069c33586550c963fbe0798009012d3fa602c8055001600347f44fed888e042a7f5c647012d3fa604b8faf01e93f9e06d80f486cf11441b34fe581f23f8e33586549fc30b3c0ca81c29fbf021c06180a69fbb16cc2dd8fdb8c5e211c1784fd9841e3c9c1478295047608f47ebc1f303693f562f480ff057e0b0c7e9c1f503653bee01b8efa9fa3021c04e4e2b8e1e181a712c5df0bc2) (q (ReplayFast.packedGroup 6 0x411c2484ad395a60c0a862c5950b5143060b280cd1e0d42fe2f884670c1138460248365004d38262978ad6999f384466784131c1142f675584619d961182818c60f07d21d0a532c5ed0bee299279aceff07de132c79a87649f3b14d42ec857f20d641b413387691f3a08da200c5c120610ffe75d87270a22088c2d443a5874604f424c849b08020e9401343a387fe0e8c24b50bb851e3c9a7b5c57f0a6a3aec3938db50756169a126c39d049a3daa85bc20f046d42d629a90b39c5641b2835c5910afe41b429a901ea0af162c44d504f8a5a17f281cc5e10a6a3f0281ac5950b3a2a3280ed04f0b513fa62c385e10a6a3f048148f989fcb14d418f8fc11fbb3f0c8364fc98a5617f27e3c287060e40e2118c53504613f0616d85f30c0d2d7608c8b5c8e930e6c3a44d178c1a345a158c5c71ea504b609682b09f0318347c043a98bf20ea2503d06b140d3efe2ab8fdc887317fc21c4aa38bbe2a8a178c28d05e13d262c8901c9e53046c7f24815808a205259fc11b167d11560eb84549dc3046407a4eb5898e3e5a752c5ef1e513a662628ee0993304ac64c4c1d83ee30725bac1f516e9337e0928cde966f07dc59b451b83e2146a74ac1d71f8108e62b482389b6b15fc6da40938ad2024a1b3c38506cd37160f98fbe9a5302d47e44c69818231a2693c4d71d291cfe2fa873e8a2f17d428b425183da094239ac6110e6934960f590349a47066c75a4d21806a3a921d4c31520ae0ea2178c203062a0bc268bc5011d0a3b72687c293216d2cb608e8b2c9a07133c6e24cf98b0229da394c1f90e5133be1a8801f01393266224810a98bf0df40608628983b0e3c2a6464b8c0214922c6c0c91e390f6e06d811d1f8d00262c68d2106ee34941b683db0b1a34841b78d2306f2349c1b6864b001232640978481087e34a41bb90bb1a49192e62f8cef0b1a34841bc8d2706de348c1b6848308f601bc099843f217e33e2004c58d1a420dbc69183791a4e0dec69583771a4a0db4004803503ee192c2408e99087e42f2325c58d1a4201bc7a440098806002468141419fd2192a004c58d1a420dec69583771a4a00240a08d0e8013345c60e858d1a42016402a834900113f9615180f89a2f163469083771a4a033c68b4c5f9fca1634690837718be34927f2c58d1a423d261bb8d171a4916368598d2306e234942c680d31a2f0db41f1458d9a2e3d248598d2306e6349c20f858c9e930db41ab4d17a166348c1ba8d2b06e234941b98d2700b2016c7a48403084a32648628d03218e07f40f881fb1a2e341468782a3032a42d460e8089218208647f28fc0a18f42cc69183751a560db42a850c5a166348c1ba8d2b06da430e0fb85509e9342cc69183711a4a0dcc693836d1e920f6a860c0cf013903560fd80d498bf034c0648cf902d2317a85fcd2902ee3c7462f50bd9a5242ee06980c919f205dc62f50b9867e0d4285bc291004d42d6112864aa1670cfc1b68350a16300940d94815824e2052857c13f02763b4a856c0c7011942ae1cc83b684c70e141b4425b84c615cc12d50a99ea6162c2e38616a14f3ab42f38ad2a14b1db477550218afe408272cc0c51e3932466488e61078639627f9c1131fe5428e29682e2a13b0f041ae5099870e01ea849c6c900b94236073815aa10b032405350798d3e0b8a11fc133090508d611a856d047d2d061af8b41069d146e28d81d0a023056411d4fff8d820d7c21a810c9fdf0cfc1c1835286bb0dc41ae4f5183fa01ea79dc4ad1dab0fcc24e4e93818a029a73fc391201139de32e818c99bf038c0854bc183ee3a625dac0411ffd0046008801300f50ade15b82af0ba92ece3228fee974b046c150844f173b404407c4b9787220f725c1c34106a1002602d82251fd206a433386690c8e194c04b800901e92dd615781b4857307f42a642b182020ac415c85d496bf04647f34b5d8056063432e865f0c9e18f400180f4836307ac0d8463f805618fa5aac12b1f4d2d4e01880cb00f52d0635c86c286870d0c1aa4b3f81b60a8c0794b37871e154259ac63b0d3e0b82597c02503692cb607a8e7708e52cae0738eca9653075c0ca81aa96430e0c79d40d581aa3a4a582c43716a12bde58184f31609209660084e91805117e0458ed2812715dc04943b5a1262e1c5d982a516610ad60588b2084ef0db48048b26812708f47eb823a80af162c2e186170a1212c41aa809304ee2ddc02b815915de0eb41ec8b7a80af024c13b8b730b16170c30b84b1095e2ca415a805705320a941508b6920e62dba15ac50906aa2ddc25085770a0e04dc0a8823b15de099c2a38b81075a2dec8058a85076a0e4483c8a7f046314bc53e4057812609dc28380570a8e2e0202bc27702b6024c5948b5301b6162c2e186170a1212c41aa8b7716e6174410c830d150a1ab43578a590ca21a1c16182bf01e608c466f832d00ae01445b68b6b16ea091413842778b16170c30b857702ae0ce411d41cf8542046c07940938b16170c30b850909620d542bb909f0a0e142c10c82770a8e209411e81f31fae117c0a782b501f62bdc5ec8b5d178a2bec5d9802f06f602dc84b811f03d2191c31e803f00722e740498253039d2bde2c58577104a08f413b8fd70b86185c0f9845f056a053c14c85070a8e142c10c8b2b04f20cbc18681cf0d5a1abc34d864915ee425c5ac8b5f165a) (ReplayFast.packedGroup 6 0x42ca204c5910b36293a16fc2df08122b3a367c3e70e65102686f82df881227142c882df136e17b428e8467899a265a204c2c9062a102416f84670c97133c1ec84dd21e2290a233c5ed0bb61bf2204c5db059217b416f8aab158a102445b858b07d20a3430884ff0e121c2c8188765062a43cc317440987d20a342ed86110bda13fc384870b12721b3c352858705e20d347d882291f59101e76b906c85bf0b7c4e182df138a0b24880829b8a6a15fc2f685db21da0a6c14189330bce3cc2202c2db062a0a342f6861120a23efc20442df85be0b6c16483150bb610142df87690ece3aec38787d30536439c5614405895e0b24146831505be1f5418384670b160b6c2f686110bb6100c423906d053642cc3b385290d261c3c16990bf0c1244bc0dd8a9b1272192c20384051fde38ca423cac509fe0b6c2f686110bb6293c26b8f970b360e643b487671e66443c38790ee8fab0b6c18a828d0bda18448a042df85920c5414682df0a311f4e5628f2315951d2e2f38315051a17b425791190c2e119c2b586d98406145a2dfd06d1dba2b2a28cc96d06ba25aa16fc2c9062a0a3416f911908cd0b7e2f382c9062a0a342f686110bb6080c25786170ad6145c1f283f905be16fc3a185b10eca0be489b871c8a2f0c541468497093a12cc09b88470c39119e45b88b506bb43b483642df880611ec27f8be108ce2a6a16ec3cf13c10b264c480a394320c8450c860d131217cc3ea87d30bb6285483685910ed21d9c28f87270e1e1b6421a80a31426140429790e70a32145c30282df05ba0b2449c83eb0b0216a42d383cf18be1b041ae46d98e1e27f43a585351421028e83687670d4626242f9843913fa45144f088ed09ae028c1cc83cf0db110e626a8438a28b16843b487270dae164430089e109ae0f3c2c08f438732169c7a183c8a28714042978f028b3f08142cf460b859e182a8a0d051177e102289fc2030e8d414e29a90531b6944f630882031c0f0e647034f238bb63c8a423c84705f11bf626886fc9d2306f428c46fd86260a3430883e902721bf424985630abe3a443a346fd86260a3409c86fca27717b477a510387be3bfa785c5e71e153e1630786190ece3e143b24f038bb60f9c88146778cee3c0a89cc269175d44de09b84b309351c460d28f990e220ab2345c2870406069417b868b055944d618d8fc69fb70c642ce82051fb51cbe2ed83e708ce1c2439748d18a6a15fc2c8876905361c9c43488d104d216a214dc5350afe17b42ed829aa26709a4835429b8ed21d9c8768ebb0e1e144414d8606a2631674824c4d10a393b3614d8510890f18348248939090e3b32879c59d123209e410582370b0a43ca897ca4d07b20f3c5ee512d92721bdc24550ed8a6a13fc2f6860d0bb61da43b38ebb0e1e43b449c5101863641b278bc60d0a02165c82447338be2176c88043bd8b020e6c1f490c71e2e0ef409b8732a1bf294c86f8ac8a2570bdc894c6a10e15440627f853522013b5e3b282ef1f8d167e2cf83991dad449e2b9823a8e7f14b439f4f7387363dca892c2790675448e29a8ac2a24315fc39e511f82be05940448144a23b05140ad511b8b86348415e5119895e3fea88bc03500660b0a88ac2d9069a176c35f86df1f121d6c0d18603057603c420e4d178b2e345a889cf210c3944463008f86a21f1b4475d84ff0b0a352c787451d8a3a1a02886c6fb0d013e1649c8ec91f09442e2ce862e9ceb0f7c73a50518d4a1d9c8284fbf8ac23efa267c4cf09ae134452144cf955e133c5295109871a120a883c1431ef9333e09c8ccea1a30f442c990d09cdf38447375105917e14b446250f5894643d2881c5f122033f2c3a550ff871a0d5a747ce8f21551bce25486f2a1fb099c2d650fb895211b42ed90e50a6a43e475d85b50eae181221dc43b08f51bce1e684b70de61a0287cc5db069a3c6487250f784ce068c182471b8e361a0287ac4b71d192a8e1f48aa2889b1b441db40ef80923c2422680ee8aeb15d42ea50f383463e22878c3cf1c7d0576018803302b943be2028608a1db18142038db4881317cc1428408a1d722c455d81bd0395092e0b681690916158c12545198b1e14bc2f78518a1d300ac017841aa1cf14bc2f786068e6703c404a815a8b470d342ef84ff0736129c2c08ebb0da21cf43ad85a3076d105e20b86e38dc61cca7d6c4a71f591d2e2ed874aa17f176c85f50e5869a36d23a5c5f10e950ef61a683bd1b69438e2bf85350b4d3c5e2ed834d1b6a3c5c20d50e1879e169a86fc5930a6a15fc1a683cf21bb36d4386c70d0b4d436e04a80f102c53dde1f481390dfa333a5fbc57f0a6a2fdc81c42499d7a1c9c12485a903763dda866c66b0c55352e0ff873c8dfb184437b86fd127216c42b082f88813176c2044ccf894e4332208c4111a96333a127c4a70736093a86cc56b0af208f286bc035006208d286ac34d2195432625390c89f2b17cc7ca50d3819a0272127c24f2199381e2c4873c9aa306b411e4411999e104420a8e069a9733242078ccc99ef352c6b8817d19ed31c66a8816918e119fe2678680842b085433f8302a1a31c9c2d550c98bbe0d3486490cd87d24332867cebb0da23c3a817c57f205d43361cd8490a19715fc29a90cb1b69431e25390c6a1971c342d450c9a08e144a1a0c34106a9431e2ef857f0a6a0fa41a6839b0a1e)))) (q (q (ReplayFast.packedGroup 6 0x1da43b387650ed63aec39386930e1e0bbc31982f304122fdc45a885f07aa169c2d585290a8214bc45e81bb061a21ac35790230d0e118c138818b09f506ee2f982db0bba18241698469037616fc45242098be60fcc28b8203040a0c5414686d910c222fc2ec820710de0c3407f90230d5a10c42318667068e1814289853d0dcd081e45f85d90be60b6c7e0860905a614a48828469037616fc4534197895e0c5414681970b2241b417887690ece1a8c103813704120b542b5857d0b16127424d8a4f07ca0fe425983a913fa17cc7bc8a6285ab04dc83687670e1e1a4c3b486d70b2212bc2f98ff917561f5475782db207228cc25988d105a9082618a906d0ed618cc178846d098e1cca103c31520da1d9417787670e1e1a4c25785f3051a0be439a81ff0406081c527858b22323e7430b87d5120617042eb82db1f820b4c294823103761462103c28d062a41b43b282ef05f2080c10382090ac20bcc39a87670e1e1a4c2f986110bb611b41ae89390c0a18241f683eb0a8214bc16d830d0d5a19c40e082d7007a189c3bf91190f5d065e25785f3051a184448b819714fe13fc2ec84c70e3a1da43b386d70e1e24e41f2843b093212742b583971ff228d426f89530b363a641e683c905b63f0448283591d4a14a40ae81028877245c263871d0eca0bbc3b3870f14fe12bc18a828d026e0be439a81ff0406241482b889b04f23fe411b823b12a60b147ef82db1d363a9480c4197922e12bc18a85f3051a18442ed846d032e04dc10d86fd0ad6127424d85c507ca174c259843b0e3a1d9c62f893901e22f84198815e8dfb11b42ed84af062a17cc7fc86170b8a1264259871d0ece1c3c30482db09521bf20cbc46d0bb612bc18a85f3051a1844423856b0b16352c2ae82030c5e1e2445f87850ece3dbc0cb4d4b862a0a3430882f90e82145c35285570e89211e23685db095e0c542f98ff9108e07fc2ae8563040618bc3b487671d761b44387860905b625d443784a91e1d211e18a828d108e0be25d5d06d0ece1c3c2f98ff90c2e1f542eb82db207218242348a6285e30c54836876505de1da42c88611014629cc67c8bab05bf176416f82f098bf1b7c2ed846d095210625fbcdb515960d1c2318428975741b43b48ebb0b2229cc67c889709fe40cc6da858b074e352c7ce4acb8bb2416a3eac74b12a11cce2548aca8dfb1bf44a387330ed50ea610182f1075216c42c8876d0faa29da565c3d509e9293e3a5889893fb176416f49e1871a10c2372c59b0dca27f44f0876893fb1b942668e7493c316e489e49b7868e10c248cc5d90b0a144248bc0a314ed242e105823691a305e4780485d88d213d2423c5b10eda1f56263871c8fa7156c24947c189723b3a3cdc1951fea06aa3a5c3d5206512462dc84908e6718cc2aac4c30aa91bf6836862f0b36251a372c59b099a18822dfc6010a331684291419789fe176c3b487670eca3aec49c82ef0eb63ec41f683eb05f214f40cb81a704124332243c62f0b36291a20bc4ff069a105a1dec2691f450a6e2cd89e4849f028c4e480a3049e0c3c4e2906d0536270a164c2db1f4905762d0904a81470574564824f01460574418882f0c962abc56784a706620ef20aec5f302ba0b24127415d8146093c187840302ba2aac83687691d764394554415d895e0cc40ae42c9861e211a0aec14302ba39c416481610026017c85d809c8593050c0ae815f1ce2005424340a3859217cc127830f0bb6028c14685bf0a311b3e0808075036916fe16480a30be6176c37e828d049e0c3c555906d21da2aa228ccf77155d10e62ed834d20a50b26164828d087217cc127830f0bb60c9c10582790b16446473d82371fbe0b1474d85bf21be3e7428c8ac305b61cca2dfc24f061e2b3c3e9868f0b7d10e61648611051a1d2c3728439153e1b3c5644439849e0c3c83690ed0ece1a8c21c8a9a8dcb1d2c14686110be6176c567879b153a0f9421c8ac50dca13fc3a1474b87f21e6c86f83f90f360a34127830f20da43b445a874b080e14623cdcacf116e1d2c4b6830708091b6656786d9116d119e29a90dc87ff135c52742df8a6a0ffa127c24f05be26dc4e48467049e27242f682df136e27142c8851c85bf093c16f87c30f82192e2578f3c8abf0e2c1f0448780c2040217fc2e50365093e243824f05be0ac42c5861709422b3c73c814302962abc1de8ac8849f121c45d824f12e22b3c17f891d0b2a09a45fb8ac885ff0b7c5678ef1026e050c55790c71591093e24382df1ee224742f38acf0b2a0a3c17f81371e9622ec13485831d5a07fc8539107029e2abc7ad860f049e0c7419a8baa891b3b241f484910abe40c2243c9e107d2192c16f8f610be6176c24384a111a2123473c830105fe07fc2b982170506173414b87d5063e1e6c48c885d073616242c88f351e2e242c73789168fab17cc423448d87d204dc24682850fa9234632589e1090e128416f83e90bb63bc47a3813705061f5626887d4891b25b42c89048890f0b7c1f4860d0be6176c8548adf026e0c84268861d0ece1d94764848d0926158c2a9855b0abe121c7ca828312da25ac78f88d093c3192c16f85db13c212bc4b08aab05b617cc19090b5155127868548adf0286265e554896115563fa4455464b85be17cc88383210c96211e26891128c970c843258aaa8fab3e0424647338a5e) (q (ReplayFast.packedGroup 6 0x271a78bc4a10eb93c4656385df159a164430684ff0c5e1d9c49c828d138d0826568858b1cfa29e4416882b07d22ab4104864b142d082652885b5159a164410487691e2108265668f170b72183475d81bb1172162c563857f04121cf448d81ff04f208dc0d187849e2f0fa455685bd07ca158c1cb8497093a3c5c09b831b05f13c5e25985b50b621db430c4f118636135c3104f0f9cea2b442328aa69e07179c01a803305813a3e2f3828f222e419a25ec4c90979189e6908527148a148a027c6510c4e013c07946d989fe1b623adc34b0a76143a2cfc4ff0b3e1cdc2c98e8e8d5f16143ad84a90d5d167e308859e9def028c4e04ed793b2028c5154ebf898a292a4efc5ed1d7d26564ca819713bd3afe7ee8aca9d5f13445344e9b93de065c4d14e8f8a6a4382115c22d017208aa511ceed1e890f7e1ef8a229ceb11b41274e739ed63cd2738c11f031a3bdc1704e3387320b7a715c5910b3a24126f4c5ed22763f0c5654dbb898e3e4a357d0430d5d352e1128de89a07271c6938a5098bf239418a88f297fb04dc1cb849c97c304dc86d46d9869a161425486d897570fa41a684a708351b661e686d888c317142e0846108ad2dd62668a50949f15fc251834d07361a041ea8ebe944b1644775467f944a19fa522c389218529060a3833a944f09041934a259e22340a511c59b099a1862509c31b0642263a4f9c5ed1c5644ea4bac9cf0146288247dc5930b2a23ea118c2312105222e5098a2712ea222c4f984a9144a11b45118a35a2760f547454a1b8d02411c3c2488b94361c144454a1b9446284c2c183d51436289451385ed0a6a131c2c8901b1de928ce38187011d923a043e085b50c3927f67d78ff293c7022c0a24975944e135c4f1495189ae3b9a4a3c3931ea124ae25f85f71de9245e2f68618921717e4468c4b90a3922f625881608e3306946dd45fd8e3217f2453c60f0dea0fbc79745e981fe17a47ad48a59482425a430c42b10bf0fd41a8484781b218fa3eac39b0e791e6e0eb879a8f5f174488d47898bbe3e223c2c5df1f611d6e2ef875a8eff161c7cc419f833e2dd2318c4af02860c0c2e386311ce51d1e2ec8f308e8b17747a7456185ca158239ac27912151cce1cd84a507751cbe1dd904312310a9e2c38f99034a0a9a382c4b10dfb162c73e46f38a5a2b6a372c5850d5d15860fb82ba8a7b04dc0ad40a38dca028a20bc52f0a5a25d2051c1970ac2105c1f38aa5014611b42f984391541105e2b0840308f6028c0cb85f3051a184429e841708da13fc5fe84af15b62adc37e83d5096a418220bc611051a17cc0cb8561014614f423685db0e863c0c39787510a5203c430482d905b6105c37985db12721bdc25786fd8dea2ada379cadb12f2450c7fc85e71ff60aec15f8ad70ace34842e685228a7b2a942ed846d0a7a2a82373c31305f11b9625480a28d5f0d3435746dd8a5a3c8c814875e8db30e6474746af879a42aa318c56b0c2d158618986310ac212bc05181970be60f64254846d0d5e295c1ea8593098a13d472f8e651c7a1c1422183310dae34f46c6816f1e011abe23684388c63028c236819714ba2b6c26283cd09520d342c284f50c6242aa338c7351255199e2c983d10b4d1586051846d032e17cc2b08abf08722ada2b0c0a3032e17cc146861109460fa423684170a931bcc52b44178bb6105a29ec4ff1f962b2a28cc59307a2438a28bc8e30a9112662dc8ece890f0f442d5443b87aa16042d5441d8b22169a1a9c38b06a5081e30883e50b72081c39e4405844e41521f6c59b1c0d081e2b1820687d70f3482e43a9826e0582179d06d0ece1c3c81984ed15950bc62c88f6a85bf13fc2c28208840f0e5c28b4197862a065c103906d0eca3b241788611051a17cc103831520da1d9c3b48ebb05be179425883a90866162c17988b487531c3c1f542f3862a081c836876505de065c146913e85bf065c16f8315040e41b43b28ec905e30e6c25286cc85bf0bc410342d3880e2542103c19705be12e438e876505de3b243b3870f0d261da416984330b1615f425885e5062a17cc146839b094a3b3c24783e50b7204dc10483a905e62184103886e85e73f1c372894685bf0b4c219858b0afa065c18a828d0c222b1445b84ff04060e6c3a386a708121cf2169c197122e12e438e876505de3b242528f74841318442ce82050e79065e0cb83150be60a3430882df041241b43b487671d761c3c16985e5096210cc2c582f307d713fc2ec874517ed0bce836876505de22b4101840705f2258c09b80ff0752057c2e98337057d0b4e18a906d0ed618cc1ea903314d611b425482d309e908260cb83150be60a3430882f30bca12c4219858b156622bc27f85d9040608243b3876512720bbc1f282f9026e0ea47e38964875303fc7b38431071a057c0b1819119dd0bce17983a9032e29b21d4c58505be065c2f9846d09520fac1d4876704110fae1a685850bb217cc16d84050c121d5c3a88ebb0dba3e24152841c87531c3c2ec8a6d12ca11b488a860885e7065c55942df832e0c54179859120da1da43b282ef075210cc2be858b15520b7c45543a9832e028c53442f3832e2aaa16ac5dd1f810b4e2618a4484130c5424341bb8c22080c2c1873c832f12bc18a85f3051a065c2f2843307e615ac2be858b0a92127428b84b3026e157410282030e3a) (ReplayFast.packedGroup 6 0x1e9e4e782ed0ba2170c15e87a68de73a143ae830f05da15bc2bb850700ae220c4ec86f3175e09a4473825d1d2e2b923d3cee912751d763ae82ed0ba215a4283850b0b86015c44186f30a8e27245f2832f06621e9c30b88c917b22ebc5c081b3057e089c03c9091161240245ff41d18a0e142c0f681d095c73c0c3dc4a4181f201041ba8f5693cb00cc285850901160394013497f8a0e142c0f881d08ebb1d7446447a785da1e9a464c2ed0a0e142c02b81b70a8e1bcc3d3cbe5065e2b923aec97f11920bb42e885c3057a1e9c10dc50b0b860bb42e882bd00ae06cc03c875d13ae086c28385c305da174415e8e97057e3c0c2b785770a122b4481388f51da6097c12e808b0eda0da45718a4102ce0cc44f24a41968e2d4428a8b4c8437170c17685d1057a015c4eb85071d2e0afc781856f0aee0bac10d80e51da6022c12f83271481086e17685d10b860afc3b682ed0b86174415e850b00ae06cc03c875d05da141c2e185d1057a3a5c5718139057e3c0c07f8b450146086c56e4b458ad2170c53884af0c2d086e1768ae30272028c560850906a2086c427815513ca059c1a68b4a95c72d5c5a282cf16b11e9e2838e970ade15dc285806300861e9c0d9827904bd25fe4648507124e0bb42e885c300ae3d1c44586f315c625fc05182bf01fe2a225c3c1a5170d39c62bb85d11ec52326283850b0482074c02b86f30a8e2e8c5f281bd065e232489c8ae092ff141c56b88c91ce225fa5bcc52d12590bb637982ec96d70c4444581bd11e90bb62e88577065a0bf42b7833503de09747428ba317b22ebc5f2824511ea239c17682d116ce3cac5a849e596d62de2379c9e50a0e12243798ae09e2f0dd41b98c0096d72dac28a8b809e230dec1c08bea9dfb2e345948b9e83df141c28581ee909f141c28483688f9f1f3c42781bd0f4d2b365668b80938f2b6c4e3898295a315dc2e88ad09d0b141c2a34e718efe44a47e34e5b872a38260fd82f893af142c4eb4db995fe0ebc5f44d0396da088c5b94bf396a2059c5b34bc195de2db41128b6895cb15a42bb823715ca2eba5bac347085d2b962e185d1057a2ef45ca8bd9053e088c4394ad98a0e1424223836a95a342bc1814acda0fe2da2563d08f16e52af62e88f030aee15a428585c3057a409c3ae8ed3013208ea556c5d10b860afa10dc50b0a12086a545c0bd1ce129e65f98be7075a2c0252dc5690b86055c30b4a2988522a0a4f2c50713c9086e09e821a942f12d455b49e593ca14d42958ae293cb141c7048adc93af07cc0d949c7834a2332452cb7715fe2d8405b81191149117e073845e92df25bc1034981951a2a3c29a8a8292df093c53d4929849e081a48dc5ed0972128c2ed8e751446418a48bce750c11232e7328c930786396a3a9c5ef0ea522e62cd891690a705bc6c283c31b1920b601a8bc08dbb17bc36e47e790ae21543254215842a20b21ffc7e90fce009a10ac215098e0ffa10ac4b310ae215410a48518b9a42f2416ca2b09ae27923c4c2cf03851db60718f828e3b012484c46a586420c8c472449f8976131c5604489891228a424f8abd10a621443528fb91e791a962448a29093e2af44298851042b050c10a448995ca081c56c84c70636296c24487690da21a9454586e589521b92352c769093e2af4572861120b2162c56c88cb09fe080c352457582523e9a24fc20715ca12e42ba84b115161a0437d876b093d15d61038ae509722b642ba88cb0e0a2a2c790820715ca12e424fc49f091115d61038ae5097215d4514876d0e3a275a3b6c4ff0aea28a41018ae50c1e1da4352c3ed14b515d6572849f15b2161c2ba89290b3a080456c84ff040e2b9425c860f07363a1424445759ee22b6410c8981034a0c94572849f040e3d840db84a51b7115362c5820f1f6e185a24fc32113ad12267738a5a841315d424f42078a9a2ab4104896f2232081c45c4209905a08242c28ac68413122450b854d155a12bc35288b90e0a29e41048ad11e3e3c42352c54d155a12bc2448a171f8e1a9c3528ebb0d1a2b1c2448a17060e0a1c2a68aad0bc206943c48513055a29e41a380f10bca3bf22a6cad10a9a29e448d86fb16ea1a022a6cad10912285c3088acd0736164438288b904062b1c1df876914a2271a1dfc4ff22410ee61df855307710be6283854c840f081c2d8876d1a062b42103c9c70912285c101828d06260be456681370b022b4425785f90c6a16447fc87690ad6081c24e8f1107e629e2528c3151e91246e5688acd0ed620b431a85b312362b3456885910912285c308858114a2190a48dc7130912285c0ff82050406246c45c82790b161c1411b8a7903461e145634a5187322942244c48915a120ae0fe82e88ebb07dc0d9448989123bc448d8d030ed23af441588b9105a2b341de8a50891312240a18aac89132b442688ac71e663c8c4b785e1105a3c5c3b3882b1172161c27f860f064a271c48d85f9050a3a1c49c84890eb93c8e791832d0bd229e2799c485105a294426e83d921e22b323aec82d1e2e1d9476481370eb93c5e7738a508fa73a0477683ef09961f4c77f482d95a20c844e3482b905a20ac78b864b15593c5e4e38ad10bf23c5c192891b22621c1453c4f1795a213444e3820f1ea60c042e381370b16185c78b86fb1f513cc604480269e5f3d342474f239ee2246c8988f1f8bf2))) (q (ReplayFast.packedGroup 6 0x6d6015809317d2037c0558bb702363acc020884f17cd037e1b6837d06e21e9c5f54093815606d40498b6101b602ac5db80df023600ac28480dd01e6194c0f78b7703a22eb405e816d02ce05a45f78b4b16360d9c06480a717ce006c02081091d963acc8378f1683a302ac078875d01262d8406d8bb70236037407986550d3e194c33480df0a0e0b8c74281d117e23bf411cc53512f507be19c8bad03de2e340498b6101b602ac5db811b01ba03cc32a869f0ca619a406f823904ea088c5e242758a0e21ac4368e9504ea2e7c4bf8bf0847307bc11c427581562edc08d90a283df024c5b080db01562edc08d80dd01e6195434f80f10eba0b145d68b9f089e0b2c1988bda827b020405c809681bb02ac0fc8bb6812702ac5db81f901ba2ddc05580f10b9e174428585090b8609d457f81ef171a0b045e2809304521dd43b8814b027a2fb42188867094e21920f7c275015603c42bb85690a161d740f7823b036d09d606e814916ed037606e80b1065503760558bb701be03740fcc2a11789037e28381d503d2153c5f840dd81562edc08d80dd04ea2f6c0c680df0d5a1a140fc832f171a2eb45e28223061908e62bb8569046d07e605580f10a161d745d681ef036e0b1410c8239173e09c412082471e5a2c6a0f7c0ab036b03c455640df81562edc08d869b0ca20b8c07980f908da03645f58b2b169503760558bb715ce13f432f81ef171a037c14c80dc81bf02ac5db80f10eba2eb40f2811b0056141c285850920fa06d45f88079176a0ae206ec0ab176e03c427e8ae703de2e343ae8bad03ca197c34d865d0c9e046c01580f301f20b8c170800301b2037c06e85f30bb618f45a5874308e21ebc3a8860483df197c34d865d0cca193c08d802b03c20a8c79480f305c60b84001800d01be03742f985db0c7a069c0d587090b0e1c2c3ad40ab815607bc0fc8b77065a2f6c13ac175065507e60fc8bad03de02ac13a864502922f1457f82270172025c03f832b8b1a2c6a0fcc1ef04ea193c28581f915fe00c40448dc5171a2f14152814916ee046407980d701b23b4c0228b4a83f309d4322832b03f22c6c03f80970432275c1b48b8c83f30cac0fc8275157a2e341998b7702322ecc1b4c22917890cae05b836883f30a64839832a83eb095479641ef83ea2ddc13a864516c207bc57f81f906662eb20fcc0b9124e42520facb6102321a0a0f7cb6103de07e45d681f50d072f1406d82750c9e03cc14c82a520e62e320fac1310156033c01882750cca04740898beb16960e4474e8815173e07d45c68bc5044611520fcc0ab0062036c13a864f03f21a0c079811d02262fac5a5839110291a0e2858dc506572e341528bc483df2ddc5b08fdf02d22c6a055c2750cca00ac0f78b9f007e23243418bad03b2296c5bb811915ca09041238b1b214202ac52d81ef173e1a0c5d681d9007e0cac0158aff124e2292055c683175a07bc5cf802b007e09d433288c903b2296c5bb811915ca091c58d824101552b965f48b1306563c9252dc683175a09d433281ef173e23243228ae514b62bfa572c095124e42545b08db902962fb2493c50b043208947e98b8c8d0709d433281ef173e2324322868316362b9457f807f012e08644eb892717192b962858dc5171a07bc5cf82750cca193c5e282a508aa0864869808916c2036c079811906d11a0e13a866503de2e7c4648abd0d052b6615280f2957b010c0fc82750c8a142c01a90730366371414c821915fe2ecc84a811316c2117c5a5468384ea19940f78b9f171a1a0c57f8927978a08a422a46839fa21a0c5e248c997d2142c06080b501762eb458d8aff1b8a3f445e28b8d0d07086422a432b86da0caa13ac1ef04e90da61998b7685730da45f34275973e09d45a58113157a00fc01582b900e602b431c832b0192034c493432b8a0e1a0a15cc275169615bc2bb833505722c6c4648bdb04ba05ec7968b60857306044648bda84eb09d45ed82b906522eb215cc27517b60ae405e832a85732e7c0ec827517b62e7c01f802b0a0e2b6431c836d0f5e0ae45f84ad982320cae1958b768d070ae45934275973e2b645cf8683066a2eb40ec8ae517d2030413a8b138a0e16942a38bf095cb2e7c19a8bad03b200fc01585071e1a2fc43d78b130c7202f45724b1382322b9619b8b7695b3091419a8bac957b07747428bf0919323241958927963605bc5bb48c986562ddc0b38f1d16c11f3e01f81dd0c711ebe1b68f1106ea1e9e56c8be68ebb17442e182bf1fad1bce0ed82cf037d0bb605880bd1625086e296852b0911074e3ae86f305da074c18785770ad20c4c18e88f504361e9c13c82368f4f1d740e982ed0de60c4c4a288c905b628b2176c75d061e15dc2e882fc843715bc2bb85071d2e3f5c12e41d38f5e141c28581d30eba1bcc17682cb059a2d1c02287a70436249a3d3c6f3063a1d72176cae505da015c4eb42ed8f5e141c2bb875d061e3ab4379850b03a60bb45cc8b6b1246249c3e78b790f4d1f3e28387af0a16074c1768b990f9e2af2572c2ed0ba2170c15e47af8eba0c3c176856f0aee174428385c30f5e097474b82bc8f5f1d7418782ed04f21eba464c89114420bb428581b7170e25123d7c56f0aee17442e187af057a275c12e47a7977a0b2c5d146f385da17442e186f300ae220c4eb8e71057a1e9c4c883071275) (q (ReplayFast.packedGroup 6 0x12c3c8804b0f3e15fc2c885e1006600c401a806b00da18b43b7823504ce1e8c2a8840d0bda14d480e8053853e014a316c04b0f3e0694206c04b0f3e15fc2f084ff0c1a00cc01a803700d601b43d185510bda14d4817851119763704385840d2081181602585ed0f450ca62f38d6e84a7179c77c420b8ed21c9c20e41958b2216a20a1c03d04a5012e0a18067006600c401a803700da0654105834d009618143c587c90c5a3dc43ed848905760c54194892907c60f5462182291b7d0ca60188035006e36bc70d8c3b0652352a316c34d00d200cc01a803700d60ba434187b48c0b012c0ca834d00d200cc01a803700d618143bb80a30ef23dc4174877105b633243318daa8c0b06540a186050c591a0e0d28dab196e0a846d7462d869a00c401b806b00da154431687c68c0b06541a68143006200dc035806d014618147b887d90aa218b62c885350d0518160ca834d028601a4018803700d601b4174862d0aa21ecc30285910d07435462382271c4518b601a803705b61a0a105c195028601a4033806b00da20f4105862d106e24a473a8761095212e451a4683834a36aa33bc031006a00dc6d58c35044a377a0cac19502861ff43df81970fa23dc43d687f700961df47f487f88cc70a946fd46058f6214d43d945ad8efe40a416a45558aaa274445c450989861faa246c5b51de9117e25c913a832b17940ca4411898622e20a1c85900d601b42a888550822050c14c885900d200cc01a806b0f9a0ba416d8dad08ab334c1528dfe828701ac036855108be050c42c88430bb221542c0841100ce00c422a87571d761c9c48c882f07c6012c1ea8c4b0f1e08942d6445f90b217cc3e644558f72179c01980370c0a181c23182d9085e174c571441180d2019c035806d0a6a1caa1b4c3b3189506560348033006e01b41b483f103290da6019803704c50bb627f895c856b089c6d24263896210c20cac481096210aa0bfc17f02f233fa0becc6d02fa31720a1c1430329095608f8ccc84a308a43b8420b8f8a028c3eb41438f9a21644008f710f720b6c035806905d200cc01b806d0286120c208414390023bc40a1881d026e21642ed8f710f9a1ee416d82850be6128424681d18ea2245a0cac7cd1002216405187dc809f1dfc1838676809b0d34205404b8416162c84f400789a2135c3f04005870642e2001c04b000e00140018001009a0a940278fea81bf3f8c59f40ab848e09c2029c2a319ad014605b80b100a24224574805315d616341b44053816e0144176908906d62c240588ae903a22bcc1318b010a2a02ac021845f00a502ae0068507006a20cc2868af080a702dc0288aed00a202dc17680b115d24224029816b15f9014e12a8f1280a30bb405f80ad01560ad4021808703a22f2c5d0805100a62d8c32f816b17bd014e2858dc5171e41c459e845504320272028c0bf0156142c1768dc5171e0ad40e88ba1032a010c01880871da6035c0288053015a198c334865301be2d3c8078251059e2f7c1948bb881bf2f2c01880df15b22cf2128c053015a0b4480740ab8a160bb405885071fbe14241288b190d0602ac0b58b0c8d072c640b88b0a8a1302c47ef8e7f04c62c7400682ed06d62c942858dc5161e14345888515066a2c8c5928507162a180c56a4055832a015402986730cd61bfc0e18b2905b61512131c5070a12098a32fc25501490dae1c98e0885db0dac7ef82ec8c8b02f40c644d389a63fca31ec3711d65153e1ba8eb289fb03e4269c64f1ced07d606381f488ef035c085447181b618fa0fec1fd1df5119e28385350a5e20d206fc04501bd106e2f0871086d702f405b8af486d3059c5764333823e2eea15ac0bf05690cae6008b0517e90b060538275810e022c0b1400d8582003211cc50714b208e413a42c18ad214242198354857307f475342758a0e25f452c42738afe119a129c113108d07e61f3841a83df28ec26940ab808a039c13a400d801a2ce43b680aa836b17242e7804500921172055cb4b01560372079c0f3040d02ae0068b3902aa02ac5bb41a787224242055c00d1672059c0b78b6101562c6a079c5072101037e0718ed281bb15a42e186168157010c4f2409388e639d423b400d801a02ac5db80f103ca07845d6875d171900360498be901562edc08d800d1696036406e80f30ca6037c33481ee81bf036401e8be901562edc08d802b0a0e142432686530cb23acc1b68b2706e22f9c1b58435020e0b3c4bf8b9e801b024c5f480ab176e046c015804501be06d4329825303f22c6c01d86390cca09cc5c682a3167e03cc5b080d7001a069c13a836915fd09d6285850900623cc2139c09317d2094c06f80ab03f22c6c07885d10b860afc05580f10eba2eb401d8bb7023600ac28582c520fa06dc5cf8bf1043209ca0fcc1b50ca601140558bb7023609d45c6803508be2d8406d81f901e509d60da865304ea2eb40498be904a6037c02280ab176e046c01582a3167e03cc5b08003001a117c31c80310cca2bfc11281a684eb01140558bb7023603c43ae8b8d05462cfc0798b6101ae117c034810884a7030405f8bad06722dda0dac09317d219a40da81ef818202d44648bad16362e7c0e8c1ed04a63b6a0dac09317d2037c0558bb7023600ac7598041007e00ec5f38b9f163606d403c838707123b6c5f58bf104a6180c5d685a50911) (ReplayFast.packedGroup 6 0x2fc31e40a1827216dc3664017a2761a3c6da4007800e216c3f7883100be004c031806510ae0f442c9801709522014382809d108a154429a836904e500e6254834d1c9500560ba818119f5001e12d80150986166c30680070092011c00c804300ca0f341cc8351002e00e47808c8f190e31cc58f8c850daa1b5c26f83b1067a0dbc38b8769086a06646938dbb04ca0d7c33a81c680730f3400b805f0092011c01c8013008a02840808d071a6a34cc01783b306de307c04e8219050233ec0c481751a5a0a941978d12854b076472180aa85030114198847d05e634b2080c3cd002e12a4261859b02de060477387690ed61b5c31983eb09f6118c21b810105020ecc6bf83311c61040602f801302020272140cc4106623082080c049008a1c147aa87f10b82171422e401780860114140401584b6001c030805f002a004c00c80650fca131c20687690ed63aec3198351002e0274382911902021f7c3d584a9069a1e1471082a519b9005e3f2801700c60ffc25487df07e61794218870501fe06cc3bd87ab034a102c1d983ab184d0ffe00a8013002e006422983d507fd114e02180451a7a32340b784f8881b131c7cb87bc873b0cc471f42819a7a3234024828110a50bce190831b0f750a060248043008a0bcc1e182811a6d0bce0248043008a34f4140c18106620a0212dc0070fc6096c26f89290fea208c26b801900ca0d441798463040e37a441442f387f201240228f3f0b82117212dc4d7081a0bcc12d850885e7135c0248043008a16bc6478c61017e059c08a8c6505e6100c1d78c0d029a134c62b42f392521fd2003c4dd08a6001c17988110fc60e7412d85090a7a3b9c3b387650e1e3b242cf85af809201140b78d39078634fa2cfc8110092011c021804518ee31840b384930b5e16d41f7880708b2118c1038ec30f8514f6021804502ea05c4630425b8092011c02183390662320c12d83230f390bce003853d0b3e1fb42f687e900c601943f2855105e614d4736459f86421ef229ec049008e010c206853d0a120ce4198825b19060c8419187948a7b010c02284f1191e05bc69f45098092010c6c78c6d0786361a22ac4ed1b1d114e26e8831103e1fbc25b84a5081b012402188ca8793110c43f42e982520424086845301d504f6113813c85bb00c44a342bd867a0dbc1a742a7805202ec31d429f884a04bc8844293851e4192140ce3719020f0c71e4253805600a460742518b261c9c36b83cf1e8509261cc8593079108ae1ea86f5096a3bb4380885c809f2a0c0d285e10b0e0a6410c8803050e080c18389810efe013c38882a70e161c5408d81e50d4219ec17b822b01b618fc1b6834906ae36bc81f8e2280db179c15e406b8bce0a4c161406987aa0b72033c32d1ea5014e2b385730479012e0ba818119e900d603f8a90806715fc2cf40318062210c42c85d910aa14d42bf804b0f4a1654035806d0aa200cc03487b9006a1e3c86b8267066a16a439d86bf0a22014c22a40358096019c01a806b043209a40d282811b4d01a6018884310b2176442a85350afe012c3d28595006600d430282bb0f1e0b643e682690be6407201bc6e51d8243d2018c0370b3a00c4034858b21ae427c244883d04ce083c2bf87db06320924425852b203e3b72124c0690062094c3da858b213e083c3ed87050ffa0a1c01b8319107a178427f84890afe15cc0ff90d704ce167430682510c6a1da43b38249127218041f3880c84a301a4018858b213e083c3ed8207006e0c6441e84890afe15cc0ff90d704ce16742f582490ed21424512406980621e2c01b8069006209a4244406984a600c43da80310f1600dc018883d00ce012c0358281006600d40d28cb51b420a846cf832d0c5900c61298037009601a40338031006a01ac12882e9053e0a0420688370f021ec413482db1bba367c1148c2c881b00dc2ec840d0a7a09a47f287708a7b01ac03482e9006200d43d98787034a0b6c6d4822718451036033804b00d60a0401b861b0ece1c3c03482e9063e17b483587b30f0e0b6c206429f84a2065c01b831f04a6162c86b909f04ce083c33b906b0fad094629e82510b163b42128c66300d601b42a885ed04a600dc2ce804b00ce0a043e387c5006200d42ec857f0a6a369c80e8c331bda0a7c12846638f8e099c86b803704d21dda29ec06b00da15442f68253006e00cc01a86770a7a099c13490d70f021de43b885d90a6a0c6433190b3053e0a8465d46778bda00dc0198031106e1f643d984ff0bb20c64143866322160c1c3b2878705de1c143aa87f9026e40c40b184af102d14f612987c500d601b42a885ed006e167401985d90afe14d483585a9203a0c6439d87a90d7e014c2884253806e167401980350c0a094c15d82d90a7a17b433b87c70f8a1ddc2ec857f0a6a09a480e4677806e0c7c0cb87d90ef244cc3eb453d806a00cc15d82530c0a00dc2ce80310f161f243ed82010e820cdc29e4663850e3f6a316c3231b4510362ec80350cee367c2868606806f103401b4605806600d486b8335057510362f3804b006600d46b787930f2e065c3d1403780961e8402587910f3e10343cc8037034a198a01bc60500ce00cc0188035006e01b43168683182232dc1d683e319711a0e025879f0bc20a8481787a28cc71c143b7462d806200d401b8c251b5e0ecc2588db2881b))))) (q (q (q (ReplayFast.packedGroup 6 0xa4e2b68432845714ac3bf41d1877a07447b882ed0c6227044ec88e71352272425b89db0b02165414781d3045626d47cf82930bd6275429785a70e76178c4e743bd85da18c44e082ed03a23dc447384b70cfe267a0e8c2ed03a224ea176c3bd05da10342448acf097615e42588a8c8af339d45518ada881b10341478f7105da12841de85810c2625bc1ea84bb00ce1dec2bc861515ba293c54746158be63bcc54189810c822422033c28f2176019c38d461389620bb22bcc39b0e061c04764848b0d0216e43c7889e881b0bb40e886310962184a176c3bd0736074431882ed12e226144bc89830c2612941ea822b097617cc2ec85850a6a1794822895f068e0fc4214846315961d6427a42ed877a0a3c8538ff91ff60cb42b6857d00da0c0c0d1813705da2b6c206876f15190bb61478303026e3dc41cd8579040e16b449688cf094a0bb22bcc28f1ee20e6c30785f30c4e0a3c18181371ee20e6c25283d50af20bb449190fb0ede24222bcc76f0ef50ef60e8863115822abc4b48abf0be63dc4147858112260ef47fd8ab70cfa22ca1dec63103a225a455f858107aa0a3c30a83bd0ae61cc474143bd851e3dc41de85791d5a1cc6181832d0e37053c1d843bd9226165418e81d31d4222cc13485ab077a1cda33ec5350c83178c39d87288c4f2b2448e88bb0a6a13fc2ca82010bc61902309c96912e2255c4bc824d849a260a2f1c5d90d7e1c3c288860703460b6403645e18e363bca2d6c20707aa12222a4c20f1cf512de4ec83d513910ef633e83bd1495093625d8a4e83a307442c5824d096e10cc54144b78c62093455b8add0a922b22126c1d1049a162c219863115820e6c2c5820f151e129c86786f90d02127c494424d83a2162c318843312de09342f982850bc213fc2c5820f096e2afc546860f073612941f490cf0e6112de2c285f305b614d481c825b07aa1d5c0d1872721fa0c12126c9c1135227641f48e75094643e20e8c63103a2093425b8ab7034a18c455b84b1155e29c43c287130da61b9452544b783a212dc56e84b115922a0c2a4c46d0a9112de0e884b103a212842f0824d034a161c25b896f09230fa41cd834d0f0a286c248871309ce1b4c1db44b7849a069425b8a8f05b617cc3c344b7896e0fa42d644b7896e16b60e884b1135112de12681d1139e06944ed85e3094239d4248c34d1e321e120e8c1d1049b233446188cf110640e445d87570e4e146444a41d183a22b7412681370c622adc1cd85dd15b6160c56484a507aa0bb44918f47139e171c2e982db0be61244252839b091e1be437b8eed0da21c3c38083b70c123bcc1a384631451124656484b714ad0bb62c1860f0402165413485ab0e723b242488716849b2b6c3188ab71de22b7c49189cf04d20b6c196832f159212946f141d1834a093409b878b03a20bb473e85ac85db069409b878b040e122430786310c26276c1cd84a5081a0f541428a8f0c4e102c1a38761093e1bdc776870109ea118c21483e507e20bb42ff8aa68c4f12941cd870b1dda1d822d6c40d151d07463c58791034a07442d689d883a3178427f821b15c2276414282db0be6189c73e8a8d20620742313cacf0ace229c2528aa50c0229741ec8627079a370a3c8c5350efe3aec3ab86bf0e7640e44e48519133d1e3e3078909206a3dca3c5c631157e2b0429a877f1d761d5c81c89c0849b0a6480a81b715be0c3c778858709fe18c43c58ac1091224b4100859504d2093452f478b95be3bc40d2878b05ea0b6c19683311abe05848508c708f173bc42c385350efe1afc75d873b0eae0b5439488e68f0f096c5464781997a0cc4652477d84361c3481046318c621f9c3be88050c951df63be885b0c951df6318896f21f62114325477b913e230c46690fb119d18c682c856d0c611de62548a348eef01dc7ae4775850e0bb23b8c9e108591dbe2f4832d1d591d8609b849f091d1d7671289770bc62a023adc5970b2224920e7c0d9039d1d1e2f684b90c31155626185548e8712bc7aa455b8736164477f8e730ed1155e2ad855722591d062cd84b91e811cae2cd84b9221918760158119017a18a22cdc4b90ed6187425c876b1dd6166c2fc84b90ed628944cd472984d2431238ec60f0fa91c463888d8509da360a388c4ef09e6395a36ac029005e1b52384c39b1e691b561ea83b88d5b12c42f4832d214d1a6e1f490e88cf30ab433c822c806300c4568468f80621c72345c0311cdd192e018864a8d0b00c4888468380623c2a077c03101dd19de0188e108ceb00c486043a580620e92331c0311029197e0188d0e8c7f00c4394463d80623cf206ac03101a918ee01890248c5b00c47c3460580623c222dbc0311e0d16d60188d648b5f00c446b45a380623b7a2cfc0311d39009e018802680f700c403d453d844e088c613450998be0c7c18c898e89f7173c4db800c8203010408040ab816602aa26bc5d310a1134e1278e9a88fb12e4519441b8b0e106a124c3cf049108ae252822a88a7177c5d54273860e09ca206c5852191071e2ec81c687ff036c0e743ed818e197a001c22900050fae2c888fa8763179c7ad43698bce409a161c5e705850afe2f382be849705ac125424d8c1e0932179c5e70e8d0a0630683ec84e7178434542658c1e168a12dc5d9205d071e2f690b483332a14006413980620e540fd88d68203) (q (ReplayFast.packedGroup 6 0x94c07f803502b60644323833105c20f5c152c72d05490f5e650817b19b10b860c880ff193a0f5c152c3e307163dea129c0ff0bce055c3d88cae806b079c07f8299029605446578cab181e094c1528227192e00f408b82711962107c3968cad01920dec01a8c4e84e30e0484d408b84ce002c2d2806f1eca174c07f85e71ece10c434a808b02ca064432d80ff001616940f38f650ba63d9c03785e708621a5404581650322191c0df83d7022e0a64198844f05c21a743438697182a32fc66c824504e2089c66a469781fe05940c885e71eca174c3b883e08d2b03fc7b285d30bce10c40af81630c8e209c64e8ca102f60cc466c465b8e5a19f2227c2cd059e1e021ebc72d1939022e0a48827195d01be08f80bd030e002c0f385a501fe179c14c84031eca174c03781850116056c3d881671941061607c81430caa14fc83c408b86d217a407f8f8f030a12b40a881e7028a01f4045816f18a630141138a2720a906162d28f650ba6061c055818701fe05940b78fdf18a901be0c380ff0f5a3d941418369023e02f40c3800b03ce16942f482670532100c09b83d7005603e43d386530caa193c34f865d05c6063430185f30a7e1f3c7598041007601bc19d830f05ae1a5432d818509ca12c42028d3680df0424765807700de408c1f181450116322a1ebc0ff0016169415283d919390a967b285d306d217a47659023028a007c3d440ab81fe179c0b288270861002e00585e901fe0a642018369015635cc66980bd023203e4327865d031a0a9468f817302ce05bc70c8d5918fe16340458e0f028a13c424a8e16854b3b2c0848e130eee13cc70740ab86d23d9400585e901fe0a6420181e50d2e0a9405583d70f4e0b3c6b181671aa50f5e3bd8cb28157079407f829908061ed4256815101561e9c7f982cf0ca6358c6e88c2b0c9202f4113809700fa0512055c117007a07946608cb319ae1ecc60b82cf017a089c014844f166a1a741b683d70d0e338c05583e3019231623dac11703ca174c07f85e70532100c0b28431080a209c3da802b0f4e3fcc16786531ac637640808dda8f6b32cc6718ce709e21ece0f28cc119660b3c54542a580160a943d747b1a012209c217c391085d1ebe07f87ad8962057a152c00b054a03fc3d5c4b102c91ea659581091ef61e9603b8350854b0a640f2800b0d2e0a9408d840301f2194c0158f650ba603fc2f381511ece10c42028b2b1a0234ec08088271a8110160248404854b3d942e983690bd203fc6608c9f1966335c01f80bd023e0424765807700de3d9c8118ce502a20f8c0a28c1719c6022c014822706fa0a9462c477b82ce328a379c17119b51a5e0058f65008e03fc15d8d230b9a3a5c29084b1080b03fc0b2840502bd1946228810e880b174c07f85e702a20224218833f0cbd002e00581bf808e03fc0c8818f1eca0aec74b85cd0ba6348c0f5852100f61a3c1c18f7a8017194413381dd01fe100c2028cd31b9e37fc00583311c09002e7f9864d0cda0b4412281bf02f6002c6ac81491872089c05c877a880b194413381dd0532100c20287a7059a0b3c1988dd6880b03fc328826703ba0a646608cd7080a0cc466d4405822e0b3c22786970cda0914379800b02f6328c0a48405182d194607f87a5193e191e0938369021103de323865101ed1e9e08d901301f11e96201818f06d204246858d1f1a560cc45d282cb1a61189e65981431a01185631386148f470c9c19d47a18972130c4ca8a488f3f100c7f7479d89763afa18cc31506322372213c42706ad1e6601f803b18cd07763cc81dd03ce07646e741dd8f32371c0ee8de68f33076c0f481e51b910c2615083088f2f401415e4795898e1e4e4948eae8f23379470685a51c311e3e1f4891a8f1724a453b478785aa25b416a875f12a51d061f487408f0726fc24490eb12211596512913b0d49060e25c85650e8d05fe0be817f02ce05b4630417d830605fc0be418398c633ac0c18d4e8ef727f404b42dd8aae3e12050c4bb094a0e6c05041318262034c16e47399d72186a24cc60f07aa0e6c2d587391d92126438b476f8716402a3b0c11d0242048c65440918116024413047598056421a3abd0b120791cc617a82db091105fe0b4817e8e07119449584bf1d151b8e43d8105114518c625a8631115512d625a84b9097e228225ac8b3096a22a2340c727207519fe50284b5141d031e063807a8cfb19f460a80b9198519f605d80c11825190638084f687cf0a142fc8f8483e3011c0f8807a83f30f9c37181f88a7b3a2c512431d8a7a0c72318c4cb1145189e31384b9097e2562313c9610996256a30ac97112d212d44af42b5987e08a615a8223045230c215ac2b51851143611484c98a1a0eda034c0691f42285218ecdb1044a30f2027c957113e013c4fc431785ea0c8418981d1145509ee13d8a1913920c4448e427b84f623b418f898884f70c6418a88de84bb0c7418b8323132106e647a832111b106c60d881b904f609720f7c4c903dd12f6679816f18c907be0f784bd155d095e12b8f050af5184e1cd84a5091d0ea604a83a88af3179c1478ad2896f131c51243b791861e0c43e88b5117e23042c881971112192c45684b90e8e12943b487650da23b241cd85810d020f547678a35076e22641f28463068e12c42f28428881b0a440d943bd83ca28f2176c39b0925) (ReplayFast.packedGroup 6 0x9160b881671ab508ce29a88c6845f08bc73484e51ccd08be27584f11cd907165668bc1076d06fe006823515ea2ea45d7850d1709064e29b853f0a622b520c8c1911c0234b41678dd28323064468c82cb1a0d064616682d11b95063e16682d11b9906361fb83f3223d00260c6865d0c9e3fcc00480f8830b05dc62d406f817a01ba055c0ab00dd0026150800916b9060668e816d19d902ae06080aa81130a840444047808e07b403d4175886a2c820a2c40d057504d60f4827082271d8412a404b87aa012c1034107803a00840a2400189620002063c377069d02be2a085390a662b5201ac043018d005618988e680031c14000400b835e0b9415d40018016000406280ff058100060058035001605d419c80011ece174c19b8f64800303fc0b18b2b000206440c780ff0bce0cdc7b285d30ee2001c03d4001802a000407f85e70532100c0ea82e5020e044c2e98431030a02bc01481810ca600140c98de1023604d20c9c3af07a6050c68a40af815e02ec63c418599860ebc66241819fe603e408d8d0c8227304c6048c33185e306c05a811282eb002c065818f02ea0cdc07f85e71eca174c3b88011802202720bac0ff0bce01e408385d319de10c2058c0b102ea02ec05a8c0682eb30840578c6a816302dc05f80b11815002e005807101fe16da005c0ff0016059209acdf504a637ba089c37f0285023e0478df709d637c2047c4f109ca37ca005cfd1012e04d4005811280df34a46348c78809714bc891400b80160cd419680ff00020a642018433214e16dc81580ad00de012c1ea8d668097012c63c84f118f501be19a832d04f6023c0378722826b03fc595815e822703fc15d840d1ec9041e1728f648097012c0b78d10811f329c0478c50812f3d9c07f808b8856217c03985b6802b022c1ca80ff0ac21542000c001002a3fdc00084b10115022608d8b9d05c5005600080ff057607dc7cd800101fe0aec7b285d3002a12b40fb83690bd202247bd903d0032007c04b81912239025e1c7807b031e4472044c089000212c404b40ab816631aa04bcff7011703fc7b3842b0ba62cdc1614089800203fc15d81f71f36000407f82bb1eca174c00a815703ee17442f482671ef60e3c3ab8b830a9608bc119857b0b421e8a00ac0ff0bce2cdc2184001815612c455c80ff0f56022c000813507b203fc2018151011205d40c085a5195e061467d811301b23fcc3268659012e120421a8107037e33ec00a82d118d609146b04097880616946578ff30ca61aec326866d03ce179c032836d070e0e343b881431b0635fc1fa83f70b4609ac15e8097032614ac0e08d60830b2cac045418181fe054409a84031b2232cc6cd8b2b1a02044c06c8ff30c9a19640e28481086a041c0c2818105a231bc6b182458186167a0e2c38d075636020c2c32d1af905d62f380ff02a213ec0458001026a0f6414c8403017a05d42d281e7030a09140e2827502860db4240817102e605bc15282af065a38d42258e3e854b03fc16184051fbe321a13ac5e701fe13ec69a8405070e12042228f9e848b03fc64e80ff02e20cb466c41859e5600020bac15100020f6414c84031e5605d4122832d030a13c46a381711c8d09166a08171065a39020bac00101fe0cb40ba408b8962022c7af41bf865a35ea045c7af01fe05440448f6707ea0fdc04b808b0b4a3d9c1f880ff07b200042ba85cb08562c84292829908060cb413a8245037e071467d8d611b1635ec28a843705a226c20e2c02b03ce02f408c8a40837f1c4472a408b87b206fc7b383f101fe10ac59080010532100c2ba808b065a07146a184f309de399a13ac32d048a061467d8d831d52362c06c8437165909166578cd902e232720e2c32d030a05d204bc047012d06fe05e80c11b2105d665986f3193d04f61db85350a56231a07bc225099102ae19b8000812f197c013819b0585023e0b781751935022e74f8d971b120dcc313403581a61cb407f80d30abe10aa005c00b026a0e4481680aa801703fc7b3842b07ea41da000c0ff0bce0a64201800b0b4a000401a808b0296055c7b285d305c2332c6aa8c371bfa036c07b813c811700d4000800b0b4a0f6420180ff19960a646b5811901f2194c324808f095a17a41b48dfd0f5e05440a28c3700fa025a01ac00b0b4a000401a808b054a04cc07f85e71eca0aec2e98771037e02b405980b918fa30dc021827516a606bc04e41bf854a03fc00585a5000200d466581e708060cc432381bf1c0234646e58ff302860b44122864d0a6219b40e242a581fe002c2d28001006a332c01581e70532100c6b5808f023203e432982531c1610147b242538082153a01ac03501a61cb4045c08b1ecd061608c80f91d621912045c5d31ec901be08c84fc806b3d942e980aa800312c4005829903ce00d408d840301f2195435887a71eca174c03785a501fe179c3b88001015a09bc1f082990116191c0df8185059a0b3c1988dd2830b341c16583311a59022e1868d748003002c03780351eca174c07f85e708620a640f3811b080603e432a869f05c614fc32986490c9e00ac2d281851d661f3c0208001011602ac4138647037e30646828097844e025a045cf650116191c0df8d06811710146c140359eca174c037800b0b4a099c07f808b04a600d405682a50cf90b860c883e30abe10ba01acf650ba6))) (q (ReplayFast.packedGroup 6 0x2f5205cc05116da02e4577445188a204322d1caf715dd161e2858fd28ac300343f8834d10110a96006802f147a0a92199c00d17960eb457d412382460ccc5be455b96d22dcc577850d1701048e091812116dd1556032805f07c514ce23d801c85f3019403182f88a2f00fc01d879918e613cc63a42f3823e145a122c24505e50ac67aa83310561145e08b812319f91356103824f09aa28c44f78a77006629ca1ffc3ff141d113e2f9844e895722c413489108853130c25c899483b707a40ed42cb88ba0014214418f831e0b2c68d43c18bda17e41e0444f8bde27521e2cd770956113a1e0c5f513a502ae05583c1078a3222271c51709c6398c1bd8e488a2f0df428b411382261d846b6811b023e32c228bc37706fe3942271c3790702393a270c20712e224cc0cb893c83c7078c27144d5840e093c48044ab89d2139c6ba422d834a161c116449b94461902122c4650489113e71484f31af1112e306859d04023b62216c57f089d0fbe1f784e0882f14042cc871c881b17ec2ff89d487a717dc2fc83d28813073429143ff9dee2b021ebca6f032e26821e9c5ed13650ea62068ab48747065c4c943858a6a1dfa128c58104a107260e4901686af12ac2e54313a102081a179ca2f08da28fa178c02b1eae0ffa176c5c30b9e2dd400641dd83ce077215ac8611dc5091651b8469145d08a619f903c820f17444eb82c281db091418940e58a6607746fc4097807e00ec63b408b870a402200ec5a3040e093c00e84df01ca196473e857d0dfa112c20b85d90cba025c04585610c2a03c41018307050e069413983a90cf10396103824f0a2e13544b7401d89be007432d85a3040e00740e885ed0c1a18f412784df026e0394534878b14c233e453983ef227613fc2ec833b0a6a1f4c3b382fb13e60bcc38589391d9a253a072c1370c7a074410386fd012e022c0a68cdf01da0cb419780e5085a38b46a2903f04521b8a076ce7d0afa081c0e885ed08121d9476486490676041a072c30f1f561da43b28ec90c920bc4083401d89be168c00e80e502c2057c103824f19be03b40c6c3d302f9041e54d82ed1551022e0458ee281cb00742d18207049e0394076ca6912de1e2c530855b14e5039600e85a30c0e03b407289e319be05340788107026e081c26f8e7d031a15f40db85550be2164489d87690eca0bbc1ab833b056a0f5a1abca11076e44d44b542b5865e0ad47b583b681db447c0768ee3059900762d1860709be00742e5849b0c4e15ac7fc401d89be0e9400e83a30b46181c103824f026e0d5c7fc90230cbe15f44f7896f14ca1e2c539831b0b2218c4310465d8c7a07ba32dcef102be058466f90a102f906362f380ff031919665308a7b099629a232ac3d9085d135626a8a608c6314d41794357840e189c2f2818d1e7e03c41a385f106ae44ec3b48ebb0c6236d44b583b70636101a2f8ca1512da22dc1398ac48677176429a8591227627cc3b482d90e4e40dc19d4555953e28645578971159217c41f7839b0aaa1bdc2494649953a2aac176c3ef05d9102620486188c4f081c12789ef12de0c6c3134631910e24f42058a108c4f081c12789ef12de1e2c44b8407129d181e37e82cc86af286445d897104e62b221aac35706aa01e4597442d9c2a39b43018e6a831b063421645cb91c63b522afc55f0911082e1058a2483c7078c1e645a387b2168a2d8c32105e906e62c7877c802b00540dc4135824604d21c2c38b070a0d122d1c4df08a9097e2b6825e8af7248c47088ef032e24822bac5ed0e9e181a270c5912206124a22ac45509c11556308877489e312a4236855489df3c3c533846908ca2a3a271c1e3159d138627084e309d213ac72f44e19b2636642738d8c88ab138422a44e5841a009a271ce6509e639aa22ac4ef08aa3652270c4e109ca138c6c544ef89de13c47304561940e28622afced71519153e0cb80a31519152e5678a15032e27121e6c3cd14b912f618d84bc8a6f12a42528a6e85bb12e425183e905b914ce0f381e51c3114c62f685dd1d6a0b6c7b645158fea0d3441144fd8b62429227dca230e0112f619188f0895b2fcc5c041e387aa12b20c2c33d06de0d7a0bfc6c106bd05f60bf817d097a05cc0c241dd83c607a40ee82c51b3d0f4e2f283d28227046408944cf89461d020bfc13702fd13262c1872883af075c7f040ef804203ba25ac6010d1512b61e78a5289032f8c5b2816b16fd11c626784c70f390b3610384d312dd0b2e16682cb1a11113e3868510889718c425a88ba888b012401385a3067e10c2217c3b31cca31341d68e52862314242178a2d0622276a217c5091259105e4098fcf142e2b22206c19713710ece1d98c45075631221d9c3af07663932202cd9d1ad216946c743f787ee02fc05e8df287ef35a40608d8e87eb331c67485a519c10f866f58e2f0b4a38a21ebcc931b3205bc6a243d39eaa3f421e3cec50b55095e2bf8583076d02ae0558e56811b095c04640ab878e3232037c06f0155076e0ed8dd0862735ec67d817b1a9905160a282be861b197c15f42e580f24032170c1fb00690b462b4857704790b061ea83cf14990abe2b39126854b2dec1d68aee84f713fc2808ad6833b06740db427597f62e3c2868b0284e3105c29a897284d717942184263823211c212ac27d0675094e2f28262848b0914678816b1a59) (q (ReplayFast.packedGroup 6 0x26c0ac90a10a76041c3988d7100f20f8c668806f04c50fbe38280a115190f7e2448705151a0f7c05089f487bf3d542e387050a9a3d1c09b8e2b073612940c140038192000a091c13702450f5e43b819711390cf6538827784ee0c7e19e88ff134229c418f8a6f14da08043a58a6a867b07447b889a1064225345378a6d14d60b6c0e34007800e0cf2108c007042104c600381308797001c299401d800e0072186c007061907f600381fc8273001c09c42b9800e0ae21e3c0071d1d0f0e003864a8767001c34243a5800e0e92168c0070c7d035600380d48157001c31d409d800e3bea03dc0070c09019600385b480c7001c2d74027800e009a030c00700f5017e2f1873a809316441e3404589f613d2021ce8b0c31001e2aa8006803344ec2f682d0802742dc107832f047a054473c400780263ee4003401380261fbc3f184c70fda1fa43f1806300ca1f942a8853507aa39a2009c05f0092004c00c804300ca01840228929040212c43828351126e02ac04e8811099a0eca022c05f0092004c00c804300ca130c02284b10e0a0d44055809d0765018603180651062216c42b84c50aa2211429a80490086397464a83c31cd10116024804500c2019424184590086130c64883cb0ffe11a43f843cb9cea1194407433b8afe0cea1dac593090d02ae05588ca830333dc0c0817302ce355a11fc39b047d0e4e2c98399079e0f2a0d0c4890726259c103898512ee12e40d08a4f086625521d4c4b90df21da4246848a87271edc3258943095e06844c282070c2e252418d89511d021b2c2f289770dca25521b5c4b11e710d6e0f281e90b510b2e1f882ca81d703ac224887e8693038c0858c99069103d63cb80f484b309640cd8f368697049c3b14349887a04b2184c39303e1073e184908b039d04ee14b813b1e4d0cf62f386830c5a0c3c17c4105820a0a92075c0eb1d95093e1278206865714bc2958a1e849f093c10043238722120a100ca7b067a2404191859d065627bc3fa864b040e1e4c2f686210ed20d2444b8a73067a2404100832b13de1fd43258a6919f213fc38e4349840e0cac4f7833d12020c8c107858b14e63e7453b433d94f60cf44a789a30642081c53982db038e29da19ec32b1ee227ba199cffb0b164042195c2eb05990c66000854a85f304dc26742ed87d20ba625c849a85a33f0c3af423f847e1bec37a42c989fe14d430f425d8a6a40ea108c21109c9005612e801483630c8c0d842b78bf226ea152c5f3059109de1eb89ec84eb16042c488cc84db0674244423f8a021664321423987522822046c501040a17f2001c003011908ce00182e881df000c077421b800642b2104c003056d04b6001812c81d7000c07541e1800617520eec4cd07be3a320e9c8e911f2236c05188f6838b0c644c3861b11d506fe0d38488836b0cf41af41b1864223720d3cabf137a065c505419d934e153c4fa419983ce41d20bfc4cb07dd050623687788023128c0084123851a1b9a083c52903b903de2608e4481e717b422740dd8bee1032004c11b001102e62f9878680af160424c403180623e12028c19d036100c62ac85568023177c248400d82fe18a2001c0dd000601940068011096208fa008c0030962011402482f9036a1584195805100610036001806100ca00342588482801b000c17c80630a16015c0d98049008a018402f8065001a06d425885150ac2004419582d10aaa0034563855b0b4501462338199108100c60da82f900920114283880b1072212410d832a800717242e785d10a0e170c7dc8003006205640a781550412015c25889d70a8e14341688051066a069c0368eb708b607ba028c0570a1a0034199805109d609d2028c00d01e617d2018c00302aa015c0018fb91d0a12c40ac814f00a2069c28580b9006240040d940b9801a081c12780f314ee225c3f98a73175e2e04600826d0692048430a4051817200341a3850b164e18c425681b31a42075478a8b3b024620841524031801a0d1c0e281bf0b96189c412400380620ce4001403180061744283805702ae3a142c381bf058603dc2ff83b709620cdc1da887110da21a436e886480073ee4001803100a2015c4eb8107066a0ed425885f10472181c6014051801a0d1c2e485cf0a0e396c1b58e0905da2cec1c48207049e29d422b8a7914c20d6c518403180063ee40a8850b1b8a3a142e882c3066a0ed411c8c03170205b45b340038aee15a47428031047602e42c385ef037e03dc2ff83b7046617fc0068b9516862c247de81df000604643ac834b028100c60e98e85006205441da85770ad208dc2e882bf001a0d1c13b8239175e2f645ca805104461dca018c03103a7015c2c340318aee15a411b8fb902a200c42b7832d03a612c47e8826109aa131c240405197b22e045de8b9516862d9c02885fb03c20bc2256c5d1037e0ccc03685ff1d6e08cc2564631801a41340df83330bfe08cc2fa46278bfe08ce28383b7043608cc46245ef8aee15a411b800d068e17ba2c3c5d10a1606dc2c382be8c2b00340178051147917d62fa8bfa8a1b2f540068c03160e14345c94607898e074a2f8c5f1001917fe111822715e117ee08c811f166117d61d68b088be325ac1a6894e8bdf2da45668d03076d156e28685ee85a30b442ad800c8bdf2e442798b8e81ef003457d8b8b01ee2f622e5cbcf09d2) (ReplayFast.packedGroup 6 0x4c7fc84a1223200c4382803307620aec0d1808b00ce023c12780978b020f5404b87030f0a004438589ab13f63a04528409787aa164419e839b1e6a0ea44f582df014223f2047c591049e023c19e870914c5023e1ea85910e062a4c48589ae8117004c01983b10e0a019c045808f134a27c40cb8a80811f00c438280132232162c7fc84a100660ec403385910116023c1ea8097137212e41cd872b0bc20ea40508508812f00c438280132232162c7fc84a100660ec403385910116023c2fc88d10471023e10089c3155217e40ee8a4c811700c4033801300660aec0d681a307620da42c58ff909424464382824f00f713fc2c8858107aa01ec19e839b07521b44393871d0e6610ec0ff8fb280f70f542c885810bbe1e141a68011085a1c2c38986bf0a563a04369873b077210ec04a826701163e4415781c5096a0adc31a40678062160400980330576068c1d8858b1ff2128488c8705049e01e41ea8039807200441ff4039867a27e4547860f073608ea019c0130b163fe401981a3035a067c01c8067011e00c42c082d90b16004c88c85e70e0a093c03c8335011601ec0f085eb04b62a3c0088ac0811f0b642c580131ff2128488c85e700621c141278335011601ec0f085eb0c02023c19e8231073640ec39383a8811f0f542c8858111a208e42ef825b069a06e455d408b803e006c04c80aa80f3004c88c8705156e2a0c0cc8adc80731c142c580131ff211ec019819f0346128488c85e7053200c410c83d903de136401c8ce11c52093c730811d00f23a8c07c407989b207bc73a8465082639341a181e10bd6091427781dd152d00e60f782c107aa0f3c1008a1b148500ce00982c30ba60ca4035858b1ff200c438282cd066e0cb419a82e7046a08dc7fe81510422022c019810b07aa03b2019c0130586174c2c583351ffa01ac11b821105ce002c11a809b00c238e42e685e706c23aac119845c8017004c00580130b163fe40d7815904fa08d2009c015078600c438280330b22093c04780130346065401c830f078218bc3b48ebb0e4e01e481d4013811e00542c580128073023c00a858b006604ec1e180310e0a0b141aa84dd032a0c3c192810700723c9c80a8fd91fe2067c367879506620cbc85081d51e2a07dc80083e107ea1e446ae809707ee044c27182f08073023c0198031002a0f0c0a885810a92099c01c41959ea639e47f8819f02960952083c529002a0f0c16284dd0e0a0d540478033006204ec1758219064a0cb4198832f020e152404c90a102a2056479390150b9a3fc401387950a4a01d478a900106ca0f841fa8791012e0fdc086811309c6073c1788cf2811f00542c58705049e04ec1e182eb006208647aa82b1215215341e5832d065e152485b814d09ba11841ec8471148a11541f0840507ea1e44595822f011e073c2d28d3e80f308c43958785098e050455a40398b22065439b8e8108e23baa019c1d1002b00e41208327006201e41318033040a1c14127803904f209041ec81e3002a12a471e4205806200e42ca807904c600cc1a08a2d15ba184410286d914bd00e603c826300661c142c582f906822b0456e892d095e1cd40f183d906aa00e21a0c705049d0be6382824f00f2098c019803105f243ec51042f9806201e41318033014643ec4e74279895e43ec55b403380621c142c5833d13f21d0c2eb8a8f150614d401989090e6a068c0f18a390b2610b2019c0331471098e03c870504c627e43828a8f0062162c127860f07360f542528a830477160429a823b121209e439a8f910346025439742e994be09b601b8adc84c7066403c80310e0a2b741278485093e293a0ccc0310e0a066211dc595040a0b220ccc24f07aa12ec2f040a18e4e1b442c083bb0b5602541338f9080f301e4131870501422834127870513ee00c425c8a4f143d0286131807903321c14050824e83331c14127803104320cf418d84b70ed21c9c36b84c7103620642c883d5095240ec21d853d1f7611bc235818b03323a6452440798b161c140188263095e1d0c2e085c50bae093c13683d50afe164430684c7047627dc1a684a903721c0c4458a0313ce0f6436c86af007201e42948fef02ba142211dc4c707aa15fc0d08591050e0c6c775820b0ed21d94294852b1d761c9c17785ab04ce0ba417c849d026e3c6c0ff82370476068c16281490f0a0f2c48385bf150d0be62b883d906823ff401c82c50a462a1a174c75517fa0b7a136c5910432287c41d883f15020c6c2638eeb0ed21dac36b87270c6612a41ea903b087613d427c838103ce11bc0c590751d322952131c70504da098c4f88197134909b601885350e0a093c13684c7227509b6340876884c700c4382824f02821c14263824e80631c14018824e817339d43958465152d01e60ff855d0ac63bac8678768806300c43828079067a0f0c1364079891239d4018870505ea153c03783c32232157c298894080df2afc2788a46806301bc2448e750062128c1f48079145617b43c7872b05d20b6418784bd030e449203cc4bb0142333c7768701079a3bca018c06f09460fa40e884890bda1e3c25c82f50bb600c414182c705f23c9a037c7050b161fec25d848907be12841cd83ef13ea083c0e88fb90bda29fc4d383210e0e3cbc3b381370e1e3bc485d8e7906063f6405c895306620cbc19680131fe2)))) (q (q (ReplayFast.packedGroup 6 0x122403b85ed0bb611b401983e905ba1e3c2518a2305060b6436d8f47083203c414e82bf22622352019c01f004e01bc24440278012093a00fc009049e0744004831f00160e6c01c84b90912226c2f6801f1de20bd409b83211e5d007e2c4839b097238ac482861908961d942dc8ec90f81002600f800909b60004258803300a2019c56f401d8a6a017c81d4009803a07441e084350806007c2c88009040e127c30c87690ed61b44393863300f6012c29580271575012e2bf85910b5a169a013c207015e012c0c9852b094a1b5427c84f5109a009a03dc3c10b2218643b586330ed21c9c55a89cd107620fc19084a508760f5481d853d03ce13e40c980278312062c23a400983a2007c2c8801d0782002400b86190ed21d9c28f87270e1e009c03d8ac313860c4c74882d5122a3dc44b5407b83a20f042c886190ed618cc3b28ec90ed21c9c368903b009616041cd84a509f21ccc2478187012a04dc45e402795522ac4297903a802f1344013400988e2007c0e880090bca005c1a3836a80cb07440d88064803f00740e883c10912406417a80770b2e007c29685d900f61ce42ba890f0e623dc44b2407b803a07441e082f5003e01dc80c854700f60c947b88f61001606dc24485d90a5a165c17a85750e620c844378e1f1b7a16141cd82211a2d01ee244852d03a2165c17a83170c421da43b3851f0e1e413c75282d505b217a446a401f83a201dc5598ac50642166c1cd84a50df6123c09b8ef1123e002c74483b6801300740e883c10a8e179423180eb003e17342208f470eb60024244901905ea0c5c03b86210ed21d9c3b2876b0a3e1a4c3878ec90c6601ec044891f158a06f41cd87c1094a16f424784f702ce0b5a044c52d0bb21cfc3058d4880f72acc827890e80ef13442638aaa8013074400e801f0b9a3d1c3ad846307820024268800b036218bc3b48ebd0f06277c013c4c7155100262f280eb003e11042e6800908420a7c569814d0ca90026013800b000200742a3840309620cbc198832d01ca16dc1ec80ad07c20fd43c88405001202241508271045d009e14982fc803f17941f881e1052e007c26e84d6803f17941f881e101d610fc00f82fb004e1084033c331031a0582013c3f1000a094a00fc3f10bca10fc00281e1052e0a5401383d908e2007c2108adf029a10ba00fc01f0bca12c422240278bca0fc40f08295052e009c10b813f0601007600e80670bca0fc430081e1052e0a54005843309620ce4197856b0cea2b7c3b6813f0596009c33b829f0689019e2f2801d07e218040f08297052a10cc258856700f6019c03b847902120b2a03dc4330ace007430085e507e212c40f08297052a01c403a807b021212d426e80a9027e2b7c198817c80f70c9410981c880cf18042a88f7f0a42073433b832501223bc200ec5e50d5a12c473e856700a22b4c80a8adf1de21734198801d05ca3e6c204405189b607bc73e85670bca3d540e883d3026e01ec7cb83210ed21d9c3b28ebb0e4e1a4c3878ec90116184c033808d00a212244b28105152901462c8903b087609a4028408d956a258c0828a9280a314d448881a1064a014438c408b840e265c1cd849320d20f9454e8bf7153501ee1e982f50b2218643b487651d763b2403d839b0c2605fc4d6407b90f226e44df8385126101e614782bf05fe0ca2033c00b116222ac1db874b115d019683687691d7617b427f857f0bb214d483590331b6a144413381a3060a0f541d3890d1d0e22aa029d06d0ed23aec49889b90bba15fc1c2853520d621e487b8510809344d418d84fc8073129425382008067337c43f810f021a10ac01187a4806323d447488f111e623b420887690e4e146447740138bb617e430682dd058e1e3a005c58b00263fe401981591ed2004c00581a30072019c0188591006603ec2c58ff902b201240558267011e053c85d84a122321c14127807b087608e4393839b075100e601c800a8093002c02480398e0a093c01883d50b02004c0d1858b1ff200cc0a790bb09424464382803900f10126019801300160acc0d1858b1ff20564047814f217603ec25091190bce00c4382859100ce0fec0f085eb0c02093c2c0807b009215ec11c82670736234419983a914fa07fc20b4049834616041ea807b009212e411c400b8b16004c7fc803302b208d400585d30119002e2c580131ff200cc0ac81550062023c07e8235012e0f64029821b01620fac13380fb047a08440ff90d9001607340a790bb01e2128488c82990e0a04b41278065065e38e428b809b068a0d841b18389011607bc04c85090676015c11c409b8b161c1412780131ff200cc0ac823500a6023c07e80970436055400581cd00620f6486c80fb047a08440328e390a2e0cbc13f812d01620fac133814f2176446414c83471fde02742938099062203cc86582c100f210a42c0804881330f6404c81e30b5a41ac16040999c8236dc71d8e01005a04d204bc3350801023e1068d5080cf019c1a0408d866a01b2045c08d04022abc0458ac8811b023433f89f9141e293c510408d8b0209ec308808f011a26a404589c0811f2adc5508ad7047e248a046c28d0c22023419e8a990bbe0d3406e81f8811b18442c0839b01162a24484858f0a560232045c2650dc2114a033c0130b163fe4019814f2176128488c80310e0a025c04740338b16) (q (ReplayFast.packedGroup 6 0x139c3608bd306be11445e3400d8eda012c5e4802d174e140427f800d024e3ed47ac80510d8a19a40298bd703ce0dfc2d2854280a7006c01080231666017c5d8830d03ca014c83d8b8880a300347ac801b0042008c7da8127007e2d6c3b68b330ca601445eb805f17620c3483d8063967e2e2202fc3fd105601ac104860118390146377800d1f6a10d43b68b33005600b45d3804b1792030400f81e706fe00dc0498bcc801b00b45d3801f16e200343308644801b012c5e485030d6a003443f83c9086a111c5e9909d178d003635a876d16662dc4015804b179200b45d3801f0a0614045e6837d00a22f1c006835f176210d482f405180962f245e6837d007e1db40ba8bcd16662d6c06d879f165900fe3b68b33005600b45d3804b1792030400f834b1e562cac7728b7117622f3421a84f303ca0df401986f10dde19ac37f81011d66014c0288bc7007e2e245eb8b9b0336146a025c04b179a3b2c075802308460d4a025c38b005a2e9c00f805f16e202f402580630eda2ccc0328129176207940068bc7067e0d9c7f78bd3080613a45ae838104522f5a006c1e5017a01041b9800d1d660ef421a865308ca043c06b8ee0801b140c2808373001901963b680610ec6033c0ad4063805600a45998af9024a033c030404b83aa01d4038805f16e20e2c0168ba70a0a140c3b18109021a1db45ad801b01ae03a4599804b00562ec40fe859f17ae2e6c1c0803f014e187458b80850c45017e1c5802d174e007c2828503024e198c1a580d303aa2d6c7da8f590eda006c06b80e9166600ac0258bb103fa167c5eb8b9b070200fc0538b17016602143a6404b9666006c28084ff00962f5c0fb830917122e6c151879b0482091c0528b1680972ccc00d843516b60e2c28185010702014438f87210d82193c1af83db178e2f4421380ee808b1db459940359dca2d6a016c76f005900ce00f8092805b00cc0168035086a2dc45e48bcd09e60df405f8bcd16e2007c3768092806b00cc5b88035162e043c073816916b500d601a8af900662dc404383ed177e043c073816b16b500d666f8033006a043a01dcb21178d00d604a908c805b00cc5b8833517622f2400f85050a0604ac1c6802d17ae07ec170809d162e033401d8af9005201fc01a810b19be035c599800f080611fa01ac443009500b609580bf003e141428181e906fe00b45c481f300c200d40668b1715f200ec014868900fe00dc23b8622805b07a4016803716aa337c5ad8b3301be014a019c3351762017c5e6838d0272018c0228bd703b607cc5cd8b8910fe00b428084ff006600dc02a86c680bf0344093833517622f2400f85050a020df402f804700c22e6c0ea81fb03e600fc5eb8b8900a200b438f87250dfe017433682a7016a070457c8b1704822fe202fc37d024e140c280838f07062f5c5e380511ffe1c7a02cc379009d014e28284ff054606aa028c50109fe180c0f483810a89013e28184ff08260d3a025c17717a501160f68062806f111c5e38041003e00cc1ba90928067140c2808435088e2f1c1ba835e804f140c27f834f057a0db45e384472005007e00f8b71022a2d2408c8b3301c6047c5d88121179a016408885030a0213fc66f83491fda10d42018425178e2d045e1401f866e2ec408d811716661db45a4401982a62be200bc14716b500460058010801f003c763401183a2013c00b8011117600dc44a40118b0a0694008896e802f255c12689708013164c1644007868e102a001c00b03a2007c004824f000e15fc27f8003063e1644306803907aa0e6c1d4873d0da21c9c1dd843b2076087c29a889c800f0024001831f003e002c0e8824f0b2200e41cd83a90e4e2a041db843b030609a409b8ef11205000e494801f03a2000c0038e75002e00647a38283004e24c44b1832106b9009e73a802708e237a2013c5311371006600f81d103620194029853112c5005e73a85db0bda164430683e9094613443a382dd008a0bb400c8de90ed21d9c3b285bb0506169475e8ec90e8a3d1c7c5824b11a5001e00181d1003e1644004860d093e06843ae80070c321da43b387651d763af439386df1d92005c1f484a305ba1a6c7c5848b07ce0a0c1458289026e0e7c1d08f4706061a943e588e5139a083c31588810ce613240e5822b0a72070a00bc1d1003e164424f80070c321da475d800303422ad4005804d1161001e00181d1003e00242fc89bf004e0742001c1d1051e005c00185eb0bf20f4c00389be800700240e88f71002e1a94019804b099e04dc80a90bb051e3df4196806d03663c5403c876d06620c0c2b9856d0a6e007c24f85650eca3b241f4848b0aa61da439382990b220bac26e800280973dc40e8801f002e127c2b287670d461da428f8ab5137e24447e480f715762a5c1e3832d002e2ad400f8f7103a2127c2b287690a3e24444df8fc915761d9c35180f7152e179c147871b076500ce00480170a6e3dc40e8801f093e15943b48ebd0d4a0a3c7fd8ff90af2429c2b38137065a0cc4267803300da0f2c3c185291a4a3dfa00bcf7103a2007c2f68e7500961d9c3878acb002e0502025c5ed0c6a117c0d8400382fa0604001835b05e60f14171830b0d561a62019c591003218643b487650e4e3b247c588b109922442013c4b909460fa42c881a10eba0f9c52789cc803f009c00f81d10c1a) (ReplayFast.packedGroup 6 0x160c2c883110092289401889e70ed209a48684003805600bc001831b0075000e0178207091200ac7e68003001600d421980010afa06842c883d5073612941d486d10e4e0eec21d803d001a087c1df8a1e801b0c1c00681ba807b223c18a8880806b1224017859100563f34103858107aa0e6c25283a90da21c9c399903b0876079c01a80830486087c82a4035894a0e6c1d485810b220efc38e8a810b662342017c003145a002c4678203040e2b04252848907aa002c467858307b2297c01a85930e9209b402b8227151e12c4713402b80061224103802b1582002c017800105d22a3a017c39b145a233c0d080191f8e003435381bb0b26297a015c4890b22081c2c083d5007a12e42cd802b073611f439584a504161bec369802f06f63cd41d483bb091613d47dd8727012a16e405b812108761c7413381e703fe087c23a8e7b0f1900f6244820707aa164401d800b116200d451287690eca1dac39382ef0c6610ec7e384ab0342000429b827709ea02e401e8abb0a0244f4524403d8c0216841288a488077000c5064037840e21ec0cb8886806b127c10340339396273c016801b13160c6c49a800b076e101c4e6402d800226944e189cd09e22662015c39b094a0f5422683a880232afc0088ada8053159c12f40278d9a1aa47c64023863627c2010c3d71109007e2ec875280370f0c0014019834228b418388ce802f254c0518940801f063c6ea818f1a5e0b3c701400d801a006c5e1838b005a0f745b8400d801a2d240078b7102e62f4c00b801917a2125426e40198032008457c40199fbe003c5b8800d007e2d2200bc00f16e200340138b48801f006c5e18017179a0e345e4800d169200f400f85050a0604cc00c8b5b01c2003c57c80290176020431286230c9a00ac58b80c500c20754011863916660dc47f3879f178d00ae00681791691008e2818505001a2d2400c8b5b01c2003c57c8029007a0204312866f179202ec00d8bc3002e2f341c6801f00e2075431c803506fe2f5a007c00f02a62cca007c01916b6008c201800e8047006c5e1801721fe2f32007c00d169200f400f850501c200ac281800f010a2c5c03e8e92803300dc00b8bcd00362f0c00c841f17a200861d78bc88033006c5e18017179a04cc8844017801a2d240118b71003203640708017166500660118b7100322f241be800d169200f42828503004200ec5ad8045162e010401986e90c4601fc01b404189da0102022c02316e200ec72c8b5a8083052c5e8403b801a2d240bd8331177d0066015802900322cca01bc14915f1008e5e4837d09e600ec599800d16920364015802300422cb4201801b178600345a486c9006e3fbc5e3403b979200345a4816716b6053c5e8814d075e2be2010c01b178600340108b48806f140c280843706bd008621a84370075006e010801b179a0164599803700362f3427f850300420de41a7840f17a201645998155005a2dc200dc01b179201045cb8b708083006c0168bc88037140c27f8021075a2be400d8b33018e10545e8804102ae2dc2020c50309fe00841d68af900362ccc063841517a200345a48151004f059c5ad401b8042140c27f812f00362f5c1bd834f08060c8c01b401b825e008428184ff072a009c00d834e806f2f241d683ab15f205645e84027825e141427f805b06ee0dbc5e48bc701aa2e9c0168b71004e034c337882d0cca2e240d48225003100b60068b4902ce05bc5ad858d162d0086017800d16921af435b867300422dc4016836d00b60de41bb837b179a2f245eb8037166600d4064803f82de2c5a01bc00d169200f4282850301b2188c0b7807d210a2c5a01ac00d16921414280812f057207c45d88789173500b60108b710d6600bc011c00d169200f400f816702de05c45ad8b17177e07d45d380bd00ba07640f381df17362f5c12c8b8880431adc0178023005a2f342098021166500b60168bc9006a032c1d68af8806b00b45e481330d7a19cc013802308061adc360802f0a0200d45e38185086a11ea01ac6b30d7a00345a4803d003e140427f83870d1e075402e80b501822c5c5d382e1008e0b440f98bd717362ec402a8b88805b04cc01184030645009e0068b490a020de41bb837b06de2f345e48bd7178e04cc0698309026220b45cd8bb103ae2e22011c6b30cae00345a480231fe62cca011c6b7005e00860068b49007a14142818153028e2be45ad808101c2188a006c04500420d2c5ad80db001a2f0c00f85011f6a10d401186c3030a2f1c2238bcd0826401c02c402380420d2c5ad80db001a2f0c01785050a061ae402c8bcd088e009c5e3841500822f44312808102ae2be2010cb7100422f3459583c916b605b45e9402180421db4599800d1786007c1bc8413009e1ae435986eb0cae11cc5af8435006900863b68b33001a2f0c2808021179a0de42748413009e2f4c35b86b30d82195c5af8ee116b6035c7728651086a06d45e340218eda2ccc0108bc9001a2f0c00f84ff02560e44765887f088e035c5e380f50037100c241400d80962f24006801b16e2008627984eb179a0f245e9401b807e2d6c3b68b33005a2e9c0938fb51eb2008c010801b006e2f5c02f805317620c34334907b0ca6018a01bcfb5086a049c006876d166600ac0168ba700962f2406085030a0213fc0f3837f0b4a00dc2a18bcd0e3e))) (q (ReplayFast.packedGroup 5 0x644c6888d034e162425c839b094a004c4fa84b101fe10cc00785670ada287419b832d066a13fc2db81650896030c1308030802712e42f680132225006600080190012164400185ed09720e6c28e8039075227c4013c72704b900660018009037e0f5400c87690f4244ea00cc5810012000c393841d0a6a08e2008c0690086164414d400d89860e8c4ee4009802200ac0e880030016009c258802900122b2445d801912e1002600181d1005600440058027005210cc2b584b1001225e41db830707aa0f640068e27026e129479d8ab680130044001802b0016002443988950a321cec387903911050026008800307aa0744015800b004e00a430884b1040600244a58019840614d41438307070a006420d8715026e03c433d8163012a08b2014c891128a288450c85dd0a6a06941ea842d0b2627a2013c00b00520042006c203050e0c1c00c82f714ae1a9c1cc85930019004601581d10006009c7e28a2b1306002c466830704060a1c546801115b6271c257804d0e161c54350867b0d220bdc1168be10559009e01581d1000628ac4c1800b0962177414388cd04ea2b3c56d89c704060c1c0138abf06ae00bc09b80f104e5009e4c188cd060e080c143839b094a009a017c5e507e60d5c2188137068e0bdc894851280570744015800b0abe12c407f89d9005e051415d82bf00e207ac77785b70e5a191c19881e3032100be015800303a22b6c2af89d9086615b42b380ff096217640058a2b066e00bc2db846300e60ad2007c0ff028a0aec03881eb0b6e191c198800e805f17cc16c8337065a0cd4304816502be1d447e8813705de0984338402b80160004014c1d10006093c1ea802913f2227c5418611040628e4004c58107320022014d0fb12e90066143838504060c1c89540038052000c56e84ff03a228b400588cf04061844244820714be164c70386d90d4e2a3c00083570342006409b86368053122410380290016006c4478257076e0c6c26384b70ed21c9c01588930cce04f43008e3304a21684431402b801600a400d888f0636000c257802a8053000c257801b142600a4015c003040e131c26f8937079616b41ec839c8053006c5098003095e12242c185910c1a081c1fc84c7144a1da43b282ef005600a44f38a55133a080c27f8717072e048c24e40298e4e1b5c00d84890b06081c1da86670a5200a40d08fc70656222c2d0860104a100a6103848907a2000c25783f91ff20f642b5849d04ce0e4c124809f06b240ac014815d065a3a5c15d814d063900ae5098489040e131c51287690e4e160c2c883270056068400085ad07b216ac70e8bdd04d2087414081d28057) (q (ReplayFast.packedGroup 4 0xdc20382f48017002418d8009000600cc3a582f4800f001400d80010012000c49789890bba005443a898b05ea14d40d2859107aa10b2002c01b0002002400181970642001449e82db003600240018a11038e152a002c0090642000c0cb80050806006c00084c71d6a1da43b387270d1a1a4c003859107aa16043a5820b087614fc2a08015076e24fc13785dd054a0b6c14281430556088c1544007803600140018009032e3ad43b48ebb0bca00044a0853108c611a450080150962223479c80071439001600d8003000a067400280030012006c26980011cea0bd42988016800b000c004801b09a600042c083d5000600242f684c71dea05043b48727083a14d400a802113e2008c16940018036002400180010632134a000c009000600140cb82f50006002400281970bda00040058ef50ed21c9c81d85350059002e0018009032e17b400680331cea10e2002c0090bce000c2f6800f095e185c2b5857d000a000400584b3097e0e9424b829107f200744ff400b8bda050477a89f1004e1da2002c00f0012000c2f6898d042a2874002819d1cea12a40084005800617642f384af0c2e15f42b3800b001203fc1f990230ee209ac23185b1068e00141a88707004a1da43b38fd51d761c3c2e6850f003e14a42908102801f002c00480030bda) (ReplayFast.packedGroup 0 0x1b000200240018005000e0c6c00584e1002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23736 : (runProg 6 (evenMask 217) (s23736,get4 s23736 0) p23736).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h38 h62 h64 h78 h91 h94 h96 h102 h103 h114 h124 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u126 (R u121 (R u117 Z3136 117) 121) 126)
  have u127 := (R u128 (R u126 (R u96 Z3294 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have good : Claims4 f s23736 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4586 u127 127),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u53 Z1027 53),(R Z5555 u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u121 Z2128 121),Z6682,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3039 121),Z7699,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z5099 u91 91) u124 124),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1231 u120 120),(R (R Z5776 u114 114) u124 124),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R (R Z2293 u112 112) u124 124),Z7005,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,Z3543⟩,⟨⟨Z490,(R Z5270 u112 112),Z490,Z490⟩,⟨(R (R Z1497 u94 94) u125 125),Z6002,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7200,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3758⟩,⟨⟨(R u15 Z722 15),(R (R Z5412 u120 120) u124 124),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u4 Z1838 4),Z6342,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 (R u38 Z2756 38) 53),Z7466,(R u53 (R u38 Z2756 38) 53),(R u53 (R u38 Z2756 38) 53)⟩,(R Z4166 u114 114)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4651 u112 112) u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1081,(R (R Z5576 u114 114) u127 127),Z1081,Z1081⟩,⟨Z2175,Z6787,Z2175,Z2175⟩,⟨Z3237,(R Z7744 u94 94),Z3237,Z3237⟩⟩,⟨⟨(R u15 Z290 15),Z5157,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1300,(R (R Z5806 u114 114) u127 127),Z1300,Z1300⟩,⟨Z2348,Z7062,Z2348,Z2348⟩,Z3589⟩,⟨⟨(R u4 Z564 4),(R (R Z5300 u114 114) u124 124),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u15 Z1572 15),Z6078,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2660,(R Z7249 u94 94),Z2660,Z2660⟩,Z3794⟩,⟨⟨(R u65 Z851 65),(R Z5465 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u53 Z1891 53),Z6426,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2845 117),(R Z7502 u94 94),(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R Z4238 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4684 u114 114) u124 124),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1129,(R (R Z5724 u103 103) u127 127),Z1129,Z1129⟩,⟨Z2221,Z6850,Z2221,Z2221⟩,⟨Z3357,Z7785,Z3357,Z3357⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z5180 u114 114) u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1338,(R (R Z5836 u124 124) u127 127),Z1338,Z1338⟩,⟨(R u15 Z2408 15),Z7105,(R u15 Z2408 15),(R u15 Z2408 15)⟩,Z3642⟩,⟨⟨(R u78 Z634 78),(R Z5336 u120 120),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u65 Z1692 65),Z6158,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2684,Z7281,Z2684,Z2684⟩,Z3833⟩,⟨⟨Z940,(R (R Z5487 u91 91) u127 127),Z940,Z940⟩,⟨Z1982,(R Z6534 u94 94),Z1982,Z1982⟩,⟨(R u121 Z2930 121),Z7544,(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R (R Z4342 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5069 u120 120),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1179,(R Z5754 u112 112),Z1179,Z1179⟩,⟨Z2241,Z6914,Z2241,Z2241⟩,⟨Z3472,Z7834,Z3472,Z3472⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5216 u91 91) u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1415 u32 32),(R (R Z5865 u120 120) u127 127),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2455,Z7160,Z2455,Z2455⟩,Z3712⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z5390 u112 112),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1793,Z6262,Z1793,Z1793⟩,⟨(R u53 Z2732 53),Z7417,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3880⟩,⟨⟨(R u4 Z984 4),(R (R Z5535 u103 103) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),Z6581,(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩,⟨(R u57 Z2955 57),Z7637,(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R Z4524 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4600 u114 114),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1043 53),(R Z5560 u114 114),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2140,Z6719,Z2140,Z2140⟩,⟨(R Z3075 u64 64),Z7708,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u65 Z206 65),(R Z5109 u114 114),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u57 Z1244 57),(R Z5782 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2300,Z7018,Z2300,Z2300⟩,Z3550⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z5276 u127 127),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R (R Z1521 u14 14) u32 32),Z6022,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7223,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3763⟩,⟨⟨(R u15 Z765 15),(R (R Z5424 u91 91) u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u68 Z1854 68),(R Z6361 u94 94),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 (R u38 Z2763 38) 53),Z7472,(R u53 (R u38 Z2763 38) 53),(R u53 (R u38 Z2763 38) 53)⟩,(R Z4175 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4660 u112 112) u120 120),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1093,(R (R Z5581 u120 120) u124 124),Z1093,Z1093⟩,⟨Z2183,Z6803,Z2183,Z2183⟩,⟨Z3323,(R Z7756 u94 94),Z3323,Z3323⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R Z5164 u127 127),(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨Z1311,(R (R Z5817 u112 112) u114 114),Z1311,Z1311⟩,⟨(R u38 Z2359 38),Z7071,(R u38 Z2359 38),(R u38 Z2359 38)⟩,Z3596⟩,⟨⟨(R u68 Z580 68),(R (R Z5307 u120 120) u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1637 96),Z6110,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2666,(R Z7254 u94 94),Z2666,Z2666⟩,Z3801⟩,⟨⟨Z887,(R (R Z5472 u91 91) u127 127),Z887,Z887⟩,⟨(R u38 Z1929 38),(R Z6454 u94 94),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R Z2881 u64 64),(R Z7512 u94 94),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z4258⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4696 u120 120),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1151,(R (R Z5729 u103 103) u124 124),Z1151,Z1151⟩,⟨Z2225,Z6871,Z2225,Z2225⟩,⟨Z3376,Z7803,Z3376,Z3376⟩⟩,⟨⟨(R u68 Z367 68),(R Z5186 u127 127),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1343,(R (R (R Z5842 u112 112) u114 114) u127 127),Z1343,Z1343⟩,⟨Z2412,Z7120,Z2412,Z2412⟩,Z3651⟩,⟨⟨(R u78 Z680 78),(R (R Z5370 u103 103) u124 124),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u38 Z1724 38),(R Z6193 u94 94),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R (R (R Z2714 u114 114) u120 120) u124 124),Z7290,(R (R (R Z2714 u114 114) u120 120) u124 124),(R (R (R Z2714 u114 114) u120 120) u124 124)⟩,Z3840⟩,⟨⟨Z950,(R (R (R Z5493 u91 91) u112 112) u127 127),Z950,Z950⟩,⟨Z1998,(R Z6545 u94 94),Z1998,Z1998⟩,⟨(R u121 Z2936 121),Z7576,(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R (R Z4358 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z5081 u112 112),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1186,(R Z5761 u112 112),Z1186,Z1186⟩,⟨Z2248,Z6934,Z2248,Z2248⟩,⟨Z3493,Z7840,Z3493,Z3493⟩⟩,⟨⟨(R u65 Z427 65),(R Z5224 u103 103),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1444 u91 91) u124 124),Z5954,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2461,Z7170,Z2461,Z2461⟩,Z3725⟩,⟨⟨(R u15 Z707 15),(R Z5396 u127 127),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R Z1814 u103 103),Z6294,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2738 117),Z7431,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3884⟩,⟨⟨(R u4 Z990 4),(R (R Z5541 u103 103) u127 127),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u57 Z2089 57),Z6606,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2982 121),(R Z7644 u94 94),(R u121 Z2982 121),(R u121 Z2982 121)⟩,(R (R Z4540 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4624 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1059 117),(R (R Z5566 u112 112) u114 114),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2149,Z6734,Z2149,Z2149⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7723,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z218 65),(R Z5114 u127 127),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1270 121),(R Z5789 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2320,Z7028,Z2320,Z2320⟩,Z3570⟩,⟨⟨Z546,(R Z5289 u124 124),Z546,Z546⟩,⟨Z1564,Z6050,Z1564,Z1564⟩,⟨Z2582,Z7229,Z2582,Z2582⟩,Z3780⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R (R Z5430 u91 91) u127 127),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u68 Z1862 68),Z6382,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2808 53),Z7477,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z4190⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4672 u112 112) u127 127),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1114,(R (R Z5710 u103 103) u112 112),Z1114,Z1114⟩,⟨Z2187,Z6826,Z2187,Z2187⟩,⟨Z3335,Z7770,Z3335,Z3335⟩⟩,⟨⟨(R u4 Z339 4),(R Z5169 u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1317,(R Z5823 u114 114),Z1317,Z1317⟩,⟨(R u126 (R u78 Z2393 78) 126),Z7077,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3603⟩,⟨⟨(R u68 Z589 68),(R Z5319 u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z6126,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2672,Z7263,Z2672,Z2672⟩,Z3808⟩,⟨⟨Z911,(R Z5476 u91 91),Z911,Z911⟩,⟨(R u38 Z1941 38),(R Z6493 u94 94),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u57 Z2918 57),(R Z7525 u94 94),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z4290 u114 114)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4710 u120 120) u124 124),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1160,(R (R (R Z5735 u103 103) u112 112) u124 124),Z1160,Z1160⟩,⟨Z2233,Z6889,Z2233,Z2233⟩,⟨Z3415,Z7810,Z3415,Z3415⟩⟩,⟨⟨(R u68 Z377 68),(R Z5201 u112 112),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1358,(R (R (R Z5851 u112 112) u124 124) u127 127),Z1358,Z1358⟩,⟨(R u15 Z2417 15),Z7125,(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3675⟩,⟨⟨(R u78 Z687 78),(R Z5376 u114 114),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R Z1761 u102 102) u114 114),Z6226,(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨(R (R (R Z2718 u114 114) u120 120) u124 124),Z7309,(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R (R Z2718 u114 114) u120 120) u124 124)⟩,Z3859⟩,⟨⟨(R Z967 u91 91),(R (R Z5499 u91 91) u120 120),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2038,(R Z6553 u94 94),Z2038,Z2038⟩,⟨(R u121 Z2943 121),(R Z7595 u94 94),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z4382⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5085 u124 124),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1203 u32 32),(R Z5767 u127 127),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2256,Z6948,Z2256,Z2256⟩,Z3501⟩,⟨⟨Z440,(R Z5231 u120 120),Z440,Z440⟩,⟨Z1469,Z5974,Z1469,Z1469⟩,⟨Z2469,Z7182,Z2469,Z2469⟩,Z3730⟩,⟨⟨(R u15 Z711 15),(R (R Z5402 u112 112) u127 127),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u4 Z1825 4),(R Z6309 u94 94),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2744 117),Z7441,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z4126⟩,⟨⟨(R u68 Z1006 68),(R Z5545 u114 114),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u121 Z2112 121),Z6622,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3002 57),Z7674,(R u57 Z3002 57),(R u57 Z3002 57)⟩,Z4556⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4637 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1076,(R (R Z5571 u112 112) u127 127),Z1076,Z1076⟩,⟨Z2159,Z6751,Z2159,Z2159⟩,⟨(R Z3232 u64 64),Z7730,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 Z262 78),(R Z5151 u114 114),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1288,(R Z5795 u127 127),Z1288,Z1288⟩,⟨(R Z2344 u125 125),(R Z7043 u94 94),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3582⟩,⟨⟨(R u4 Z557 4),(R (R Z5294 u112 112) u120 120),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1568,Z6066,Z1568,Z1568⟩,⟨Z2635,Z7242,Z2635,Z2635⟩,Z3786⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5458 u91 91) u103 103) u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u53 (R u38 Z1874 38) 53),Z6406,(R u53 (R u38 Z1874 38) 53),(R u53 (R u38 Z1874 38) 53)⟩,⟨(R u53 Z2819 53),Z7483,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z4214⟩⟩,⟨⟨⟨Z88,(R (R Z4680 u114 114) u120 120),Z88,Z88⟩,⟨Z1125,(R (R Z5716 u103 103) u127 127),Z1125,Z1125⟩,⟨Z2212,Z6837,Z2212,Z2212⟩,⟨Z3351,Z7779,Z3351,Z3351⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z5175 u112 112) u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1330,(R Z5828 u120 120),Z1330,Z1330⟩,⟨Z2404,Z7089,Z2404,Z2404⟩,Z3633⟩,⟨⟨(R u15 Z615 15),(R (R Z5324 u91 91) u124 124),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z6138,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2679,Z7275,Z2679,Z2679⟩,Z3827⟩,⟨⟨(R Z916 u114 114),(R (R Z5482 u91 91) u114 114),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u38 Z1946 38),Z6510,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u57 Z2926 57),Z7535,(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R Z4310 u127 127)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4726 u124 124) u127 127),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1172,(R (R Z5743 u103 103) u120 120),Z1172,Z1172⟩,⟨Z2237,Z6899,Z2237,Z2237⟩,⟨Z3422,Z7824,Z3422,Z3422⟩⟩,⟨⟨(R u1 Z389 1),(R Z5208 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1394,(R (R (R Z5857 u114 114) u120 120) u124 124),Z1394,Z1394⟩,⟨(R (R (R Z2448 u103 103) u112 112) u127 127),Z7139,(R (R (R Z2448 u103 103) u112 112) u127 127),(R (R (R Z2448 u103 103) u112 112) u127 127)⟩,Z3686⟩,⟨⟨(R u78 Z696 78),Z5382,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1765,Z6250,Z1765,Z1765⟩,⟨(R u53 Z2727 53),Z7351,(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3863⟩,⟨⟨(R u4 Z976 4),(R (R (R Z5505 u91 91) u120 120) u127 127),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R (R (R Z2077 u102 102) u103 103) u112 112) u120 120),(R Z6562 u94 94),(R (R (R (R Z2077 u102 102) u103 103) u112 112) u120 120),(R (R (R (R Z2077 u102 102) u103 103) u112 112) u120 120)⟩,⟨(R u57 Z2948 57),Z7616,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4406 u120 120)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5094 u91 91),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u96 Z1210 96),(R (R Z5771 u112 112) u124 124),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2270,Z6976,Z2270,Z2270⟩,Z3531⟩,⟨⟨(R Z466 u14 14),(R (R Z5265 u103 103) u124 124),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1473,(R Z5989 u94 94),Z1473,Z1473⟩,⟨(R Z2478 u64 64),(R Z7192 u94 94),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3738⟩,⟨⟨(R u15 Z716 15),(R (R Z5407 u114 114) u127 127),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u4 Z1833 4),Z6322,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2751 117),(R Z7450 u94 94),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z4134⟩,⟨⟨(R u68 Z1013 68),(R Z5550 u127 127),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u121 Z2121 121),Z6662,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3012 57),Z7685,(R u57 Z3012 57),(R u57 Z3012 57)⟩,(R Z4574 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4587 u127 127),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u53 Z1032 53),(R Z5556 u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2136,Z6702,Z2136,Z2136⟩,⟨Z3072,Z7701,Z3072,Z3072⟩⟩,⟨⟨(R u1 Z181 1),(R (R Z5101 u91 91) u127 127),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1235,(R (R Z5778 u114 114) u127 127),Z1235,Z1235⟩,⟨(R (R Z2294 u112 112) u124 124),Z7006,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,Z3546⟩,⟨⟨Z493,(R Z5271 u114 114),Z493,Z493⟩,⟨(R (R Z1498 u94 94) u125 125),Z6006,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7205 u94 94),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3759⟩,⟨⟨(R u15 Z723 15),(R (R Z5414 u120 120) u127 127),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u68 Z1848 68),Z6350,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2757 53),Z7468,(R u53 Z2757 53),(R u53 Z2757 53)⟩,(R Z4168 u114 114)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4652 u112 112) u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1087,(R Z5577 u120 120),Z1087,Z1087⟩,⟨Z2176,Z6795,Z2176,Z2176⟩,⟨Z3317,(R Z7746 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z301 15),(R Z5158 u112 112),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1302,(R Z5807 u120 120),Z1302,Z1302⟩,⟨Z2349,Z7066,Z2349,Z2349⟩,Z3591⟩,⟨⟨(R u4 Z566 4),(R (R Z5302 u114 114) u127 127),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u15 Z1573 15),Z6082,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2661,(R Z7250 u94 94),Z2661,Z2661⟩,Z3797⟩,⟨⟨Z864,(R (R Z5466 u91 91) u112 112),Z864,Z864⟩,⟨(R u117 Z1914 117),Z6442,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2865,Z7503,Z2865,Z2865⟩,(R Z4242 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4690 u114 114) u127 127),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1131,(R (R Z5725 u103 103) u112 112),Z1131,Z1131⟩,⟨Z2222,Z6857,Z2222,Z2222⟩,⟨Z3359,Z7789,Z3359,Z3359⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z5182 u114 114) u127 127),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1339 u94 94),(R (R Z5838 u112 112) u114 114),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2409,Z7112,Z2409,Z2409⟩,Z3644⟩,⟨⟨(R u78 Z635 78),(R Z5337 u124 124),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u65 Z1694 65),Z6162,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2689,Z7285,Z2689,Z2689⟩,Z3835⟩,⟨⟨Z941,(R (R (R Z5488 u91 91) u112 112) u114 114),Z941,Z941⟩,⟨Z1984,(R Z6537 u94 94),Z1984,Z1984⟩,⟨(R u121 Z2932 121),Z7553,(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R (R Z4344 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5070 u124 124),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1180,(R Z5755 u114 114),Z1180,Z1180⟩,⟨Z2242,Z6917,Z2242,Z2242⟩,⟨Z3488,Z7835,Z3488,Z3488⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5218 u91 91) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1420 u32 32),(R (R Z5867 u124 124) u127 127),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2456,Z7161,Z2456,Z2456⟩,Z3713⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z5391 u114 114),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1794,Z6270,Z1794,Z1794⟩,⟨(R u53 Z2735 53),Z7421,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3881⟩,⟨⟨(R u4 Z986 4),(R Z5537 u103 103),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R (R (R Z2082 u102 102) u112 112) u120 120),Z6590,(R (R (R Z2082 u102 102) u112 112) u120 120),(R (R (R Z2082 u102 102) u112 112) u120 120)⟩,⟨(R u57 Z2956 57),Z7639,(R u57 Z2956 57),(R u57 Z2956 57)⟩,(R (R Z4528 u103 103) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4608 u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1053 117),(R Z5562 u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2141,Z6725,Z2141,Z2141⟩,⟨Z3076,Z7712,Z3076,Z3076⟩⟩,⟨⟨(R u65 Z212 65),Z5110,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 Z1245 57),(R (R Z5783 u120 120) u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2316,Z7022,Z2316,Z2316⟩,Z3563⟩,⟨⟨(R Z543 u91 91),(R Z5278 u112 112),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R (R (R Z1523 u14 14) u32 32) u62 62),Z6034,(R (R (R Z1523 u14 14) u32 32) u62 62),(R (R (R Z1523 u14 14) u32 32) u62 62)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7225,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3775⟩,⟨⟨(R u15 Z767 15),(R (R Z5425 u91 91) u114 114),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u68 Z1857 68),(R Z6362 u94 94),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u126 (R u117 Z2788 117) 126),Z7474,(R u126 (R u117 Z2788 117) 126),(R u126 (R u117 Z2788 117) 126)⟩,(R Z4178 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4662 u112 112) u124 124),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1098,(R (R Z5583 u120 120) u127 127),Z1098,Z1098⟩,⟨Z2184,Z6816,Z2184,Z2184⟩,⟨Z3325,(R Z7760 u94 94),Z3325,Z3325⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R Z5165 u112 112),(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨Z1312,(R (R Z5819 u112 112) u120 120),Z1312,Z1312⟩,⟨(R u126 Z2380 126),(R Z7072 u94 94),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3599⟩,⟨⟨(R u68 Z581 68),(R (R Z5309 u120 120) u127 127),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1638 96),Z6114,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2667,(R Z7255 u94 94),Z2667,Z2667⟩,Z3803⟩,⟨⟨Z888,(R Z5473 u91 91),Z888,Z888⟩,⟨(R u38 Z1935 38),Z6457,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R Z2883 u64 64),Z7514,(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R Z4272 u103 103)⟩⟩,⟨⟨⟨(R u4 Z143 4),(R Z4698 u124 124),(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z1153,(R (R Z5731 u103 103) u127 127),Z1153,Z1153⟩,⟨Z2226,Z6872,Z2226,Z2226⟩,⟨Z3378,Z7804,Z3378,Z3378⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z5187 u120 120) u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1346,(R (R Z5843 u112 112) u120 120),Z1346,Z1346⟩,⟨Z2413,Z7122,Z2413,Z2413⟩,Z3671⟩,⟨⟨(R u78 Z682 78),(R (R Z5372 u103 103) u127 127),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1726,Z6202,Z1726,Z1726⟩,⟨(R (R Z2715 u114 114) u120 120),Z7296,(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩,Z3841⟩,⟨⟨Z956,(R (R (R Z5495 u91 91) u114 114) u120 120),Z956,Z956⟩,⟨Z2001,(R Z6546 u94 94),Z2001,Z2001⟩,⟨(R u121 Z2937 121),Z7582,(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R (R Z4359 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5082 u114 114),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1192,(R Z5762 u114 114),Z1192,Z1192⟩,⟨Z2253,Z6940,Z2253,Z2253⟩,⟨Z3495,Z7843,Z3495,Z3495⟩⟩,⟨⟨(R u65 Z428 65),Z5227,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1447,Z5962,Z1447,Z1447⟩,⟨Z2463,Z7173,Z2463,Z2463⟩,Z3726⟩,⟨⟨(R u15 Z708 15),(R (R Z5397 u112 112) u114 114),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1815,Z6298,Z1815,Z1815⟩,⟨(R u117 Z2740 117),Z7438,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3885⟩,⟨⟨(R u68 Z999 68),Z5542,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u57 Z2091 57),Z6610,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2999,(R Z7649 u94 94),Z2999,Z2999⟩,(R (R Z4542 u103 103) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4626 u114 114),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1064 117),(R Z5567 u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2151,Z6736,Z2151,Z2151⟩,⟨(R u128 (R u126 Z3195 126) 128),Z7725,(R u128 (R u126 Z3195 126) 128),(R u128 (R u126 Z3195 126) 128)⟩⟩,⟨⟨Z225,(R (R Z5145 u103 103) u124 124),Z225,Z225⟩,⟨(R u121 Z1271 121),(R Z5790 u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2321,Z7031,Z2321,Z2321⟩,Z3575⟩,⟨⟨(R u4 Z548 4),(R Z5291 u127 127),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u15 Z1565 15),Z6054,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2585,Z7232,Z2585,Z2585⟩,Z3782⟩,⟨⟨Z811,(R (R Z5454 u91 91) u103 103),Z811,Z811⟩,⟨(R u68 Z1863 68),Z6390,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2809 53),Z7479,(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R Z4194 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4674 u114 114),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1121,(R (R Z5711 u103 103) u114 114),Z1121,Z1121⟩,⟨Z2188,Z6827,Z2188,Z2188⟩,⟨Z3337,Z7772,Z3337,Z3337⟩⟩,⟨⟨(R u4 Z340 4),(R Z5171 u127 127),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1322,(R (R Z5824 u114 114) u120 120),Z1322,Z1322⟩,⟨Z2401,Z7080,Z2401,Z2401⟩,Z3613⟩,⟨⟨(R u68 Z590 68),(R (R Z5320 u91 91) u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1649 96),(R Z6129 u94 94),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2673,Z7266,Z2673,Z2673⟩,Z3809⟩,⟨⟨(R Z913 u114 114),(R (R Z5478 u91 91) u124 124),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u38 Z1942 38),(R Z6494 u94 94),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u57 Z2920 57),(R Z7527 u94 94),(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R Z4298 u120 120)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4712 u120 120) u124 124),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1161,(R (R (R Z5737 u103 103) u112 112) u127 127),Z1161,Z1161⟩,⟨Z2234,(R Z6891 u94 94),Z2234,Z2234⟩,⟨Z3417,Z7812,Z3417,Z3417⟩⟩,⟨⟨(R u68 Z378 68),(R Z5202 u114 114),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1363,(R (R Z5853 u114 114) u120 120),Z1363,Z1363⟩,⟨Z2418,Z7126,Z2418,Z2418⟩,Z3677⟩,⟨⟨(R u78 Z689 78),(R Z5378 u120 120),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1762 u114 114),Z6234,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u53 Z2724 53),Z7330,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3860⟩,⟨⟨(R Z969 u91 91),(R (R Z5500 u91 91) u124 124),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u38 Z2042 38),(R Z6557 u94 94),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u121 Z2944 121),Z7599,(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4393 u112 112)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5087 u127 127),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1205,(R (R Z5768 u112 112) u114 114),Z1205,Z1205⟩,⟨Z2264,Z6965,Z2264,Z2264⟩,Z3505⟩,⟨⟨(R Z461 u14 14),(R Z5232 u124 124),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1470,Z5978,Z1470,Z1470⟩,⟨Z2472,Z7185,Z2472,Z2472⟩,Z3733⟩,⟨⟨(R u15 Z712 15),(R Z5403 u114 114),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u4 Z1827 4),(R Z6310 u94 94),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2745 117),Z7442,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z4127⟩,⟨⟨(R u68 Z1008 68),Z5546,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u121 Z2115 121),Z6630,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3003 57),Z7675,(R u57 Z3003 57),(R u57 Z3003 57)⟩,(R Z4563 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4639 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1077,(R Z5572 u114 114),Z1077,Z1077⟩,⟨Z2161,Z6752,Z2161,Z2161⟩,⟨(R Z3233 u64 64),(R Z7733 u94 94),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z268 78),(R Z5153 u120 120),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1290,(R (R Z5796 u112 112) u114 114),Z1290,Z1290⟩,⟨(R Z2345 u125 125),Z7044,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3583⟩,⟨⟨(R u4 Z560 4),(R (R Z5295 u112 112) u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u15 Z1569 15),Z6070,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2649,Z7244,Z2649,Z2649⟩,Z3787⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5460 u91 91) u103 103) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u53 (R u38 Z1879 38) 53),(R Z6409 u94 94),(R u53 (R u38 Z1879 38) 53),(R u53 (R u38 Z1879 38) 53)⟩,⟨(R u53 Z2820 53),Z7484,(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R Z4226 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4681 u114 114) u124 124),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1126 u94 94),(R Z5717 u103 103),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2216,(R Z6840 u94 94),Z2216,Z2216⟩,⟨Z3352,Z7782,Z3352,Z3352⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z5177 u112 112) u127 127),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1335 u94 94),(R Z5829 u124 124),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u15 Z2405 15),Z7093,(R u15 Z2405 15),(R u15 Z2405 15)⟩,Z3637⟩,⟨⟨(R u78 Z631 78),(R (R Z5326 u91 91) u127 127),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z6142,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2680,Z7276,Z2680,Z2680⟩,Z3828⟩,⟨⟨Z917,(R Z5483 u91 91),Z917,Z917⟩,⟨(R u38 Z1948 38),Z6514,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u57 Z2927 57),Z7536,(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R Z4316 u91 91)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4728 u124 124) u127 127),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1176,(R (R (R Z5747 u103 103) u120 120) u124 124),Z1176,Z1176⟩,⟨Z2238,Z6901,Z2238,Z2238⟩,⟨Z3465,Z7827,Z3465,Z3465⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5211 u91 91) u103 103),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1398,(R (R (R Z5859 u114 114) u120 120) u127 127),Z1398,Z1398⟩,⟨(R (R (R Z2450 u79 79) u112 112) u127 127),Z7143,(R (R (R Z2450 u79 79) u112 112) u127 127),(R (R (R Z2450 u79 79) u112 112) u127 127)⟩,Z3707⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z5383 u112 112),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1782,(R Z6253 u94 94),Z1782,Z1782⟩,⟨(R u53 Z2728 53),Z7364,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3866⟩,⟨⟨(R u4 Z978 4),(R (R (R Z5507 u91 91) u124 124) u127 127),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R (R (R Z2078 u102 102) u103 103) u112 112),Z6570,(R (R (R Z2078 u102 102) u103 103) u112 112),(R (R (R Z2078 u102 102) u103 103) u112 112)⟩,⟨(R u57 Z2949 57),Z7621,(R u57 Z2949 57),(R u57 Z2949 57)⟩,(R Z4410 u124 124)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z5095 u91 91) u112 112),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u96 Z1213 96),(R (R Z5773 u112 112) u127 127),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R (R Z2289 u112 112) u124 124),Z6978,(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,Z3534⟩,⟨⟨(R u78 Z472 78),(R (R Z5267 u103 103) u127 127),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1485,(R Z5990 u94 94),Z1485,Z1485⟩,⟨(R Z2479 u64 64),Z7196,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3739⟩,⟨⟨(R u15 Z717 15),(R Z5408 u120 120),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u4 Z1834 4),Z6326,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R (R u117 Z2752 117) u125 125),Z7455,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,(R Z4148 u103 103)⟩,⟨⟨(R u68 Z1015 68),Z5551,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u121 Z2123 121),Z6666,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3013 57),(R Z7689 u94 94),(R u57 Z3013 57),(R u57 Z3013 57)⟩,(R Z4575 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4588 u127 127),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u53 Z1038 53),(R Z5558 u127 127),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2137,Z6713,Z2137,Z2137⟩,⟨(R Z3073 u64 64),Z7703,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u1 Z186 1),Z5105,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u57 Z1239 57),(R Z5779 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2295,Z7010,Z2295,Z2295⟩,Z3547⟩,⟨⟨(R u15 Z512 15),(R Z5273 u120 120),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R Z1499 u125 125),Z6010,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7217 u94 94),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3761⟩,⟨⟨(R u15 Z731 15),(R (R Z5416 u124 124) u127 127),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u68 Z1851 68),Z6354,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 (R u38 Z2759 38) 53),Z7470,(R u53 (R u38 Z2759 38) 53),(R u53 (R u38 Z2759 38) 53)⟩,(R Z4173 u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4655 u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1088,(R Z5578 u124 124),Z1088,Z1088⟩,⟨Z2177,(R Z6796 u94 94),Z2177,Z2177⟩,⟨Z3319,(R Z7754 u94 94),Z3319,Z3319⟩⟩,⟨⟨(R Z328 u79 79),(R Z5159 u114 114),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1305,(R (R Z5813 u120 120) u127 127),Z1305,Z1305⟩,⟨(R u38 Z2350 38),Z7069,(R u38 Z2350 38),(R u38 Z2350 38)⟩,Z3593⟩,⟨⟨(R u68 Z574 68),(R Z5303 u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1581 96),Z6094,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2663,(R Z7251 u94 94),Z2663,Z2663⟩,Z3799⟩,⟨⟨Z882,(R (R Z5467 u91 91) u114 114),Z882,Z882⟩,⟨(R u117 Z1917 117),Z6450,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2878,Z7509,Z2878,Z2878⟩,(R Z4250 u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4692 u114 114) u127 127),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1134,(R (R Z5726 u103 103) u114 114),Z1134,Z1134⟩,⟨Z2223,Z6860,Z2223,Z2223⟩,⟨Z3373,Z7791,Z3373,Z3373⟩⟩,⟨⟨(R u68 Z365 68),(R Z5183 u120 120),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1340 u94 94),(R (R (R Z5839 u112 112) u114 114) u120 120),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u15 Z2410 15),Z7114,(R u15 Z2410 15),(R u15 Z2410 15)⟩,Z3647⟩,⟨⟨(R Z651 u79 79),(R Z5339 u127 127),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1706,Z6170,Z1706,Z1706⟩,⟨Z2690,Z7287,Z2690,Z2690⟩,Z3837⟩,⟨⟨Z942,(R (R (R Z5490 u91 91) u112 112) u120 120),Z942,Z942⟩,⟨Z1986,(R Z6538 u94 94),Z1986,Z1986⟩,⟨(R u121 Z2933 121),Z7561,(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R (R Z4346 u91 91) u114 114)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z5078,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1181,(R Z5758 u124 124),Z1181,Z1181⟩,⟨Z2243,Z6929,Z2243,Z2243⟩,⟨Z3489,Z7837,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5219 u91 91) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1431 96),(R (R (R Z5870 u120 120) u124 124) u127 127),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2458,Z7165,Z2458,Z2458⟩,Z3718⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z5393 u120 120),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1805,Z6282,Z1805,Z1805⟩,⟨(R u53 Z2736 53),Z7425,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3882⟩,⟨⟨(R u4 Z987 4),(R (R Z5538 u103 103) u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2083,Z6594,Z2083,Z2083⟩,⟨(R u126 (R u121 Z2978 121) 126),Z7640,(R u126 (R u121 Z2978 121) 126),(R u126 (R u121 Z2978 121) 126)⟩,(R (R Z4532 u103 103) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4610 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1056 117),(R Z5563 u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2145,Z6728,Z2145,Z2145⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7720,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z213 65),(R Z5111 u120 120),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u57 Z1248 57),(R (R Z5785 u120 120) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2318,Z7023,Z2318,Z2318⟩,Z3566⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z5285 u112 112),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R (R (R Z1526 u14 14) u32 32) u62 62),Z6038,(R (R (R Z1526 u14 14) u32 32) u62 62),(R (R (R Z1526 u14 14) u32 32) u62 62)⟩,⟨Z2576,Z7227,Z2576,Z2576⟩,Z3776⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z5427 u91 91) u120 120),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u68 Z1859 68),Z6370,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2806,Z7475,Z2806,Z2806⟩,(R Z4179 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4664 u112 112) u124 124),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1101,(R (R Z5585 u124 124) u127 127),Z1101,Z1101⟩,⟨Z2185,Z6818,Z2185,Z2185⟩,⟨Z3331,(R Z7763 u94 94),Z3331,Z3331⟩⟩,⟨⟨Z334,(R Z5166 u114 114),Z334,Z334⟩,⟨Z1313,(R (R Z5820 u112 112) u124 124),Z1313,Z1313⟩,⟨(R u78 Z2381 78),Z7074,(R u78 Z2381 78),(R u78 Z2381 78)⟩,Z3601⟩,⟨⟨(R u68 Z586 68),(R (R Z5311 u124 124) u127 127),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z6118,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2668,Z7259,Z2668,Z2668⟩,Z3805⟩,⟨⟨Z895,(R (R Z5474 u91 91) u112 112),Z895,Z895⟩,⟨(R u38 Z1937 38),Z6462,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R Z2885 u64 64),Z7520,(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z4274⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4699 u124 124),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1154,(R (R (R Z5732 u103 103) u112 112) u114 114),Z1154,Z1154⟩,⟨Z2230,Z6878,Z2230,Z2230⟩,⟨Z3412,Z7805,Z3412,Z3412⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z5189 u120 120) u127 127),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1347,(R (R (R Z5847 u112 112) u120 120) u124 124),Z1347,Z1347⟩,⟨Z2415,Z7123,Z2415,Z2415⟩,Z3672⟩,⟨⟨(R u78 Z683 78),Z5374,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u38 Z1729 38),Z6206,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R (R Z2716 u114 114) u124 124),Z7301,(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,Z3854⟩,⟨⟨(R Z964 u91 91),(R (R (R Z5496 u91 91) u114 114) u124 124),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u38 Z2032 38),(R Z6549 u94 94),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u121 Z2938 121),Z7584,(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R (R Z4366 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z5083,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1195,(R Z5764 u120 120),Z1195,Z1195⟩,⟨Z2254,Z6943,Z2254,Z2254⟩,⟨Z3498,Z7849,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z431 65),(R Z5228 u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1450,Z5966,Z1450,Z1450⟩,⟨Z2465,Z7177,Z2465,Z2465⟩,Z3727⟩,⟨⟨(R u15 Z709 15),(R (R Z5399 u112 112) u120 120),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1818,Z6302,Z1818,Z1818⟩,⟨(R u117 Z2741 117),Z7439,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3886⟩,⟨⟨(R u68 Z1002 68),Z5543,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u57 Z2093 57),Z6614,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3000 57),(R Z7650 u94 94),(R u57 Z3000 57),(R u57 Z3000 57)⟩,(R (R Z4544 u103 103) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4628 u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1067 117),(R (R Z5568 u112 112) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2154,Z6742,Z2154,Z2154⟩,⟨(R u128 (R u126 Z3198 126) 128),Z7727,(R u128 (R u126 Z3198 126) 128),(R u128 (R u126 Z3198 126) 128)⟩⟩,⟨⟨Z228,(R (R Z5147 u103 103) u127 127),Z228,Z228⟩,⟨(R u121 Z1279 121),(R Z5792 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2325,Z7034,Z2325,Z2325⟩,Z3578⟩,⟨⟨(R u4 Z551 4),(R (R Z5292 u112 112) u114 114),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1566,Z6058,Z1566,Z1566⟩,⟨Z2623,Z7234,Z2623,Z2623⟩,Z3783⟩,⟨⟨(R u1 Z814 1),(R (R Z5456 u91 91) u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1864 68),Z6394,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2810 53),Z7480,(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R Z4196 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4676 u114 114),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1123 u94 94),(R (R Z5713 u103 103) u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2189,Z6831,Z2189,Z2189⟩,⟨Z3339,Z7776,Z3339,Z3339⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z5172 u112 112) u114 114),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1328,(R (R Z5825 u114 114) u124 124),Z1328,Z1328⟩,⟨Z2402,Z7083,Z2402,Z2402⟩,Z3620⟩,⟨⟨(R u68 Z592 68),(R (R Z5321 u91 91) u114 114),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z6130 u94 94),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2677,Z7272,Z2677,Z2677⟩,Z3823⟩,⟨⟨(R Z914 u114 114),(R (R Z5480 u91 91) u127 127),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u38 Z1943 38),Z6498,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u57 Z2921 57),(R Z7528 u94 94),(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R Z4302 u124 124)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4718 u120 120) u127 127),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1163,(R (R (R Z5740 u103 103) u114 114) u124 124),Z1163,Z1163⟩,⟨Z2235,Z6895,Z2235,Z2235⟩,⟨Z3418,Z7818,Z3418,Z3418⟩⟩,⟨⟨(R u68 Z379 68),(R Z5204 u120 120),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1364,(R (R Z5854 u114 114) u124 124),Z1364,Z1364⟩,⟨(R u15 Z2420 15),(R Z7131 u94 94),(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3682⟩,⟨⟨(R u78 Z691 78),(R Z5379 u124 124),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R (R Z1763 u102 102) u114 114),Z6238,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R u53 Z2725 53),Z7347,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3861⟩,⟨⟨Z970,(R (R Z5502 u91 91) u127 127),Z970,Z970⟩,⟨(R u38 Z2044 38),(R Z6558 u94 94),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R (R u121 Z2945 121) u125 125),Z7601,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩,(R Z4395 u112 112)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5088 u91 91),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1207 u32 32),(R Z5769 u112 112),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2266,Z6966,Z2266,Z2266⟩,Z3506⟩,⟨⟨(R Z462 u14 14),(R Z5234 u127 127),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1471,Z5982,Z1471,Z1471⟩,⟨(R Z2475 u64 64),Z7190,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3735⟩,⟨⟨(R u15 Z713 15),(R (R Z5404 u114 114) u120 120),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u4 Z1828 4),Z6314,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2747 117),(R Z7447 u94 94),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z4128⟩,⟨⟨(R u68 Z1010 68),(R Z5547 u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u121 Z2117 121),Z6646,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3010 57),Z7676,(R u57 Z3010 57),(R u57 Z3010 57)⟩,(R Z4564 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4646 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1078,(R (R Z5573 u114 114) u120 120),Z1078,Z1078⟩,⟨Z2162,(R Z6754 u94 94),Z2162,Z2162⟩,⟨(R Z3234 u64 64),(R Z7735 u94 94),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z277 u102 102),(R Z5154 u124 124),(R Z277 u102 102),(R Z277 u102 102)⟩,⟨Z1291,(R (R Z5798 u112 112) u120 120),Z1291,Z1291⟩,⟨(R Z2346 u125 125),Z7047,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3585⟩,⟨⟨(R u4 Z561 4),(R (R Z5297 u112 112) u127 127),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u15 Z1570 15),Z6074,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2657,Z7245,Z2657,Z2657⟩,Z3789⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5461 u91 91) u103 103) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u53 Z1885 53),(R Z6410 u94 94),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2821 53),Z7486,(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R Z4228 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4682 u114 114) u124 124),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1127 u94 94),(R (R Z5718 u103 103) u112 112),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2219,(R Z6842 u94 94),Z2219,Z2219⟩,⟨Z3353,Z7783,Z3353,Z3353⟩⟩,⟨⟨(R u4 Z351 4),(R Z5178 u114 114),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1336 u94 94),(R (R Z5832 u120 120) u124 124),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2406,Z7098,Z2406,Z2406⟩,Z3639⟩,⟨⟨(R u78 Z632 78),(R Z5333 u112 112),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u1 Z1663 1),Z6146,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2681,Z7279,Z2681,Z2681⟩,Z3829⟩,⟨⟨Z935,(R (R Z5484 u91 91) u120 120),Z935,Z935⟩,⟨(R u38 Z1949 38),Z6526,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u57 Z2928 57),Z7537,(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R (R Z4328 u91 91) u103 103)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5066 u112 112),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1177,(R (R (R Z5749 u103 103) u120 120) u127 127),Z1177,Z1177⟩,⟨Z2239,Z6902,Z2239,Z2239⟩,⟨Z3470,Z7830,Z3470,Z3470⟩⟩,⟨⟨(R u1 Z395 1),(R Z5214 u91 91),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1403,(R (R (R Z5861 u114 114) u124 124) u127 127),Z1403,Z1403⟩,⟨(R (R (R (R Z2451 u79 79) u103 103) u112 112) u127 127),Z7148,(R (R (R (R Z2451 u79 79) u103 103) u112 112) u127 127),(R (R (R (R Z2451 u79 79) u103 103) u112 112) u127 127)⟩,Z3708⟩,⟨⟨(R u78 Z700 78),(R Z5387 u124 124),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1787,(R Z6254 u94 94),Z1787,Z1787⟩,⟨(R u53 Z2729 53),Z7395,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3868⟩,⟨⟨(R u4 Z980 4),(R Z5532 u103 103),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R (R (R Z2079 u102 102) u103 103) u120 120),Z6577,(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z2079 u102 102) u103 103) u120 120)⟩,⟨(R u57 Z2950 57),(R Z7633 u94 94),(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R Z4418 u127 127)⟩⟩,⟨⟨⟨Z175,(R (R Z5096 u91 91) u114 114),Z175,Z175⟩,⟨(R u96 Z1219 96),(R Z5774 u114 114),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R (R Z2291 u112 112) u124 124),Z6986,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,Z3536⟩,⟨⟨(R u78 Z478 78),Z5268,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5994,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2507,Z7197,Z2507,Z2507⟩,Z3741⟩,⟨⟨(R u15 Z718 15),(R Z5409 u124 124),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u4 Z1836 4),Z6330,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2753,Z7459,Z2753,Z2753⟩,Z4150⟩,⟨⟨(R u68 Z1016 68),(R Z5552 u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u121 Z2125 121),Z6673,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3014 57),(R Z7691 u94 94),(R u57 Z3014 57),(R u57 Z3014 57)⟩,(R Z4578 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4596 u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u53 Z1041 53),(R Z5559 u112 112),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2138,Z6716,Z2138,Z2138⟩,⟨(R Z3074 u64 64),Z7707,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u65 Z202 65),(R Z5108 u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u57 Z1242 57),(R Z5780 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2297,Z7016,Z2297,Z2297⟩,Z3548⟩,⟨⟨Z517,(R Z5274 u124 124),Z517,Z517⟩,⟨Z1505,Z6018,Z1505,Z1505⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7221,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3762⟩,⟨⟨Z758,(R Z5423 u91 91),Z758,Z758⟩,⟨(R u68 Z1853 68),Z6358,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2760 53),Z7471,(R u53 Z2760 53),(R u53 Z2760 53)⟩,(R Z4174 u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4659 u112 112) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1090,(R Z5580 u127 127),Z1090,Z1090⟩,⟨Z2179,Z6800,Z2179,Z2179⟩,⟨Z3321,(R Z7755 u94 94),Z3321,Z3321⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z5161 u120 120),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1310,(R (R Z5815 u124 124) u127 127),Z1310,Z1310⟩,⟨(R u38 Z2353 38),Z7070,(R u38 Z2353 38),(R u38 Z2353 38)⟩,Z3594⟩,⟨⟨(R u68 Z577 68),(R Z5306 u127 127),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R (R Z1605 u79 79) u91 91) u127 127),Z6102,(R (R (R Z1605 u79 79) u91 91) u127 127),(R (R (R Z1605 u79 79) u91 91) u127 127)⟩,⟨Z2665,(R Z7252 u94 94),Z2665,Z2665⟩,Z3800⟩,⟨⟨Z885,(R (R Z5469 u91 91) u120 120),Z885,Z885⟩,⟨(R u38 Z1925 38),(R Z6453 u94 94),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R Z2880 u64 64),Z7510,(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R Z4252 u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4694 u120 120),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1135,(R (R Z5728 u103 103) u120 120),Z1135,Z1135⟩,⟨Z2224,Z6861,Z2224,Z2224⟩,⟨Z3375,Z7792,Z3375,Z3375⟩⟩,⟨⟨(R u68 Z366 68),(R Z5184 u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1342,(R (R (R Z5840 u112 112) u114 114) u124 124),Z1342,Z1342⟩,⟨(R u15 Z2411 15),Z7115,(R u15 Z2411 15),(R u15 Z2411 15)⟩,Z3649⟩,⟨⟨(R u78 Z679 78),(R (R Z5369 u103 103) u120 120),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1712,Z6182,Z1712,Z1712⟩,⟨(R (R (R Z2713 u114 114) u120 120) u124 124),Z7288,(R (R (R Z2713 u114 114) u120 120) u124 124),(R (R (R Z2713 u114 114) u120 120) u124 124)⟩,Z3839⟩,⟨⟨Z943,(R (R (R Z5491 u91 91) u112 112) u124 124),Z943,Z943⟩,⟨Z1995,(R Z6541 u94 94),Z1995,Z1995⟩,⟨(R u121 Z2934 121),Z7567,(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R (R Z4354 u91 91) u120 120)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z5080,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1182,(R Z5760 u127 127),Z1182,Z1182⟩,⟨Z2245,Z6933,Z2245,Z2245⟩,⟨Z3491,Z7838,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5221 u91 91) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1432 96),Z5923,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2459,Z7168,Z2459,Z2459⟩,Z3719⟩,⟨⟨(R u15 Z706 15),(R Z5394 u124 124),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R Z1813 u103 103),Z6286,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2737 117),Z7428,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3883⟩,⟨⟨(R u4 Z989 4),(R (R Z5539 u103 103) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u57 Z2086 57),Z6602,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2979 121) 126),Z7641,(R u126 (R u121 Z2979 121) 126),(R u126 (R u121 Z2979 121) 126)⟩,(R (R Z4538 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4612 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1058 117),(R Z5565 u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2147,Z6733,Z2147,Z2147⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7721,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z214 65),(R Z5112 u124 124),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1268 121),(R (R Z5787 u124 124) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2319,Z7024,Z2319,Z2319⟩,Z3568⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z5288 u120 120),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1553,Z6046,Z1553,Z1553⟩,⟨Z2581,(R Z7228 u94 94),Z2581,Z2581⟩,Z3778⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R (R Z5428 u91 91) u124 124),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u68 Z1860 68),Z6378,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2807 53),Z7476,(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R Z4186 u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4670 u112 112) u127 127),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1108,(R Z5708 u103 103),Z1108,Z1108⟩,⟨Z2186,Z6823,Z2186,Z2186⟩,⟨Z3333,(R Z7766 u94 94),Z3333,Z3333⟩⟩,⟨⟨(R u4 Z335 4),(R Z5168 u120 120),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1316,(R (R Z5822 u112 112) u127 127),Z1316,Z1316⟩,⟨(R u126 (R u78 Z2384 78) 126),Z7076,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3602⟩,⟨⟨(R u68 Z587 68),(R Z5313 u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z6122,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2671,Z7261,Z2671,Z2671⟩,Z3806⟩,⟨⟨Z901,(R (R Z5475 u91 91) u114 114),Z901,Z901⟩,⟨(R u38 Z1939 38),Z6486,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u57 Z2917 57),(R Z7523 u94 94),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4289 u114 114)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4708 u127 127),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1155,(R (R (R Z5734 u103 103) u112 112) u120 120),Z1155,Z1155⟩,⟨Z2232,Z6886,Z2232,Z2232⟩,⟨Z3413,Z7806,Z3413,Z3413⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z5191 u124 124) u127 127),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1349,(R (R (R Z5849 u112 112) u120 120) u127 127),Z1349,Z1349⟩,⟨(R u15 Z2416 15),Z7124,(R u15 Z2416 15),(R u15 Z2416 15)⟩,Z3674⟩,⟨⟨(R u78 Z685 78),(R Z5375 u112 112),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1736,Z6210,Z1736,Z1736⟩,⟨(R (R Z2717 u120 120) u124 124),Z7304,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,Z3858⟩,⟨⟨Z966,(R (R (R Z5498 u91 91) u114 114) u127 127),Z966,Z966⟩,⟨(R u38 Z2033 38),(R Z6550 u94 94),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u121 Z2942 121),Z7586,(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R (R Z4368 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5084 u120 120),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1198,(R Z5765 u124 124),Z1198,Z1198⟩,⟨Z2255,Z6944,Z2255,Z2255⟩,Z3500⟩,⟨⟨Z436,(R Z5229 u114 114),Z436,Z436⟩,⟨Z1453,Z5970,Z1453,Z1453⟩,⟨Z2467,(R Z7178 u94 94),Z2467,Z2467⟩,Z3729⟩,⟨⟨(R u15 Z710 15),(R (R Z5400 u112 112) u124 124),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u4 Z1822 4),Z6306,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2742 117),Z7440,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z4122⟩,⟨⟨(R u68 Z1004 68),(R Z5544 u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u57 Z2095 57),Z6618,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3001 57),Z7667,(R u57 Z3001 57),(R u57 Z3001 57)⟩,(R (R Z4552 u103 103) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4634 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1069 117),(R (R Z5569 u112 112) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2157,Z6746,Z2157,Z2157⟩,⟨(R u126 (R (R Z3209 u94 94) u125 125) 126),Z7728,(R u126 (R (R Z3209 u94 94) u125 125) 126),(R u126 (R (R Z3209 u94 94) u125 125) 126)⟩⟩,⟨⟨(R Z249 u14 14),(R Z5150 u112 112),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u121 Z1280 121),(R Z5793 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2342 u125 125),Z7038,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3581⟩,⟨⟨(R u4 Z554 4),(R Z5293 u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u15 Z1567 15),(R Z6061 u94 94),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2634,(R Z7238 u94 94),Z2634,Z2634⟩,Z3784⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5457 u91 91) u103 103) u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1871,Z6402,Z1871,Z1871⟩,⟨(R u53 Z2817 53),Z7481,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z4198⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4678 u114 114) u120 120),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1124 u94 94),(R (R Z5714 u103 103) u124 124),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2198,Z6833,Z2198,Z2198⟩,⟨Z3341,Z7778,Z3341,Z3341⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z5174 u112 112) u120 120),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1329,(R (R Z5827 u114 114) u127 127),Z1329,Z1329⟩,⟨Z2403,Z7087,Z2403,Z2403⟩,Z3632⟩,⟨⟨Z599,(R (R Z5323 u91 91) u120 120),Z599,Z599⟩,⟨(R u128 (R u96 Z1651 96) 128),Z6134,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2678,Z7274,Z2678,Z2678⟩,Z3826⟩,⟨⟨(R Z915 u114 114),(R (R Z5481 u91 91) u112 112),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u38 Z1945 38),Z6502,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u57 Z2922 57),Z7533,(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R Z4304 u124 124)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4720 u120 120) u127 127),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1169,(R (R (R Z5742 u103 103) u114 114) u127 127),Z1169,Z1169⟩,⟨Z2236,Z6898,Z2236,Z2236⟩,⟨Z3420,Z7819,Z3420,Z3420⟩⟩,⟨⟨Z387,(R Z5205 u124 124),Z387,Z387⟩,⟨Z1367,(R (R Z5856 u114 114) u127 127),Z1367,Z1367⟩,⟨(R u15 Z2421 15),(R Z7135 u94 94),(R u15 Z2421 15),(R u15 Z2421 15)⟩,Z3684⟩,⟨⟨(R u78 Z693 78),(R Z5381 u127 127),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R (R Z1764 u102 102) u114 114),Z6242,(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,⟨(R u53 Z2726 53),Z7350,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3862⟩,⟨⟨(R u4 Z973 4),(R (R (R Z5503 u91 91) u120 120) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2047,(R Z6561 u94 94),Z2047,Z2047⟩,⟨Z2946,Z7603,Z2946,Z2946⟩,(R Z4398 u114 114)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5092 u91 91),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1208 u32 32),(R (R Z5770 u112 112) u120 120),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2267,Z6968,Z2267,Z2267⟩,Z3530⟩,⟨⟨(R Z465 u14 14),(R Z5258 u103 103),(R Z465 u14 14),(R Z465 u14 14)⟩,⟨Z1472,Z5986,Z1472,Z1472⟩,⟨(R Z2477 u64 64),Z7191,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3737⟩,⟨⟨(R u15 Z714 15),(R (R Z5405 u114 114) u124 124),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u4 Z1831 4),Z6318,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2748 117),(R Z7448 u94 94),(R u117 Z2748 117),(R u117 Z2748 117)⟩,(R Z4130 u91 91)⟩,⟨⟨(R u68 Z1012 68),(R Z5548 u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u121 Z2119 121),Z6654,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3011 57),Z7682,(R u57 Z3011 57),(R u57 Z3011 57)⟩,(R Z4566 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4648 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1079,(R (R Z5574 u114 114) u124 124),Z1079,Z1079⟩,⟨Z2173,Z6758,Z2173,Z2173⟩,⟨(R Z3235 u64 64),(R Z7739 u94 94),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z281,(R Z5156 u127 127),Z281,Z281⟩,⟨Z1299,(R (R Z5801 u112 112) u127 127),Z1299,Z1299⟩,⟨(R Z2347 u125 125),Z7051,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3586⟩,⟨⟨(R u4 Z563 4),(R (R Z5299 u114 114) u120 120),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1571,Z6077,Z1571,Z1571⟩,⟨Z2658,Z7246,Z2658,Z2658⟩,Z3793⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5463 u91 91) u103 103) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u53 Z1888 53),Z6418,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2822 53),Z7501,(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R Z4230 u114 114)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4683 u114 114) u124 124),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1128 u94 94),(R (R Z5722 u103 103) u124 124),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2220,(R Z6845 u94 94),Z2220,Z2220⟩,⟨Z3355,Z7784,Z3355,Z3355⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z5179 u114 114) u120 120),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1337 u94 94),(R (R Z5834 u120 120) u127 127),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2407,Z7101,Z2407,Z2407⟩,Z3641⟩,⟨⟨(R u78 Z633 78),(R Z5334 u114 114),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u65 Z1689 65),Z6150,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2683,Z7280,Z2683,Z2683⟩,Z3830⟩,⟨⟨Z938,(R (R Z5485 u91 91) u124 124),Z938,Z938⟩,⟨(R u38 Z1950 38),(R Z6533 u94 94),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u57 Z2929 57),Z7540,(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4330 u91 91)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5067 u114 114),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1178,(R (R (R Z5751 u103 103) u124 124) u127 127),Z1178,Z1178⟩,⟨Z2240,(R Z6907 u94 94),Z2240,Z2240⟩,⟨Z3471,Z7833,Z3471,Z3471⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z5215 u91 91) u112 112),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1404,(R (R Z5863 u120 120) u124 124),Z1404,Z1404⟩,⟨(R (R (R (R Z2452 u79 79) u103 103) u112 112) u127 127),Z7155,(R (R (R (R Z2452 u79 79) u103 103) u112 112) u127 127),(R (R (R (R Z2452 u79 79) u103 103) u112 112) u127 127)⟩,Z3710⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z5389 u127 127),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1789,Z6258,Z1789,Z1789⟩,⟨(R u53 Z2731 53),Z7400,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3875⟩,⟨⟨(R u4 Z982 4),(R Z5534 u103 103),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R (R (R (R Z2080 u102 102) u103 103) u112 112) u120 120),Z6578,(R (R (R (R Z2080 u102 102) u103 103) u112 112) u120 120),(R (R (R (R Z2080 u102 102) u103 103) u112 112) u120 120)⟩,⟨(R u57 Z2954 57),Z7635,(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R Z4516 u103 103)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5098 u91 91) u120 120),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 Z1222 96),(R (R Z5775 u114 114) u120 120),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2292 u124 124),Z6990,(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3540⟩,⟨⟨(R u78 Z485 78),Z5269,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5998,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7199,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3756⟩,⟨⟨(R u15 Z720 15),(R Z5411 u127 127),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u4 Z1837 4),Z6338,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2754 53),Z7462,(R u53 Z2754 53),(R u53 Z2754 53)⟩,(R Z4165 u114 114)⟩,⟨⟨Z1023,(R Z5553 u114 114),Z1023,Z1023⟩,⟨(R u121 Z2126 121),Z6678,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3015 57),(R Z7695 u94 94),(R u57 Z3015 57),(R u57 Z3015 57)⟩,(R Z4580 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23736 ok23736)
