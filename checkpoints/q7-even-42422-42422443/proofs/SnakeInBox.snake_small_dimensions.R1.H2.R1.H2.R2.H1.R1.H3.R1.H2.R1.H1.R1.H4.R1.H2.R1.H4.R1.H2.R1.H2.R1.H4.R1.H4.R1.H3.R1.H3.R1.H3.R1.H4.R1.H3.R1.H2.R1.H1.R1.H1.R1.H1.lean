import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s36527 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3260709) (lf 7674638252865355120666) (lf 155653)) (node (lf 8412526037914533249156) (lf 7516438556) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681079912863791333380) (lf 9150620988537844842550) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 52232641437727) (lf 1022439174357893188) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 1384601) (lf 3490127) (lf 6936768495413189017636) (lf 1384601)) (node (lf 33538393350157) (lf 119855089664028) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698537163) (lf 981902374027870294) (lf 14698537163) (lf 14698537163)) (node (lf 66528037642341) (lf 7674593209172499939340) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14026940557) (lf 95666571690012) (lf 14026940557) (lf 14026940557)) (node (lf 12148170915) (lf 1144034160575987742) (lf 12148170915) (lf 12148170915)) (node (lf 5436448841) (lf 1022431474152505358) (lf 5436448841) (lf 5436448841)) (node (lf 7449731119) (lf 7674692289463813898254) (lf 7449731119) (lf 7449731119))) (node (node (lf 17044376608787) (lf 100064618840118) (lf 17044376608787) (lf 17044376608787)) (node (lf 136901614280857) (lf 6862999539014284247086) (lf 136901614280857) (lf 136901614280857)) (node (lf 8120901719) (lf 124809335013468) (lf 8120901719) (lf 8120901719)) (node (lf 8389500989) (lf 6493947550754970746902) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 1138823) (lf 3506479) (lf 792723705108496420) (lf 1138823)) (node (lf 6715398561535624495238) (lf 927837185984806940) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 98531217785703672605851654) (lf 8412697184591615311930) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6376071249) (lf 1044959922616074328) (lf 6376071249) (lf 6376071249))) (node (node (lf 13624369291) (lf 3318163) (lf 8191201136722760400934) (lf 13624369291)) (node (lf 130304007577741) (lf 139646433460252) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793849485) (lf 1035947768579670106) (lf 121509793849485) (lf 121509793849485)) (node (lf 1007725) (lf 8191237151226128269324) (lf 1007725) (lf 1007725))) (node (node (lf 14161207443) (lf 98965106622494) (lf 14161207443) (lf 14161207443)) (node (lf 103916265447603) (lf 7527055302971760164908) (lf 103916265447603) (lf 103916265447603)) (node (lf 1794259) (lf 1022431474555158548) (lf 1794259) (lf 1794259)) (node (lf 958515) (lf 720660612706942996) (lf 958515) (lf 958515))) (node (node (lf 981886983751221386) (lf 112159112527948) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9224218816401005428890) (lf 981880383795314734) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 104576584825608357357961242) (lf 846767996055027750) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3162371) (lf 1044923084547358742) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1220741) (lf 3277113) (lf 1044931881311469616) (lf 1220741)) (node (lf 11342766245) (lf 100063074762780) (lf 11342766245) (lf 11342766245)) (node (lf 4899528773) (lf 8412643151291691417676) (lf 4899528773) (lf 4899528773)) (node (lf 1859747) (lf 7674512144379207122956) (lf 1859747) (lf 1859747))) (node (node (lf 918828891447050372) (lf 3391851) (lf 8117504237917893689392) (lf 918828891447050372)) (node (lf 11142328842871013457934) (lf 837768490630152222) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 8707854109071898083468) (lf 1144040757645934694) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958091) (lf 7305586271203111387150) (lf 1958091) (lf 1958091))) (node (node (lf 47830836371475) (lf 94566926385196) (lf 47830836371475) (lf 47830836371475)) (node (lf 31339772796951) (lf 9371765739143089799212) (lf 31339772796951) (lf 31339772796951)) (node (lf 14832672917) (lf 1044959918186889238) (lf 14832672917) (lf 14832672917)) (node (lf 8121131061) (lf 990879888884596756) (lf 8121131061) (lf 8121131061))) (node (node (lf 52228882915351) (lf 125353251962980) (lf 52228882915351) (lf 52228882915351)) (node (lf 103916332548268) (lf 9371783757939645825076) (lf 103916332548268) (lf 103916332548268)) (node (lf 9224371956382669815962) (lf 1022435874480783408) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195149) (lf 8117414151631694954518) (lf 3195149) (lf 3195149)))) (node (node (node (lf 598033) (lf 3342661) (lf 1044942876427747396) (lf 598033)) (node (lf 3154468875) (lf 112158508154908) (lf 3154468875) (lf 3154468875)) (node (lf 15638012101) (lf 963883577471844430) (lf 15638012101) (lf 15638012101)) (node (lf 108203214782563847118798918) (lf 738678309214519308) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 7600842263877932630150) (lf 3219847) (lf 7674737350748855124028) (lf 7600842263877932630150)) (node (lf 91882494582086001678942224) (lf 102262903357470) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122609573945487) (lf 1022413881831981068) (lf 122609573945487) (lf 122609573945487)) (node (lf 8389500973) (lf 972865489972428814) (lf 8389500973) (lf 8389500973))) (node (node (lf 5972893719) (lf 1144009971924451374) (lf 5972893719) (lf 5972893719)) (node (lf 31339772813353) (lf 963864886579478572) (lf 31339772813353) (lf 31339772813353)) (node (lf 122610110882003) (lf 1130524463084568602) (lf 122610110882003) (lf 122610110882003)) (node (lf 66527500640313) (lf 8117396136133673811988) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 8338730055520019054755) (lf 139647037456496) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1450145) (lf 9372062981116543303732) (lf 1450145) (lf 1450145)) (node (lf 6376087631) (lf 1022425979681292348) (lf 6376087631) (lf 6376087631)) (node (lf 3227927) (lf 882793498230161434) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 548871) (lf 3211559) (lf 6936804518712649908250) (lf 548871)) (node (lf 30239724216359) (lf 783720896249823260) (lf 30239724216359) (lf 30239724216359)) (node (lf 125907840311491) (lf 1116992771468492854) (lf 125907840311491) (lf 125907840311491)) (node (lf 140202699612375) (lf 1022438074980466758) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 1138699) (lf 3490135) (lf 7674674287159932289060) (lf 1138699)) (node (lf 90673421238059478307651596) (lf 1117018059967332380) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8043708269824413548682) (lf 8486529212276024311894) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 128108608659657) (lf 7674638245168773726220) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 7674638256168252850316) (lf 100064618266652) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12282388627) (lf 125352647884830) (lf 12282388627) (lf 12282388627)) (node (lf 114912791199944) (lf 1022439170734014478) (lf 114912791199944) (lf 114912791199944)) (node (lf 17114718415) (lf 7674737325460087685134) (lf 17114718415) (lf 17114718415))) (node (node (lf 32437539397643) (lf 1026922978548154426) (lf 32437539397643) (lf 32437539397643)) (node (lf 1531963) (lf 819750797209681966) (lf 1531963) (lf 1531963)) (node (lf 12691900403601495359512) (lf 127558583844968) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 14093884496544902529118) (lf 8117261029244364079126) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1204363) (lf 3244337) (lf 792724804620124198) (lf 1204363)) (node (lf 8486322024707295297670) (lf 1144009971319816220) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118211393167559) (lf 1026922977138868282) (lf 118211393167559) (lf 118211393167559)) (node (lf 761945) (lf 1044959923018727518) (lf 761945) (lf 761945))) (node (node (lf 42334217805837) (lf 3375461) (lf 8117396151526836600880) (lf 42334217805837)) (node (lf 130304812884109) (lf 1026915279751708702) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306960662733) (lf 119855089844314) (lf 130306960662733) (lf 130306960662733)) (node (lf 909355) (lf 8560226075896518934540) (lf 909355) (lf 909355))) (node (node (lf 1220629) (lf 8926396446) (lf 1220629) (lf 1220629)) (node (lf 103915996995733) (lf 6862999537914772619308) (lf 103915996995733) (lf 103915996995733)) (node (lf 14430134467) (lf 124805308399638) (lf 14430134467) (lf 14430134467)) (node (lf 811059) (lf 7674539170375017906196) (lf 811059) (lf 811059))) (node (node (lf 51129237069845) (lf 113258624155726) (lf 51129237069845) (lf 51129237069845)) (node (lf 68723570860085) (lf 1116988373153480750) (lf 68723570860085) (lf 68723570860085)) (node (lf 122610379350227) (lf 1022425978204897318) (lf 122610379350227) (lf 122610379350227)) (node (lf 3326211) (lf 8117315072439892623382) (lf 3326211) (lf 3326211)))) (node (node (node (lf 188423) (lf 3440955) (lf 972878685319921720) (lf 188423)) (node (lf 11879653541) (lf 927843783054671900) (lf 11879653541) (lf 11879653541)) (node (lf 5436416069) (lf 9371873843126332932172) (lf 5436416069) (lf 5436416069)) (node (lf 107598678076773038304280612) (lf 6493929530858903093260) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 43432789811215) (lf 3285391) (lf 8560289146082511536176) (lf 43432789811215)) (node (lf 11879702695) (lf 98964368424990) (lf 11879702695) (lf 11879702695)) (node (lf 52232104501263) (lf 136347764326512) (lf 52232104501263) (lf 52232104501263)) (node (lf 2056395) (lf 6493947546356924235790) (lf 2056395) (lf 2056395))) (node (node (lf 84023517546404981246148614) (lf 819750798618968110) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11437512780695877238806) (lf 837764097012875308) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 120960373522580) (lf 1022408385213284378) (lf 120960373522580) (lf 120960373522580)) (node (lf 8121147479) (lf 6936714443421567451156) (lf 8121147479) (lf 8121147479))) (node (node (lf 1288081172555055118) (lf 1144039658604183652) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 1499311) (lf 927840487606960180) (lf 1499311) (lf 1499311)) (node (lf 6241869853) (lf 846777891659677752) (lf 6241869853) (lf 6241869853)) (node (lf 3162383) (lf 7674737329858134196246) (lf 3162383) (lf 3162383)))) (node (node (node (lf 79791760605869320014184452) (lf 3260743) (lf 1044943975939375174) (lf 79791760605869320014184452)) (node (lf 12550774955) (lf 113257214492700) (lf 12550774955) (lf 12550774955)) (node (lf 1663051) (lf 8486484171881704013902) (lf 1663051) (lf 1663051)) (node (lf 131407277777063) (lf 846764700271607820) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1140973581) (lf 3473789) (lf 8191345264005464424508) (lf 1140973581)) (node (lf 97318524526737) (lf 112158508154910) (lf 97318524526737) (lf 97318524526737)) (node (lf 122609439662223) (lf 1022424876948422668) (lf 122609439662223) (lf 122609439662223)) (node (lf 15906480301) (lf 7674584203072756809742) (lf 15906480301) (lf 15906480301))) (node (node (lf 10268893333) (lf 98964972994612) (lf 10268893333) (lf 10268893333)) (node (lf 94300641405253634983526424) (lf 9371927868729675431980) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 119311441649815) (lf 124805576917028) (lf 119311441649815) (lf 119311441649815)) (node (lf 16711876792) (lf 7969840197942238478356) (lf 16711876792) (lf 16711876792))) (node (node (lf 88253503491431971867082756) (lf 139646903238780) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12416589985) (lf 7600977392753112088630) (lf 12416589985) (lf 12416589985)) (node (lf 8523604055) (lf 972880880249536572) (lf 8523604055) (lf 8523604055)) (node (lf 3375389) (lf 990879889287249946) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 286739) (lf 3326247) (lf 7969840201240773361690) (lf 286739)) (node (lf 56628540203047) (lf 927836086473162780) (lf 56628540203047) (lf 56628540203047)) (node (lf 15369576645) (lf 918836586081779770) (lf 15369576645) (lf 15369576645)) (node (lf 122610177982670) (lf 1130522267685158992) (lf 122610177982670) (lf 122610177982670))) (node (node (lf 9597722763) (lf 3277145) (lf 8191201135623248773156) (lf 9597722763)) (node (lf 97318390292621) (lf 1117019159478976540) (lf 97318390292621) (lf 97318390292621)) (node (lf 51132727140365) (lf 1035945570361720918) (lf 51132727140365) (lf 51132727140365)) (node (lf 136904835899561) (lf 6936804511016068513804) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1812127763) (lf 126452897726492) (lf 1812127763) (lf 1812127763)) (node (lf 1482805) (lf 126452159528990) (lf 1482805) (lf 1482805)) (node (lf 114912791167120) (lf 1022407285298987028) (lf 114912791167120) (lf 114912791167120)) (node (lf 7584161873) (lf 8191291195521168441358) (lf 7584161873) (lf 7584161873))) (node (node (lf 85232590831888008332066826) (lf 102263641997370) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 94905178115550791936065562) (lf 9371783754641110941742) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 136903762043081) (lf 846766896543399972) (lf 136903762043081) (lf 136903762043081)) (node (lf 1040509) (lf 828750302433181718) (lf 1040509) (lf 1040509)))) (node (node (node (lf 1597587) (lf 3473717) (lf 1044926383753330726) (lf 1597587)) (node (lf 3825541159) (lf 98963563118620) (lf 3825541159) (lf 3825541159)) (node (lf 127008023044291) (lf 1116994970223247418) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859683) (lf 8190993956846249820172) (lf 1859683) (lf 1859683))) (node (node (lf 81000834017453136196747268) (lf 3408231) (lf 7969840213335401267248) (lf 81000834017453136196747268)) (node (lf 8707709976289488486540) (lf 837765192095219742) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121509793800333) (lf 1035953266943115364) (lf 121509793800333) (lf 121509793800333)) (node (lf 109412288176133264657432618) (lf 6124985643284297842702) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10182836929063844724740) (lf 9060712478) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101716973625493) (lf 8043591158634331406380) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832836819) (lf 1130506870629826582) (lf 14832836819) (lf 14832836819)) (node (lf 2056403) (lf 747685509006147604) (lf 2056403) (lf 2056403))) (node (node (lf 33537050976269) (lf 117656066375687) (lf 33537050976269) (lf 33537050976269)) (node (lf 33538661785629) (lf 9372062977818008420398) (lf 33538661785629) (lf 33538661785629)) (node (lf 121510733373595) (lf 1044959919260631078) (lf 121510733373595) (lf 121510733373595)) (node (lf 3383707) (lf 8191147084731138834454) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1237127) (lf 3350935) (lf 936852087324147772) (lf 1237127)) (node (lf 15637815465) (lf 1116994970222805020) (lf 15637815465) (lf 15637815465)) (node (lf 7047094345) (lf 981896877275037772) (lf 7047094345) (lf 7047094345)) (node (lf 128108474179749) (lf 8191029985643268849676) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 81604190059559036492267526) (lf 3539313) (lf 8560136028093227171896) (lf 81604190059559036492267526)) (node (lf 96218744414351) (lf 963870381587218462) (lf 96218744414351) (lf 96218744414351)) (node (lf 100949364644899552838074382) (lf 138001326563388) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1941613) (lf 738678309348737038) (lf 1941613) (lf 1941613))) (node (node (lf 819738705199775878) (lf 963865986829303854) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12416639127) (lf 8486421102795223040044) (lf 12416639127) (lf 12416639127)) (node (lf 52232775720983) (lf 1022420479841370138) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523800631) (lf 6789194534027151147028) (lf 8523800631) (lf 8523800631))) (node (node (lf 1335331) (lf 1117019160485757030) (lf 1335331) (lf 1335331)) (node (lf 17114292407) (lf 9371927873127721943092) (lf 17114292407) (lf 17114292407)) (node (lf 8389369933) (lf 1022431476971077688) (lf 8389369933) (lf 8389369933)) (node (lf 3178773) (lf 8560226081394077073430) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1646727) (lf 3375437) (lf 1044949473497514064) (lf 1646727)) (node (lf 11745452171) (lf 1035945568885194780) (lf 11745452171) (lf 11745452171)) (node (lf 6107553867) (lf 9371927887421373104206) (lf 6107553867) (lf 6107553867)) (node (lf 1044962122311188646) (lf 972865489838211084) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 5435957261) (lf 3408255) (lf 8560280156475442823248) (lf 5435957261)) (node (lf 11879686289) (lf 113258019799070) (lf 11879686289) (lf 11879686289)) (node (lf 8781587041621250719886) (lf 1044959917515800588) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523751535) (lf 7305703364793423233038) (lf 8523751535) (lf 8523751535))) (node (node (lf 10805780629) (lf 837769595309211702) (lf 10805780629) (lf 10805780629)) (node (lf 136901614297269) (lf 9371972904725949218860) (lf 136901614297269) (lf 136901614297269)) (node (lf 122609976533143) (lf 103364831240252) (lf 122609976533143) (lf 122609976533143)) (node (lf 1040507) (lf 8191237155624174780436) (lf 1040507) (lf 1040507))) (node (node (lf 99517413499043) (lf 98959536406556) (lf 99517413499043) (lf 99517413499043)) (node (lf 97322144410151951708749891) (lf 927841587118587958) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 8523603999) (lf 1022439173821022268) (lf 8523603999) (lf 8523603999)) (node (lf 3408159) (lf 6936714446720102334490) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138821) (lf 3457325) (lf 8117504225823265783834) (lf 1138821)) (node (lf 88859811120685952419553286) (lf 1116987273641295900) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 56630687899719) (lf 9371873833230728282170) (lf 56630687899719) (lf 56630687899719)) (node (lf 1144036915530088654) (lf 1044959922079203408) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 10403045515) (lf 3440987) (lf 8560081975002093977638) (lf 10403045515)) (node (lf 103915728511141) (lf 8322416668) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724082885) (lf 1117010363654537302) (lf 114912724082885) (lf 114912724082885)) (node (lf 9150634525732254580904) (lf 7674692288364302270476) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 12013707411) (lf 9060712476) (lf 12013707411) (lf 12013707411)) (node (lf 33538661720085) (lf 139646433361950) (lf 33538661720085) (lf 33538661720085)) (node (lf 5839151171) (lf 846758100450377748) (lf 5839151171) (lf 5839151171)) (node (lf 111225344864161882050265136) (lf 6493929535256949604372) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 102264984453258) (lf 1144016568389681157) (lf 102264984453258) (lf 102264984453258)) (node (lf 12685107355) (lf 8486430111093989425198) (lf 12685107355) (lf 12685107355)) (node (lf 1117012018962432152) (lf 1022435873675477028) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8389599345) (lf 936836693490270230) (lf 8389599345) (lf 8389599345)))) (node (node (node (lf 172037) (lf 3522871) (lf 891809493980594224) (lf 172037)) (node (lf 7046766629) (lf 837769590141796380) (lf 7046766629) (lf 7046766629)) (node (lf 8486466154191170060422) (lf 9372062984415078187066) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 811043) (lf 6493920523659648335884) (lf 811043) (lf 811043))) (node (node (lf 112711552868493) (lf 3539303) (lf 7674728336952530599984) (lf 112711552868493)) (node (lf 26941189349391) (lf 1035923578652311582) (lf 26941189349391) (lf 26941189349391)) (node (lf 8117504253868195217548) (lf 1117018060235931748) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941707) (lf 8191020979543525720078) (lf 1941707) (lf 1941707))) (node (node (lf 12147957909) (lf 819749699107340332) (lf 12147957909) (lf 12147957909)) (node (lf 828761849185206420) (lf 9371756731943835041836) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14161584277) (lf 1130517865746268182) (lf 14161584277) (lf 14161584277)) (node (lf 1728691) (lf 882793497827508244) (lf 1728691) (lf 1728691))) (node (node (lf 10478164998020038606868) (lf 119855693922394) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12685107381) (lf 7600896326860307644468) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956933029675210) (lf 1130506872374657072) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260681) (lf 7231970436092025864214) (lf 3260681) (lf 3260681)))) (node (node (node (lf 204807) (lf 3195205) (lf 1044938478381236284) (lf 204807)) (node (lf 3154485291) (lf 981896874993221660) (lf 3154485291) (lf 3154485291)) (node (lf 14564270279) (lf 1144026463994773580) (lf 14564270279) (lf 14564270279)) (node (lf 1044961022799544484) (lf 6936669403027247153164) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 113811198713999) (lf 3506547) (lf 8191327247407931654200) (lf 113811198713999)) (node (lf 8781442908838841073806) (lf 100063880069150) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 122609573945543) (lf 124805308317708) (lf 122609573945543) (lf 122609573945543)) (node (lf 7584194605) (lf 846764700405825550) (lf 7584194605) (lf 7584194605))) (node (node (lf 963870385950048390) (lf 95666572230702) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 100617327796375) (lf 927836089560449068) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215151174) (lf 1022431474957811738) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2039929) (lf 8191147083631627206676) (lf 2039929) (lf 2039929))) (node (node (lf 12013838499) (lf 1144040758250029158) (lf 12013838499) (lf 12013838499)) (node (lf 1548465) (lf 9371981916323250487348) (lf 1548465) (lf 1548465)) (node (lf 14832853197) (lf 882808887701962812) (lf 14832853197) (lf 14832853197)) (node (lf 3293461) (lf 747685509408800794) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1646725) (lf 3359055) (lf 999920074293493852) (lf 1646725)) (node (lf 1417261) (lf 1144031961552699420) (lf 1417261) (lf 1417261)) (node (lf 13758980291) (lf 113258020077646) (lf 13758980291) (lf 13758980291)) (node (lf 66527500755045) (lf 6936714439023520940044) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11879456911) (lf 3539327) (lf 11879456911) (lf 11879456911)) (node (lf 3959857203) (lf 117656066375710) (lf 3959857203) (lf 3959857203)) (node (lf 1712209) (lf 1022420479036063758) (lf 1712209) (lf 1712209)) (node (lf 7449927759) (lf 8560081961807954444302) (lf 7449927759) (lf 7449927759))) (node (node (lf 14563942553) (lf 100064484524086) (lf 14563942553) (lf 14563942553)) (node (lf 136901614297241) (lf 1144008871808729132) (lf 136901614297241) (lf 136901614297241)) (node (lf 999917878962077846) (lf 124807858618438) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 2056411) (lf 8560226080294565445652) (lf 2056411) (lf 2056411))) (node (node (lf 125905692598437) (lf 113254932398108) (lf 125905692598437) (lf 125905692598437)) (node (lf 14161600707) (lf 981884782647132214) (lf 14161600707) (lf 14161600707)) (node (lf 69825364451407) (lf 1022425980218163268) (lf 69825364451407) (lf 69825364451407)) (node (lf 3522847) (lf 8117315074638915878938) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 548869) (lf 3309861) (lf 8117360110635189665818) (lf 548869)) (node (lf 8412526040113556504708) (lf 136347495153692) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953940559313576148996) (lf 1116992771199991862) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 69825364418591) (lf 1044959921273897028) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 1646745) (lf 3408215) (lf 7674638258362913259556) (lf 1646745)) (node (lf 33538124849165) (lf 1144034160575987740) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893197963) (lf 9150566962934502342742) (lf 13893197963) (lf 13893197963)) (node (lf 108807751456828358694338600) (lf 6789194529629104635916) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11879587985) (lf 98964972404764) (lf 11879587985) (lf 11879587985)) (node (lf 12148170899) (lf 1035953265466703902) (lf 12148170899) (lf 12148170899)) (node (lf 7583965261) (lf 1130517865209397262) (lf 7583965261) (lf 7583965261)) (node (lf 17114718439) (lf 7969840194643703595022) (lf 17114718439) (lf 17114718439))) (node (node (lf 17044376608779) (lf 1144014369836744758) (lf 17044376608779) (lf 17044376608779)) (node (lf 16711622825) (lf 810743597954924590) (lf 16711622825) (lf 16711622825)) (node (lf 5973401625) (lf 138003474546780) (lf 5973401625) (lf 5973401625)) (node (lf 8389369917) (lf 6789095455934860443670) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 1204359) (lf 3522863) (lf 828752502127525924) (lf 1204359)) (node (lf 8486285992611741450374) (lf 1035923578652311580) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217821732469624815622) (lf 981886980865081402) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 778329) (lf 1022439175968505948) (lf 778329) (lf 778329))) (node (node (lf 7453250302387237781643) (lf 3473761) (lf 8117504232420335550502) (lf 7453250302387237781643)) (node (lf 103915460010125) (lf 810742494416699422) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510062301381) (lf 1035947769384976474) (lf 121510062301381) (lf 121510062301381)) (node (lf 893003) (lf 8191246158425383026700) (lf 893003) (lf 893003))) (node (node (lf 12013756563) (lf 100064618266654) (lf 12013756563) (lf 12013756563)) (node (lf 101716973740197) (lf 8412499018511429255212) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728707) (lf 1022439171136667668) (lf 1728707) (lf 1728707)) (node (lf 974947) (lf 6493947549655459119124) (lf 974947) (lf 974947))) (node (node (lf 981886983751221386) (lf 963883579015348302) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1548349) (lf 981880384600621102) (lf 1548349) (lf 1548349)) (node (lf 104576584825608357357895706) (lf 1022420480646676518) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3195139) (lf 6789140491931134230550) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1351813) (lf 3309881) (lf 846777895753318456) (lf 1351813)) (node (lf 11879653543) (lf 1116992771199516700) (lf 11879653543) (lf 11879653543)) (node (lf 5436416071) (lf 927853680941187148) (lf 5436416071) (lf 5436416071)) (node (lf 1876069) (lf 8117234002149041668108) (lf 1876069) (lf 1876069))) (node (node (lf 918828891648401540) (lf 3441003) (lf 8191291214212866113584) (lf 918828891648401540)) (node (lf 11142328842871013425166) (lf 981883680853491742) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 1695823) (lf 1117019159747559526) (lf 1695823) (lf 1695823)) (node (lf 1958059) (lf 7674521152677973508110) (lf 1958059) (lf 1958059))) (node (node (lf 47832447049751) (lf 1116987274514333740) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772698647) (lf 7600896322462261133356) (lf 31339772698647) (lf 31339772698647)) (node (lf 120960776290500) (lf 124805308432410) (lf 120960776290500) (lf 120960776290500)) (node (lf 8389566565) (lf 999887088139354132) (lf 8389566565) (lf 8389566565))) (node (node (lf 52228882915343) (lf 125353386180708) (lf 52228882915343) (lf 52228882915343)) (node (lf 1532087) (lf 7600977391653600460852) (lf 1532087) (lf 1532087)) (node (lf 1810525) (lf 1022438073504071728) (lf 1810525) (lf 1810525)) (node (lf 3244301) (lf 8191201127926667378710) (lf 3244301) (lf 3244301)))) (node (node (node (lf 335897) (lf 3162439) (lf 936857584882286662) (lf 335897)) (node (lf 90067113590792198824411146) (lf 963883575726948380) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14564335817) (lf 963883578277150798) (lf 14564335817) (lf 14564335817)) (node (lf 108203214782563847118798886) (lf 747685508469276684) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 927837190414786694) (lf 3375485) (lf 8191246184813662093372) (lf 927837190414786694)) (node (lf 11216124826914795094032) (lf 1144016568389681182) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 131405666967695) (lf 1022418279878557708) (lf 131405666967695) (lf 131405666967695)) (node (lf 7315497005) (lf 990879888481943566) (lf 7315497005) (lf 7315497005))) (node (node (lf 3825410069) (lf 98964972896308) (lf 3825410069) (lf 3825410069)) (node (lf 31339772813337) (lf 8412697176895033917484) (lf 31339772813337) (lf 31339772813337)) (node (lf 119311441748119) (lf 1022439171539320858) (lf 119311441748119) (lf 119311441748119)) (node (lf 136904835801273) (lf 8191183112428646236180) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1351717) (lf 136348368339064) (lf 1351717) (lf 1351717)) (node (lf 12685090993) (lf 1144013269855338548) (lf 12685090993) (lf 12685090993)) (node (lf 8523604059) (lf 936852083230507068) (lf 8523604059) (lf 8523604059)) (node (lf 3277079) (lf 891800697484918810) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 155659) (lf 3227943) (lf 8117396139432208695322) (lf 155659)) (node (lf 56628003282983) (lf 810742494416699420) (lf 56628003282983) (lf 56628003282983)) (node (lf 15369543875) (lf 9372062982216054931510) (lf 15369543875) (lf 15369543875)) (node (lf 140202699612367) (lf 1022439174492110918) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 1006739467) (lf 3178841) (lf 8117396144929766834212) (lf 1006739467)) (node (lf 90673421238057828838834188) (lf 125352647884828) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1679437) (lf 9150611998930776129622) (lf 1679437) (lf 1679437)) (node (lf 136904835915977) (lf 8117360102938608271372) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1204243) (lf 102263507337244) (lf 1204243) (lf 1204243)) (node (lf 12550824099) (lf 1144039658134208542) (lf 12550824099) (lf 12550824099)) (node (lf 941365585509941392) (lf 1044959917650018318) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17114718383) (lf 8117459183229922230286) (lf 17114718383) (lf 17114718383))) (node (node (lf 50029725442059) (lf 102262098051077) (lf 50029725442059) (lf 50029725442059)) (node (lf 11585104750433446281258) (lf 819750798014988334) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 14564384969) (lf 1022408385884373028) (lf 14564384969) (lf 14564384969)) (node (lf 17114718431) (lf 8191048005539336503318) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 1335435) (lf 3309873) (lf 882796797167697958) (lf 1335435)) (node (lf 1384489) (lf 837768490630152220) (lf 1384489) (lf 1384489)) (node (lf 127007486189767) (lf 9371972912422530613306) (lf 127007486189767) (lf 127007486189767)) (node (lf 761937) (lf 720654015100207116) (lf 761937) (lf 761937))) (node (node (lf 80999653353768227677749252) (lf 3424613) (lf 7231970450385677025328) (lf 80999653353768227677749252)) (node (lf 6936768500368374268044) (lf 94565516541982) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121510062301325) (lf 1144034160576168026) (lf 121510062301325) (lf 121510062301325)) (node (lf 811083) (lf 8191345237617185357836) (lf 811083) (lf 811083))) (node (node (lf 29139004465171) (lf 7516438535) (lf 29139004465171) (lf 29139004465171)) (node (lf 99517816152213) (lf 7527082324569524437036) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134419) (lf 137999447932950) (lf 14430134419) (lf 14430134419)) (node (lf 679987) (lf 8117261028144852451348) (lf 679987) (lf 679987))) (node (node (lf 33537051025421) (lf 1035945571099918422) (lf 33537051025421) (lf 33537051025421)) (node (lf 33539064438813) (lf 95665834033198) (lf 33539064438813) (lf 33539064438813)) (node (lf 122610379350219) (lf 1022431475763118118) (lf 122610379350219) (lf 122610379350219)) (node (lf 3416479) (lf 6936768487716607623190) (lf 3416479) (lf 3416479)))) (node (node (node (lf 319495) (lf 3473723) (lf 990893083829436472) (lf 319495)) (node (lf 12416524453) (lf 963872580610506780) (lf 12416524453) (lf 12416524453)) (node (lf 5973286981) (lf 963882477960216652) (lf 5973286981) (lf 5973286981)) (node (lf 107598678076771388835266596) (lf 6936651388628737638412) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 43433863553039) (lf 3375473) (lf 7674692312553558081592) (lf 43433863553039)) (node (lf 97318524477583) (lf 1144013269854748702) (lf 97318524477583) (lf 97318524477583)) (node (lf 100949364644900102929465414) (lf 1144050653250650224) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2056363) (lf 6789095451536813932558) (lf 2056363) (lf 2056363))) (node (node (lf 118207768879251) (lf 837765197128482862) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416639155) (lf 9371783753541599313964) (lf 12416639155) (lf 12416639155)) (node (lf 120960776175764) (lf 1022413882771505178) (lf 120960776175764) (lf 120960776175764)) (node (lf 8121147447) (lf 7674584206371291693076) (lf 8121147447) (lf 8121147447))) (node (node (lf 1288081172555022350) (lf 1144039658738401380) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 2089143) (lf 963869283820683316) (lf 2089143) (lf 2089143)) (node (lf 68725718605901) (lf 1022420481854636088) (lf 68725718605901) (lf 68725718605901)) (node (lf 3211535) (lf 8560181045397803286550) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1187975) (lf 3293511) (lf 972891879459455056) (lf 1187975)) (node (lf 11611234443) (lf 1117005965339246620) (lf 11611234443) (lf 11611234443)) (node (lf 5302231115) (lf 981897975981359182) (lf 5302231115) (lf 5302231115)) (node (lf 128108608413863) (lf 882793497290637324) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 3288473615) (lf 3506557) (lf 8191291225207982391364) (lf 3288473615)) (node (lf 11879702697) (lf 963883575726948382) (lf 11879702697) (lf 11879702697)) (node (lf 131406606491791) (lf 1022425976460066828) (lf 131406606491791) (lf 131406606491791)) (node (lf 130307430383788) (lf 6936723447322287325198) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 10805780631) (lf 1144013269854748677) (lf 10805780631) (lf 10805780631)) (node (lf 11511308765289750265880) (lf 8486529189186280128556) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 122609976631495) (lf 124805711134758) (lf 122609976631495) (lf 122609976631495)) (node (lf 136904768684216) (lf 8117414150532183326740) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 88255274378863047984037892) (lf 139647037456508) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 103366442483872) (lf 8486421108292781178934) (lf 103366442483872) (lf 103366442483872)) (node (lf 6376054815) (lf 1130522266342981692) (lf 6376054815) (lf 6376054815)) (node (lf 3391773) (lf 999887088542007322) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 548883) (lf 3244331) (lf 8117414153830718210074) (lf 548883)) (node (lf 88858040197222780681601030) (lf 981879282806915100) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15369609413) (lf 918836586887086138) (lf 15369609413) (lf 15369609413)) (node (lf 139652943790294) (lf 1022438075651555408) (lf 139652943790294) (lf 139652943790294))) (node (node (lf 10403029131) (lf 3342681) (lf 8560136017098110894116) (lf 10403029131)) (node (lf 103915460059301) (lf 126452159528988) (lf 103915460059301) (lf 103915460059301)) (node (lf 51132458639373) (lf 1117010363386036310) (lf 51132458639373) (lf 51132458639373)) (node (lf 1117020816129425608) (lf 7674674273965792755724) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 5570224147) (lf 9060614172) (lf 5570224147) (lf 5570224147)) (node (lf 33538930286629) (lf 1144040757645852702) (lf 33538930286629) (lf 33538930286629)) (node (lf 114912656949392) (lf 1022408384810631188) (lf 114912656949392) (lf 114912656949392)) (node (lf 7584161841) (lf 8560226076996030562318) (lf 7584161841) (lf 7584161841))) (node (node (lf 85232590957988797898440714) (lf 1116994971095728186) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 11585104749883086422042) (lf 7600977388355065577518) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 136903762043033) (lf 1022420480512458788) (lf 136903762043033) (lf 136903762043033)) (node (lf 8523817073) (lf 846764700942696470) (lf 8523817073) (lf 8523817073)))) (node (node (node (lf 1597603) (lf 3408183) (lf 828759099197292592) (lf 1597603)) (node (lf 7046766631) (lf 1116991671687872540) (lf 7046766631) (lf 7046766631)) (node (lf 127008023109831) (lf 102262903799866) (lf 127008023109831) (lf 127008023109831)) (node (lf 827491) (lf 720657313635139596) (lf 827491) (lf 827491))) (node (node (lf 81000834017453136398098436) (lf 3424615) (lf 8117414165925346115632) (lf 81000834017453136398098436)) (node (lf 8707709974640019669132) (lf 918829986595848222) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886822541) (lf 9371981942711529554020) (lf 130305886822541) (lf 130305886822541)) (node (lf 1958125) (lf 6493920524759159963662) (lf 1958125) (lf 1958125))) (node (node (lf 10182836931263069331460) (lf 139646903238686) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 103915996881045) (lf 8486313016404165951532) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564352197) (lf 1022424877619511318) (lf 14564352197) (lf 14564352197)) (node (lf 2056371) (lf 792721505279934484) (lf 2056371) (lf 2056371))) (node (node (lf 51129237020685) (lf 1144031962022789206) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570810925) (lf 1144009971320455214) (lf 68723570810925) (lf 68723570810925)) (node (lf 122610245066955) (lf 1022418282294476848) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178761) (lf 8560081966206000955414) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1368199) (lf 3547567) (lf 972880884343177276) (lf 1368199)) (node (lf 15637881001) (lf 102262903357468) (lf 15637881001) (lf 15637881001)) (node (lf 7047159881) (lf 1026932873548824652) (lf 7047159881) (lf 7047159881)) (node (lf 130307497435301) (lf 720660612170072076) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 81605370651179753903570950) (lf 3359091) (lf 8191237175415384080440) (lf 81605370651179753903570950)) (node (lf 11745452175) (lf 1026920777309929502) (lf 11745452175) (lf 11745452175)) (node (lf 114912858300615) (lf 1022398488668962828) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584194661) (lf 747685508603494414) (lf 7584194661) (lf 7584194661))) (node (node (lf 963853893275631750) (lf 981880385338818606) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101717107859607) (lf 918828890305691692) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106488855) (lf 1130506870898262042) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798679) (lf 6936768486617095995412) (lf 7986798679) (lf 7986798679))) (node (node (lf 2617548835) (lf 126452763689062) (lf 2617548835) (lf 2617548835)) (node (lf 17114292399) (lf 9371972909123995729972) (lf 17114292399) (lf 17114292399)) (node (lf 6241755165) (lf 1022435875017654328) (lf 6241755165) (lf 6241755165)) (node (lf 3195157) (lf 8191327228716233981974) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1187973) (lf 3440973) (lf 990910676015480920) (lf 1187973)) (node (lf 12550758563) (lf 117655261069340) (lf 12550758563) (lf 12550758563)) (node (lf 6107521035) (lf 1035941171509903438) (lf 6107521035) (lf 6107521035)) (node (lf 1071983720075411622) (lf 990879888347725836) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 5436219409) (lf 3441023) (lf 8560289163674697580624) (lf 5436219409)) (node (lf 797232803100295312) (lf 1144027563506122782) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 8781650092566125297806) (lf 124805308334094) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584211023) (lf 7674638246268285353998) (lf 7584211023) (lf 7584211023))) (node (node (lf 12416393365) (lf 918834388467810358) (lf 12416393365) (lf 12416393365)) (node (lf 12416639145) (lf 1035922480617537580) (lf 12416639145) (lf 12416639145)) (node (lf 999917878962176198) (lf 124807187529788) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1007707) (lf 8191246162823429537812) (lf 1007707) (lf 1007707))) (node (node (lf 125905692565667) (lf 100059182252060) (lf 125905692565667) (lf 125905692565667)) (node (lf 13356277955) (lf 963870383332311094) (lf 13356277955) (lf 13356277955)) (node (lf 52232909938767) (lf 1130525564877914172) (lf 52232909938767) (lf 52232909938767)) (node (lf 3440927) (lf 7674584209669826576410) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204357) (lf 3408175) (lf 8191291202118238208026) (lf 1204357)) (node (lf 127005338443943) (lf 94566321848348) (lf 127005338443943) (lf 127005338443943)) (node (lf 56630687883331) (lf 963872582355566650) (lf 56630687883331) (lf 56630687883331)) (node (lf 6376104025) (lf 1022438076188426328) (lf 6376104025) (lf 6376104025))) (node (node (lf 11476787339) (lf 3473755) (lf 7674674288259443916838) (lf 11476787339)) (node (lf 97318390243469) (lf 139646433361948) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510062301387) (lf 1144031961553010774) (lf 121510062301387) (lf 121510062301387)) (node (lf 1117020816129196200) (lf 7969840193544191967244) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 14161191059) (lf 139646903238684) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593337380) (lf 136347764326430) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6107586627) (lf 1022420479438716948) (lf 6107586627) (lf 6107586627)) (node (lf 974965) (lf 6936651393026784149524) (lf 974965) (lf 974965))) (node (node (lf 119857170497674) (lf 1144016568389681159) (lf 119857170497674) (lf 119857170497674)) (node (lf 103916399648923) (lf 927837188266770478) (lf 103916399648923) (lf 103916399648923)) (node (lf 1794139) (lf 1044959919126413348) (lf 1794139) (lf 1794139)) (node (lf 1024121) (lf 972865490509299734) (lf 1024121) (lf 1024121)))) (node (node (node (lf 303109) (lf 3178809) (lf 936845490254381104) (lf 303109)) (node (lf 3825606697) (lf 918834384642424860) (lf 3825606697) (lf 3825606697)) (node (lf 8486466157489772093574) (lf 1144016568390221882) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1876195) (lf 6789068428839538032652) (lf 1876195) (lf 1876195))) (node (node (lf 774698310208405636) (lf 3309929) (lf 7969876242132420296752) (lf 774698310208405636)) (node (lf 26941189316623) (lf 95665028186142) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707800064226900869260) (lf 9372063007504822370404) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941675) (lf 720658413281001486) (lf 1941675) (lf 1941675))) (node (node (lf 810731505810817156) (lf 837764097616855084) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 846776247694688404) (lf 8412535047308448284716) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14832836805) (lf 1022435872735952918) (lf 14832836805) (lf 14832836805)) (node (lf 137454121795762) (lf 891800697082265620) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 10478164998020038606860) (lf 119855828140122) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12685107373) (lf 8043618184630142189620) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956933029675162) (lf 1022424879364341808) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293449) (lf 7305757412386998288406) (lf 3293449) (lf 3293449)))) (node (node (node (lf 204805) (lf 3227973) (lf 891820489096872004) (lf 204805)) (node (lf 3959791659) (lf 1026932871938015260) (lf 3959791659) (lf 3959791659)) (node (lf 15638012103) (lf 1117004866096398412) (lf 15638012103) (lf 15638012103)) (node (lf 1062975421309026468) (lf 7674539165976971395084) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 113811198697611) (lf 3252619) (lf 8560289150480558047288) (lf 113811198697611)) (node (lf 1450033) (lf 927843783054671902) (lf 1450033) (lf 1450033)) (node (lf 131405666967751) (lf 137999447851020) (lf 131405666967751) (lf 131405666967751)) (node (lf 8389501029) (lf 882793497424855054) (lf 8389501029) (lf 8389501029))) (node (node (lf 1253401) (lf 1116988374025961518) (lf 1253401) (lf 1253401)) (node (lf 12282290327) (lf 9371873825534146887724) (lf 12282290327) (lf 12282290327)) (node (lf 103367511432038939215151126) (lf 1130517866014703642) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121032793) (lf 8560081965106489327636) (lf 8121032793) (lf 8121032793))) (node (node (lf 11476983971) (lf 8926494832) (lf 11476983971) (lf 11476983971)) (node (lf 1548449) (lf 98964368916532) (lf 1548449) (lf 1548449)) (node (lf 14832845004) (lf 1022424880169648188) (lf 14832845004) (lf 14832845004)) (node (lf 3326229) (lf 792721505682587674) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1253521) (lf 3408207) (lf 1044956070567280732) (lf 1253521)) (node (lf 24741897609229) (lf 1026940568519524380) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698520779) (lf 1144027563506401358) (lf 14698520779) (lf 14698520779)) (node (lf 57731273498697) (lf 7674584201973245181964) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 14026940559) (lf 94566925828124) (lf 14026940559) (lf 14026940559)) (node (lf 3959873587) (lf 1144031961552699422) (lf 3959873587) (lf 3959873587)) (node (lf 5436465229) (lf 882783598934523918) (lf 5436465229) (lf 5436465229)) (node (lf 7449927727) (lf 7305739393590442262542) (lf 7449927727) (lf 7449927727))) (node (node (lf 14564139161) (lf 100063074762759) (lf 14564139161) (lf 14564139161)) (node (lf 12416622761) (lf 1116987273910353964) (lf 12416622761) (lf 12416622761)) (node (lf 999917328870719638) (lf 124808529707088) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056379) (lf 8191345242015231868948) (lf 2056379) (lf 2056379))) (node (node (lf 125906229502117) (lf 117653515780124) (lf 125906229502117) (lf 125906229502117)) (node (lf 8338874188302428700867) (lf 1026920778115612726) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 52232909873183) (lf 1022431477776384068) (lf 52232909873183) (lf 52232909873183)) (node (lf 3178789) (lf 8191102050933888303130) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 90119) (lf 3326245) (lf 8191147086930162090010) (lf 90119)) (node (lf 8412526040113757855876) (lf 8321744924) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 11953940561512800755716) (lf 100063880544310) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 69825364353055) (lf 1022431477910601798) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 1646761) (lf 3424599) (lf 8117360116132747804708) (lf 1646761)) (node (lf 59926403915789) (lf 1035953265466703900) (lf 59926403915789) (lf 59926403915789)) (node (lf 14698504387) (lf 981902374833176662) (lf 14698504387) (lf 14698504387)) (node (lf 108807751488355205487591464) (lf 6936768482219049484300) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 14027071633) (lf 98959536390151) (lf 14027071633) (lf 14027071633)) (node (lf 12550856883) (lf 125351842578462) (lf 12550856883) (lf 12550856883)) (node (lf 114912858317001) (lf 1022435872199081998) (lf 114912858317001) (lf 114912858317001)) (node (lf 16040911055) (lf 8117414147233648443406) (lf 16040911055) (lf 16040911055))) (node (node (lf 32437673631771) (lf 1144014369970962486) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711622809) (lf 810743598760230958) (lf 16711622809) (lf 16711622809)) (node (lf 8120901705) (lf 124809469231198) (lf 8120901705) (lf 8120901705)) (node (lf 114852565098911132447113276) (lf 6936669408524805292054) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1335431) (lf 3178801) (lf 846766900637040676) (lf 1335431)) (node (lf 8486322021408760414342) (lf 95665028186140) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 98531217821735768226848774) (lf 981886981670387770) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 778321) (lf 1130525567025397852) (lf 778321) (lf 778321))) (node (node (lf 1155085) (lf 3490145) (lf 8191291208715307974694) (lf 1155085)) (node (lf 130304812884133) (lf 837764092583575582) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306155323589) (lf 9371981937213971415130) (lf 130306155323589) (lf 130306155323589)) (node (lf 892971) (lf 8117504218126684389388) (lf 892971) (lf 892971))) (node (node (lf 14161240211) (lf 126452897726494) (lf 14161240211) (lf 14161240211)) (node (lf 101716973740181) (lf 783720900679024684) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728659) (lf 1044959918052671508) (lf 1728659) (lf 1728659)) (node (lf 974931) (lf 6789095454835348815892) (lf 974931) (lf 974931))) (node (node (lf 15944730714125) (lf 1035941173053407310) (lf 15944730714125) (lf 15944730714125)) (node (lf 33539064504365) (lf 9371972905825460846638) (lf 33539064504365) (lf 33539064504365)) (node (lf 104576584816600607743361050) (lf 1130506871703568422) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3227907) (lf 6936714444521079078934) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1613957) (lf 3359035) (lf 882806692772347960) (lf 1613957)) (node (lf 12416524455) (lf 100063880069148) (lf 12416524455) (lf 12416524455)) (node (lf 5973286983) (lf 9150512914241415659596) (lf 5973286983) (lf 5973286983)) (node (lf 57731139018789) (lf 8191020978444014092300) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1171471) (lf 3457387) (lf 8191345257408394657840) (lf 1171471)) (node (lf 11142328842320922066958) (lf 98963563118622) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 44535523106831) (lf 9372063008604333998182) (lf 44535523106831) (lf 44535523106831)) (node (lf 1859787) (lf 8117243010447808053262) (lf 1859787) (lf 1859787))) (node (node (lf 84022336846697872777953286) (lf 1116987274648551468) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11437512781245968695334) (lf 8412553061706957799468) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 120960776290452) (lf 137999447965722) (lf 120960776290452) (lf 120960776290452)) (node (lf 8389566517) (lf 1044923084413141012) (lf 8389566517) (lf 8389566517))) (node (node (lf 52228882882575) (lf 1117018060974129252) (lf 52228882882575) (lf 52228882882575)) (node (lf 1532079) (lf 918833287546896436) (lf 1532079) (lf 1532079)) (node (lf 6241869901) (lf 1130524464560963632) (lf 6241869901) (lf 6241869901)) (node (lf 3260685) (lf 8560136009401529499670) (lf 3260685) (lf 3260685)))) (node (node (node (lf 598041) (lf 3211591) (lf 972886381901316166) (lf 598041)) (node (lf 11745468587) (lf 1026933971449659420) (lf 11745468587) (lf 11745468587)) (node (lf 15638077641) (lf 9371909873022863589454) (lf 15638077641) (lf 15638077641)) (node (lf 108203214782563297027211302) (lf 792721504743063564) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 927837190347636870) (lf 3416479) (lf 8117504244514963456060) (lf 927837190347636870)) (node (lf 11216124826914660876304) (lf 927853678659469342) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 122609439695047) (lf 846753702403866636) (lf 122609439695047) (lf 122609439695047)) (node (lf 15906676941) (lf 999887087736700942) (lf 15906676941) (lf 15906676941))) (node (node (lf 5972893717) (lf 98965107114036) (lf 5972893717) (lf 5972893717)) (node (lf 66524279136309) (lf 981879284283686956) (lf 66524279136309) (lf 66524279136309)) (node (lf 122610110881991) (lf 1130525562596212762) (lf 122610110881991) (lf 122610110881991)) (node (lf 16712007896) (lf 8560117993903508357140) (lf 16712007896) (lf 16712007896))) (node (node (lf 55528894275619) (lf 1144050653720461432) (lf 55528894275619) (lf 55528894275619)) (node (lf 12685090977) (lf 837769593765707830) (lf 12685090977) (lf 12685090977)) (node (lf 6376087583) (lf 1022431477239513148) (lf 6376087583) (lf 6376087583)) (node (lf 3326231) (lf 936836693758705690) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 286731) (lf 3260711) (lf 8191183115727181119514) (lf 286731)) (node (lf 30239724199971) (lf 819749693805658140) (lf 30239724199971) (lf 30239724199971)) (node (lf 13758963909) (lf 1144014369366966326) (lf 13758963909) (lf 13758963909)) (node (lf 140202699579599) (lf 1044959921408114758) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 1812045835) (lf 3211609) (lf 7674692301558441803812) (lf 1812045835)) (node (lf 90673421238059478307602444) (lf 1144039658134208540) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 51132727140421) (lf 1035945569556414550) (lf 51132727140421) (lf 51132727140421)) (node (lf 136904835915945) (lf 8191147079233580695564) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1543675923) (lf 113258757996572) (lf 1543675923) (lf 1543675923)) (node (lf 12550824083) (lf 126451354222622) (lf 12550824083) (lf 12550824083)) (node (lf 941365585509941392) (lf 1022401787740766228) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16040714415) (lf 8191246159524894654478) (lf 16040714415) (lf 16040714415))) (node (node (lf 50031738724379) (lf 102263507779642) (lf 50031738724379) (lf 50031738724379)) (node (lf 11585104750433446281242) (lf 837765195719196718) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 16711885015) (lf 1022413883442593828) (lf 16711885015) (lf 16711885015)) (node (lf 140204511707358) (lf 747685509140365334) (lf 140204511707358) (lf 140204511707358)))) (node (node (node (lf 1597579) (lf 3375413) (lf 936839992696242214) (lf 1597579)) (node (lf 2751782949) (lf 1026919677798285340) (lf 2751782949) (lf 2751782949)) (node (lf 118211393151171) (lf 1035930176393625658) (lf 118211393151171) (lf 118211393151171)) (node (lf 729169) (lf 6493893502061884063756) (lf 729169) (lf 729169))) (node (node (lf 81000833945388945089052676) (lf 3457381) (lf 7305757426680649449520) (lf 81000833945388945089052676)) (node (lf 8707709976289488486564) (lf 94566321848350) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306155323533) (lf 1117012562677792858) (lf 130306155323533) (lf 130306155323533)) (node (lf 811051) (lf 720657313769357326) (lf 811051) (lf 811051))) (node (node (lf 83417800140907063963435012) (lf 9060614174) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103916265447589) (lf 7600869300864496861228) (lf 103916265447589) (lf 103916265447589)) (node (lf 14698569923) (lf 846759199962005526) (lf 14698569923) (lf 14698569923)) (node (lf 111830139851395718072385586) (lf 8191048004439824875540) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 51129237069837) (lf 117656066375685) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723570860077) (lf 1144009971320356910) (lf 68723570860077) (lf 68723570860077)) (node (lf 122610379350171) (lf 1022435873809694758) (lf 122610379350171) (lf 122610379350171)) (node (lf 3514795) (lf 7674638250666331865110) (lf 3514795) (lf 3514795)))) (node (node (node (lf 581639) (lf 3506491) (lf 999900283084193848) (lf 581639)) (node (lf 15637749925) (lf 1026922976333217820) (lf 15637749925) (lf 15637749925)) (node (lf 7047028805) (lf 963882478765523020) (lf 7047028805) (lf 7047028805)) (node (lf 130307766132933) (lf 7674521151578461880332) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 25840603750411) (lf 3457393) (lf 8117414170323392626744) (lf 25840603750411)) (node (lf 11879702671) (lf 918834384642424862) (lf 11879702671) (lf 11879702671)) (node (lf 100949364644900102929465358) (lf 139646433460336) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1663147) (lf 8117261024846317568014) (lf 1663147) (lf 1663147))) (node (node (lf 118209782161559) (lf 837765197262700590) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107957911) (lf 7600977387255553949740) (lf 101717107957911) (lf 101717107957911)) (node (lf 1761367) (lf 1022418280818081818) (lf 1761367) (lf 1761367)) (node (lf 8523800679) (lf 8117306064141126238228) (lf 8523800679) (lf 8523800679))) (node (node (lf 10551960965571011592206) (lf 126452763590758) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 2089135) (lf 981883682330198068) (lf 2089135) (lf 2089135)) (node (lf 51133398229021) (lf 1130506872911527992) (lf 51133398229021) (lf 51133398229021)) (node (lf 3244303) (lf 8117504223624242528278) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1253511) (lf 3342663) (lf 990906277968969808) (lf 1253511)) (node (lf 11745452195) (lf 113258019799068) (lf 11745452195) (lf 11745452195)) (node (lf 5167996995) (lf 9150566958536455831630) (lf 5167996995) (lf 5167996995)) (node (lf 1071984270166999238) (lf 891800696545394700) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 5435957263) (lf 3539325) (lf 8191345268403510935620) (lf 5435957263)) (node (lf 11879702673) (lf 981897974504865822) (lf 11879702673) (lf 11879702673)) (node (lf 8781650092566125297862) (lf 1022431474018287628) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1957999) (lf 7674593210272011567118) (lf 1957999) (lf 1957999))) (node (node (lf 12416393367) (lf 1144013269854748679) (lf 12416393367) (lf 12416393367)) (node (lf 11511308765289616048152) (lf 1026915280557473836) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 122609976631447) (lf 124806382223408) (lf 122609976631447) (lf 122609976631447)) (node (lf 136904768684216) (lf 8191201126827155750932) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 88255274414891845003001860) (lf 94560953024540) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4765294659) (lf 918834387058524214) (lf 4765294659) (lf 4765294659)) (node (lf 8523604047) (lf 990895278759051324) (lf 8523604047) (lf 8523604047)) (node (lf 3490077) (lf 1044923084815794202) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 548899) (lf 3375405) (lf 8191201130125690634266) (lf 548899)) (node (lf 88859811084653856798556166) (lf 1035922479140667420) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412634141899923931268) (lf 927843785336537146) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 139652943790286) (lf 1022439175163199568) (lf 139652943790286) (lf 139652943790286))) (node (node (lf 11476770955) (lf 3359067) (lf 6936768496512700645414) (lf 11476770955)) (node (lf 95119232770189) (lf 1144040757645852700) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114947140) (lf 117656066588758) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1117020816129425576) (lf 8191183108030599725068) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 10134659219) (lf 136348502523932) (lf 10134659219) (lf 10134659219)) (node (lf 33538930286613) (lf 136347495825438) (lf 33538930286613) (lf 33538930286613)) (node (lf 1728595) (lf 1022413882368851988) (lf 1728595) (lf 1728595)) (node (lf 62129454063665) (lf 8191345238716696985614) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 120409073868947) (lf 102263507877946) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685107379) (lf 918829989012013102) (lf 12685107379) (lf 12685107379)) (node (lf 16711885001) (lf 1022424878559035428) (lf 16711885001) (lf 16711885001)) (node (lf 1040505) (lf 882793497961725974) (lf 1040505) (lf 1040505)))) (node (node (node (lf 7158066364012550996100) (lf 3424567) (lf 846773497706807344) (lf 7158066364012550996100)) (node (lf 3288670245) (lf 98964368424988) (lf 3288670245) (lf 3288670245)) (node (lf 7896134315035445444742) (lf 1144016568390123578) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 843875) (lf 6051198665889813790732) (lf 843875) (lf 843875))) (node (node (lf 112709673787531) (lf 3457383) (lf 8191201142220318539824) (lf 112709673787531)) (node (lf 8707709976289488437388) (lf 927837185984806942) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306960629901) (lf 125352647983204) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941731) (lf 6936642382528994508814) (lf 1941731) (lf 1941731))) (node (node (lf 10268876947) (lf 783720902088310828) (lf 10268876947) (lf 10268876947)) (node (lf 846777897163571364) (lf 810742498443296812) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14564352149) (lf 1022425977131155478) (lf 14564352149) (lf 14564352149)) (node (lf 1859795) (lf 828750302298963988) (lf 1859795) (lf 1859795))) (node (node (lf 51131384569877) (lf 1035947770123173978) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570810909) (lf 819754095744565300) (lf 68723570810909) (lf 68723570810909)) (node (lf 122610245066907) (lf 846773493613166640) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211529) (lf 6936804516513626652694) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1630343) (lf 3424579) (lf 990895282852692028) (lf 1630343)) (node (lf 8560118009301034123428) (lf 1144016568389681180) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13490512069) (lf 1035940071998275660) (lf 13490512069) (lf 13490512069)) (node (lf 1062977070778040516) (lf 6493947545257412608012) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 81605370723237347941498886) (lf 3391859) (lf 8117504242315940200504) (lf 81605370723237347941498886)) (node (lf 11745419407) (lf 1035927976698888222) (lf 11745419407) (lf 11745419407)) (node (lf 122609573945547) (lf 1022399588180606988) (lf 122609573945547) (lf 122609573945547)) (node (lf 8389533805) (lf 792721504877281294) (lf 8389533805) (lf 8389533805))) (node (node (lf 7896026202252887867526) (lf 1035923580867362862) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12282388647) (lf 8412643133699505373228) (lf 12282388647) (lf 12282388647)) (node (lf 47834326425623) (lf 1022424877887946778) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986798647) (lf 7674638249566820237332) (lf 7986798647) (lf 7986798647))) (node (node (lf 11208532131) (lf 126452897906790) (lf 11208532131) (lf 11208532131)) (node (lf 139650460467374) (lf 1035926877858742324) (lf 139650460467374) (lf 139650460467374)) (node (lf 8389369885) (lf 1022438074040942648) (lf 8389369885) (lf 8389369885)) (node (lf 3227925) (lf 8191345243114743496726) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1253509) (lf 3457357) (lf 999917875270238296) (lf 1253509)) (node (lf 12550758539) (lf 1117010363385823260) (lf 12550758539) (lf 12550758539)) (node (lf 99739700883462732043010058) (lf 1035941172315209806) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1908841) (lf 999887087602483212) (lf 1908841) (lf 1908841))) (node (node (lf 9731956877) (lf 3473791) (lf 8560280160873489334360) (lf 9731956877)) (node (lf 1466419) (lf 981902372551442462) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125265038) (lf 137999447867406) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584210991) (lf 8117360104038119899150) (lf 7584210991) (lf 7584210991))) (node (node (lf 14563877013) (lf 1026920779524898870) (lf 14563877013) (lf 14563877013)) (node (lf 16711622839) (lf 9371981911925203976236) (lf 16711622839) (lf 16711622839)) (node (lf 999917878962176150) (lf 138001327063100) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1007675) (lf 8117504222524730900500) (lf 1007675) (lf 1007675))) (node (node (lf 125906229436579) (lf 102258473943068) (lf 125906229436579) (lf 125906229436579)) (node (lf 13624713411) (lf 9150548930943806783542) (lf 13624713411) (lf 13624713411)) (node (lf 69825364451415) (lf 1044938474623098940) (lf 69825364451415) (lf 69825364451415)) (node (lf 3473695) (lf 6936723453919357091866) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1335429) (lf 3440943) (lf 8560226083593100328986) (lf 1335429)) (node (lf 127005875298467) (lf 1144008871808172060) (lf 127005875298467) (lf 127005875298467)) (node (lf 56630687948871) (lf 9150548933142830039098) (lf 56630687948871) (lf 56630687948871)) (node (lf 6376104017) (lf 1022439175700070488) (lf 6376104017) (lf 6376104017))) (node (node (lf 13624270987) (lf 3490139) (lf 7674692302657953431590) (lf 13624270987)) (node (lf 130304007577765) (lf 136347764326428) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082829) (lf 1026940569324912730) (lf 114912724082829) (lf 114912724082829)) (node (lf 1117020815994978472) (lf 8117414146134136815628) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 10403111059) (lf 139647037456412) (lf 10403111059) (lf 10403111059)) (node (lf 93091568025198314593337364) (lf 1144050653250650142) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6107586579) (lf 1022424877485293588) (lf 6107586579) (lf 6107586579)) (node (lf 958563) (lf 7674521155976508391444) (lf 958563) (lf 958563))) (node (node (lf 119859250946194) (lf 1035940073407561804) (lf 119859250946194) (lf 119859250946194)) (node (lf 12550824091) (lf 963865985285799982) (lf 12550824091) (lf 12550824091)) (node (lf 52233044189211) (lf 1022413883576811558) (lf 52233044189211) (lf 52233044189211)) (node (lf 1024113) (lf 990879889018814486) (lf 1024113) (lf 1024113)))) (node (node (node (lf 565253) (lf 3211577) (lf 990888685782925360) (lf 565253)) (node (lf 7046832169) (lf 927841584031383580) (lf 7046832169) (lf 7046832169)) (node (lf 8486466157489704943750) (lf 7896134317226884448332) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892579) (lf 6936642381429482881036) (lf 1892579) (lf 1892579))) (node (node (lf 918813498284261508) (lf 3342697) (lf 8117450194722365145136) (lf 918813498284261508)) (node (lf 25841409253391) (lf 1116988373152940062) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707854109071898132620) (lf 1144039658134405220) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1958115) (lf 6124994650483552600078) (lf 1958115) (lf 1958115))) (node (node (lf 1237015) (lf 1026915281966759980) (lf 1237015) (lf 1237015)) (node (lf 846777897163456660) (lf 819749697698054188) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14832836757) (lf 1022438071759241238) (lf 14832836757) (lf 14832836757)) (node (lf 8389599349) (lf 936836693356052500) (lf 8389599349) (lf 8389599349))) (node (node (lf 10478164998020038557708) (lf 1035953267547095140) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 103916399665325) (lf 837768494254080052) (lf 103916399665325) (lf 103916399665325)) (node (lf 9224371956933029609626) (lf 1022425978875985968) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326217) (lf 7674692293861860409366) (lf 3326217) (lf 3326217)))) (node (node (node (lf 204817) (lf 3260741) (lf 936856485370658884) (lf 204817)) (node (lf 3154468899) (lf 1035940071326973980) (lf 3154468899) (lf 3154468899)) (node (lf 14027399365) (lf 1144026463994871884) (lf 14027399365) (lf 14027399365)) (node (lf 1892455) (lf 8117261023746805940236) (lf 1892455) (lf 1892455))) (node (node (lf 783705509597364358) (lf 3449251) (lf 7674728343549600366652) (lf 783705509597364358)) (node (lf 62125695688749) (lf 981886979388424222) (lf 62125695688749) (lf 62125695688749)) (node (lf 114912858267791) (lf 1022407284762116108) (lf 114912858267791) (lf 114912858267791)) (node (lf 7315693613) (lf 891800696679612430) (lf 7315693613) (lf 7315693613))) (node (node (lf 1677910037) (lf 95666438111278) (lf 1677910037) (lf 1677910037)) (node (lf 828762948696850582) (lf 8412679162496524402732) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 103367511432038939215052822) (lf 1130522264061280282) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121032761) (lf 6936804515414115024916) (lf 8121032761) (lf 8121032761))) (node (node (lf 12013854883) (lf 9060712560) (lf 12013854883) (lf 12013854883)) (node (lf 1515697) (lf 1144013269855240244) (lf 1515697) (lf 1515697)) (node (lf 1826911) (lf 1130511271226540092) (lf 1826911) (lf 1826911)) (node (lf 3162391) (lf 828750302701617178) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1384593) (lf 3440975) (lf 1044957170078908510) (lf 1384593)) (node (lf 33538393350181) (lf 119854284357660) (lf 33538393350181) (lf 33538393350181)) (node (lf 13758980235) (lf 1117005965608026190) (lf 13758980235) (lf 13758980235)) (node (lf 66528037642343) (lf 8191093036038052151308) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10805715085) (lf 94567060045852) (lf 10805715085) (lf 10805715085)) (node (lf 12282405043) (lf 119854284357662) (lf 12282405043) (lf 12282405043)) (node (lf 62127843434573) (lf 1022424877082640398) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523735119) (lf 7674674275065304383502) (lf 8523735119) (lf 8523735119))) (node (node (lf 7969822190145161576596) (lf 100064618741814) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16711622837) (lf 9372062976718496792620) (lf 16711622837) (lf 16711622837)) (node (lf 1777753) (lf 138002669240400) (lf 1777753) (lf 1777753)) (node (lf 8389566557) (lf 720660612841160726) (lf 8389566557) (lf 8389566557))) (node (node (lf 6641602578041397330052) (lf 119852807471132) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1613893) (lf 9150611981338590085174) (lf 1613893) (lf 1613893)) (node (lf 69825364451359) (lf 1022435875822960708) (lf 69825364451359) (lf 69825364451359)) (node (lf 3195173) (lf 6789194537325686030362) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 155655) (lf 3162407) (lf 8560081968405024210970) (lf 155655)) (node (lf 1368103) (lf 139646432690204) (lf 1368103) (lf 1368103)) (node (lf 13758931139) (lf 1144014369366868022) (lf 13758931139) (lf 13758931139)) (node (lf 122610245099727) (lf 1022435875957178438) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 7379454317793767374980) (lf 3473751) (lf 8191147092427720228900) (lf 7379454317793767374980)) (node (lf 90673421238059478307651620) (lf 125351842578460) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698504331) (lf 9371927891819419615318) (lf 14698504331) (lf 14698504331)) (node (lf 136904835916005) (lf 7231916387398939181068) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14027202705) (lf 98965106622492) (lf 14027202705) (lf 14027202705)) (node (lf 12282388643) (lf 1117018059967332382) (lf 12282388643) (lf 12282388643)) (node (lf 114912858316945) (lf 1022438071222370318) (lf 114912858316945) (lf 114912858316945)) (node (lf 16040911023) (lf 8191201123528620867598) (lf 16040911023) (lf 16040911023))) (node (node (lf 50029859676187) (lf 918836587491065914) (lf 50029859676187) (lf 50029859676187)) (node (lf 9150418326558640242840) (lf 9371756733043346669614) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 8120901657) (lf 138003608764510) (lf 8120901657) (lf 8120901657)) (node (lf 2089087) (lf 7674539171474529533974) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597575) (lf 3211569) (lf 936838893184614436) (lf 1597575)) (node (lf 8486322024707362447494) (lf 95665833492508) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 98531217821735768159698950) (lf 9371927876426256826426) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6241853521) (lf 1044959922884509788) (lf 6241853521) (lf 6241853521))) (node (node (lf 42333143965709) (lf 3514795) (lf 6936804530807277813808) (lf 42333143965709)) (node (lf 130303739076749) (lf 918828887084204062) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724033677) (lf 1117012562409291866) (lf 114912724033677) (lf 114912724033677)) (node (lf 909387) (lf 8191291194421656813580) (lf 909387) (lf 909387))) (node (node (lf 7748434236364146507923) (lf 7516438533) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103915996995749) (lf 9371729710346070769708) (lf 103915996995749) (lf 103915996995749)) (node (lf 14698602707) (lf 1022401787874983958) (lf 14698602707) (lf 14698602707)) (node (lf 811091) (lf 6936669407425293664276) (lf 811091) (lf 811091))) (node (node (lf 33537051025429) (lf 113258624057422) (lf 33537051025429) (lf 33537051025429)) (node (lf 33539064504349) (lf 9371981913024715604014) (lf 33539064504349) (lf 33539064504349)) (node (lf 104576584825607806998102042) (lf 1022424878693253158) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3260675) (lf 6936723451720333836310) (lf 3260675) (lf 3260675)))) (node (node (node (lf 122887) (lf 3391803) (lf 936849888300892216) (lf 122887)) (node (lf 15637749927) (lf 1144014369366392860) (lf 15637749927) (lf 15637749927)) (node (lf 7047028807) (lf 927853681746493516) (lf 7047028807) (lf 7047028807)) (node (lf 107598678076773038304280644) (lf 720658413146783756) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 25840603766799) (lf 3506539) (lf 8560280138883256778800) (lf 25840603766799)) (node (lf 11879702699) (lf 1116991671687872542) (lf 11879702699) (lf 11879702699)) (node (lf 52232238784527) (lf 1144040757646032998) (lf 52232238784527) (lf 52232238784527)) (node (lf 1859755) (lf 720660612304289806) (lf 1859755) (lf 1859755))) (node (node (lf 84023517438318590189256710) (lf 94566926483500) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11437512781245968695318) (lf 837764096207568940) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 118761350267028) (lf 1022407285701640218) (lf 118761350267028) (lf 118761350267028)) (node (lf 7852564533) (lf 6493992585651732906004) (lf 7852564533) (lf 7852564533))) (node (node (lf 1288081172555055126) (lf 125353252061284) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 2089147) (lf 927840486801653812) (lf 2089147) (lf 2089147)) (node (lf 8389369947) (lf 1044959919931719728) (lf 8389369947) (lf 8389369947)) (node (lf 3293453) (lf 8117450180428713984022) (lf 3293453) (lf 3293453)))) (node (node (node (lf 598057) (lf 3227975) (lf 990900780410830918) (lf 598057)) (node (lf 11611234467) (lf 1035941170838618140) (lf 11611234467) (lf 11611234467)) (node (lf 15638143177) (lf 8412697195586731589710) (lf 15638143177) (lf 15638143177)) (node (lf 131407277777095) (lf 828750301762093068) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1187857) (lf 3441021) (lf 8191291220809935880252) (lf 1187857)) (node (lf 11879702701) (lf 112157702848542) (lf 11879702701) (lf 11879702701)) (node (lf 122609439694991) (lf 1022420478901846028) (lf 122609439694991) (lf 122609439694991)) (node (lf 15906676909) (lf 1044923084010487822) (lf 15906676909) (lf 15906676909))) (node (node (lf 5973155865) (lf 1116991672695062580) (lf 5973155865) (lf 5973155865)) (node (lf 11511025036863824265240) (lf 981879285088993324) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 122610110881943) (lf 1044959918455324698) (lf 122610110881943) (lf 122610110881943)) (node (lf 16712007864) (lf 7674692292762348781588) (lf 16712007864) (lf 16712007864))) (node (node (lf 55528894341157) (lf 1144050653854679160) (lf 55528894341157) (lf 55528894341157)) (node (lf 12685025441) (lf 837769594571014198) (lf 12685025441) (lf 12685025441)) (node (lf 6376054863) (lf 1130517868296405052) (lf 6376054863) (lf 6376054863)) (node (lf 3162395) (lf 972865490777735194) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 548875) (lf 3309863) (lf 7674692296060883664922) (lf 548875)) (node (lf 56628003266595) (lf 837764092583575580) (lf 56628003266595) (lf 56628003266595)) (node (lf 125907840344261) (lf 7600977394952135344186) (lf 125907840344261) (lf 125907840344261)) (node (lf 1144036915530088654) (lf 1022435876628267088) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 1812062219) (lf 3227993) (lf 8117414159328276348964) (lf 1812062219)) (node (lf 97318390292645) (lf 126451354222620) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388872717) (lf 9150621006130030886998) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835899593) (lf 8560081960708442816524) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1812111379) (lf 126452763508764) (lf 1812111379) (lf 1812111379)) (node (lf 6863008549520194945170) (lf 1117019159478976542) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 114912791199888) (lf 124805308383252) (lf 114912791199888) (lf 114912791199888)) (node (lf 7584194609) (lf 8117504219226196017166) (lf 7584194609) (lf 7584194609))) (node (node (lf 50031738740763) (lf 102262098051079) (lf 50031738740763) (lf 50031738740763)) (node (lf 11585104750433446215706) (lf 837765196524503086) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 14564384921) (lf 1022418281489170468) (lf 14564384921) (lf 14564384921)) (node (lf 8523849841) (lf 792721505414152214) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 1335443) (lf 3424565) (lf 999890387479543846) (lf 1335443)) (node (lf 3288670247) (lf 1035926877187244060) (lf 3288670247) (lf 3288670247)) (node (lf 127007486173379) (lf 1035930177198932026) (lf 127007486173379) (lf 127007486173379)) (node (lf 1585318752055656528) (lf 6936615359831718608908) (lf 1585318752055656528) (lf 1585318752055656528))) (node (node (lf 81000834017446539126980612) (lf 3359079) (lf 7674692308155511570480) (lf 81000834017446539126980612)) (node (lf 8707655931444491223180) (lf 1144008871808172062) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306960629957) (lf 9372063002007264231514) (lf 130306960629957) (lf 130306960629957)) (node (lf 614443) (lf 6051198666989325418510) (lf 614443) (lf 614443))) (node (node (lf 10182728842672787832836) (lf 8926494750) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 103916265447573) (lf 7896017206044386557996) (lf 103916265447573) (lf 103916265447573)) (node (lf 14698569875) (lf 1022420479572934678) (lf 14698569875) (lf 14698569875)) (node (lf 2056419) (lf 738678309751390228) (lf 2056419) (lf 2056419))) (node (node (lf 51131384569883) (lf 117656670666838) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570860061) (lf 1116988373421981742) (lf 68723570860061) (lf 68723570860061)) (node (lf 121510733439131) (lf 1022438072832983078) (lf 121510733439131) (lf 121510733439131)) (node (lf 3547567) (lf 8117360108436166410262) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1171591) (lf 3522875) (lf 1044936279357980728) (lf 1171591)) (node (lf 12416589993) (lf 102262098051100) (lf 12416589993) (lf 12416589993)) (node (lf 5973352521) (lf 8412697194487219961932) (lf 5973352521) (lf 5973352521)) (node (lf 130307766132901) (lf 8117243009348296425484) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 43433863667727) (lf 3482023) (lf 8191201146618365050936) (lf 43433863667727)) (node (lf 16040468655) (lf 927841584031383582) (lf 16040468655) (lf 16040468655)) (node (lf 100949364644900102929432590) (lf 1144050653250683000) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9224444023323630321834) (lf 8191048001141289992206) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 118209782145171) (lf 927837189810274350) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416639143) (lf 7896125292435443646508) (lf 12416639143) (lf 12416639143)) (node (lf 52232775721031) (lf 846761398985261082) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800663) (lf 7674593213570546450452) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805772432) (lf 126452897808486) (lf 10805772432) (lf 10805772432)) (node (lf 12550856879) (lf 981883683135504436) (lf 12550856879) (lf 12550856879)) (node (lf 68725718605853) (lf 1022424879901212728) (lf 68725718605853) (lf 68725718605853)) (node (lf 3260687) (lf 8191291199919214952470) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1384583) (lf 3342667) (lf 999913477223727184) (lf 1384583)) (node (lf 12550791339) (lf 981902372551442460) (lf 12550791339) (lf 12550791339)) (node (lf 6107537483) (lf 981897976786665550) (lf 6107537483) (lf 6107537483)) (node (lf 1071984270166999206) (lf 936836692819181580) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 3288473613) (lf 3383707) (lf 8191345275000580702288) (lf 3288473613)) (node (lf 11879686313) (lf 113257214492702) (lf 11879686313) (lf 11879686313)) (node (lf 8191291231262545068174) (lf 1022435872064864268) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584211047) (lf 6936768483318561112078) (lf 7584211047) (lf 7584211047))) (node (node (lf 14563877015) (lf 837769595174993974) (lf 14563877015) (lf 14563877015)) (node (lf 12416639157) (lf 1026915281362780204) (lf 12416639157) (lf 12416639157)) (node (lf 118211661586583) (lf 124806919094328) (lf 118211661586583) (lf 118211661586583)) (node (lf 1024123) (lf 8560136008302017871892) (lf 1024123) (lf 1024123))) (node (node (lf 88255274414894044227608580) (lf 95660598870044) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 5570601027) (lf 927841586313281590) (lf 5570601027) (lf 5570601027)) (node (lf 6375989279) (lf 999902478013808700) (lf 6375989279) (lf 6375989279)) (node (lf 3522845) (lf 6493992588950267789338) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440941) (lf 8191237158922709663770) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 94565516541980) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630279) (lf 927843786141843514) (lf 1630279) (lf 1630279)) (node (lf 139652943757518) (lf 1130525566220091472) (lf 139652943757518) (lf 139652943757518))) (node (node (lf 13624254603) (lf 3391835) (lf 8117360117232259432486) (lf 13624254603)) (node (lf 103915460059277) (lf 136347495825436) (lf 103915460059277) (lf 103915460059277)) (node (lf 100344827939109294114947084) (lf 1144031961552912470) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1049465172316979368) (lf 7231970430594467725324) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10403094675) (lf 8926494748) (lf 10403094675) (lf 10403094675)) (node (lf 31339638464533) (lf 8322416670) (lf 31339638464533) (lf 31339638464533)) (node (lf 6107619411) (lf 1022418280415428628) (lf 6107619411) (lf 6107619411)) (node (lf 7583965233) (lf 720658413683654676) (lf 7583965233) (lf 7583965233))) (node (node (lf 120409073868939) (lf 102263642095674) (lf 120409073868939) (lf 120409073868939)) (node (lf 12685107371) (lf 7896134300734210031662) (lf 12685107371) (lf 12685107371)) (node (lf 16711884953) (lf 1022425978070679588) (lf 16711884953) (lf 16711884953)) (node (lf 1040497) (lf 891800697216483350) (lf 1040497) (lf 1040497)))) (node (node (node (lf 106501) (lf 3473719) (lf 882802294725836848) (lf 106501)) (node (lf 3825541157) (lf 1144013269854748700) (lf 3825541157) (lf 3825541157)) (node (lf 8486430125394151096454) (lf 1116994970491748410) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 811075) (lf 6124985642184786214924) (lf 811075) (lf 811075))) (node (node (lf 112711552835723) (lf 3506535) (lf 8560136023695180660784) (lf 112711552835723)) (node (lf 1433647) (lf 963865983540641822) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132676) (lf 1144039658134306916) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056429) (lf 7674512145478718750734) (lf 2056429) (lf 2056429))) (node (node (lf 12147925139) (lf 810742499852582956) (lf 12147925139) (lf 12147925139)) (node (lf 846777897163571348) (lf 810742499248603180) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14832787605) (lf 1022431474689376278) (lf 14832787605) (lf 14832787605)) (node (lf 1859763) (lf 846764700808478740) (lf 1859763) (lf 1859763))) (node (node (lf 51131384569869) (lf 119855693824090) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570745373) (lf 9150404814656219037748) (lf 68723570745373) (lf 68723570745373)) (node (lf 122610245001371) (lf 1022420481317765168) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227913) (lf 7674674279463350894614) (lf 3227913) (lf 3227913)))) (node (node (node (lf 139271) (lf 3178821) (lf 999902482107449404) (lf 139271)) (node (lf 1400875) (lf 927853678659469340) (lf 1400875) (lf 1400875)) (node (lf 14027399367) (lf 112158508449868) (lf 14027399367) (lf 14027399367)) (node (lf 1062977070778040484) (lf 6789095450437302304780) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 81605370723245044590043142) (lf 3424627) (lf 8191291218610912624696) (lf 81605370723245044590043142)) (node (lf 16040452239) (lf 100063074762782) (lf 16040452239) (lf 16040452239)) (node (lf 114912858300559) (lf 1022401787203895308) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584194637) (lf 828750301896310798) (lf 7584194637) (lf 7584194637))) (node (node (lf 963870386017198214) (lf 95666438012974) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12282388631) (lf 927836088755142700) (lf 12282388631) (lf 12282388631)) (node (lf 52232641372183) (lf 1022425977399590938) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986667575) (lf 8117360107336654782484) (lf 7986667575) (lf 7986667575))) (node (node (lf 11476967587) (lf 1144040758115811430) (lf 11476967587) (lf 11476967587)) (node (lf 1548473) (lf 1035926878664048692) (lf 1548473) (lf 1548473)) (node (lf 68725718491165) (lf 1044959920468590648) (lf 68725718491165) (lf 68725718491165)) (node (lf 3277077) (lf 738678310154043418) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1384581) (lf 3539277) (lf 1044953871544025176) (lf 1384581)) (node (lf 6862972516324592599178) (lf 117656066375708) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893214411) (lf 1117005965339525198) (lf 13893214411) (lf 13893214411)) (node (lf 62129454243941) (lf 1044923083876270092) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10805715087) (lf 3506559) (lf 8560289168072744091736) (lf 10805715087)) (node (lf 3691421747) (lf 117655261069342) (lf 3691421747) (lf 3691421747)) (node (lf 8781650092016033906830) (lf 846754801915494414) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8523735143) (lf 8191147080333092323342) (lf 8523735143) (lf 8523735143))) (node (node (lf 12416458905) (lf 100063074762757) (lf 12416458905) (lf 12416458905)) (node (lf 136901614297257) (lf 94566322405420) (lf 136901614297257) (lf 136901614297257)) (node (lf 972895731106496662) (lf 124807724400708) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2089211) (lf 8191291198819703324692) (lf 2089211) (lf 2089211))) (node (node (lf 99517413531813) (lf 112155286552604) (lf 99517413531813) (lf 99517413531813)) (node (lf 13624729795) (lf 981884781841825846) (lf 13624729795) (lf 13624729795)) (node (lf 52232909938719) (lf 1044959920737026108) (lf 52232909938719) (lf 52232909938719)) (node (lf 3490079) (lf 7674593216869081333786) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597573) (lf 3457327) (lf 8191345245313766752282) (lf 1597573)) (node (lf 127005875364007) (lf 918829986595848220) (lf 127005875364007) (lf 127005875364007)) (node (lf 98530627489893313900199942) (lf 963872583160873018) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 778333) (lf 1130525566756962392) (lf 778333) (lf 778333))) (node (node (lf 11476885643) (lf 3539291) (lf 8117414160427787976742) (lf 11476885643)) (node (lf 103915728511117) (lf 1144050653250650140) (lf 103915728511117) (lf 103915728511117)) (node (lf 112713566560397) (lf 1026940570130219098) (lf 112713566560397) (lf 112713566560397)) (node (lf 893027) (lf 8191201122429109239820) (lf 893027) (lf 893027))) (node (node (lf 12013723795) (lf 95666571690014) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025196665124454420) (lf 139646433460254) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1761491) (lf 1022425976996937748) (lf 1761491) (lf 1761491)) (node (lf 958547) (lf 8191029990041315360788) (lf 958547) (lf 958547))) (node (node (lf 119859250946186) (lf 112159112429644) (lf 119859250946186) (lf 119859250946186)) (node (lf 12550758555) (lf 963865986091106350) (lf 12550758555) (lf 12550758555)) (node (lf 104576584825608357357961290) (lf 1022418281623388198) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 991345) (lf 999887088273571862) (lf 991345) (lf 991345)))) (node (node (node (lf 1155205) (lf 3227961) (lf 999895885037682736) (lf 1155205)) (node (lf 7046897705) (lf 1035927976698888220) (lf 7046897705) (lf 7046897705)) (node (lf 1646665) (lf 8043708269816829296716) (lf 1646665) (lf 1646665)) (node (lf 1859779) (lf 7231790286609372577804) (lf 1859779) (lf 1859779))) (node (node (lf 7527046280383705464964) (lf 3359083) (lf 7674737344151785357360) (lf 7527046280383705464964)) (node (lf 11142328842871013457958) (lf 95665833492510) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 8707854107422429315212) (lf 126452159610982) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056431) (lf 6936651389728249266190) (lf 2056431) (lf 2056431))) (node (node (lf 47830836387863) (lf 1035922481221517356) (lf 47830836387863) (lf 47830836387863)) (node (lf 1499191) (lf 819749698503360556) (lf 1499191) (lf 1499191)) (node (lf 14564237461) (lf 1022439171270885398) (lf 14564237461) (lf 14564237461)) (node (lf 8121131109) (lf 972865490375082004) (lf 8121131109) (lf 8121131109))) (node (node (lf 17044242358287) (lf 1035953267681312868) (lf 17044242358287) (lf 17044242358287)) (node (lf 12685058221) (lf 837768495059386420) (lf 12685058221) (lf 12685058221)) (node (lf 9224362949183415074970) (lf 1022431476434206768) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178765) (lf 7969840199041750106134) (lf 3178765) (lf 3178765)))) (node (node (node (lf 335889) (lf 3293509) (lf 990899680899203140) (lf 335889)) (node (lf 3959808043) (lf 1117004865827602460) (lf 3959808043) (lf 3959808043)) (node (lf 14564270277) (lf 8043744299713359953998) (lf 14564270277) (lf 14564270277)) (node (lf 57731273252903) (lf 8191048000041778364428) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 927820697673220230) (lf 3187075) (lf 8191237177614407335996) (lf 927820697673220230)) (node (lf 11215841098488869093392) (lf 102262098051102) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 131406606508239) (lf 1022408384273760268) (lf 131406606508239) (lf 131406606508239)) (node (lf 8389501005) (lf 936836692953399310) (lf 8389501005) (lf 8389501005))) (node (node (lf 3825410071) (lf 95666572329006) (lf 3825410071) (lf 3825410071)) (node (lf 1515577) (lf 963864885774172204) (lf 1515577) (lf 1515577)) (node (lf 103367511432038389123694614) (lf 1022438072027676698) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8120901689) (lf 7674674278363839266836) (lf 8120901689) (lf 8120901689))) (node (node (lf 12013887651) (lf 139646903238768) (lf 12013887651) (lf 12013887651)) (node (lf 1515681) (lf 1116991671956865076) (lf 1515681) (lf 1515681)) (node (lf 6376087639) (lf 891816086956720188) (lf 6376087639) (lf 6376087639)) (node (lf 3211543) (lf 846764701211131930) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1646737) (lf 3457359) (lf 6789194542823244169252) (lf 1646737)) (node (lf 26941055082509) (lf 1117012562409111580) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198019) (lf 1144027563506499662) (lf 13893198019) (lf 13893198019)) (node (lf 66527500754985) (lf 6494001588452941152268) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11879456909) (lf 95666437472284) (lf 11879456909) (lf 11879456909)) (node (lf 12550840499) (lf 119855089664030) (lf 12550840499) (lf 12550840499)) (node (lf 7583965263) (lf 1022425976594284558) (lf 7583965263) (lf 7583965263)) (node (lf 8523735087) (lf 7305757407988951777294) (lf 8523735087) (lf 8523735087))) (node (node (lf 1269787) (lf 100064484622390) (lf 1269787) (lf 1269787)) (node (lf 136901614280873) (lf 1144008871808827436) (lf 136901614280873) (lf 136901614280873)) (node (lf 5973401673) (lf 124809066578008) (lf 5973401673) (lf 5973401673)) (node (lf 8389566525) (lf 6051225692985136201750) (lf 8389566525) (lf 8389566525))) (node (node (lf 8412490009117514285188) (lf 126450682544156) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11953832472922519257092) (lf 1035927977370370102) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 69825364418639) (lf 1022438074846249028) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227941) (lf 6936768489915630878746) (lf 3227941) (lf 3227941)))))))
set_option maxRecDepth 524288 in
private def p36527 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ab2767cedb1f2a06fc7f04e319d9e3ae40d28e30a4933fa47ce81bf1dc5491e0108023033549162ca8764a45f0df419e48458c6a1bec3aa8844927f24fc49c8935127618d437d87550422097c91748458422198a3d8c7b11089490e8c382bea47318cc91c48358286237441a83469033233c40c5241834a350a91fcfdb1e660694732510584be441291ecfd91cc60694798523b85b60afa91cc8a9105a192418d867506be1d9a91bc5170bea168243fc8cf10fd48d673481a51fbd488e0208043244548ce187873a87171dd412f838aa4630c6c456c8ad119e20c240bc8ab11ba205a917c66323ee0e2a916c81f10954496892872ca43b0104021918985fa4872161c6fb0eaa08448c482c2a457079c6c9520ba41601a2914c7710f11489e1ba8766a44b22cc46e887ca4470df419c52218b1a15ca90fc8cf115948761ba8338a4371bdc33047b791b61edc03451e980d247a40f4521991562374473521782da021a90ac5970ed1484e1648222a42347d48f987689a57361c6a28cf50ae206fc69547dd91be1f728f9c17723e5235647288d50e59268e26285531345483e44687d391c21f4a906cb3907522d2a905c7c10f6948260868146a40f177c2f085e318c948169018c870bce31c2901c5e90bda317a900c16f02a147fe171836b23fb20fc41451fb91ba20d28fcc74711af237446b872c911f236c44747c991be1f222fcd1f90bf232128fcc5f50bfe31ba8c8c74d0dee13cc27885dd082e1e248c88660a3ef22d4425517d8ea615648be86608f8323843e051f582f247ce0818086926f0eb41d48936a3e3118c3b251ef820a021a8f6c3a9151547ae02784f0a3d31ff43da51e7a20e20ca4e5c7cd0fff236c3ff49c99392272c04351e587c61d9a8f1c0fb010d47860bd8086a3bf1de43bd819c833f16342ba419d833e00a40ce45f98bf2318a8eec30d0616465a8edc77305f6063c88b85a1110b213c429889e8feb1fd4267862d0aba072c44288dd0fe51fd643f88cf0fea072a8dfc757237d47662af91d791ba22128eac8a71101474e429884ea3a320dc45ac8cf1169473e8e582110df6212c40f9180a39b448c47151cb85f647263ba838aa38f145c2ef859ea38b1dd40c785e50b45470e8c786ce90f323bc43c517f8c6a45fa8e0c6c50e6a16fa8dfc143069146f620e8660a3770c2c2a18407006944862e986e3015244828dcc477096d43f623d85210bb216fa87dc77b21f60e8487e830b061a466a3f3c8df0fcd1ee63dc8068a1f71dec366827304ea43ea41fc8db107d46de126869a9087228442148158a2e156a3d8c7b1102946d646286b0a3331dec39c830b061a46642e051b3882612da8d8c7390a8922564778894914b01fc04181ce843f10cc10f47ad8f5a22928d7c11d02b146b62918525006946ae186873aa353120c23f80348ccb18d433251a78c7a1c142198672a34b11dc8c651a3848e090432b51a18c7a1904111519fa33e1ac245fc7b1117e1ac28cfc8c70b3e22763d6889ca33b239444b519b890e46662428034a32f11f423c80348a1f143c44b51958062066a8c9c6770cc546468c288f2a31f18fc320803490eb233c43a518d8dd2456a8c5c6e50d9d208e31d86e722b51ebe3d78822a313198c8c3c81d230b2374459518384be0afa8c0c25905ba0afa460c8c10d6145fe20e8664a2fb22d4467888685730ae4266517b84be0bec1c950c98e2e1c448645179912a23bc471481f919e207a8bbc0e501c600a403d8152a2eb08843838224a2e70dac03488410f7323243dc517187e610da8b7c04304820754100516d80a6090c1648220817700fc14f80baa2d7149c2dd411b8236046439d516980820bf4184813aa2cf1ce42b9504fa09e40cc11f9040a09f08ec11e904ea2cb01040b98086a29719ac22d914aa2c707540ff43f780aa0fdc23b8434a2c318ec31f8414a2bf090c12082aca0b7416c221844120b9416e831844920b54576372869689cb13941fb8434a2b71dec13486cea2b31c1423b86cea297014c8a5515780a609140435155822e04ea8a9c19903360e7c8a8c5b70d9d453e08b8173027545363bc9139017a0994374847b0d9d452e1128033087115ae2b5873aa293115c26c8510a28f015422d8086a28b1c4c38b9070a2870494290819aa28318f489fc7770e7544f608b8331027544ee89c80bd0dd20ab289cc03f01751ff647087fca26f090402981d5044944d616480530486089a431c8df10c544ce1c981cd108f211c47287f0a2631dbc422884d0f621eb4471889d0b42168c38f86a30f0944be06781c8a25b0e0c1c28086a2571dc43a88788a253119404351278d3e1a94396838b224b235c46e8848a24723bc42247ab8ef214842dc450f8f5623c2284c50900fe143a890c4fb08d6125a87cd0f90b810a2e371828a8c9718cc3a386dd0c95447e17f833a8cab18ec32a511d8fc2236c3e6511b8ef211ec2df511986fa0cda88bc18f072544560a181c6a2271de42938607090216e2888c7790a4e181c24085c0a21f07ec886c63b0826196a885ccc10f2232fa884c8f1220f2394423428b81520a2a882c2f90715192e0f3864a91832394460510385f60e42880c773031e0e3a87fc7ad11ed43f62df8739074143ee2df90f98a5a14bc01a421f8c7a1c1c10f86728d2b179c235841d09951a4e34980850d29) (ReplayFast.packedGroup 6 0x9644505143818e450a277c6c109dd1fce4be87f2a2fb0fcc21c51778f1a1c245f7514d8c162fdc3b9851708de17148cf4141827e05048a1c7a10f5144f63a392388feb17bc3fa513b8ee24642899c30d2375449e3ba9132a22f096c9425105809e49ca881c63b24b143e631a917c91df1de487c48e5807e4532470c03f22751a863509126858718d416148df8ea646f246ec775222d1a5637c86949103126c44048db8ef2493246cc7752209234e0249208919f18d490d48cd80a6484a464c24f23e5231e3b8923691871dcc8e348bd8dea460245dc05122ed22ae0b9913c914f024c8a1438f8eea0e3a323c6330c8d04b601c812c8cc318d433041eb807607aa0f6c03b03d907a601d81e8880300f420043ff807a0ffa201c03d080502be01b80ae816300dc05840ab806e02aa056c037015902ce01b80b2829301240a441478092051a0a2c049028904c601c813081a3011c06840d5808e0352069c04701a5035e02380d6842b012c10a42178096085a109c04b042504ce01c8132880b00f420241ef807607ba10cc04b043104be01c812e90d31dd48814421809a1082211c04d0845107e026841e884f01342134425809a1092331c6350cc51fae47287ea8f7b23bc3de47a791921e9a42ec8c910b92036464880c9003232440047c591921f123e7c8c90f9d219e46488688f4b236c3d2485b91b6216a405c8db10151f8646d87e08fab236c3ea485391b6219a41cc85310711fe642987f88fdf214c3f74889914e22223fbc8a70fed1fb645387ec9143233c8da4893919e23321f8c8dd07e120be46e882e90a32374455447590a211d2430c85110c121be42888bc90db2144449485990a221b242ac8a1117520ae450882a901f228440748039142200a3d1c8e10f45204e47088588f43237c3d0480791be201a396c8d90e591ef6469872c8d63231c35847bb91861ac223ac86f08e90fc642a83f084c7204c13140698f7a01a23dac7bb00d11ece3da80688f531ecc03440178f52005a3d3c7a7002d1e963d280168f471e8c00b484f909e214c47c9228a3271bbc31a919287271dd41c9438d8eea0e321c8c77507211e163b787848b471dcc2d145a78ee6169a2cfc7730b3d16863b985a08b4b1dcc2d246498c661922931c04f24c548060289200a2eb014c8ba40bb81fe02ea8d1c63b234545c602a9170a35f01448d7516b8ef245aa272c05509c9458e1209162a29f01048a7514b848e452a8aac04122a9088602982208447014c111422580a60892114c053045110e602a8438887b015421e443780aa10da21ac055086910ee02a843a8f1b1ddc3c6422780a6089a0ffc04303fd16f63bc85bc8b771de42dd45c18ef217022dcc7790b7116fe3bc85be818300fc06040bd807e02f20f0c64103c10fee31f83fa8277010409d40e1809e0382072c04f01c919ce31e867282a701440a9415580a205520acc05102b1055e028815681c7013c07140dd809e037206fc04f01bd02fe01f80be818700fc061415180a2054232bc63b0cad196631d86588ce318f4338466f8c7a19ba336c63d0cd907f602181fc840b010c102420180860802101c04304051056022841487431dec1d0465b8c76196a92fc04f24c9492e3b7925ea1fb1de487e51c18086492a8d0c7792381458602991a0915f01148b047f3980a1fcc4575285875a23123f9c7f324fa4a02778c5f7118b063c89891008fe749ec5ff8bf317122b5c3f9928091670f1c5f247f38d661fca457cc05118a49ec94087590d822ffc5f9875317121bec31a8ad702ae1c245f780cf0c0210743b38675237a22cc46e887d09a21a8c235847117da2fdc93f8bfb0d2e1d0c03e822b115e3bc293fc5d923652316602927f118a49da941c3c703391fce37d87f2918b49ec5c48bff0df62fcc56b87f3918a2fbc06787f2918b1da42be87770f1a177437d86350ede182c5fb85170b8e45f41e3841717ca097c0c787f30b42031444d84f1119e11a423b88c50d621b7c5f647f38ea618d43bb878d0ed217742be8efb17de10748de917d1166145c46e8bf70fe621f4268846b17da07240bf90fc9df717743b79282915f2ffc5f9875317121bec31a8ad712f625dc21d8bef1df6038c20e91bd1e123b0445780f3027e23bc8b988a90892191a941c60b17ee145c2e383c717ca063c2d08897912e23943f881c89de32e245f98bff15ae10ec5f780e3019e107477847a18f42005a77dcb8917e62ffc56b843b17de038c067841d1df54a063cd8c02a4ff19d43b39276a4fb19d43b3527b8f22301a93bcc030f36301293ad275042249da93cd22d058949de5868143191949d65ce8143157549ce06e809b013a1b3a938c5ad033949be7238f17034a3df2936c73b024e499a935c6c704ea09cc39d85298a5214ac01a5269a0a218b482952678d8e1b14051918ea1ff425485383431f55220626a850a8f131dc437e84cd0f1243fc440526581f6135c931c09d01bd4986027805305b1497e3b987751849497636e81e7050d496e2f885e315fd495692a80550af1496632086c704020aba1bcc46b09f613321bbc37906ed05361bc814d06b9493e0a6924ea4af16343b452558af215d41fc8436a4a7147c2a3525182de05b43b4524f8b2615e2926c5210e750dde1bb8086a49701bc01282009d733ddc75c84c51ee53b6e7638e2b034a)) (q (ReplayFast.packedGroup 6 0x293c966c51704be476a965c4770c214b261228226a58f01f4962c081039d4b0e96183b507622dda961cbdb076e2cd2960ca990f362a5a95fc1df0069470e0cb8195073e470a95ec07f08290b968fe82e4a57701ec28952b9830a0e3295bc2ff066d4ad61cc819ca5670a9436752b182d60542957c1fb255b1b9c32d52ab84b60e3a899c52121fa17640cb9132a5530bfc39d409b81360392953c273254b09d48d652a3812a44e294ec1f105594a3e0bb808695af1fb40dd4695886613b212ec6870cc10336066825d0d2a25ee381878c84bb2b5c12e897b18094406015830e97e718f4219851f24ae163494746718d0e19c25c4c89d0b4125ee2ee8791180e1834305897b078e2fcc5fb8b8917ca145c2e3818f04be168444f91d322020ebc52046718cda19c43598707249b468c9268220a4f714842a1425d84ba301293bc1d903f9097612e927aa49b075432b4bfb840e105c339425d84ba49da5f7c3f3086922ce2ec852124b2198420984670b3205d42a4425d980a03349268609253a2fec2ee863d0db61d0c12e88b297db1a2c951425d92f62e2412f8ad717de033c29088db05ea0974952817f21fa16fc5f68509090e174427d80e51e1d4a961c9884d0fee072212ec5c31482061412e529d8d0e4a74951c76525431c0c22c84670cd94a7e38186730cda091c34e529d8e061a1c3b3866d0cde091421a8033079a088294dc51f0a85493630a924d17dd4a661238220a52f0774110524d97ee177456b924d18094a4608d832502754a3e39d8577023e133a926c4710b8e25ec5c483c7019e2f940c7889723891cb639688c68af30ed43c240cd8af203349264579a4ee4a3c2bc525587fe21840344bff8a4210342ec85428b231644042808300fe4952396c89d11ee48a2207c6e5081e1952066c0cd24ed1a8644e872c819b2ffc9488bf30ea603342bc86a118094a5604c80dc9e13119c3b446a18d424a4a2bccbf3180a4a545ff8bef083a0334042808300fe25e456b897b1712038c0678595248a15e423291471e114a5606692938b2a1da2948d277251f0334042808300fe25e42c892558eca451c230851f0a8e15dc5dac11502a115e631683df1dc1133e0b68150883349540b681510af200c421b40cda4ee133c066869515ae1064602837d07ae0f7c1e38bb517ca0ea482b528d84a61a5a945c26907414a262c68764a50f11c428b88b1116e46748ea88890b4e13440df855ea503475c44c527f8d461e128ddc82b0f693c2e0b9813a9e0745e42d144cf819a133c1c2927692fb0be41c644cfa4ee133c0668bff12fa2fcc3a98bf30d42301277fc1231dbb0c3c01581988d431e444bd8c071712182c1be8bf7176a145c2e383c70e8a2f948dd82f907521a824bec60d0d29133e2ee92810c22185c93b84cf180921f60f3913c899f2ffc5f78bf3083a10ec37c80cd0c6a25f44bc8ad712f62e241be912d019e2ed476e8f031dfe133c43e918511be19d43b24eff8c5a419276ec37d176a1d1456b8bef12f62e24067876324fe2fec36d8edd17da17448dd4edda1fa17649428f0b0f063b741f28efea50b0264072527f8e8a19845f685d124fd4a0693b8c05019a1e444bd8c07171218241be8bf7176a16349408bed0eca0e0c1be8791180e1ddc34b851f24e54a063a285c724ff1b7c8dd52738c76104c2a39265823604ea781c3e5020a03dc52083b51e0218b478150db8f6a20ac17150d98ebe1d6c86d420b841643628bcd1790f09496629085d90826150a926c2610d2903360669276a4731e8c3e55237879a185a066d2150199486e0a492138fba1ea22c9c5930ed146ce37291b2a1ef026406f4efb8bb21eaa4bdc791079a301a4bbc70b0f191ac617c8392819b033434acc070f223012330c6e508261952066c3cd0199106e27d8694819b2b5c20c80cc84bb097c12e44198bba17c42f786b084bb0ebc3c291cd071d083e07d80e2819b033493b420b8eba43da0a0c5650b3103366028bff17121bec4bb897b15ae1e44603825d0e121e34306860b078e2fcc3b38bf717ca1d4c33a85170b8e063c2d08efb1136227c06680c7116a1fe433086630832106c107820b0282071a12ec25d09f22ffc5c486fb0c6a2b5c5f780cf24ae2fcc20e84cf24fa21f48c288dea41308ec8b951f384a21a5a12ec25d1809471e238859e84bb1e6c12e51bd85e20bbc043425d84ba495c60151bb878e2f948cfc3a90f0a473446c5177823a05428a6c7b510560b922bcc5790ae614ac0a850f98a4e16e212ec25d18093c3608181ce84bb09749404b3d84be0e4a3f9c2510d3509765f98ad704ba177430186010d6345dc60342618e121e3212ec7f317e62ffc5c486fb0c6a25f44bc8ad704ba1b4493d87671e1a094434b915d010e1b9c5f680f9167a09641e383d9229a2f9421d8bef075a10740678efe84bb1dbc3f98bff17e61d4c5c486fb0c6a25f44bb897b12f22b5c93d8f0d233e2fbc38487670c1619d41288bf7010e145c2e380e701f21da42be90f9082e106420d84f108d211dc4618bed1136226444e86df116a475c3588663102a098412e820b0281467e5ff86fb019e49f48cf51b590fa475c2ac519f97fe2fcc20e863511be22dc8ea84d108d211ac238876717da2fdc128927f0d2d3c365f98b8917fe2b5c3c6870908762fbc20e80cf1e1a464607c80e2a303) (q (ReplayFast.packedGroup 6 0x27844ef8ccd0ef61a8463d8a9b13c2277c17f8bdd076a176492b85910b1a3164284912d09f649a407b8f00a6a303dc071534f8e0a0874339534d8fa61f7a9a5c7050d9d4d26049819a8d3f02640cd434186821a7a9a3c6ff24514d16417831ca68713ec625534184721ee2890ca9b18b231ec8908b788d3f32a41e1869ea67f02ac99ec7c50fad4cee3dc88910b114ce608e8152a66f09649785335982a13ec6085333860a1cea998c1e307fa196a997c705086619b2996c4670d394cae0f387470c91143e357839286830d04287532986de4c9e17e8336a6470ea446c450f8b36143c3099323199a1e549878cc8a6474c3c6654341a6460cfc2cd8340a64b097c46e53238796033298bc3710ed14c461d783a914614c3e1ba9256a61b0bf41b88334a61309943675303831e0e4297dc3750ed14be65e292eb178d4b8e238870109a12fce1cd873a8a1f170c066869f162e32a42878c3305f6063c5f98ccd25c6168c35786a711ba442489552e385f64c225f9c69f0a1e03341a08bf2a5ab11bc8e24bf3962e32a4619818f0ee6170c1e68bab22f6213444e85a308e2098463c450f8d3e0f1c2878ccc918f0f145d5450f8d3e03342e18b1719522a640c3850f18f22fcc4638c948a1f11c498b850f0b45231e0a188c724eb4b540e3469f86821a7c93a92e2a5ef08448df52e398462bf453e819d075e061480a83db1fd54b4e414883f06d949d634f83c7260d49ae1d7818d25c11a8693583a08d3f1e44066869f1632170c969469f8b860334350869f186a0bec0c792e123570ebc54d46958e0a1a5234fc6a1199649d4350876f0682170c0668a9b0bb6061c8d58c970eae145c2d08899113a23ac34f51ab8ef64be428f92570b1a10642ba83850c7a46ac0a8459f8d56167a968c7450dc24c0a93ac2ff0772225e1be83370a7a4c4a350c3410d420f1c93a83cd04c2170c3cd8896a4eb0f344bd82610ede170c066841925a2226444f91d723a64c3428b930e8833495c2c692f70831225e5d48c77152e061c44b46a1868249d435052d9812200d2350c3cd078e25ec06692d925fe4c44971876f0b864bec44f91d3261e4c8c0c7917b0d421cf45d453238b0230c2971c76f25c64bec988c5170f36324a97dc5c325f61682968c5c32622145c63092d118354c462e19310a5b325ec3bb89770f1a098435e83c725b2147c2ba873b0ae6047c0a8808302d245c42a352d9819a14c42c7858b0e760c04181822902a215ec21b802d03464c8c0c792d8a6473fec7c583431fd60f7c80652758eee0d041e6931306fa25ec3c686bd078e033492b85310b2e1cec0ab8301045249d2971c899113e475c8e992e3261d49d697d819d1f1649d47fd53218ca21a5a98fc3c518654c7617d83af257115e63a28578a637147c2bb469f95362f7417b8745076a1a7c46b5319a2564c5c37f8b9aa62f1bf489552e585f64b92987cc1b173a063c8bd530d8ede4c343a2930ea62b0f3455d530da5fe1a8460a8c1b261a30b234fc69f0f094c4e1be8768a623167c2d08471030e29a2987d2ff178e2f2c5ea930d828610742af52ff8eaa1d5c646434186824bfc58b879116314c2e0b48150a5ff0d0430a861325fe2fcc6665309913e22748e988f711ba1aa48954bf3995227744ed85db1532061c5f98d5d8f2a33225f9c58d24ae16445f9912d0ef6141c0ce8d5b0c5a357297fc34125fe4c1e3c88caaa60b07ec32b52ff8682184c97f8614a3a31d54108884523a20d12981c3b30f094c0631a875511ad4bfe2e192f90bb54bf61da8bdca5f34be4665c79b19954be6066925717e60df43bd879125f14bee0c78187149d4be65ee8a9b186a0bdc1d3818725c1332e3c88cca97e7147c92b858d17e60e141be876524e64a3497bc0790b2146063809180a5eb22148e252f384b60eb48e552f1819e1c0416046a1831e0bec35052ef8f7a238a1a0c341019a170c58b8afd25a70f1c56f83cd157628043b7818d075e4b4a976c2fb237d4bae067870106f14ba63b486730afa105c2ae52e7840e19ca972c2f717794b8e0a188148d43476c2d086ad0d414b7e36682b09fe311c4067870109990d060668341195229f43b783c7079a308c5d0818522f621343fb912f038e31ac0a1860d19010d062e183c7033a0d047f852cf85f60e321a0c3a3019a0f6c1e683d7259e061c96f9257242a055c7ee8f7d02860d0460d8c9525c344c41c652dd82de055a7f8c5c3078e1ddc066878b079a3fc496792dd25bf061c96f877322621e6c618917b17514b760c392dd25bf2eac619825f112e476c63c85170c1a325296ec3af25b31e6c618489788e2033c44b85a2a5ab1fe444f52cf8ee6289452792cf031e45ec306884d14d22274968c47123893fc60ce85db0b86033496892d5030e4b5c7ef92c707be4b6496e92570ed24854804825d0dd2055c29e82051f0a3c9c7f88143062e2f2a96ec3df24ae1da490a86110a76073c23b850725b703f425d52d9a58e0f7c1139257242a40247fa815706863e1296bd2d717b60e9c61952d7876a0ebc5de52d58ee628c454c8a25149e063c1d492d3a26245ea968c37d24ae1d9c3b49293242a184429e853b066e0cf439b8301049a088496886e90dca07fa968c24d008611dc36792d104ee07ec14a86970976136433952d188ee008404a80870a0e12ea967ca73144a) (ReplayFast.packedGroup 6 0xd0c69454538082514aa35c63b0c7a2a265448a970cee2a42a34c63b0c7a28c451786771459519e22e94658202129c28954638c7618f4038806f0d2d51866c08cd9035a06cc6a194331a1d4eb608093aca37746ec16f545f9c321c5c6e3545b82f6021c127945aa8bb47cc3b3545b84960abaa2cc1010a1547c623291f0a8af092c10054559ade35a418b8d0e9a7f382c70e85531a7d514e08b94518126463aa27c63b0c7a020c0408696a89b227c8e9838ca89711c42d1544988ca511e0838510a88b1b9c32a544382de15a40aa5441890213ca2b7c56f0e7550fe1228224a87b07540fe543b81fe44e2a1cc171027550de33992990cd950d632d824d0ca92e4e28184ff172544ce87e85d9003e0bfc39c9133080e1524a19c17522a9424674f909104fe42d2a18c0ff020e12ea96dc10525b550be07e84bca85b03dc94a51998e724662a15c6cd04e609d4477542988f616e2a13c58d2625509631e9420a847151c2588544a843147c39d48df8c6a237aa0fc16b02a5507638884ca8f7b0bdc3ab87bca83710cc99794130af619cc9008247005e0882a0cc1431f3d505e0b68156a33317042439198a82b149c2b95413886615caa08c6e70561503e23584caa2b318f48ac540d87fa191a413c0ef05be02ac3e08826a8170c0c08d833aa813093410254079e161da238fc46108291c6e390871b0e3e47ec8eb83470ab60d7ca02c57d0ed1500e3bb940185fa1cea998c875103212549988286a7ff096c8e453fd84b628229fdc1d504414a9639c93c9254a0e82887c6e9221d4fe623d848508294fde20383faa7eb104c372865b066615229f9c143083a3eea9f8c7f7038d4fbe328854683f707ec37382aca7db147c2cc53eb8dca12dc25f865502021a443478086a7d30ad415881f104d600d29f3c4130a914c1637393049073211410888b910720d2294bc68d252e19ca9f2d3d902de054c90093e38ac64f861ab873aa2fb04140e7414b805e00a40a5917ca7bf0c5c0f453dd887210d41fb934aa7b705549ecc121023e1cea9ebc09101ea44e405e936101ba4f5623b870d26114f4e0b4815122d21cea9e8c16f0ad2054a9e7c10d02614f3635986c10975130633986968973130435c84b8a79712d425086cea7930c2c13983a0a78f04b41b388430fb14f1600280aca787201c10982b701b94f0601b80f10f514efe23084d70d9e4ef632684a508294e26129817b0ec64e229ddc6bb0d9a12f29dcc4650a254e563729394a76f21643f244f587da0ffa277c4ef09e90b863da882b05c14ed634d93b3810216625cbcb970bde2e5c2f38ab6a763041c28953af80f616629d6c4ab0a254eae0808510a7534e6428953a7828a00441094b97972e17ac55a53a588b610ea77dc47b1df54e8e35986c109794c263749308a74305e42cc4c8f8cee323a9cfc08500fa14429cec4470f6d4d96045936501a54e6e35c86cd05594e6624e84ad0d9d4e5e11b803b0092057c3dc539584a6119c3b1869ca7270594086855302914e46299873aa71f1374070538d8c9a10529c5c30906060e1a9c4c301060e0e1a9c3c1230e754e16086812ea69b04bc9a688d2a70707641005381865604ea9bfc6510d394df6096800b01554dee0328061001a00449bd434d869a1cea401c8030f8d4dee0559379a67a04ba9bbc10f034a04ba9b2d365015d4dd603080670576022c10a80af0f8220229b9c09301794dc604f819aa6df019403381ed26d604ca9b6c217100e1fea9b5c8030fb14da61a181d3042d4d9e04580d3015a4d963e087ca8caf02fc37386cf052a195a9b1c08b01a94d8604880f501bd4d7e39b835ca6bb0924100535ba3524d2a009c7b900d21f8c42c81490026107a9acc5270ae93d267a98f4904fe38f29abd1ad0a8d4cce075903aa633023c06952f981da3b5285dc44f089242ea974c35102ad445e2f29116a2fb14a42ba4d5d84be0b02467c45522f9225e0e981e88fd70a6c0ff45919a4a0c646cd434184be44bc423838e851b105c2af428b8ef64cca137c07f039d06f61a083c70b861644467861725f22a6464a874f112e0e8c1dc83bb17b62ddc1e180cd0bb2315c6ae80a90dc60bdc0a188f511e623c447b881923f61fac3fb91bf068e06f40e5820705160c5c0628bab051a09bc38682db05b1357664a874f268e231a44bc74f07860f140668bab268e23cc8fd91d71aba050c44b8bdb05ee46fc1a3820704220d7c974910a912f0bfc44b52f98f221642467c591119e2e0e3c88d5c919f16441a083c3019a181c1e2931911e647ec47a88b510fe1d442d483c70ef6176492b858d06be0df41c287650cea2e0c17b8347027a15dc20b845b119e442c31e8687086215ac20a830d0276151a5c1d2f917054d4e3c88a988b230d042d485ad078e170c6668a9b0b22185c9a983b907762f745bc92d111d2239c475881923f61fb41e183bb16f20ee45ee83a3192e2a6c2e180cd02861d5c2ec8c59015206f414583c517594d5607e80c285170bdc12c8347062e0a2a9a9c3c3078a332c0668bad192e1d5c0a185c326a62f7417b85d918b21b7c2bc88e723f6475c1a391bf06be081c1088cc125d31c1497453538ef60bfc1d086c70e7544860b581568b230f1c66683410b5a170c303859107720eec5ee8b7925a223a443a85d92241164663d8ccd078a2eb40678ccb0786)))) (q (q (ReplayFast.packedGroup 6 0x52162a980492716042c01487d10fae218c3ee87b90193107ca6280e709860324a9153efaaa63d4c017846727de42aca9f9555290a0802aaac64307da05740248039271601a44308402aaa7111422090b127de42aaa9fc0230036039c043953582f240d290dc46700924e2c085817b0ec653dca9d80e70a9a486a9dbc149276e108aa42c3032a694fbe0178db71b7219441008303272113d60ae8049271600a42328461215e42ac9e084f51d094e2e017822b00ce549c7d5938b214e08dc11f9081216e4fbc22d846708c242b485890ab2a9e3d4ca9f831106c208043219484aa9f36dc6dc811aa7df36dc6dc811b27dd447688e8144a90b0fb49c994850805552e0bc94c8a7df4e2c9f7953786060cda9f7c023003600bc01491ad2716429c11f90b7046e42041189095045636dc6dc82010ca2151ca9b93ef044954de9c590a7046e420411f90b70ca242ac3218231212a019c32e866b0d0e42b41f6840310ae218c211854d274240d29f7c3090e7519a6334869aa7174e2c85b8239210200bc11593ef03fa0804373953704664254110826505621984014954b2a9e01ec05e554f8eca0e1aaa5c02f271642dc11c908104564fbc1009531082207f437395370466425411082650562008c0bd94c920694fbe017938b216e08e48408023003600a48d68db71b720c8a9c5c023003600bc01491ad2a6e08ac6db8db902363d4c9c590ad2a8a425411690810646551c9f78200a717008c00d802f005246b4a9b95271f5608ac094938b0622551c85885530a8e08aca9b9547216204a4011801b005e00a48d6806700c6042c6db8db92aa61d642c485450e76223409187d31ffe04bca979034a71704a4a9b95271f56019c031822b021636dc6dc81310fb621b4aa590ab271642c42a985890eb2553caa9c3872aa305dc81a554f8046006c0178029235a5536181873aa71711846dc817b0ec654ecaa3938b067650943288698aa97042c03181310fae2174a938fab00ce08ac6dc83ed2a7e100c858864302f61d8ca9d84670d324e2ca12553f87da019c031953f279e190c3eb885d080554fe2a9806700c64f3c3e887d70fb6218c42e886d0b121d64a9f5549805244e2aa3c17b0ec60e1aaa2c66b0449550e22b84d9086955061109094aa7f019c11583ed083e108c1ff865d09f61a6423290aeaa330694a8c553d88b610e2a9dc17b2a73119c2cc5537861254d66db8db90a4a1ceaa99c75b0b1154c60fe9445040154be0d28e8501fa54b625880bca3df008c00d845d23dd54ae1ff8e85091654a607e80bcaa4f36dc6dc93d8aa4b03f489c552381be3bbaa90c48b091e547e05e8e84aa3b42dc38880ccaa3703c424780acaa33023405655178886107aa8ac253010d544e29085bea46f48dc07155118922123c859853b2155543e58a879b162d54369ec8152aa17116421a5509a7ae3bbaa83c09101ea02f2a82c4a70179540e08a815286970d2c39d5501a6e6045c0498efb033553fe12691468b3b16740e181ad13f953f629085baa9f7118c2cc54f9812623829cec04d273953de00d8023010d53d60ec830ea9e70064010808686470c8c39d4a5d8f822972a78c493015953be9ec94bca9db118c26c8565086953ae02683ed24a94dee033827f26f607ac3ff88010f861f5c055800b025d53a61918200a9cf1c1433754e5865e3c2aa71c1250a420682a70c32f229d537e04a80970d9d53762b394cea9b7194420a543d848250f2a6cc1bf05760342a6bc1bf2631528e01c94a2a9ab00e40b2844f294547b652691ed1459534e1f6865f08415346045848f015d533e0b79338a99b03d489c54cb8a3e15eaa64c03f01fa021a26bc4d709c61b3aa63c60d04c113d621f807f10ae13d424580bca98b154c0a354c3821e0c5c09654c184fe02baa5fc081010619ac34d537f88c24dfaa5ec16f0ace054a1b3c7b510860d9aa5dc80f042d52e62b6812102a552de08e9200a96b13a421a54b3845a074c0f654b189d243daa57c51f0b1a151a9a6c15d021a07040d4934c8007219c3dc8003083d44a60839128a95b00f422587b8a9570ab415980ff017935062a98d40a95302648c75451a93251426c7c6c72951345e6888d8f1b960c6468b54a98566324c15854a78e6a0ff42a3537da6fa380c2248e18a94b0c6444b54a38f7252863eb812ea93f03d404880dc991f1b1c39b863b0c820ac41569453191d4d7604680aa992718ec320935c991f0cdc1004c8b8c7618f46498c8f19153446a4f8d1b06263442a4fc315062e364aa4ecda3062a344aa4dc4ab01794df6228844d1bf547a60e991e894bb1f4c9be4a5b94ba19e452d5499804201ac05e549786625232170c71505c151ce22c9472a92b35fc6c286211af551fe3f18146a8d718ec31e946a8fdb0e340dc87ed109951aea35947f150b19f43408a84a92745540369452a91f05a4a4754918f920342a47c1150275523631d864128ad522e891882ca913137421b54878c8a35daa42c85d0fc5520e014813aa9031cd431e863f0aee15d426c84369ba752043ad875d1ba552066eb875f1c4151fe31d863d151e19e4543547d8d5e1692a3dc63b0c82093410054798bbe51de28b85a0a8eb35ec3168d7e90ab21543da54738c7a18fc2b2843885c30aec17049039206241c04348ff91fe24040435471894651be22e8414a8db) (ReplayFast.packedGroup 6 0x35c03f845708aa42bc8559521093a064c8588f530092005485b845307e200e49c5802f0f721ecc3eb8813279e101620283110c86191410090808fcb073c81a449d9b6e36e4078909481af3eac0248015216e064c858845307e23d4c01c938b0046006c06b854d206a127485a87e507e23d4c99888d2893b035c2a68fab0092005485b81932162114c1f88f5300724e2c0858023003612740a387e58fc61f943dc886d01ce482c043449d81ae15347d580151ea636dc6dc82d1216612747ff81a5037e542224ec02f24e20f1493885ad078e0f0c1ef86150442136487f951d215d0b460248015216e064c858845307e23d4c01c938b021600a4011802f1b6e36e40d98e8527ae532407e8eef02ee44e405e90a70ec2162444588910fba1ee40a480ed067e0b4485791750442127498440d79f56064c8588031086a486c06b9331216a1364a5a90af1dde06fc7ff93930c4e42ca9c9c5ad24e24e3e1e38612a663064c85883f10216008c00d8551038207140a490351ffe3bbc07b929505aa0b44043521b8062012400a90b7032642c422983f11ea600e49c5802300361f8c3f287b910da039c0438873216a154481a920b82ee429c85dc7610b1121ce21a84d9296a42bc0768eee81af00c421c84350e0a130c7d58049002a42dc0c990b108a60fc47a980392716042c0178147028a154419f90b509b252d48578eef01da1ea43e480d7056e08843374193832640d23dac101293509be27080fb01bd064e1f88015216e3d4c01c938b0046006c0178179032642bc22895271f56012443990ad04de53240438e8501ce03dc9e087b51dde1f2442184c526c60adc1ef90a70eba0dac19f822121fd09be0bc826ea12b03b4a844873aa4e3eac0248015216e064c857845102f20fc47a980392716008c00d8db71b721164a6480871d0a039c3dc87d726ee548a334c1a5011a03c4905951a8a3305e4236c0fd039d0fc67a9815d27dd064e231938e802b3d4c0118193002a05941f840158326008c00a83f1a16213d481a42d182d605dc87f401587e242ac0c99535002a3d4c9c5810b05a25354a3390ae85a315f4168819287e33d4c00a810b025e15f43eb81932a6a4e2ca5682d181ce00a4011801b005e02f48d69422850b0c5c1b641939ea636dc6dc819302ba4f647d541939d0a00547a9810b0046006c097819301ce018407880e9206a42bc7778465271e021c858816b02ee0b4414290ac85a33eac23287db10da1f443ee8039005200c46db8db90aa64e4c85d858921fe0fb43ac80df01ba19a416893bf21550a16014827b89ba037a0c9ce85002a042c7a9812f0fae1f143e887e70fba54d490d908100724e2c0148023003600bc0188db51b6e36e4a51843f2a76122ca68857d29aa112c22290ab215a10548d685450c9a170c9ec873b1f56048c1848fff2a8a023484a80ab03a60a1413d87a708da1254998887310960fc428c851b0292472c0c954d19ea60054742953b2a6a042c9c594a3087e42c4a8894d0aa77042c09787d70f8a36dc6dc80ad011a548aa9ac0492a6a3eaaa97c7d910860db227ac4672a95005681a8f5309ea486c8408db71b720054a91d3871ffd521619f875906d142ee2229484856b128c28942ab85561aec15a4015aa2e3eac0ae938b0052008c0d281a91d0a42cca6480fd227202f4255952f02f205dc13c848b215e42ac85390bb062e4f3c3eb880110ba07a400a83feaa2f008c08e8fff034a40d4742816b299113d603f843f08b611942338461215a42bc85890ab02ca13d4a9d8faa89eb119c85884612156116c85683ed08ca42bc21f807f0052154c27a88632a2e130c2629522aa7700e49c580291b6e36e408e8fff034a3a149eb80bd1dde122c07694eaaa6b00bc018804d009654d48569095029e116c3358438aa1354247425535809a012c85695452129486e90d93efaa4e3eaa90dcdb71b724fbc856845b298a42ac90d844b089242c4a68d0af271e40d29c3c125270d4e3e0bc810529ed486e6dc8db727de42b4a6290ab08b63d4c0ae804900724e2c011802f271e54d403d80e70f6e1f0c90d90352992041407b8e85215e3bbca6882792a6e07f290dc0290046006c0178db71b721d8c90d953b067e14a41918386aa6b006ca9a9146a71f36e46db93ef215a5314855845b1ea600bc85895530c8655440fe953f214e5534327864308b6057402480392716042c01480311b6e36e4aaa840510ae204c43087dd111a1ecc3ed93cf271e0a5405e93dd0a9a05241b28588a71f3a1415880f101d20994857938f1ddd555622d8029091602f4742848f215e143426c8623216955360ae804900724e2c01180e700d22184aaa8404aa7f190c22d815d009200e49c580232a9a01a443084052a7e555681a807b29920414742848f215d54fe00d953eaaa33d4c9f790ad02ba012401c938b2aa1554e9f790ad1ea605740248039271600bc100955186220c0c9e787d70f720cdcaa6c01b01ce54feaa89146a6af00a4011801b005e4d5aa62c0290046006c0178651235a553410053ef9ea6057402480392716042c0148023003600bc018955327de42c406490ab08c21944a6d91ad04020c44098854528461f5c2518e850f7203c485740c98aa6057402480392716042c014802f07da52149e783110402190c20188571026218c3ee80c90f65)) (q (ReplayFast.packedGroup 6 0x302321cfbd089e3efc1f9843f08a23f1427a853b1f8214fc78d84150c86194c7d28055008a019403081b326f63eac12891f51f250fc67de844f1f7e14ec7e0853f1e3601940308f850352043c09787d70f8a0fc472584912a310fc63298fa51f7a113c7df84511f8a13d469883f3087e34bc9c884150c8614fc78d853b1f823e140d4865700ca043c09787d10f92193402a804500c20fc401a94df0122199c75f88cf086e15942618fc303864c6232bc1d127124dbc18b8fb487e3019478d8fc11f0a06a4087812f0fae20047d28d311a5e00bc014940b06120fc4aa395451f6a3e9c18b94b289eb0fcc21f8fbd089e3efc2288fc50ca63e9402a80451a6234bc32b849f096614fc9c88413257e00a408583f109ea3e4a1f8cf1b00ca019c03e824704a63e9c7da831702621f5c40083f0a7bb0184033843f0576023c10a80d50cba130c21b52bf80aa4f7404a92bea7bb1b3c9ee86672777163434946579f7a113c7df853b0cad4e5618080348caf194c9dd8fc11c963ef42278fbf1f4a0fcc022843f1a6234bc29f84131e3606cc32b93dd0aca3f0c30e8fc08caf122c2288fc5089e3efc0328061087e4e547da831702661f5c3e2840501663afc13f8fab01f209448a385970d39194e1f98055008a10fc6988d2f0cae194c7de844f08a23efc7e294db0ca209349c8853b03b253149d193bb03fe465ca56c6e90d9d194ea5684a31f8210fc1f986530cae392c02a80451a6234bca68951f09b6136426e84d30d9e3f0c75f808b0826539c7e284531f7e14fc78d95172a21539e12694e70d2d52b61f9843f29b65424a56551fa9ae10fc8b894d107e6194c02a80451a6234bc24c841329ce3f142298fbf2722076401a8303273e4e0aa73c3f300aa011412686670d9e075ca628034a9a310fc1f986530cae34c4697802b29ce2fbc8b8951f0a3e09ac1588107049253cc2c78fbf0aea114ca688fc50932199c3674653894a194c20a551f887e2fbc28f951f0aea5424209939f03fd547ea8f843f17de147c1f994d129da128c2a2551f887e2fbc28f8d311a5e14fc7df85750e76114ca68832b1f8a104ca0454e78112195c725806500c234c469784c309b6136426e84d30d9e3f0c75f809f1f0a070c06987cd0faa539c9bb93671e3606b42a08fc0aa130fcca768fc30cae392c02a804500ca018421f8d311a5e105429f853b0ca63c6c7e094d70986136c26e84d31d7e1b3c045951703ae5424a8887d1013e1f247c2951d8386034aa8bc1b300ca018413c8267267e5422a88c05500ca01846988d2f0986136c26e84d30d9e3afc0eb808b2a121f443e480d501a60adc0e18277073e3e1232bc3f3087e34c469795111f7a0404253841529b6194c28584db09a6537c32b551187e60154022843f1a6234bc22784511f7e3f14a6d8651049a53149c881d903fe02dc01a54e789160fcc21f94db1f8a114c7df853b1f8214fc78d84150ca6015402280651a6234bc3ea94e709b6134c36781d72a12392c08080950cad54260d99377025e3e14085809f0069539e24594d7887e142ca6ac1051f25534621f83f329da536ca56cfbf08a63f12a4dc4e127df03ec28553c191de065401a53bf85f60d248f391c8a5531dec95453af86020c0c8d4449588d61252977c57905ee4bba9c5c457086d4476a6b811122394e1603f93ae85831bd416053638c6a1bbc45f53318b7a16fc29386168ff31fe488a521b85fe0ee488c47f98ff223e489550aba15612da907c52f0b7145d68ba81c8a41703dc87b51ef8a4e18242dc51758fee23da886c02d006214b40cc85bea1ff03f485bc093227142c605b90ad84d6028a855c6e9227212e284ac15d270936e60b6835102a1223633c836c911710d4a73843890e712440d98405811610123f2c0e91d091ea6349849d8dca4432202c0e901590a5614a86ce87e3225c13c9138800b40d4963800485a34e6405e4193807a11243dc40d78046006c0ba8463010d032622c8086800b553c002401582e2073a002d38b021600a4011801b1ea600e400a90b707e2064c8588453019204747ff80d7206a05ac00290af020a47bc04390ab08ae42b402694eb2946122c0d2951e800b40d406b80c9023a3ffc00a90b7032642c422983f11ea600e49c5810b005200bc6db8db9000a545c0d281a900fe3a14859952927ae54b42458eef2156011c3dc87b30fae204c2028130800b032481a816b01ae005485b81932162114c1f88f532716042c01480230036528c097804d008e001400487d7215a3bbc3e2885d01ee021c22a90ab2a3654aa06bc0e70192008c00d80d7010e05ac81a40d78106039c3f240c9802a42dc0c990b108a60fc47a9938b021600c47d580490192528c06b854d0aa2154c85a90ad10e6115c85780f101da3a1477782b589d24d8206bc4530eb604bc907858881933eac0248015216e064c858845307e23d4c01c938b021600bc06b90ad0aa640d406490ab056a039c07e80f7020a4e743d48e851dde42bc3e688630fba13149b1842502920adc32f833f2a8103260c990b10aa6005485b845307e23d4c1f680c9210219142018813111a54ca15acf5300520b44857845d2a0a3a140d982b521650b4601487e501061274742952d05a242ca24ec015216e064c8588177214e1d84024845307e23d4c01c938b01e24cea06bcfab0052) (q (ReplayFast.packedGroup 6 0x6fc78a55bd8e022282addc05300aa19caadcc213101a1f8aadbc211117956d60ea8222a46700c40199232ab6722d446f55b18a4e1ceaad7c03308125542ad6c309006956ae38684810d9d56a638684ecab4f020c040869cab4b2124ad1c5a52b431aac46b559f831a2c028c3c2bf230e198a0f8c30103e15676381866eab3748b497855998eea226444f88d723a61ab41c95287883a4a1c46f5597a0fa3b9c0e28fa083e3099c0f85595808600fc1555593830a063c5405591805a00c40cc4c538dae1b4c629558f88ee12f2ac6d38703451b8e05486e30511562e07f80beab1340fc7ed81c11f1d3b867cd81c51dc1561e76c8f93038a415aac2c1b103664152ac1cee31f3a071483c5581a09a3e440e28ed6aaff0d0c814557d9e2e3d0c0e28eacaaf739d471581c51c8d55e613482ff077a0e82a15d42b23320e82abbccc92aeb32d433c8cbeaae71a0466155719eae400c0d28e8a893f127c25986ce9f9710747e5556fa9be02f2ab6c0ff018555ae35986c1096d559eab3903caad31a1c3375195805a4652ab3cf3303523f6aab2c055086200d2ab1c101216d558633b8cc6aabf05bc0a9555d8cfa32caaadc0a1012612f2aacc739073616faaabd167240215eaaaad4350d3619528d1d1a30445554e36c8288aaa3196ca1a81fcaa9f22d4332554d81260302aa3c25f05f60844aa2c345057e550640f8836a53b099c94e553fa5d2055c0b48336aa771b6c3a18648a3371ce4181919b0b8154d62438034aa6714b424285b8aa5f11ec8c6552b806a0154a8441f183e20782a93d1070725548e13482acaa3b3c0c9e452438422490ca8e552184a61a72a8fc45b086945d637f8605019e45d49144f03805600bc0cd45cb88de172c781551d8cee2112a8cc2f9074e4ae29ffc2f9074a4ffa9d4c1012751545e31e873aa6b718f49ad400180920002350c77b0d41470e3bd91c2a27718d489d54c58d9253127ddc2511f755446a39873aa9d71104a754c8f8d6a323a9e3c163278d4a1e2fd9286a3eb114c8fa511d837e4472a6cc08f29b11fe630187f8a7a7180c88a414b80ea052a9dac11527a549ae23393b490731d5441c50d98b9e49aa105d0d90415440e35a9102aa131c0ca1b4fb982c63ee2a61c1632985530607794c0a9a71134a6955058c765002886c4852219529611694a4a8a300fca28536781d24d9aa81c17122f94f7e11b93de837b17740de52eb8bde4baaa74c79d1995539e270820ea6eb09349ba44db88b6136aa6dc17929f542c623e90b0a6af04dc9ab54d7849653a2a6ac1692a054dfe126937ea9a31184a6d5491848e551244bc22d112d363e35a8d8e91bf1be446f47eb84921faa999c0ed26654be607992f8a5d305b497448d382ba234a466c243119945ee3ba917a91570104455482581d60b8ca488824800703d400154cd812253329fdc24127f52fbe22a8beea2e311548b851638086458aa62d3870142068a9cac30327293fc62fd8ff0a96706342d151e1849e4782a55c24903f9235646a88330689004e08080c2800702449b0870d01b90006009800300021f8c0a45465809205843db540b8caa07fa9eed0fd0c294ef607d84e121ed4e2635c84f2a6f71c3427853758ca208028fac23f2253059c3db485b807a216c3db800980120ffa7e2c0ff216d3efe07c92949f774ec424e869c9f730c5c0994fa780f614421f8c3f11f25194e08084ab26e50fc61f88fb908923ef4082844b0ca534c60bc917c91931d8c1f543f187e23eec2218fbd1f26041422286539f7e190e0bc81ce89334a7c3494489aa5e04ca1f8c3f107e612647e284531f7e53b47e184890946187c7e0448989123e1421f83f109323f142298fbf28ca392c046806500c2535c29f86431e361f343ea9376893310fc1f983f1277a136c6988d2f0932392c08094df2a09126621f83f307e24ef426d84891f0a194c7d2806100ce34c4697808d0932122c2518fc1035a02b43e187bf10161f2432191710cba19ac7d381d3042a0adca248fab27ba3afc07d91048c87130c26c84dd1f86547475f449989123e1404683f100ca018424c84c309b213747e18ebf0386034c3e687d526ee3c6c2a0853f1f82186c7df453984a244a224cc50907e112261f883f300aa011421f8d311a5e190c78d81170a7e3efc2298fc509b64ef424c8539091200d4269c0a1013e1b3a244c3f3087e0fc47df84531f8a4ef426d8d311a5e00ac39d81df0d9e134c5f784890b6e15d224cc43f07e60fc46978d310a7e3efc2298fc5277a136c08b8055008a1264367809f006a077c32bc5390e75190e32b8fc508a63efc321853b1f81190e3218e4b0cae3f142298fbf23ea0fc43298fa500aa0114032806100ce10fc0d98f9302f24e2440485130916502c3e187d5025e04cc00883171f6a23248ab8fab1f4e09fc9bd867b26ea085475f82b72529502e20280ad1d7e022413d538980ca018421f87c10fa604bc099800b062e02ac7da827f11923eaa8fad4d507e1195e8fa83f107e60154022843f1a6234bc26d8657277a1b3c04f803504e606629b7c10704a20bca95fc1050a2547d61f8849909a6535a26dc66709b610da32bcd311a5e4e1a321c3f1012613d6080950487e3194c1f98055008a10fc6988d2f1f7a113c2288fbf1f8a13d420a93910c9a0fc409186431c96024c01a81df2956) (ReplayFast.packedGroup 6 0x85a618c1152615032602a80c8952f2a5c6188cc9078e53a256bc3ab01522b5c9554a9799922a5ca744c77a37e55041624c0385f6449a5d4c23b23fd2c5642381c6952f59f45d48ca72bba31dc58a83cb1806226454b4ba9ad6e33241e38c31152e0ebc0c696b70b920f2c1e68c03162a2ea4b2185e522614aae1d592aaad6f53a466442bf8df60afa8e3c8950e4e471ab5ac6e1076e1e1247cc70909ed17d62fa851711f2143c1c988f10d5248a2b59c45708715ac629085c0ad5f1d3c3019228a2ff1d4c8bf55cb8ef21b1424395caab9b1de4ae685c0ab9f1de429386092b9e579ab56c74d245158163aa9604abe318ccaf8438f84be0e3ab55c63d0c761a62b54c17f21f95a9e474921f26550afeb218211245a0afa18dc2f926460ea43a2831aad4b094c1c356a3849a07fab50c137024d102e2058548a2ff1be48bf55b1812600d2a0ec7792b611eee37c841d0c6a1eec460918510f6507446f569f8086010419c569d8c221e32b4dc3cb18094db60e9936d112d56f63ba95bcad330ebc2ea91cca607063c981872b0b41169e28b818f0b4d56f62fd818f08e256f4425889b2d2f5a5c99256958bde5a52b4bc72b0b4d5a560c78471225e1fc48ce91070b4e1cac59e5693877e0cf2b48c3ad14395a3e0eb8276a81b487ca06568d87720e82b45c6cd096d5a2640f918298e317bc63856878b021572434c25b10d15a168598f050576427a9a7d62508661a549a7814f235156f612f95bcab3356642d3568390fe3fc2b40c8011081221e443855eacff19dc587567d879a2ea2893c143224d4a1e3a99286acf7041c28655b3ab66226ab3cc42f286d59de24085c0a8371c14a0d47938f2632d2396c5f50e5959d616e8a1aace72afc16e8aac90ab19f433b8cb88d0b2154342567189da30be22c8438985b30bc3ce8c2cacdf02640cc566d89be1b3ab35c58d0c214cf699e9094834702640d1551588ca5452136c26d29b159a69d196678a764f320cfc51f033d4e9e015802f0341134643f84d0a3d308b48f447e18fc2202c9d3566581160342b31c45f008a013c07c91e0acc30a7c7e2565f82e24552b2ece6703663cd243bc0290fd301ec09d46a58a2e17cc8e34497831a174c24b86a510ed125e237818d0ba6125c2d1889f0d4b1fbc0dd4497831a174c31281bb092e1fa4352912310d1512e2e485e1289557b608694a2ab5f1cdcaf655ab8dca56baa6cc7792b5544ce07594d8804f009c899414b80da052a0fdc3bf03f5588e3a796228ccb1d343324c538daa314a995c6dd2655535e0ec94d6a5df1d14977565186f65942b15c2e72c554bd697a91caacb701f434e449788de171424b52318dba4cac0f39230acb319e465b565790fe4baab02c2fb2c0a590ab2ac6c10b71594e0a18c60a7fb475442648d784be4ff244cc1850bde45ec423912e8d5b226444f88d723a61ab41c85651849a0cf2b08c6e12c21593e1d28b7e96b702a45ad450b80f6142ab26c4fb09294ae617d92b8ac97475441056498f5e0b128b3c7770e7615ec8b3816f2c8f4f640a85645840e0d22b21c2fb071559061f984148a1f441c8ce850eac7f1f5484a563d8dae2d4ab1dc4ff18ad503e27d940eac5b150c2a2840d2c5958e6a8384f28a1f143c2d355bf8dbe56fab1bc6c1097d0c6e18d8848ac6b1dd412d86d9114158ce0c28afc988313fc2818c409787140c5e1563188be1522b17caff02863212b16c139010d58ae13282ac91f3474c47c884d113a145c2fa92290d4e169ab14d1710a8d589e5b2818d142d568e0c695a2ac4b10cc2bd56238dfa17fc914562184ca0b6256bcad710992e161d38b84853b01f403d8386851f0a3c14e86ceac3f45b41f5561d916a2112204c529232e102401a533785ba4cdaa08c2692821586e0b48154abd757acaed555384be0eac05482dd23921ec4aa94e9781523a5ab0ccfc1213e0d0c866561784be4732ad2c2fb072551f617d8773031e57e4ad2947cac2b047c0ac561386620faa8e6d1cd239158461d6960fa5e647368e68784ac1b1b0416c431b905e0c6ab05c6b3274612fc22e8510ac1301ec179560782ee073a9a2d34511cd07ee17381faac0b084442491fb0689580e01781988b3f239c47188d7112a167aaa7d3d902b1221eaa78886ac03213c1c955ff8cfa47de8bd91f71089332e3ac8799199507ee13281faa8fb51f41c95281828617dc0c3881525021682afed4b70af557ee1238226a24b1abc355912511b957e617d818f2b3157de26981a0a4bb458c1ae48178da60b74995881724b957d60499528915b079c99588ad063d522e17c825b03ce0e44a45831eabe7134c0cc48a9a24622a2ad0c18f0eea4c94acc88492b42169aadec4712b79559636182b08813559420483faaa6b54cca9a85b88ccb1bdc33251ef88f647baaf8c6d3114157be07b80deabdb18ec8b18334ab5b0c1cad655eb8d82579aaf4c3270e75579e29386090b8157968f786c12bb5578e0218041067557863829436abbf084433240af811603a405755dd8c1609821a0c1850681576e304878cabb311dc25d5213a426051aac6c4d32b19575e0d88e52abab1c0c33655d388f612f2ae8d4df0181573e8cd95cd8d8a1cea8cdc3012335572e9ca873aab93063c0c28a82ab8f0dc43b555c58dca12eaae1c1a51ce557065b8867716e956fe23588a09e2b))))) (q (q (q (ReplayFast.packedGroup 6 0x1ad4b6782b1293a2472b67d0ff143a0a0466f4a9587b635aa4c2cc0b1ac618ec31e8641042232cc4c283b907760f6c5ec820316ea079c6b449858c7a10f415b898519761b1c39b83eb0742331ca168a952d9e36dc15d8cf8ad9f32ec39b863d076a0edc5ec8b75066a07dc6474c0b9ac60adc65d843d0c7a5b7410883d907c235bcb7e96cf18155bf631e8cbb087a0d0c1b28bd9256e30c469456dd8c7a190421e822907c235aab67cd090ecd5586a29806b216d247639b86c7074232ec51b92b7123a514aa4ec311292652726c5cd2f0686368a6b1c43d198b0adc1ea4cc1875e2a5265dc3dd19760df46654cbbadfa32ec6e383d71bee10f4a1f8db10d6a1b1c31d863d291a366c156827d2dba2dd45a083c504222c9a65dc3d7087a50fc363863b0d6a18f465d8cc507ba59646608c0706fa0844a468d8b055a358a918c7550df6551a662c3dd19761ad41eb86c70c761904b2c9711175a0e0c1be83c504022f7461a82ad0752358c6c94cbb8d6a0f5c662817b0d8e18ec3208cbb2ac20e0c1be82012e1e5c341e29231055a48343898db6a4635b3c320863b0402558417382ed246248346c9871103ce379423189c8ae1f32ec1be96cf0c8218ec1c1820107ae55841ee86c70d6a0ab4918970f076636dab88d56119995c3e16e9230ae1b18ec31e8ba7175a19dc5d24cc5adfa1d946654c0b998a302c1088bb0ae1719dc6fb5709ae123812b83d7071af1596665d863b0c7a2a5cb2c8cc0a8e318ec31f9470ae13386432f8daaae0f35ac32f8d88ae0b11342298dfca87f18f4320943eae0718f431f84390c0e10dab80cdf90c8a365a4c2c98513b208444b055618c7618f4ab056ffa90e36226b1ccb71ac62f72b7ed6f907be1d8c31e863b28ea119494656fb8c7618f494656f98c7a18ec34956f7adee30ec1db8a54adef0eb41d58aa0adeb03fcb79d4f322715bc623396ef84a25aaa8d5c63b0c8246aab76cce9092237eab6ed20d2dba2f8a906d20d07660eb45e056eba8461052b74ccd91ada09fc6b456e7857635aab72c2bb0395352e12382229a8f351c6a5827f19ad5b8e6b48d6f062635ca920d2411a1d5b860b581ceadbf0efc1f556db894e1052b6bc63d0c7e15a421c56d19b1619146d356cb8c7a1904466935ea90f521c6b45561aac232f221ed6db2da20c4421e96cb28f65b7cb6b8d16adbf0f6c188947b291e5152b68d6db2da210f439b96df2dae0cdab6fc7370c7619041df96a32dae0ce2b68d6d117c55b6e9138cca887b10f41ba836f2db61e7c5f056db87ae18f431d83750d2610f465d836f291a366cb6896db2dbb32f40f38b7eadb71b1c35a83dd05595b663cc8c38ad9f18ec31e96ceadaf5b2c31e863b0d264c3ca6a56d5849a53fcb69c46709815b463ce843cad9f2f4c33b8bd8ad974d7c1e496c7848e4582ae0c63b0c7a33fe03f8cfeaabb0da4b408896997718f465d52318c7618f4ae04cbb99761a0433b8cc4997718ec31e955d19750a6631d8641053246ae12481fe9ac7079c5bc48ad8e6a1cfe22f8544887b18ec65b863d19821b1c35a8641115a10f41e18c351ac60fac1b9836f0e7e0804b634d639ac610f41e18c350c7632dc31e8cc107ba1d9c6668a970cf246ac6fb473f86be0dd41b78a9717ba1cfc33c83a505f248c26b1c63d0c761a4c456843d06ea342631e863b0d265b3c1f5443d8c7a330435e86c50e6e18ec31f96cb0d26513c1ba83c907862eb461a8b191e121da41ae84670d2e01f46b18d09023a053c64b953d087a31ec27884f70c26144c2ec91a09a132c6435e86c527a252f427b8c7b019e17bc6844d639632038c06e92950052054ca5e9111195617940c78d62ad970f5cb6554a9823a52a2b66c3c922c15b2e456863b196e18f46608767152e19e46c448ad87b622b2784c63b0c7a1a4c1238f08ad93119c34b48adad9218ec39b863d07865b2c61a8a972d9a22b4b68833503ee3c267848696ada31b1c31d86b50c7a51ec15696cfa52647ca456c6750c7632dc3208b792d461b749868bdd0e8e345c17c83a5025222b2b66d6c92d961d9c54b56cb878630d431d8cb70c7a33043ac86790d2637dc8d58cccad9318ec65b863d19821b1c35a837506de1a4c54b948d17ba19e46cd8d8903ce0f941f496c7855a2de267fc07d0d2d10f631e863f0986033c20e843d19fd5b1618a8317211d5b0e2318510902f096440b56c188ca5aaaabad575152e1e7442a8cc2aaeb1e6c3cf9574ad7f41cc316906cad772f845e9867917b1333eb5e8ccb999e332cb5d56bd8f2a1e5c54b56bb8f3e3332667d4e9199d478e23191e2a7131acc9c453458a3e0a2a912d3450f09168e2f285a28837106c91288dead7306740cc8521005654d2a14c5272851265e293912691f3120447c4991932e1e744c856b78e0656ea444d29328b9156628b88b1116e467444486a50c521562a7fc04329fd49361228220a26317a42f18c808c0b44c43028ccd0be22c5a302d24d22621812893c05100aa15ea302c791224d17fe30286030bfe2bba302caf70c0a3182893cb19224e17ac64b51279632277c4f085ef18f644440ca8197073a449ab3ec0a918b148e691c80d2a6170b9c15752ab860e1cea926d131186a17c456f51ffaad21b9c343924ca2630f1c56f85eb0bde306ca638c14a24f463c46d4cc9a68e442459e4ca78686) (ReplayFast.packedGroup 6 0x19ee6bb8aaf19d22c2c4eb8dcf1596058c01c863b0c7a1904593947b040645bc70182791b4e297402587b3145e19ec5164b2793ae2c7639b8129066e0f6c6bb4b0b81de0f846dd4aaf82521cd45574acb8c7618f4115823f1c06119434b4aaf8ca6152254ac63b0c825a8c1df947a9453380c3b3946a91130b3494a48299bf618ec32080f301da03c46dd8cfd19d220a43f588891bb6365413c94a4869f0d3ca1f49e784a61d8cb6049d787be35da171c0f30e2e0b8a4cdc04b04661eca4cccd9506be1cdc68e8339062e2eda4c2c63b0c7a47ca4b5c3e11aed247621f9705088e22a6b6b8df885331cdc14c833719252226048943a9053024405d47a584620d0c109479386b607da324c7910f2632e2318c2472d8111d61ba943e887b3c243b343ef8cf219dc54b41818e262a5a098c131087a303421e81310f3a301a098c18107b204c21b0c63b0c7a2222131c63d0c82090c11241e593ae35ba0c0c6c70d7a0d84098843d03020b641ed882903ee36220c0c13106c206040f28263078a0f6c1f781e50d8e1af41b09261026232ec21e87370c760f04a6683391862281c514847514aa2a3450e896d0e8658442e191a088eb11d4b748aae88eb0614b748b4a87df04c40c081e5077e1e745ee4263874618ec0f183c507b620a413183bf17822f4c5658a372a7622a495c42638c761904b518d8883cb06041b08131074618f46638be30eaa0f141df8c3b15422dfc17d825b2392212c45a8263299a079458f81851a8e335c1ed83332481079609883610c7a331c3aa83a303022f8c1e28c3b05f60efc5bf825b2392212c45a81e504c718ec65e863d198e1af436382d9040e464c66641e583022f8c0988361077e1b1c35e926119761cdc31d8641140e0ce4b51896a830734a40df8cf2830326141b08cbb087a1af4363818105b207dc1e28c3b0ece5b6461a418182620d844f38985123a0c440bf83a30d8e18c431d86b50c7a0f144148c3b185a266c4cc8c2b14aa0f04571876f0e8a1d5436d8279030e060c0c08c272342170c3c292ef11d2238c90f86490c8e078c0f283ef055e1e9400b950726c2098c24584c308ea4d8c61a49e786221b1c35e836124c232ec21e863d0c82279ca478a2905b208940fb808122aa20a46b34a29940e0b545ba4a078082190431f8099022e00d24f3c98506220d8465d89e728f60f1441487671bae0d9461c49e7826232ec1ed9454930b0c4436386bd06c204c465d843d0d6a0e241e083db12d651ec0fb930b05b2541c4c2945493b31b5436d8cb6930b32eca47949316ea43f44b6d5c92b3e281a4b5ccbb0ece332a41fc18f0bca171c9704829997619d43b3965886c304c421e836107760f521b0c91d176618ec5d286db0e8604c41d18b27145217541b08b870772583c5c8482584b647321b0c91d164e2ecc31d8ba50e8628a42ea96b511d2487cb86932a83ef18f43208247044904c648e898503ee04c439b86c7074232ec6e5836106ca10f431e8641078a08a45d887691b4652dc4f34361887a32ec1b083c5170d0d8639b8dcb0c7a0cd419b9137152904c665d843d0e6e2094697813118620cda098c361104a34bc21e8bc115962c2c6db813101d603bc6b98cf919ce05ac890936102a204746a89111174d04c665d8dcb06c220946978b0b1b6e08ec5f1813110521e7417141319976372c5858db7047610f46188d1b02c625b44b5863b107e1f544ec87b706da37dc21f87592d5604c4040810b02a12c2e31d8bd319760f84684970b17b927664b58bd30cf61eda412c3611976372c21e87370c7618f432083431b46089489b8247066a37dc3b396ba86c332ec6e5843d0c7a1904188836113b2368c112822905aa44d489b8081048e33e46db8d171bee2ed4697882522aa3542412c63b011e06fc41286771615276665d8dcb06ca0c4421e863b0c820d0c69789d902a202040b482011a2127661888cbb1b9618ec31e86410c7e045408e8d111aa251ec1008df7010a197c6f0843708725b5c888876b163a32bc0c78c3883ef07dc48e89d9078a2c4c5f18bc1075e28da5d3c18f17a12c4e58983b5074e30ea589caa1075229524eccbb3170e0ed45144961a41a30ecb278be283ef247465d8737066a25840fb89d916260ebc1d58b7e96272c4c59383b717652c4e1e296f7169527664ec8a55078a28a24ecc1f72d222a820fbc43d0c7a32ec39b8335226e0cdcb4f86bd0d8e1ad4320863f03ee27641588c8f07422c4c16c8091026e00d25bacd491a4e0d0c6a64b1397662e441d78a2893b30b9c5d9879d1759258621e863d226e1af4363863b0c8201bc027896103fe0b9c16c49d7a8da35aa4c2c63d198e24745d38cbb087a1cdc4c28dcb13ae276419b95af152b30c46c549e7868634ba4ecc63d16ea18ec6598641040648ac5ec49d78c7a2c4c65d8dcb0e6e0f1461689d713b210f435e86c70c761ad4320863f05ce0ab415891371b460b641a19361012234bc01a8c31023a0cdc6a88201031e0204652911102ad261631e83c5198230b248ec63d0c8210f415b822919761b1c39b86b51ac6302c4c28d9d152a368c1f583a1123a344c15880fd0c8632ec6cf87370d8e0e84a4e87691b5a1d7c4f38be128a64ada689ccbb1b3e43fc66f8281036e06c46d78d130a7a1da46d6875f16f9247639b86c70742368c6ce8cbb1b3e)) (q (ReplayFast.packedGroup 6 0x11c31d86412a0635fc66c8d811af2022c07481b7088a35cca708d6f02ce19ec0408169027208046948d690ed2154c9cb96ab112242ec6c4467baa0653846b78167088a00dc8aa9339066634a46b48553046e4e5c3db88910f861624a6087590ec235b47dd8d88800318ec31f845d082a129c2a0853f0986141c33d84d90e2a00546bf8cd91b0235e401b808b01d206dc6b994e11ade00040b4944f1a5236243b585530ec2322a000d4e11ade059c22280470c7a19048aa9339066634a46b48553046e1edc00087cd067e0d0c06a8d6b056e08a238ac7350aee444c0b481cf033a33646c081b7073235ca33dc0151b09131e0038541098e3604a8185410a7e384c3108e1a898f001c263863d0e2a45c433d84c92a0635e238ac45d0c7618fc20a85dd0a7e031435e86c50e6a18f427b8507119e15d40b481cf0c37186c6bf467b8bba1b1439a85c30b7217542e48c6e898f001c29f861b0c3a383a21fc4c7099238120fbc73500a201542bb41e9809e4b62003c1f7000e34746bb8171087e07a438a85ad1aaa19ec35e86c5039e2294a6a810501ee5c0c6998dfb09e233f44cd8df883ef001c68e8d7702e210fc0f487150b5a355433d8607039e229407e810501ee5c0c0fb8dfb19fa37e4699899b898a06fc4fc47159aee001c68e81e90e6a1b142df83e719fa37fc33d843f0d7a1ad40b88543039e51cca8180fd25b637e42788dfb2dda131452b467b8e2a001c68e8d7702e211b421f81e9133616b46aa80071a3a35dc33d8ce90356376c29e83e50ed1266e0038d1d1bf607a421f86bd0d8a1cd435a8dff0b7e12dc2a1811707ce5144a398cfd09e25bb46fc84c50baa311a4ccc17529f519ee0038d1d0c7618f46bb8171039e5704aba8e0283d3001c68e867b1bf607a43168dfc83d307a40038d1d0d8a1ad429e8dff096e20362e4880c92d718ec31e8a5a923b44e425d480d8b8e171453047a582be0d0c3d2836b101a21020f4c1e91bfe001c68e8d770a7a37f448e81050c5a37ea48ec007002a3472482c4ab002507a62e186c50d6a07a405284bf0fb222a654085d114b11f662e985d518a107a60038d1d19d21f642ea89bb28a635540d781e88fb333a42e187350a86001c68e81750d8a1ad454085d114b212dc08087d8905329bc2ea8c848fb3073c6bb443f8e2a10fc6ff8e010c3a37ea38ac0071a3a19eea818d768c631cd42a1443f800e347429e8e010c4637f21f3c04f140d0b8631e863f2d6507de0b8804100a2045493381ef81ee073a0a4c0fd2c0d001e0038d76825b05e42a34007800e33a407e89d71b9e04a439b863b0c824b1c0e7814907b605ac0bc8da7066e34cc9af8dfd0ed208041a1875f1331001e0968007036207a66bb83db1bb5052631e86412d9a0892096c9d71b9e04a411d82371b760a646ca400783de37ec4eb8dcf02c6001c699810d03d233a40fb812d0fae052440080f3105236ec6d396cb04c507de4eb8dcf0c7619041888317062a36546ed82a3040507a60038d33021a01240f78dfb13ae373c0b18129007218ec32080f1029204b418883171b2a0a64a3d82031b76380c9be82790e2a45320a4c10d009237ec4eb8dcf02c600e431e863f0fa21f5c3ee87b9087e4df42218df9087215340a4833f068607dc6d3400783de37ec4eb8dcf02c600e402883e70c621f5c3ec800719fa011c3d987fd05c2365418b94c3025a3554085801103d22234674827f0cf52236320863f007e56c2170c1ef1bf61f6401c83e713ae373c0b1800719fa011c3d987c10c621f5c02881290d7a1b1c31d86410c7e010c14c8dbb05c20c44096810b0016043c01a8d55012633a405582792d46458c7018da705b21c5415d8a2485c3275c09482991b76011c6e78163007218ec320916f28f6080c6d38e0304f20b82003c1ef1bf61f6431887d707ce01444eb8dcf02c600e431d8641111a36ec0038d95008652a46aa810f025a0c4418a916f28f6080c6ed8da71c0609e4151899b19d21f0448e40078c621f5c4468dbb03de37ec3ec83e700a2275c6e7816300720c5ca61812d1aaa001c00894a90f6600fc3fe8ce904fe07a2446c9d71b9e04a414c8d9529863554421c2cd1f7d1f66079867b92d636ea318c1ef1bf6200431880f301da20a46dd8cfd1b4e0b2e12182cb22c118c601c81ef1bf60f9c4eb8dcf02c61ee40258da7000e275c6e7863b0c6245bc6ca8317120918c609487370c7a0c4419c93c7067e44da1f3c43f089e110c4548dfc83df275c58e8d7707c228a46ca83e71aaa043c4eb8dcf02c619ec09687d70f8a36ec0f78ce904fe24720f7c1290e6a07bc00984ab0a9107be5148d9507ce355408789d71b9e058c33d812d0fb2210c3eb8801159618f413c81ef112e369c517888d1c0618c4a4281f6911b275c6e78163111928a61f38d55021e275c6e781630cf604b43ec8843159651ec701875d06d9247604680ef015519ee1f38d5513ae373c5658163025200e439a87370e5e18ec31e86410c7e0c5c18a8d951bb6010c14c820128f64704101916f054636ec0428e0304f2369c67480ef00964d743e187b7273a24746fc948924d90f9e4eb8dcf07ce0c4418b8d9528f628a21f3c9d702521cdc5578ce90cf6365419c83e71bb6363c1418a0a87cf275c09487370cf60ce45578d7707ce365467486c70d6a36ec157827f1415) (q (ReplayFast.packedGroup 6 0x35ac15d91f31ad910963ea8853008e362422382391afe14fc68790951a5210946b78163047e1eda212c42506a650fa212cd89088e105cb8384250a9a4ba211cc447008e1cd42be91f50a8a35bca4b8d690472519469481151b71173627c862b0c8e001c2e68d808c8f1b1420b86bd018a13e42788001000e191c07e84c70962295c2818a688c8f001c000862b0d8a105c35e80c509f213c4323873f0a7622b42d69271078e1852456c7350ae6296c2a78a628e7f18f4533863b14ca1b1435a863f097a105423088291c4d191e36284170d7a031427c84f1000e243402286b524ce22b432384bd0e7d191e00384170d8a1af406284f909e224340229267115a1cd439b872f24da191c508853b0c5a33bc0b5863b0c82073c963810303fe370413f8d98915b105c39a853f022a15dc53185411c36154c69e4851875a1e12323c6c50d7a13c44868007008a499c31d8a6514da1b6c3a188ad0c8e21444738785074604dc6c746478c76299453687430db618f43238a66915b18ec5328a6d0e861b6c31e8a67115a0e8c3c288e9243e191e4148646915b1b1c39b86b51b1e0ac41f483368e7f1cd431d863f0e7e1052414c67714d10dee3c18d728297091c16c4001800e00040a58d4306f60f446bd88291b0206a4687853f0c4e35fa414c3d10b9b14eca3a437b9a86336492081ad0a8236020a5c001000e0dec0a585410b9a0f6c38ac715034e0694673471599a606ac68d45cd99ae001c0a585411a1a06c452e414b818a011431e814b22e228a4038846108ba117c4569267022a1cd42bb86b50d8a12f42df92450b9a1c540d6880d19aa33ac677855310511c5639a85771c121c5470d45cd8e6a1b142df8d571ab2357c26285cc94531ad4362863b0c7e105425e85d7820a131e0e783e5808a1cd431d863f01060204036807b02f2131c20a414b818a1af4362863b0c7e052c278845d020a10541f2817915950f9636286bd018a052c8be84f082971b14022863b0d6a18f431f805508aa233c9338415097a141c26c81cf02f2052a1bdc0c5000e1af4362863b0c7a18fc07e83d106f645c422a84f3082a51cc2588acb039d0dee0038001145e0f4406286bd0d8a1cd427883e51aae28a425885bf1c1206a468f853f06f50f9600080070c7618fc1f284b1114a10521f2c0fd0c861cd436285bf07a21af406284f1145e2abc1f285d69597011439a808100da131eb168aca87cb1b141e886bd018a13c41bdc4c701fa1cd4363840d0a8a05c43b28b0b1ba6525c1f283e911c200a4a79837b02752c2e63e85cf18d9131e07e84c68baf03f42eb84c7802a131a2ebca2f0d8a0f4435e80c509e22abc07e85d7258e2b2e39a840d0a8a05c4a7b813a8baf28bc36283d10d7a031427880fd258a357c39a86c50b7e1b1c39b968d0bad2abe39a86c50b7e03f431d863f082a030c05e8545010602142308029027655e42e685d71abd17362e68c470b9e30fa2ebc5d7031a061c56d45d79c4e18ec31e864118ce31a433c865f18da36bcae382248b9b17342eb8c6e94bb0f6c6a84a2f8c7618fc5178a5d082a020c2364a5d87a235642588e130352348452cc17108d928be31e84c322e213146ab8a29096238240d48d1f0a7e189c7034a2981fa18ec31f8415018602f404180291452150409d8e09035e0efc6f04a299a3e069c1ed8de087a318ec31f845d2db5000606280070d7a1b1431e800107a228bc52e809309ea13cc8b88aaf14ba28a439a863d000e1af436280c5012613d427991710af629645858b1d164e2b2c3c68130964f348c0da83db1be12b2e3c380070e6a1b142dc8aca963b388c70485571a792c2e35e86c5018a13cc39a85b918be318c2e78e231a7a07145754a5d800e1b1439a863b0d6a18fc52e88ad082a151469884bc959704c439a863d22e215ec903920294bb031400386bd0d8a18f4a3884f322e22974557c43f14df38542628e0a94bb001c29d863d22e21cd42b98a5b0a9e1af43c681310f2e31822a7cd3f14ba153c2a88d3494bb381c2ab8d3a94b705ac99c4a2f87a200040038d0f134628bc29d949494b318ec31f809309624af4a964a2f9a1e268c6bd8d850c3a3602514c051023a22324d1c63b0c7e1174a3884151b02129c4d143d18002001c39a863b0c7e0f4422e9471082a15142538d31140f343c6c089a3836633621e8c001000e18f44d183d122e2233ca39860d07be275e3b48cce87a3031435e86c50e6a18ec31f84f1114a10544eb886d02d604740a885450b5a49c41e8861493af1cd431d863f114a105443685770a8a16b4308486d8d8a1ad429d817910d926ee08182512dde484403681ce9347001c4cdcd7b28ea14ec3158d80898f1cd431d863f08c25baa000c0c5000e011435e86c50c761ad431f853f022e15042638001133635fc6c08d7b1346463ca29955b19b210540db849108c211546b98d8909e235e4a7084c51ade1dac3b08c44934735ec6bf80c50d7a1b14028805503ee34a427889a31af1266e2a086c50c761ad431f8171114a224620a886d88da12f238ace271a7a1d6c2a98c8a8cf730c42bb40018a8214fc31d863d0c7e117420a84a7000245c424580470e6a540c33d8d7f19b236046bc854d0aee00dc04580e9036e1114a478d73066653846b48d6f046e059c3db80690f8621b4a6085891ada1d84a248d888cf7) (ReplayFast.packedGroup 6 0x35ec6df83e90cbe116409680f10c9203bc6df80e91a020b2c6d58d370c763744b658343130a386405387670eba0fbc5fe465f825a03c43248d7b01de36fc1f4865f08ce261232fc12d01de03c46df80e91a020b2cb8480a7825a03c40778dbf01d234041658dab1a6e00041fe86c50d6a12ec31e8dd12d960d0c5f580a7147d1926073864308c604b407780e901ce00041fe863b0c7a33cc6b6804f0ae20f441658d6b2e0e19248f080432dfe26f2324cd891a5218f46b796cb0ece0d0c3ae8c008c8f03bc0788d7b07c236fa318c00107fa18c230dc45729011736a538000825b186c66c85cd00020ff439a812c8b9b173466c461b99b217d60b885cd81ce073a2b8c4dd07c9131e39a8548888b00041fe97010cbe5b4221fc75105f617d21f2c63d0c7e4e2a1e8c46513090b561f6841e8447003c1ff4145ab720512109c09103030b3406e40d58c7a190416a8222816338846a08e0c800f29d46418bf5183a06345ba40018002001c06a8cf3009e266c22e947107a203ec6c0821301620f9421f8d89008a1b1c35a853f28b635bc3b382990eba06046b6443f9b1218ec32081ff2356092c6b68d6f0ece07de38981f68163266c1098d8908ba03ec1e887371ad210fc29f8d0f134602c4b7496631ade1d9ca2a83390eba28ca058c53f1a1e18ec31f84150916336402284450fae1f1440080b3016203bc0068d6d27be598c6b744459a1e013c36386b50c7a42547dc8d291ade5b5c0b7945b22ae5c1c50a443f933651c41f28d80842751c46c0821307cb18a46bf423984a64592109c3d108ba26141098cd91ada03bc31d863f082a122c29f89e71a1e35bc4d1816301661f0c3ea8133062251eca2a42138c76190413c96a32dd107de3ae8a9681ab001c31d863d03ee0f9411c80d508c2084a06ac4c707ca1cd431d863f0eca035407b8541087e15c4b0388a5039e13a46e9841502d62a5c2ec84b10aee184c1e683e107b64a542eb87151ab110fe1f280d50d7a1b1439a84450ae613b4452843e898f18ec31f88a5098e173420a45f9952e0f7c6e945d78e22517a2e6c6c50d6a0414a17458987be1d9a1f2c3e50a76175a0fbc1f7000d15c607b863b0c7e43dc07188a5082a43f41e68614887f1af43c681310eca18ec31f84151df610fa222c0f70e6a18f446796e10ae910fe31d863d0c921e442fc8e1d1c521d6c1f78cc283ef1f2c1f2863b0c7a22940fb8213adf24a343b441f78eca51ac70c862d1c41035668587651a0a3404388875b152d0006003800101aa084c00386c50c761ad431f823903ee05c42a088910c7a130c8b88461088a4914a3541f78c7a130c8b8843f14de1cd41f285450c7618fc45292c7082a508c2ec86110c2a15dc1ed816b039e039c08181f7084b0f1c93841f78c8218ec35a86c7056207fc31e84c322e21cd42bb81f7018a0114933814f044a10942628d591b5636fc6f28ced011e08bc14082bb104d10960238ceb1c0e347c6d48d97084a378401b844f02ca0c6414191e8888b38642628e0c87cb18ec31f845f10da105211cc7cb000d084e31e84c322e21cd431d863f1af213142648d7b1b0a1174a3883d1082a3364245803701d210143e187d5111e0f9429f8d7f088a084c69485770aa651940b08a710456162433f87592d563622109c80b19b203a401b8047047230c46c4833f130a1e4c6b68d6b057608bc109873f03a635bca4b8d6887cb1b1439a8d0f0a8a4254694856729ba16fc30840d58002001c06a83e51af2173431d863f08aa105431e88cf22e2031435e86c51af613cca3985711afe34a430d84b10c4e360230dc48b0d8a1ad466c84bd080a15043e1963f1a1d173631d863f1af2115420a848b0c7a45c4a3883d109b2360466c8d8526ce071469496d70c350f9600387cb000e18ec31e83e508c2173446792c70d325bec92b45cd8d8a1af406284f1000e0f942e6800708c218ec31e86968b9b031435e86c704a2091c6de8da905b20aec51043e5818a1af436285cd09e2383431d863d07c9173635e86c50c7a45c446784f30c1a51cc3b28cce884b031435e86c50e6a18ec31e863f1c0a45c422a88cf09e61054a398571091634dc2128d212846425467687d70f8a1012212c6c50c7618fc22a84150d6a1504a1784c681ab000406280070d7a1b1431d863d082e173421280d50f9613c470c83e594ce20a4532414b82ba57b206ac41708c2035407480eb02960f444c28ce081ab18ec31f8461082a122c20b80d50f8610143e5814b8c7618fc2308415018a1af436284f119da12c41f2890d29920944123814b1b7e0aec6d540d5882e031432387bf01aa022c0a587cba8e2175a06ac0c5082e1efc323863b0c7e118420a848b008e03543e587c1015a052c1e887d50c76118431e8697251a08ac1268ce319ba00ec7dc873f19a614fc677414b8c7618fc23084150d7a1b1436384f119da12c448683e51442052ca6447bf88c201144dd464788c2011415b96c70c8e36ac15d89bb1b7d191e15b96c708c20f444c28647006e337c15d8ce08c8f191c08282b72d8e011c6ce83df1b3e08ec39f86431b59191e3ea82bb0c8d1cfe22291288c8f18ec230863d0d2e1a4c94691f3049a36cc6c68fb91a2a14fc3b444258c7618f431f8d7b08ba51c41e8841519b2122c01b808b01d202b43e187bf0f92035415b84252d8e)))) (q (q (ReplayFast.packedGroup 6 0x1cc03c82e10a22260c1e38829007e01149e695db0f3a26a449789952d2a26e2499c745134d007e039807905c214444c1899f07960f1c4148699007e007400f8045086a542449984b90bb24f34b4e493381c224cc4d0899d130e277e1d49323057e212c389961c933f260c1e588290f3a25fa414c9db1052270436d89330e8a0b8434c895701c2267c4c18073007e011403c85110972170c1e3919f1319269e1d49616905320a4070c0e105c2269c3ce89a881c303844dfc69912ae1a644ddc79d12b926de01f804307ae26ce1ee82aa9253033c0a18ec281c301cc03c82e10916143400c869901c224cc0208043136624a47748eb706320c5c78083d71df924a606789290f3a24ba4d9c4fd136624a60678928936713f44ed86df12661d143b78701003201cc34c82e101c201144d1898d05f20ea412f9323239a212c2468cfb2b7d268e1e389838f7e260a4cdc6cd09750b863df82e1130727a43ce89de85c324cc170898307960f1c4948979131a4b941d4883f2bba26da4c2c51728f9260e3ce82e092c71e743cd8a9685c3258c497869912ba24cc1e583c712fe0b844ca82f704c2097caee94c70bba26e44d7851711ba1d5c0a18969ab421c6c4244963925e1a644ae8933298e26bc1e583c712fe265417b875702860d1c41991072bba4c944dc49378eaa551a49ac317204124ce4b1879d12d1169628b85a492370f2c1c342bf84be0afa486c041007e48fa466c1e7227a448c9ff48ad8d32097c12d893480af015c86883191ec9224624890b8911f0c6418b8e9080af0c4c02b488d8082010c1d1922f126d222602080430772447a436c3bf077224ea38ac2f70e29214e4e088299016267a413c37d0ecd202e02180450dca196a325d2d12432192a34cc7bf0d312006020803f0f9748d479b47bf8f221e5c4ed414b8092052a3c9c75f0eba43d234cc3cd0d3227943cf89de8eb701d4020804500f2152c9f6854887cb0f9425f47158c6647e234cc045008252bc1e686990c2601d403981cf0e291a661e6801b00ea011402094af02a624cc4d98073007e14842a4891b039e1c542d6926f02861a6239fc281210d1c561e68045008252bc4d98933003601d40a984550d330f244c1467f9e7e39c40d28fe68cbf471435793028b971b7c2e54649838606fc7cf46479dca070475d45f5a0460c6482145bf80820114b4f85718e721522263c7390a8d11562f59418888b51342d043ff9e82570c7f443e98dd20aba1f2c4770a210dee36d86e112790b864bf896906ca278a165c6e11049098e17e941c83d30bf41b7969e825b1154b2040d5a7be4daca6140cb85760b7a05dc07d0102520c89c40a78a6a1cea030c309024d017e14892a280af0c5c7b74011802234a4073800107fa1cd432180150a8d005e13180008023005c00880e700020ff439a86430a8d005e2fa80118022039c05381e91a860444096801101ce1cd439b8017004600a40939139019602ec2328239002204b40f48d430222005c39a8737024e039c014913900ae35b40758cf3019635a405d80d51ad6074c00085711af20fb405e848b00c2017c0f293c310ae0ffa05dc00107fa5bfc05d40d5848e0352065c0290f6a3604151837a8177004439a86c500521ed42df8d810baa360431d85c714f5015e01487b51b02350c00083fd0d8e1cdc31d86410fd60f4405d96ff1ae60e840d7813723d9005e6a18011007e039c00083fd0c76190402e8cf3030603ac0478d6d0fd60f446b496ff00ae005c02a82e108ae186c8f096cb03ca2b4a02bc6410c7a233200bc0011af20fb46c4805700be00f46b5970703a6005c3d188591012534c065821483d3004400083fd0c7618f432081e91af60b2c446805d00a6015467980eb1ada1fac1e896ff2e0e26fa165c001002207a46bd8653022e098a14cc0010ca6098e1fe84c683d3039c131412d81ce04b40f48d7b04c703b40798cf3111235b20f4c011025a00041fe87350ca607a408b854883d318f4446805d00e2014c02a89d519e65c1c07589851ad904b6008800107fa18ec320812d03d2017467980eb1ada1fac1e896ff1a86060c31d8b08842713641f241e98e6a1b14008812d00521cdc09387b50b7e360407391390046350c00083fd0c76150c09b80d7042607a4151949722de35cc1ae81e5035e29120f4c0e7002202f4245913900c2017c00083fd1ad207a414f8d6d01d633cc2b88d7907da0ffc42b96ff13ce091c0f28d6b03a64f0a109c63b1516172464f41e988c6039c01f86c711c235cc1e891e1035e3624b719468825b004407380a79af603b40798cf3042635b202ec03f0c8218fc0f44011825a029c00880ef1ada039c00a85cc8023191c053861b05c204b407480e700020ff431d863d07a20a64008833f04c60fa46948cf31afe3624b838d790aa632241669487252a525c9208a7080230a6409680e900220b2c1f48cf280230a6432383d1014e186c170805d00c2017c000844507d235fc6b597071af20fb42a98423276e21ac00894ba888b0a641f48d288533191c1e880a70c360b8407396cb04c6192414c876b0cbe35ba14cd6cb04c60f443b5861b05c20a646e9863b0c7a2ff46008bf5088a02c232fc63d1afe3624b83876118010a6600a82988c935b2c13183e103c9186e39a861b0aed191e323812c814f04b407780f10c92) (q (ReplayFast.packedGroup 6 0xbc0fe49e592f20fea4f1c6e50ef61b3c8c682752b5600d24f0c1f527f12776049819893b703fc17946f985763aba2f9c753083a1be42f984710a2e46d426540198032478a4e9c0192b9d273600c95ca8193006406449cb80325ae24e4c019269d102600c8408938f0064a1549c1803256b24dfc0192a6926f600c919a93770064a9549b980324eba4dbc019272926be00c93c08a73006429c49a980324fa24d3c019254d268e00c92a4934300649f5499f803246624cec01926b51a8600c86a08a53006429449978032470a4cac0192205264e00c926c931b00648de437780320dda4c4c01923b9261e00c90fa930700648d4497f8032465a4bcc019235925d600c918e91df006447749738032455a4b7c019228d00d600c8034810f0064043472d8dfe1cb2448c96f1122430424790bc9123124c448496f9d163a242468e8692bb123c727495b845e08ec84d4957850245324a5c28104fa39ea4a4c2b104d609a40cc49478e6a1cc4aa749438a3e4ed220fc179083d032e07580ca92670be449947a584621e924a0c7392aad1cb63a7872c92171d5c4854677809a19da2ebc4f90bad214637088508fb317243ec493f8c824aaa49ec22d26d924ee37c928691db0e94476427b81f609ea16ac44105a901d617f80748087120c021418181f2060249cc60926b123e630588f8926f03a4b3244eb8a3e13aa497c609132d245e0b981750ed9243e2699152921b1b04b05490b8a2e4a022cfc7730b3d23ee377924291db1d1ca4548bd8d8a5312456c4651f75225e01e94ea8aaf0a6c7e240d3838a0574086855701a651fa446c3b7076628da444c019082614948d69197016e12fa1c7c185071d21b68b480a690a7147c2c6854490531acc35c84f0904b20944f588250f3a2782412c7910f2e2772405c47b236513ae02a80510b1a15da273c62b20dd0a9614982a509cd03560e980d489cf13ac27386ce9003159c96e434d82da52e41a696468fff12fc25e845d0f7f03ec28847b185fa50823adc01922591c862f685e116011a6600c95148cef111c022441f914a1662069c7cf10ce034c007841e8b7f0fb4220840286f7024c2d6819a8513147c910427180fe01f434d41e980321d943b48253251d038601c80371c65036e2cb81ce80f317442e98aa080ef1b6412c82dd050d01d61de833480e7225c4e59132808b00ec9a0404384e2036c051404185560ac40eb8200807f006404391e104a21d9a00fc019020e14e48f08766803b0064028921680370f7419e8337049207640ff4019803e006417a969f07ae578a00cc01f03d2038400e87430db61a6401f80410032252412f91cd003e07a400c803f003603841d689b712710066020803f01c200743a186db00320eb441240198032010401f80e1003a1d0c36d869900861e1447187992246590c4ab4043807e006c07083af136e23ea00cc041007e006c00c80e1003a1d0c36d869912b6097c8e683ad136e250a020c5c300321d6a01fc019134600fc070401b803203844d1801b007f1e6c4c9401b803e010c020833d077e0e8c070801d0e861b6c456801a8033006400f804300820df419e83bf115a0e8c91182f501c200743a186db003716fc8e64019803e268c020804306fa0cf44c6801f134621b41df890b0d32252c039801b003201dc16e82f307b60664486401d9346007c34c8073007e0074021804500ee01d44a5898903d2202c32c92af044225bc4c3893b05e6263416e807913261a1c4858c2d0152084473f4079934601d44c6879901c101d600f87bf0d3201d40398041003a010c022807700f226fc14492af139207a41df8677044225d419e82db06be0df4a9089c12b3a1bd449b89bc8513038402180450512196c3ce89c085130384144893d12820dec3cc894286f7007c0f4893905f6010c02286590cea268c070876f0d322234343893e85130a244b180e08513007c90e80e1075a0dec4df89a30082006c00c804306fa488c19e876705ea06641ec83db0cea0e2c42591d31032207c45a88ed05121ec4422879d0ba225d439088508513007c90e80e1075a26fc12f83111002214c45e82dd041208341608289050e07b4074808b0ffe1f0c48680ac900325d440589728f63122c4df86eb0d0e2734aa9890e8b7f170c2df437b81c2010c02286d10cb60dea390c043008a007c32c867501c21c8439e838b152e212c90e8687116a25e442289cc81c3007c44480e10cee1ec44a346778cee007a3d8c995003624bc00c8829134200fc3d883db122e066405481851ca51ec63d8801f0082006c00c8043067a0f7c48b819910011ec64ca80e1007e010c1d182ab128e0eac48b40e1803e011407082db1052268434c895d0f7e27a400f894711120f2c4ca897f122e09641d586e30f62590a070d2af01c120a640580e193b61a644ae801f01c20b6c16e89470cef0efcaca40e1938e01dc03c80e10d3a1a644ae86f50f7e27a400f801d00ee22240f48995044225fc12f959d2486274a070c01f0d3201cc020804300ee0384179837d2d25038600f921d12fe1efc4f489c70d32006c00c801d00ee01e407086970e0650dc4449313132a510c48b878d0aca24bc0cc89af05c3050c0c28f8081c325fc03b8699003a08844ae87bf13d256744e986770422426200fc8290d3226ec41480e1003e1e744d0401f803e) (ReplayFast.packedGroup 6 0x7bc70b87790eee1b2435f84ed09e603dc57a8d3f0eee1ccc39886cb0d6e1dec2ba817901920dcc1ed835d1bce457c120800d12c131c62f28c709a071de43bb8d3683df385c3bc87770e621b2435f8af51a7615d469c817903de13cc6818b63038a34da69dce170ef21ddc57a86c90d7e05ac0a88029023a356c69d80f701be13b469fc5690c46384269dce170ef21ddc36486bf09e6340c5b181c31a6f1c845794d2f9a5e35f2334c4490cd134d63bb87790c2534ce35a86c5097534be3128d869a530ca40534d279ce206ac7f34d238c4a3892690c32b0e75347e14d958a9a3b012c0238ed29a37346c85482352115346e11b823b2109251e73182311ccd15b62b6894699971e5c6654285846e0a1268ac4a9161525061868940988b2a5c28184ff1889344e76c8fdf037e3e4a688c1a7035638ca005c2bb0015034e26480d285a70b4c04d4c8399063faa324cd110c8f19243234d119d8e3df40e28fea9a1b398c7198e471cce39840ae834304620c5caae4d0b811a022c7634d0982ba3cca682ce2d1d6606947644d019fde0a0c72a4cfd9d063d440d28ffc99f7544cb354cf9a67a02aa039cf4f1eaa3d2c7208eb71e523c7413f80728b8b171496a4cef87fa5932674c2ff19d2294a675c407006933a617f8ce289a30844300841d09a1338e3ce8a4e99bf1a4c22d91712aa933765228791148d202e2ec880a99af18f4a004cd592fe463221fc18f087d334e0bb81050d31168628b85f70b4133061328cbd8c761b9c3674cbb8a3e162c2a344d1819e1c048df8c77106e1abc2684019809e006265cc2cd232132ce22e93b0995f075c0fe4ca58d7e1b242784c9f8d8a1af42784c93805203724a1c94329a913d6253810108ba05c427a80132932021c01681f928dd299e3839568947b03341b28a9694770204b044a238df618d440f95b72c6a28ec2358a3c942b2a3c50a89ff14464cdc5334c8faa324424b574c0f8056303a645c1dd0449321e6438c89827a4922643d49b20d9320e3128fe498db3b7c81682bb207531a61eb876898cf063456f4ae392da2b8a632ce95091e435a62fc02f0275314607c8086987f4e1c5cc4c398ca25022615cc2b1d5639140d48e5e985730ac80f81b31e5930ae0d281ad1ef52b5e2e9818515ad30760ef8277181f00a41874671882e19c2605c053048e021a603c53d280d30060ec820297fb0be4466c3a511992e6688081a09603096cad2494b92962c02377c6f50de61bbc5cc4bf583623d0a5f5c78d15e92f86a57812d05111cfe848873f04fa0a0c746473f8e7e39f23c4c0cf0f112f6628184fb14d12f5e17d825b11b92f4e14186458c8a2aa25e8c07f010a0bca5dbd335176b140c27f8c0e974b2e9438b871320392e968008711200d2c06846827f1d312bee38990c295eb2bd42f885eb0bca321a57acaf51602177c57d4af58bd2178c57a487da0a2189482b46dd8dba21f25c8c5eb02862c525bac41b165d2dc65a68b5111be2d3a5b7c5ef0bd63192575c5ed15e6179c57d45ed8be217b42f48aea96db481c9024145831a05125b5c03100660c3a5b1c5ed0bc617c45764b5d87ae495a3d2c1d30f492d56169925f0d9d2aa65548b710f2e2db22d8c5b103352d16242848700692c8e18081fe95532aa41e68b2296770bec976818f17212aa61e58b3b15522dd45d28b6b0e062dbc5b195dd0c122d545ae8701019e1d5c0a187f5082e19cc10383c7168a097c17d8c7696df2e945b58aa916de531c5aa8701019e0f1c1e58b3b168a2ed412f82fb11ba081c93c4b6f87962cec5ae83c716de2d125d2c3cb16762aa45ba875504222e945ae8143176e2d543058b63078e2d1412f82fb11ba479c9764bb78df6033c20e87f4974b2aa41e58b3b16ea531c3048b5516c6033c5d282110df6097c17d927911b92ed65a28aa907962cec17d825f16ea17743818673082e2ed45ae94c70c122d545b180cf11ba4ff49714bb587962cec5ba875702862ed45aa860b16c62dbe0c78b6e976b1c045d8c0cf0fe915663ab8211083a15648bf4ba786e21d9a5d2c3c716892dd65ba897b16d60f3459186fb042209843c683c716aa1b045548b45019e097c17d82c518ee206c5ae910722f623740bf95e716c52e462878832971312144e64b878e76150c1fe800096df050c28b85eb038e1fc48ce85a10b8e2dba5bac3cb16752c9e37d95de964306c47334b1d8442091412387669617020c95d4ad3849a094c19c4acb8896100a174c0d905d25882557d6310a89093e127824b05552a9e006833506020882168d4df05a12a2e2e494b294e31ae436084a129be54a20c8c111037e06423f0cb21169a033c55347cd8c761cea0a2ca3f0bc62e22068cbd50f3a2f5a006c2fd0669002e11787e10f9a0344005800d028929be24091130c0e194cb1c4a3f8bc6213447b87970f2228fc91486a90dfe2eac98f83c9180a298c54c4a3f8f2a1e5c54b87510e9e28fa532c6870ecd298e17d818d072529763459244947f1e4464a930f180928be1e48c0494531bdcb564695848256d2294c79d193502fea6f80be843b1c14add91a708664cbc10e824713921cc429484830d2a13dc23280fb010e44149dc924f0dca1a724e4d32f234e091c10e84330e0a56ec4e485732c4a053c0b78983003213da508c1072892103c28849eb88f20fea4f4c13b13cf))) (q (ReplayFast.packedGroup 6 0x3cfe04c8c9f09a53cee23b91b29e7340d473281b11e65392e2488e4a9d173a2c85981ab20053cc67e690d521463c3c005c15f0015266e35d899a88fb11f40514e1b835e06dc7294d6f9c3635bc70d906d1e5f175442a4f2d833a1f2a78ed559078113f64fc84fd13ed3c5e339950903ba45023dbcfe51cde06943db4f098d6a1b1425b4ee98d6a1b1425f4ec991520cda705c53b2745380670080170a9212cc5ec4ceb92fe33ac4f24b23802e382a454cb230679203640688a89d831f6480c90e503563a9275ec5ad0bb53ade3bb9387033525d639b873512e93ace0d38fe89d5f06a47f24ea9936e0cda747c1152c350c566fd8319062a41fa743cf0121ce43847de80d31ecd3a0e19b833d0e6e0a52005c343001539ce6bd94551785351e0248d469cdb0c0419c40d59eae421480190a901aa425a334c79d14090f961f284b8809b3d04739904b20da3fa482f906702c601343344d1182de38623e5c7cb1a22575c7904d599cd639b444b81a51ab24dda44bcfdb1fc23f7444b8fe29cdb3ccc79d8f35112e3ce2735ce6b1cda399c73288978476225a73fc085276539f69208cd89cf726e47014e619cc2029a731c6e72aa939861948e0298a309446284e5f9ce606ac7f44a33953a29441d48a329c9f39bc0d9906c9c9336046b981af1a85327ea398c9e9c83140c4fb4dfda07a37f47994e3f93ba544a71ac0b7017242aa716c2ab1c42387a715c6b50d8e0aca714d0511cde06dc8364d299a524992711c63b0a7e387c32d4a2d8d8e0ab202bca2d23da015a710c6b50d8e0ac270fc17502364e040534e1d8042066270dce7720b206dc83d4e198eee543270bd0ab0179385682c8f45036a41ea708c6b925bd383e35995649c1b38347078e33036e3d02707c1b52b0a39ca706ce692b0a3cda5ecc777270e57ca52bcbd909fe295a544cf451cee06947f64a85950a2a2221dc45908750a4e14992b29c174e4425c4e0788be1052702c1a51cdd380e0ba92648b3b192433e8e7720f63b9c83e859d1fd9380604994e29bff1ba425e4dfd83663992598c1b31ced2cbe5978b33166217cc596470b8e160b626fdd081214e0c5c7a94d97a002365c7794df989fe2fc26f8cdad29ea1f32153c4ff0a062fa214ac2a705290fe61fc8db89bcf14cc6dc84149bb72a941d48aac93cb279401a45f58bea3cbc79a83131e6d1b6636c8ddb1ece0c5c8464de59bca3cf249acf33126a40ca658d06f1dbe132483146d99bb60c541898f4a80af015c84946d58daa1b64b1e485590aa55cc6584de5a08e0c5c813447f88fe3cf26f0cc2d183e305c2f98c249bb742247af83192195375e23391b69ba300e401e80371c7d003e82e906d1cde411c7cc800f1b9f411c11b90269a8f01346a34d9f81ce367c0744dcb8aca4e148a44dc19b523c5c0af8f3487db370482d906320ba41b473790471f320fb4249823b02be49526e0c04d00923f225e1c4ff178536de233869d093202040a0400f82be124c0074d8ba70e068a49ec343127903ce6c580f301de39ba6c6c039007600dc71a4ce183ba0d5418743e588c60f92583d6ff2dd22aa2581c001055633846db8dc717a63632340c09909e519f63408b070cfa2c0a0a0c459028136f62b286728d031a04b3f4d799af23b7a6cecd9d1f0d36ee35d968a92eb049c4ba4db98c7e48ca6d9cbd1147616626cfc4e10a2136767fb93691fe5353684a8d4c9aef01246cf447fa05a411c7f280d5204d10e627984ef08fe10e242dc85b1aed35366ce813290b703cc6a6400f90b636cc00747b79e7a14f4836400f807a1edc3e1849329e2003c92a4db38f864f126d6cc010406190439d4dab846e0c5c2444d9f8096011c75e4d9d9b3a3e8c18c8fb48beb17d418a83172049367618a83171f4934066808ffe9a3b38b472481bf1ca902ae9ae80ab01163b224a3c79d0f3e2eba42ecd9f1e410d9ea638cca84471e746ce41939afe038468e81931e2e3cf479a8f391e62057c1a1844904620d9a0c9cda902661f5c42e8193205a3e64111904690bb3e54822902b044704341a18231278d064e42e87c50892064c11189469b53058c0ae8f909b4f11242014c51809e3142111c48f0446546a6d1ce6f0e2239da6cfcf17037e3ab26cec79f163536663888fb29b2f06fc7d64d959d1e1c447444d8b9cca03c481d40e99daa03a47324d7f9b1635fa572c50309fe2b926c5c0f101da38aa6bfce6f01d23b7a6becfed0e223f926bccf99038a41ba6bbd33325f23bca6b7cc450d0231026b5d03b0e2241026b3cf5b0e223d526b1ced51f1e071481f4d5b88c20fcc0968687086d3566046933e87cb0f9428943f599f618441fa89cc9aaf2b4c8a0869a817f02fca6f806b136d33e68658e9305023d7c7498efd19f23eda6aac23b0911354632686ea8913058c24442dfa5a60b7a6a6c0eb1dbd052e0a58f989a9309fc0594d47808e3b02322c27f0c89350607580ef1c5534fe5f784351a770fe42a44cf9811633e269cc6410d6a1cdca058338801300f41b6883d1082204c00487b89a6f04042894d2fa75a519c23185469a471c5c7544d0392c63022276c7171ef107be0f78d2e86e705bc2cc41ef83de18940f783730c5a387c0bc8241039d0dce3158d2284831de436486b70bb614ec96d41ef9c2e07bc3bc879124b507be70b81ef1a061de43bb8c7083df) (q (ReplayFast.packedGroup 6 0x25c1e683cb0c22088438484f1197a30bc6db959c81ab01343bb85950b2e0f3427280d50c161484a8991a10a12295c2438d11078e0f2c33480e507ea12140e783e107be01ac07e8e111b2e1d9c4e689e724ca252c36c8a0a81ab3d6c5ba80d5079619a41ee92dd249231443b340d5879a01341f5876306fa4ba41e38ab31c8203525bac3e116673d6c1e581cf2242041407b86690ba61c5c80c8fcd037e3c3a2e9cef51f5e06fc80144e58b2e165402687770ba62ccc7248e0d1c2649940538da30fb2209c1f595130f161ae42728e5e966734dc596ccfd165723246b545d3879a165c2ca804d0eee3cc430585212a26468446d81cf258e142435c86cd0d8212142728d1107c20f1c1ef83cb26a201ac07380fd05621d9c4e68675252e49944f382270ba6379c6cb86d912962ccc5968b751655379e5da8bc30e2e0e9c6fd45d38a122b946f385d31be13cc60268f5b039e0f8408280fd1d173b0438b8e8a9e271cdc00b833502753abeab38717141328248364e5f84a2165c2ca926522d2388c180916d09813906a4d92489c27397c82a4df19e6243026dfcc9f19f5368e9328325014d366607f803e9b2b00b46174d7d8e2e36626b3cf5b1565348e69187111b4635f40d6907a809b0f640264d23a0da368c0d68d7c87c736543898d22809b0f8c02689f91cfe2b3c3bb8e609a071c4c7e84ab98f3e340a1f1c3d907c52ad6038806d0b310f8e1f1804d1cfe4e144fc85db0c16107c55c8223246e23f21f1c3d907c5280e1e592dc93fb0f346d949fb9b6e35aa4fcc46316161662276cd670e2613b22f9ca030f32281227ec9f909fa27f44fd85f313fd0f8e026938515aa0f8ca89841f090e02f450f880d8f3a1e7c54e43e3809a4e1456a878b083e0f1c1f183bf0186287c40643e395aa005c3bb83c1101a0f8c50f480d901a321a1f1c0bd0552537a026c04d0a7a2ad40ba87771a520f8c1b04ab5809a2ad428495dd0eee36fa6f3c79d15d1373e14992769b7f2b540ba8d291eb657046e187131c4d34161978766956b01343bb8ab52bba34126d5c71711212ad602681750eee18448d08d2895672ad455943ed81e635ac81d8e6f0ec600dc1f64d0582ea34a47ad8dc30e2e384a67ec0ff293200fa47ec8fd08fd321e81e8b718e2e41b255ac71715692b562318512959f18f431d96c90bad2ae6a5e816f1a2253dc23385d6956f3bcc3898f12956b1c448634ab3a1821c4c87849e79be209344f34ab1849a49da510cf831b563dfa47ec71707e911fe7ed8ed5037e3e3a026c5970b2a23f4027804d017f03e401f404d817e23f427095dd009a16543ac83c707b60f5c2ed8f5b08fe0f041888a2121823dd46aa90d494431c5c81e4a1faace283438b8a08941b1c5c3db48fd87b223f2504ceaf1e7923f63bb8595017e577447e8d1107b6176c23f89f7901a492433448fd8e6e1cd464f85131a6e5704035876725d2264a457cd7f0f6e1c5c1c5cdc115aa33f4abf926e854b492442e81b30352394a05fc3d90a1202fc15283cd0c7a18ec2eb8cff01c50a9630888db05ea02fc9b080c5009a1b5428483a3079a038c07280f7005a00ac04e950b19f6170c152882707960ee433a95090dde0e2c3db8ce911ae4724425881f116a224c50a871906ee228616e87bb8f3a289a1c5c6ef17262ed41c5884b103e1c5c6ae42a5878e0f020c9c50316e102fe284804d0b2a02fc31e863b0e6e175c34b83c715a60f0205fc04d0c2214841e683db0daa1d641d185dd0eee236c68882f5078e0f0441383cb06fa57a41808675163a1e2c05f85c30a76064c06180c101ce00b4a8592970dde0a946748a5711ae1dd48e4884b103e22d44498a150e3218d4450837705ba28842358a1e86ef28344228a08854b37042848acf20760a9416e837707eb3e6476f81bf1fc90dde5588ab515662adc55c877504b611ac3dd42a598da40ea0c9c3c106fa0c4428481930a122b3c3db40bf8622344430888db0a12165c2ca877719f644341fa86b9017e01bc03582a514ae23fc47e82dd20750a962848acf0f6e3abc039414b86ee27043b38c0b06b901362ca8777077e0f341e383d707b20f2c1ed92dd029657742ed847f009a203406a8c87249213847e640d593ee1b5c457404d8b2a176c23f801704f213e4720862b249213a49eb82a51b1a035458e81dd2722412c81e823b009911fe3ec8ad120da34dc1ff414b87964b741eb83db07b21e2c1e383cd077e1ddc30885090a4236e4a858d0514ae35ec46d8c0f01ca11fc2a485ab0e6e0a4c0a548af93de27d4502893313e111fe3b382790b2a22bc9c88de729a24a5c3488c8b08fd3416682936101ca39f460788da9a0b1484284876704f22b3c68285490b8616ac3db82a9052e35ec3674d05a07636e46e085970b2a1d6445793911bce534494b8691191600940738c6d92b6411c6368de505bd2b3e5728bb5030a2b3a56acd051f1e44747ed40d58e2e0352568c7172acd0fd6308852107ea1522567c7171fb52b365668acf15aa106c568414b90b6416c79e8dcf0295009604394f70d2e009418787cc8baf517c2eb87131b7d3a967ba8ea5034a40626b5d1451ad53d6e3ec880c9eaf1484b3b4f55964614c429d8d330e753d3e501879b14093d2e09d9265005244e47744e7b993e13c473d80a693074aa470146819e06491c0cd89830d01) (ReplayFast.packedGroup 6 0x1cc20f804d21fa02cc308414b8eee4f5ca4f82cd159d03ce0568073083e013487e861108ee1c243bb8c9f09e205040bd83c7079a256c1f58a3b052252b2059cf3b13f502b6039841f1cfe4e1402690fd0c2211dc05580d51ad636dc20995c480e7013487e861108ee1c243bb80730a7e14d4a6a80ad09b21384a81850707f602cc256814b026e10143208183079a0f2c1be8b1d06c203ca202ce230a7e165c2ca8da307ca1d9c03780532da50f969d494df2546099c4f2414b8eee53542cb8595027649940178023005236640a583cd163a060c079c0f31ad9060e0c18d4281e703cc099d6e719e502ce29e853f0b2e16541f28ee90d761b949328da30236029c23e876706022794605806f2da502b629a853d0a7e165c2ca84770e121ddc25c8f091c6a36ec79d94cd24ca368c08d80a7280613c43b3830100aa452c3db8d9905b210ba039c5970b2a013487e861108ee1c24261877700e613642708507039e02b405983cd07960df43b38405077e04cc95184ab002e4ea2202c37d22320cf41f58737051e4dba099c5970b2a0df43b38c0b0ce6073c6e083c7079a0c443ac90fd09160e8c1ec83bf046e2404481885d08fe04cc3eb87c51aaa399c10c84051d95240e4fa89f313de27b44ff88d7239d24062cb85950ece302c245838b11fe0a9425188979b8249bc76d81bf112d23fe07982dd0f3a2ab2079c79d157d02ce02892dd010e2e9c1269188815b165c02690fd0c2201cc28381cf09c213642ca84770e12130c3bb83cd078e0f2c96e80ad01661f2c25584ad002e537c367913905220facab387630e263852059c3cd01e61d8c1c1875b2baa23fc48180b3132103ce3b383eb1816007c3398991120e2404059c9191222277c48440ad8b2e073c2ca875907ae0f641e087670dd242c4605867301661b3c14b823701e602b445740b3a8c625d2056c597039e21742ca876718160f0437482791b821d6424582930d9e2dd4056830f021604bc3eb87c501663432457c9f113ea27cc50289ef13be27fa079c2791b82122c73e829301e60a942518d58846f35046cf40f389163b6c9b28d0c815b1aec36393910e7614c41f240738b2e165402690fd0c2211dc384877700e60f2c96e80ad06fa1d9c0799119067a0fac11b873706020a3cb5184130dca50c2079c04d21fa184403983cb25ba02b41be8767079a165c2ca84770e121ddc1ec83bf01e6527c64f84f111fa1edc457873b0a623abc33448af86060c04193849d085d1ede03e868d1b2a44e2217c96f0d2e02d421789ba81e7013487e861100e60f2c96e80ad07b20e8c1be8dc10ece0f1c1e68709091617743bb8f5505ea0c0458e88af018a13a40798ce904320e3442687f7039219a2079c0f3143e170c29d87b70e2e3ccc73581a51fb522be2cb8477098613c447e810901921a3446784b90b8622bc33440ad878e0f342cb859508ee1c244ad80ad293e13c402a8d99165502b61e383cd0b2a11dc38490fd0eee3d540558737181e307436786e5180202b406e80f9165502b623b87090f960f1c24584f11afe015451083dd1b820864334885d1a9a1f5c3e28e531a1602b2510c3eb02121d6a4adc4770e121ddc1e086e90156527c14b8c9f0d9d22a602793d7012225d211bc767067a0934a7f91eb010d02ae3748dff0a7612ea039c5970b2a1d6402690fd0c2211dc384848b0eee073c96383e107be0f1c50183cb07b601ac07380fd01ee1d9c7aa84f122962d3c32e825d085e22a49c180731a3a086451090950fa21f5c40387c501561c5c4ad8d9d19f102ae72a8d01015508663ce8a052b26294a039c2190e2e1b6403942199e8e3c647a88f531c720a0c11b831302be086268ecd1d1a461c5c80781b11cb5348e7ff81b11ca934760d281a71d0a1c5c74c4cfd836606d472c4c53834a06a40d38e9c915322a485889b6969f45745a74c518dd20ac2620cf2f15092f0eb33890c96eb1ba45a8c267055d1be6359963684330db441d883d100e1f043e993cf16a20d0c9b482190df23d1a5a8ceb1015e38da5a6c6c10d66041407e8b4c969f33fc20992da969b382c96d4b2d86fa0cd2574cec31dfa0d0c77644e589ca365a494d0af11221e0c57448cd9dce3fb40df8fa091473bbc7ff81bf1f55139638981bf1fa10a9e629850915ca2ed45c98bc31b56310446682a7169a2d3c2688b5088d7232455940d5879a0bca026c04d08d62032026c4e501aa11ac9c289f90a7a01343bb87cb2a0e02f40618029012e176c305955f044623f43c583dd05360a847418e732add139620f846b81aa14f42e1804d0bba16542cb83cd0bb6182c284846b09ca295c5958cb90cd20f2c96e879d14da29dc51389291489139659687ca88d714241e6857d039e4b1c08180fd01ee2b3c70c846b14ae19a4317879d114629845369657144d11ae28483cd08d60f1c1e584e5139a1e745ba81851cb606c47944b75982e2e3c5f38929183d27367de8f01037e403a272cbb50e2e061468e8f2303623ffa235c509079a15f457284e50cea0f1c3ce8af115f22ba45708abf0de6106c317846b0eea097c58888a30d0e57c458444e5974a0f8c0d581a51ecd035606a89f9009a1ddc9c284e52a26468420f86b90d8255bc4068e0d1a4605d4a9c44e581aa203402680d5083e3d6c73f938513f21ddc7099507017a030c016802b04d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf9c39d814b0c160e740d1414b809a04240078099022e4a141e98198801f042429a8777009a052c4ad800f0f161bac1f6860b0f6e570456a8c9e87db052c3bb804d0212003c375878b022e0fb431e890e87db0424026895b001e165434b824d0f161d8c0a5853d022e05d43bb86eb07da3c4c48743ed809a042429e800f12b6165421d91f30a1214fca6e83db07da1424202400f809a256c3b186750296165408485350a7e14f408b817529ba05fc2ee87770c761a1c34887cd1cc20bd41ce89930d76193c49d9505033256440ce8c8b29e630bc30580e70a121c2c1f087e11c52003a3f0c04d02fe042429e895b0cea1a1c3bb863b1cc2052c29a87cd05ea0e7449d819d0c161774a6e853f0ec6264c35d864f2a0a1a44645859502ea045c0cc94f30e160f8452b83cd176a2e4c59e884b116a064c1d5862b20a91c2e28480e70e1624a43f08717129626ca3f0c5091122241c77990831d1242bc14187e0920f2ed45c98907167a212c426881f0fee4bc40e38be9028630f2494c50915ca37c447f892893671e7420d400fa0b6003a4c9c6910cb60cac93b495b8ece0df449dc109286601323dbc73b073a56320a5c10902ea01340a587630f161edc49d86b50d8e57041b0843d2daa0aba49dc04d0212052c3db85950a6a05d43bb873b115a398415591f32d6e2632483cbb504be2e4a456c32b049a4e0a3dbc04d021214d429f81170eee1f3495792ad073a0f2ca7a414b8a7e1ddca22876729c2052ca4b8e2a829714d439d94d7136504260268109115a1edc9de8e7f029503ce0798dfa920732bc36748bd8dd2243a3dbc04d115a024c08487b70b5a1ed49c29373216e12843088709193e240a3dbc8ad009a005c45e82a50f6e118c9d587090c16240cab147b7917a042400b9385115a01343c589070f6e3802483c78b117a0a9408480171cfe4e140268611256a13c422c8141274205ec48180d507d5240e374915b033922f6084804d270a4dcc456c8bd021201343bb8e7f115a36dc233926b2d5622cc372870309a63ada456c04d115a182c94148ad82124e14026841f0c225b0c2d688ad101924066818fac917b0424026841f078e27e475e878b079a0f2c0ce95910b6a182ca85880d115a3c5c93548ad9c1a0f646b548a196c22dcc5ac893b16cd224e3ce8ac8871b104c67f4109809a0e3408447a58f3a3782368c73b0a621be21c6c78b078e067493885b50c16005c2a48509094a2f621bdc5ad256904261c68109009a1ddc3d286d101260dec89c95c1270d1e96026838d0da2024c3bb85ad06f6176c9388611270e02e41e980dd193d1b460268777002e4e1c1c686d111b61bbe1ce89dc8da301343bb8017270e4d241c6441b96e62d4c5ac841b16c112261dd83bf1db910163158c86871b04243b184670cea1d6402694dd02fe1ddc3c588ad079a0f1c1e588bd054a3d5405582f5033a182c2d695d31a7e4a148d986d1252e1a5c8f986ef0456091c12683eb07463c742448ce9071a212c40f88b5112628541bb840511421c62202c717080912266fe848905ba1c5c813827f1d0239343d28e92891337f46bf8dc10e2e31b2202c4052066122479948bd878e1e2c0848467009a3af40ce9591002e16d45ec938d0a9122b63c585970212119c02687772726005c9c388bd164612e41e683cb2506182c69f9297115922f60269393021222f434383c7033a56442da871f0a9122f6084804d27264a0c3bb8017270e1e2c2cb85b50a9222b60e7890f0c9a33fa3ebc30b00691f163ce893082131d9c084804d0eee0f1c1ee85d7095b4e1c4ee43838f3a28d2084c589009a1ddc3b3922706fa04242da85ad0a92005c9c89387078e3b72084c767070601343bb86110e120f1c1ee84ad0bae362c08447b7aa5e42da3d4c09307360662256c767117a05ec06484f11086068c2eb9386885f119c34d824d0f51101649a87171bc90f960da81a91fbd0e2e563879915910c563e58a0907b22b420edc1db04410a9623d92ca851f1ba414b86ce846f2b2455183ad158103ce18a8f5106263d1a059c9990a7e12e2056cc2d171e2f9c60f8073828620e202bc79d15c22ab45848bfd1591013602690fd0c221c243bb8073156a015c0ba89990a7e14f40a08e7b1e124f5c25c405780e62ad49c2804d21fa184423b87090eee02b42318dcb0b3205bc02b84ab28ce12b400b857107ca1494093405780e602b4231859902f605bc02690fd0c22138455a8e7f270a11dc38487770166015c07980d5051e5a4a079c77700e62ad402690fd0c2202b427084630b3205bc059805702f6107c1e583cd07d60efc0798f4f08fe1e74b3a894681e7118c2cc816f21fa15f43ce82231572251c152847f05ba170c5b3890b16c102ce39b87351325015e03980ad08c616640bd804d21fa18446e5841f1cfe4e1423b87090eee02cc16d80d5051e1ba48ad9309093a22b41e583d90d9e4a7c3e58257150a015c3ce8ab9128e23ec54940b380e602b4231859902f605bc02690fd0c22138420f8e7f08ee1c242618777046e0f1c1e583cd07d60f041498b75093a08846db880d0716088c38988cc815b01cc73f9385009a43f430884770e121ddc056814b09e203cc0a0817b016603541df8e82816701cc02690fd0c2211dc3848e7f029613c40a0817b270a327c20f877701664f2cb6f92a28167) (ReplayFast.packedGroup 6 0x1af401281750eee34a41f54057801e1e3435e86c1004a05d402b91550a6a1eac03a4057801e1e34360897726a21b0c05185bd0d661ddc01286bd1cc20ac4a6a897b087615f429f85350b2a1be439d83fb0a121b5417a85890cea264c34b88ad00de27044db83c7054e015c0d189cd12961e9459783a9114100965018025001e0fb40ec838d12ee527c0598649078e17640ce40b38446003c4bd802503b20e3425580b3096a25dca4f84b107da068423595970e2235e2235c0ff08ce09448f980d50536196a0d0c0250166003c4bb83d912f603fc1ee83cb078e0684179806f08d5068607f829b067a0684235c5970b2a00fa20dc3cd293d101e23387f2871b003c3c686c1004a076405980ff26e60866b5885da83b3003c13083ed0432003c4bd81d9085e02cc65c8661071907660ec802501660fb4007826101fe003c65c840683b3003c13081d907da086400780b312f610bc1ec85f31c2a198433e41d98166009407f937307da003c05981d915ca25ec2be8a0929fa13f210cc0b30432118c0078261288d0866007878d043255ac22f86c112f602cc1ee91b328b908660078261004a4d8405980ff07da0864203d3730c9108663c686c104c24d8457283dd07b208640498d1f0db20cf444942198b7a28244fb40b3801e0984012878d0d7a1ddc10c8405016614c49c386ef0e75101625585088167003c130802526c20fb447e82190f1a1b044bd843b0a6214ec2e083c70cd223f442d80b315da2b6c0c68c828433003c3c686c104c200941f683c7080a086423193aa834306844c84405812606749078198843316f4757821919050fb628c8024862b07cc32d4025801e00943c686bd1a2100960128315001e0f344bd842f0cc24e1420f838d04c2038a1bbcdfd0e260d2e83d8b311e890c56501800f04c2009418a834b06ee003c65c83cd12f649ac6d9853b072b51141c6c79d04462154acb437786960c540078cb9004a2034069822286970f8418ac00f12f600949358315004a27e46b543219ac61c4cacb4315804a107a056c0ad09f90766231967a83473eb486181c51de502b65d280ad09ca2ada0d0c9231262247c49289df1241064eab381098e262a22074cd4101d102ce82d8cb10e2e02ca069d5832af606ccabe40b3a07e40e476a8f3301a63e3a056c7110e2e43247d981c51df101de0268717247d01367f28e051e790096007878d12f6098421d87770b2e013477d8077004a0bfc0ce81090e721b0436186b3016614ec25d83fb2d86006405640b38d821b0c35984bf121a1ffc20380ad80d611f44db4025801e1e34026877700ee3bec35e8025073a02ca012c00f04c21e3402680ad0eee01dc39c85970d7a25dc4bd83c7004a0d2c1ef93db181e1f2c0728649115d00960078597009a1ddc3c680770e7202b41e382610212165436086c30d6625ec3b381930d2e0f2c29d849d004a49dca1882b0821301f408441938d821acc25f838d121902b63bb800f0f1a013403b859504c225ec0568321064e1d9c24e869719fe04269cf8bc2815b003c3c6804d0eee01dc77d86bd015a0e54059c777079630fa056c00f0eee1e340268077072a122c2cb86bd0d821b0c359897b04c210ec1e083cb07b60f641eb827901564f6c6e082af0ece5b0c0ec937501ce356203bc6bd27221b42026c5950b2e003c3c686bd12f6098421d89770eee1424026817f299e4e1c0849285016614c429d873b28064aa417a830103322c74010837d104e19d40d0833d2ca2078c043869701ce4abc03b8193015a33a446b83931096207c45a8a1506ee288c1d68a26815b1424056879d03462bc40818cb0815b1e7405683ab0835068e2848acd11fe1e7457490c3217e13245784193a1c23a1c22090dc80ef2ed452b8b93167a212c40c88b503260eac03b41a18a120f6c1ec83bf034240ec6bc88fe83432b9438b8d628213003c026878d0d7a1ddc9c380b30a621cec1ce81990796303a059c78d0d821eac941404d801e1e3402685310d8217042ed404d8b2e003c02685490a4a054ca7e82610a123d6c05981091c1a27dc65c846a8213003ca7e8f5b04c214242cb81cf02063a2c599404d801e53f42ca826112f601341be882701660cf4b28932081673d6c28483db07b2321a026c00f0f1a1af46888777272214cca7e82610a1225dc7ad83c7009a02cc7068a5704324062059c00f0f1a1acca7e82610a12165c36187770b12073c1ef810307962ccc15889e71bce3b02026c3c70a120f6c1e5831513ee303c072400f8eee01340848175022e14f400780b3027614fc29a81a10a7e045c29e9385156a266485b94532ad622f20d0c0930b2a06849d5860b0335068678492a913b902ce00781090a7a02cc3bb804d0212003c29e853f0a6a3ba439d839d0342182c0ce41a1821214f4007853f09721654a2387771dd23984a81814b82ea368c1f5400f809a003c0a5938526e5052e00789f9009a042408b81750296182c0a0869f0c161c2408b877710523cfc0cd414b8212003c4fc853d02ea39fc2cc95392542107c0a5863b159e20341ec8d6e82970424007841f02ea166495095390a7e27e429e87771cc2387c32c8d6f101901d6954819c801f0134084853d022e05d43bb800f012604eca4c94512a9a16546cc8e611b46387c03a939b1c7e0682007c04d0212045c3bb8535001e)) (q (ReplayFast.packedGroup 6 0x188c83949e784ce00d22ddc4ed0b75277e315862920d5274e08b95f29397187c31490749393414c3139050937718a482949b3819a258c6198bab162e264e44c8c7892b71c449e6958c929702dc67549418baa1724654493b9e8639d40d28fea926f316427d8c7a92533a9c7bb81a52035248e491879b0f2a2a82491ca9d0f222a7a246c00109261234676490d9faa3c5480f46f9861e1be45a84011800200f40088d3d0092057c088921292030ce454a87668fc717c43f148d7a6a62a6a1bfc37f010d234e8849346912f0b2c8e686db1551219e01596028fc7178c57e47cf95ce13ec57747a58db624ca05fc04f017d0b3e23b80aa858f140c27f8c48808b0f6402242338b16163ca7941a38f3a1e5c63f41938c4a41b2070c2c7059e1b3a022c193008a038435e858d19960dec3c640e1808a03842eb846303264eb42c6858f0a7a20348be8e7c81c3064c022853b0d6a18f42c681a2808b0f6c0c980e1008a119c2c6853d0b1e14ec8ef92b5046609c434d86930346398c605806f0d661aec1cc95db2b220f0456987a50f62026416c83fe8467064c07085ad0b1a08ca388c6b70d9212ea119c97b199503860228467032603849d6858d0446332c3bb88d727ae23f2070c1930b86163429e80e1101a283491f40e18b1a01140c98233121a14ec2ec86e5093a126c66581a3286a531c070897a8df357a4a7a45f39d760aec7c643679f2e06fc7f142d59b0e35140e18cf481c3158430a878b0eee44fcaf48dce808b03842c7917d0b1a0384022823386ce1422022c1930a3e17643e7858d008a235c665404581c2118c0c9858d275a14f424586610a7608cc074854d008a19242b283d7112e2032119c3670d21011602286f881c30f6c6b5404581c201246b582d520823ccc684903711a611343f18867008a039c07496c3098613744804045a08201143dc9021209e08cc196916f20510b5638887131e8a418446987e30be6219c77386910986137416a906892030b5481c47118e2639da37ccfa10e263e3a377cd7d1201064e0c9863d0c761bbc9dd85d68ddf064c231858d06ce0dde00083fd27563ba4284419387b616340c9851f1996193caf2819c832716340c983770dde332ca63897b04e25b0a1bbc58d03260ddc377c6ef1d5e2032377c6ef1cc10dde2b2851f121a332c89f8777298e1e2c1e396c30a1209c49f393f50ce6046c67041938b1a064c28c858b1ad60d9c9d541938b1a064c2c7880d0df20f8c8be83768df3250c377c7771995064e1ed8d6b0b1e16343778711032606741dc91551245064e37787110b1a064c37c80ad04451be629f858d1eb61be43c68cca8ddf163437791df1cc2248e1bb880c8ddf248c2c686ef2492088a491c4e10d211bbe2c681930a7e39843bc86ef1eb5064e0c9880c9243149c88d490d8d264cb49cf8247234d241e3cb879d18b9235e3bb816f11ad23fe2f285f11505235e9ec93e302a11c863908b6315e5006e1ec801a917b2724a0d48af81de3522456c30512810a160b18284914317c45b744e794de4442117c61f09cd032e11780ca845b08b49b4489382ba4f3a3d4c1230f5119a664f86688817148c20548918d9229c242dc92f13a5001e9af8006803f118c00f426584ca4c2a32fc5e50cbd1ffe3a292248fc31e5c3ce8c0c8f9f193c0ce47cd96c631c23dbc28b2c8d1e9604389b715a50a3ea6f828e8e23444ca1485088e171afc36484f68ddf1adc36484be8dab09340f0469f8f2e1a7a368c1050a211a7e3ce8bb28d2303ecb6146698d8a1af4279465b88b210da327c77b17e517ce3ef87e30f821f3c05782dd126d06460478190851f0a3c89c45bda1922bec87943e387c62aca2cec79d0f2e2a82276c6130c2e1204a8943e389da06cc1f1450d80aa00d44bc83f30a91124624890ef1d56123c87644fd8c7e18f436286bd2ce113966c284c91b0e4f5a248c4911d42123475344918922124c87544c9a0f23fac0d68e7488d7415c7f581af20f10f9623583e51e8206bc79043e588d60f94759446b9e6e0f9482a442fa0f23fac0d48f4287ff0e741ea43ed9ed63d841898f4c872b2d14a89438d87fe0e3472981b31e410e360d681a91c650c867278f3c854f0eac55641d99b8a370c05340b3835233f2056cfe91f3a070483c402581f64a52007c025001e098202bc185030e3092012c02529aa02cc012853f001e25ec02b80ad080e32e41ca89fc81670f84056c1d900ae003c4bd842f016602b49b0802529aa0a9a0ecc00f004a14f402b80ad270a25ec9b9926b29fa359c2319458816702b40598024815b009429e853f00ae003c4bd94d5079a02b42178efb0cc212e4a6d820f078e06742ce40ad801e009429e853f00ae25ec0ba80ad08c6536c0d0850d24d601f4a6a897b06420764a7e859c8643398c32c83212c2627a2190ce630cb20ccc4f440ad801e0f3401294d500ae25ec056926b270a038c153c321044502b6007805712f649ac00783cd26a2009429e857d29aa25ec05681d9822e0f1c70e89ca815b0f8c55994fd174a06b405641a388ce555434941a188c64fba0a5c3ad057d015e02b800f0f1a1acc012897b0eee0f742ca87671c4647ca02bc00f0f1a1ddc01286bd00ae39840a580b382ea11b202bc0250a7a015a03ac37d07d5015e007878d00ae009429f86f90a1235ac3b1800f0f1a) (q (ReplayFast.packedGroup 6 0x52bc6ad82889a23128c9294c1d983a52ba34ec2530d3a020c1c34cb3a846176a5f4ce95201a06947b141b599662fa40d781b51e4934361ec87ca9a17104c2a34d09955a04ea681c4ff153904ce0998d6c98bf089c114808118bd33e607f8cf897fb147c5fe4d019a0206ac0d88f249a0338ec0d38e5699fb391c0d58f7c99f3017cab74cf58a3e1522679c07b2a9133b67ae8e9103664332670cf7b03623aaa168c10105a11a862ba87390d41322e645900a96432c848214b6182c62d8266bc1732d492fd68298bf520ad2fce310867e96c3057c78d4a9d96c22a745f94cc1852e0aa43674bc39d3a2f0c8094cb3a19a3d840d3900a99173e24766900300163fe24cbce131c36265a22bc0fb08ad2b4e7cf903f209a40bc0058ee48cd72b4c3358270987f30fc7ed49f5983e4142345c68b169227d2227c44f191510de019802f086e32c6041813a88af137422b46f98df21cea64fc039007a3dc2645c44b21b9087631e821c990f1a1c32a4c7f8092011c75f4c71a0223a6c0d28f6898db012c0238eea987b432c7de90af187a3c02590cb211e6931768078f67034a3a6261fc1a71e6530f6005909c983f3f940d38f3c970f3c145c38fc0965f2cbc82c4c1d8962176a600c51f2c5215ca5fed48f0a7a15d25fac62120a12fce5b08bc888af115c2884be9a19a40240d48f5c977340547b681a51d3d017e07f805f279512ce5dc84b50966152a5e1c1a51ed52f0625185469773508ca6f8bb92a492efe7a98e85034a3ffa020c6e90081240ea04824d0dca240a5ddc17124c92ee64bc826717721b3a0ebc2b10556075c4bc93750a8d2ee62e684a1176b127c2a54bb39bf230125d3cba7187a140c6304ba789fe4d0a5c0c4fb2c751ab61d385c90d5927d61d789f48d5b145c17c818d0d5927b64f683b5075e2e02345cb490d162efa5a4c3b1074e0ed45a44b938f2232525b1c79117b52ce65b1888d076a2ce2207c68f081d1ab63569478970f42cc005909e970b00ac5a74b7d9fb640f40d68e6496df412c5b78fdc96eb3f7482581a91e692dceb2e904a96df06b473347158eae1c525b3c6e123012d8e5f183b116fd2cde12d825f164924f67e090cd213e24f4847485590aa55da345c3a707562cda215c70508561a2c336421b84361a34337474986fe1da23a0c3bf131a01d239ec2fb259e479c1a445a585f21cf40c685cf075e145c3a4874116c649fc2d24b6391c62254473876f0a2e173cad148d3874e234a444c6e911112d861da83af17712d661da8b53875e2eea5a7c6e5169d2d4637482950975172e3a285ca969f104caa8474185f21d04356c7750d592d163bc852119ad2cce2268402966314842a34b2f9fda069c7a2498385f6225a46cc77b1305234e46988d885bf08ec16f49a188262682595cf351cce06947ee4b299652415a235c46b085e361473041dd83ba2c72594cbf51ce92c8e77d9373017a025cb584b138e764e4429884be801703ac0054afba00a3a340d28f5895e73a447ae81a52011233e61788cf1a752bb69498c0b0ecd2b9e8d095130ef21ae4360847b2add2b967ef81c11f252b7676c81c31fbd2b6e926961e95872bfc56e83a915852b56a00954e95a7116ca5f8c0a95a300041fe8d32959f09d40514acd9c4234841554ac7807200dc71e4ab78e6e1cd45c34aad81063e9a447ce3d111e39e23e7cae50f9d28d600083fd1dd127e651a90750c4a41aa4b9c97316fe1e6c5be49738f2a1e445bd49578476255a445c973111508de4fc8236942b50f450a4aa988c2302a549d0b51e0e0aec85042839cde41441419026946b18b4311906e941b18b47cc4a038c463faa4fdc62d1fc90d5e08f835702b127e66ed83a507662b82070c63101c126f64de8336932f39a40d68fde862b1b9c18a44a5894a59b2375c1610dd51416080850500251bae0b38f9081c30e0407086128a0b4a8c9cc43ff94a628d41d28a1a872b293c54c83ad142d038607089ca83c304dc1ca40e181c22a8ca8940e1939603840f0956307fe0b22260c5070a0a1d6a1ffce0d13fe453a0f0caa301c207841c085b51526463451182c91c1a22ac2a18cb305550b262ce88d683c30384667837d020e05f64dd9054820f29bc3cb879d13f103864e58aa9154605f43bc82c907d6041c1c091490b6a2a4c0f080e10dca2c2c506439f9542223450e42c9955205f4551877907d6041c1c091490b6a2a4c30b81e105d6038416486eb0a0a130450141e1820e2a8c4fd82f307aa0ffc1248243032e06541cf899703c200d425289ea95530f240be83eb14762832551c47b0902142254ec3a7182d28465088508952b2c4c5e083af17c52a4e26f861682fb05f44e54a718e1a3302537d2d714622a641d48a4e82fb1de40be8a6e921f14842a2417d8dd20e041f5861709be243c08382ef0a0a047408b817d29ed29be5858ccf07d614e43b64a2382024dca510c07f2cb524de1638936943f2d1c1d98bbc942b32bc16c4627a0e241ec31390768dab1b542604a0d8a72280e3b68cce93ff0df466749fd82be3e6a4fdcbd1276127e65898be293ef1b3ca6f968e848b09140ed49f5876e2ca24f9c3ad076628aa4f8c79518b527be35d82d893db289c5c28b8e9393272482a49df99fe4ee21b8c2fd06e2497498649cb93be5afa1c0c9cb13d90dfe1c0837e8a17020c28549eda0f2) (ReplayFast.packedGroup 6 0x2ada002c00507170f1c667438793f63f9a159c53d15ce265a14ec7cb0b5a3832002cccf079600143058291879a099e0a0896313661e7c4a38ab9186e226463e40e381ca21dc0714255947a2b120edc24703b502ce0598e3d035a3c9a122c5b50a8908a661f903483bf1bac4fe904883af18f43bc84812695004608b89dc800b00141ee8010836b011400740d582060052008c005033a0f841ec8011000e0f9407f80d5018612d466787770f1606d467c40d5833a00141ec83e100220f9400382e705360a84a4f80d5199e1ddc1e5878b100233e46b98d1703060e2c96b40d5833a001c1ec83e1199e1ddc3c58574802300141ec83e1033a00444cb80d5199e1ddc1e68a3b036a499206ac3d9199e1ddc1e580d48293349c82940d59b1e176c374853702361ceca7a830f03be0aca008c00501fe004405d80d5199d0046a47800507c206741738291293e333c3bb878b0022380c065c18302810046a47819d0022272c0a0924903064e643ec401195b6176a003c3e11a19001600283d7000e0014008819d07be1f2a003c00507ae00141ef800502e600440ce89970a82333c3bb83cb19ae0e1c932824b049e18ec58340058022001c0658005078206741f58af3020a333c1e581d6800b001c1e0800482332aec586960515bd0016065807b027600bc003807d13d200441f580f70232333c1e583cd0442067434585db0fb2001484796851d3a404c4a38b8d04fe589a08cc10515a2333c3bb8bba8197001c1e080cb0c86333c0a480070022067457983cb079a06743458141177e31c408c875f0f3a251c16e8b7a83af06743458141177e317438b81188197001c0654149800e0054065c3c107d5010604189e8800f00440ce80070bb61f640208149071a55c408280ca8293010403d8011000e1f642ed8ccf291e04ec0a483db0eee34ca0a4c19d07d62dbc5be83cb1f3a0e8c0a08c89023203ec5b840418022001c3ec85db033a01041c69571114a144c065cea50e2e4b5c1ed8bc28083004400387d90bb6333c0ce948f002a0f2c1f58b6f16fa0e8c1e6814124920464071871709c241b2003cccf0022001c02080cb07b6333c0208011000e032c1d1807d132a1ddc0ce8b2b071a48fc1e5878b0282046438b8713009a2a2424d8a210526127208cc0cd147a4b945e68bdb107e2ef2065c07d00fe1ba41f58e110562041496d826b097a14ec0eb4041800e004402083db0022001c374848b199e1ddc13c819d165648fc73e83cb0f160f348828141019615b44008d0b0cfe1d7c54b862d0e260134544914908ca1262065c85d24de3b6c0df8e53015e1f0c3e387d51056224c0658317247a4fec7eb40418dd20fac15892c70c86073c1358267008201b4058c9791a15001e6678011000e01f403d89950276149408c913e800f523c3748ccf0eee00440ce801507d60f2c3c583cd000e28d48828e610282088c9244007802a523c0ce853d0df2190431e863b132a2b44114869322924e7c0a48dd309c22a5c00381830cfa02c2111c6291fce06b47384149a91e14f430d86f881af1ba4283958f012f1504aec4011812e0f0404b8011199e067406b81490eee0f941e5878b053a4a8c06193cb036b1a2c6b940d78eee0fac3c580fd25464d5432180d7002e2ed206bc5cd2795025e04b83d701ad0506111950e81af025c1ed809705520e8c0088ccf0eee02940ce83cb0f160f3406b85db2ace2dd400b956f0202282438b80cd147a2f145e684971779035e14b82a9033a02e406b9567002e0a3c9cc847714121c5c4d940d7a93e067425593cb0b9a19a4400818301ad025e04b8149012e0044667819d07ca0f2c3c583cd0bb60a7405b81410d8e5234470414187ca12d42508777052a1b3c24e82450d3a2cbcace9574812f09e40088ccf0eee06741f592c7114a03f41e5878b079a190cb70949f0282176c3ec80bd036a00ac04b8095044232f41008255257e12ca0a0c3eb199e1e2c0088140896706742e984b30d3619742d292d7147a24f212ac19d036a09545c345a5928e1c5cb428313203112ce3c98ab3152d0c4e0c3818516b2309212ac19d19162b0c0d3818d1e9a0c4c560414181fa073c036819d2dc202dc4ba86430eee12ca06bc223136500466678a59002202ec1e083eb02e6246a008ca2d07ae28b41518a59291e333c3bb819d0f160f34a4f80d70bb61f6468d924904aa05d40a08e611c1216940008d5f1baa11042a6801084ab176ca47819d14b21f6492485a51396531c28440d794b20f34a4f83cb052e0aa4151877701722b6c620853f02ea388c730813b0c7a3c2406b869318be0952620ca59291e06744e593990c36060c2d24adb8a7a12aca3a93ca945b2964a478ccf0eee06741f58f0b02e60f2c1e6802f0052149408c829d19ae0e1ca4f8adb017a1984125959d0dd228b447086c7014e195c69185770b4a49244a08c411199169611185a4945b14f40b99273145916962d28a969a7732bc8c5820483af176c37480410cc2104c73196b703ad34ce6c7811a8aeb0f942e685748b4b2bdc2d28b168df30f042ed85370dd2046c37c45a5958a2b7c2d28afc9a03383c70884f095e734045794d29886615da691c0b92736452470b4a2d9e1600bc08c873b28ae28b268fc5c90baa2bfa2bac05f0bb500760cf92890512116c00e40c98a3e532c06485749a3b)))) (q (q (ReplayFast.packedGroup 6 0x34946cd8db1115e0a0440194a4849704cc111853d00020ff431e863f295e30bc12583ea84cb0acc1118767065e118c35a81330d8e34dc158805d04c90cbe111858d0c7a18fc1118c2f0566092c3b342b38266232411141338266479431e8223026618ec23391f2853318ec32082a3065d04ce1bd82230566118c14c81330ece0ddc00b94e123423d6ca728023098104ce14c82230b1a002c00083fd0ec60ef40ba83e71dd257045768291001e0f34a4f813314490f9e159863d0c76277a1dec299002d0dee14c8d80865f0ccc10142b3853236043158d7a8533088c29e83d70ece088c14c863b0c7a0934b6442a592be275415f898085330f5c2e182230b1a1cdc19c800b0c760a4400783c7079a2a1c54c8a2514621e945274291826216749a9426580020ff4363863b0d6a0abc583424b84461d8c005863d0bae2a3c23a970684471da4a3a91f1093d079671580010c7612ba0ecc0010c76339c6c986451bed060e3c88a7680bb00041fe86b50c82092ca05400b80160a9431d863d258e5b242c4400b854a088c02e85a903ca002c1e8882680170a94111800b00ba01d42d4405d8016088c152853d1c92514c27582a50446002c29e8e490e6e01740c185571659060e005807480bb0a9411181e50a7a040400586bd0e5e524c159826500b9002e11182a5001616a431e800103ca14f41fe86c50d6a12fc31d89df1a09002e1528223001650ccab083bd0021002e11182a50b1a14f435e872f2342002c02ecbeb08d5002e11182a502ea07942c6853d020209941978d05026e2bb41e8805d23421cdca6a81831a3e34f46838dd51b5e002c0ec426584460a940f2853d2342523c30884e10306347c6c0422383ca088c259829904ed088e00b822306f6361473e82a50b1a079435e878d15ea1af43c681310c7a18fc152858d185e118c36287370bda13dc027802501f60a44132837f1201099635a83c10eb60994a3d876686f70dec111c2a503ca118c9d641e5854a163411182a500020ff436286b503ca0f9c25d853d0f563d6c6c043e7854a088c1f387370e6a0794ae682a509fa1af43c68b6d1b090f9e00083fd022e14f41f341e5854a07943b3822308360df42d4441b844607943b3837d096d0f9e784945084470a942c683e7054a1af43c6822302610f9e0f29289095a07943b383e7002e0a942d692710c22184c1e9949f0cd10f9e1eb827683cb0a9435e81e50f1a04c42c6822389fa17b46c241e5854a1d8c92b82a508361414a6a853d04460f9c3348617054a003c3b1843d26be079406645a98a7a5182282c4b7054a00041fe86c50a7a04dc784805d28a236fa25bc2a500020ff436294930a7a33ec78495070cd1106e20d84ad8966281c1bdc37b1cf9106e152876324ae0a9400b84ad0bb21844309841b0cd112b615295070cd257049b980bd1af600a43e794bd03050a963b482a50ed21734256837d229d12be6b48d7319b22f4c6c444ad8ed212b41eb8266895b1cbc55b85cd02e61d94a3a84ab0202526434c42a5854a01fc24fd6fb0ec90a96b03876885231b14320863f032e26ba13bcd731a86069c68742679ae633640d58d42844733646c081ad1a8507fe08e89dc835f360c6a281af1ae907de1b7800c80270f6c00940cb80e201bcb5540138196004c31d863d0d2600141dc83bf00020ff466783cd07ae0f2c6188d390102099c306815681970f640fb80cb002618ec31e8693000a0efc00083fd0c82175c54b8ccf0c1a0f5c6e986691cfe53340ff8b068197032c0fbc005199e0f2c1dc82908197138400283b90026333c305819d0195004e1ed801283b74fec73682208027004c060c777199d004e002801306521bac33e80c10026333c3c58e610a0a272a060c0c10026333c1e6894302823984111924929ce5afa060c013000a0ee4194819d23be16d439d401387b200141dc801324e209dc33e8ccf0eee53340ed83d70f164f2cae885db018603042d4860900f64e1401481530a8e12bc0a0847f096a07dc466401387b212b4ab38ccf0eee09dc33e8013299a076c3c583cb093e1414504871719ea05043bb8005054a544c4a092490ada2b52256cccf0eee09dc00283b90959004e667867d04ee5334aa680c30182004c03d802914120f2c0a885d3028109de00283b904ee49c41eb83d9165648fc66781f70eee0f2c1e68a890f261be432684b7247919369fd8e6d253112de1a1926e84ef00141dc81db07ae0f645b98dfd071a06742da85b723be333c0fb86090f160d2c367890f0a9239fc326932c83b71b0c36586bb000a19f40ed85052ba209dc19484b70dd714dc39d44b78d9a1b2c35d8657096d09de33e81db000a333c36186bb0d96537c36683b907ae0f344fb827685a71b0c36586bb13a5076e66780050d96076c4a183290d861aec1dc8bd91cc21cec29b82230282492416984e12d7d076e00283b9199e1bac93886cb07960f5c1ec83cd0f26076a13bce6d04ed1e4e00293d929de056433f885b0c5a176c688804c83b749c491f8b2b03ee2a2493781db247a0d0c37ccab901991bae36186bb17b20e3234ececf08961104832467d877e0012314c733024657da30dc77922a108a638b82288ba718ac92445a5805600bc3f480dc8aeb383c1558e1110460802257c4af1aa112d67ee8ed7037e3e42259ccd91ae606c46874497a8c2) (ReplayFast.packedGroup 6 0xa961d787bb075e097c152875504221bec42d881d230a49f433142a5ad6e244202ad6b7009e01441ec83cd07960f8416d88bf05f60a9402a825f057e590c492884b2b0e207c97889a50c1620fc4da405585f65adc02a804f00a2247c4aa883f12a624bc47c895127e6253a45fd6b7079a0f2c16d82a5115f0f2c3ce80cc9123460c9169322910f046c6034877a4a219b2436c76f16cd216e91d83ea908f147c2f6482b801e4c4a358c25f225e211c358475f989a1e74625465f8b8e197a04dc09b0ebe0392411c3cd0f75200e1e58a388fff496471193e68f771eec51247eb8e7214dc19b47e9a7f62a9a1a7d131069e2c623ecc6f3117d1f565b2800f16d11f1e1d683ab144d0ffe13589e685670acc1ff47c39e863ab40e18f2084fb25b452a827d184d1edea2084ef0e0a30ba2fec84307d50d3e2fe834e8f630ea45e545fd8bfa180c64047a5aa1619ca3c9c69506b90b06067881f10fe3fc438b82c08f0b07943b4475f813a10923a9c18718cd0b96ac8835685af08ec172836a8497092c3af9580841f083c16b863e8e7704748bb84cf0b251cde3c78a828e6b0e641f5401da512495c129801c8c37061c0c68ae08003000430d42d180020b42314c0010c511cbe0008d3a85a7000416946f78002240a02fc00100bd1bc60008cf88dd7000466046cf80022362365c00117751b1e000886c8d8b000458946bd80022d4235ac00127c11a660008d20894b0004252426d800209b2349c00112b519f600094008cf70004730428f80020a3a327c0010c9d19b6000950c8cd30004ab746578002373a14ac00105290a4e00082928c9b0004701464580023352320c0012bd118fe0008b548c7b00044a1463b80022242318c00113c517e600087b08bdb000489f40a78002029a131c00104c5175e00093448ba70004a0e45cd8002591a2e4c0012b1916a600091668b3f00048d244d38002134a2c8c00127a915be00094d88ad7000432b455980024aa22a7c00129bd135e00084d68a5300049324505800253ba27ec001270d0c8e000832289d700042b744b780025082259c00127ad12be0009402895b00049ec449f80024f9224bc0012795124e0009390891b00049cc44898002441223ac00111b5046e000811a88d700042b5443d80022392212c0010d9d106e000873a87cf4ad459443d18002147c3bd9257033e05b43db43bd84be1ac21bdca1d25a228da1bbc6f10dee32fa1b2c1bd162d0d862cf8784851700041454357805a00cc24288ee869f32ac2fb8c96869b1204ad4433b87724ada065c72b01950a461488cac865f56cc35242ad876e0ab2165c25f04b22a92159c9f3141e0ea450542ad875e2a92150c1290ffd0a663cc8a7e852330dc64c8c09259a2eba13ec18715c509de000817325221cea133c0010ef64aa493242659c8e3e642478f9484973b8483a422399720fd210dcbf117920d9463e4213800216bc3274203854255b20f2c0010699007600e925683b3048c24441b786ae54fa0c9d2970cd9035e05c80d6828b187c0c941318e0e086a06dc5e70ab103463cb852881971d4c443405d82462e6200bc5c90289002e38180d08003032c06d817922fa017406581b7002e036c005800107fa1b1439a8f091eb616e420f8a590c1212340ec8130836f01741118e27001618ec31e957481970174005863d036e014c02a80cb1b025c1c4ea85d5122106de02e800107fa06dc774800b044636240f2945304063924a3542038016088c6c4946b00020ff41118d8903ca01740db8ee90532521c00580db1e12266402294532342080c31d85c91939079602e8016836f01741018213002e002c00083fd0d8a1cd4397863b0496336424981e50b92125c0db8d7300260ccc2dc9487189d092e02e945323423d6a109c2231b11080e02e8d8083cb25ac0058a5e83b3002c12540db8c6201760ec80db00b9076602e81d90016032c02a805300a21cd431e9127156a153cb8389aa83b3080c02e802103b21ed40f2420380ba002c48c879b1229079602e800b0026099c2d6924683b3002c02e80cb0406004ca3a853d04c9017602e86bd0f1a002cb5e813080bb01741f082ad03b20174005827d05221cdc31d8641000a084c19a87eb04ce10940f2421387ba01720ecc2130406002c002827d0522017439b863b0c8209dc13387eb03b10ab610982038016080a148c3d900b9084e02e83e100ba002c1e896f128e90796109853d0e6a16b49388613078619ea02ec05d03ca05c48be822300ba079429e800b0bae17e213bd45315a23af20f2c29100ba14f436386b504460faca4b82ad28ea24140f24203a8d6362202ec2910b9a09f4005863b0c7a1a4c13b805d0a32388202ec7370c76190402e820284fb0a44132427780161b1c39b86b506760ab4002946b1b8e37dc6cd859104fa282a132c00b04ca09dc2128cce8523002c009826580162034960424b8f2227c2111c00b2df1017602e833683b30f7419a4133875a0b2a06dc06d00d6073a005c1330016036c3b341338ed2002e1ef800a81b7570406d800b80160d841ee800b82660fac1be822302f6099400083fd00163c24774810102661ad4363872f291a0ab47a58017001704cc1f581330d8e1ad4132824b09560ac4111848b00161cdc31d8763069e017458181d90a7a0cec159871305220f1c53742b399e2)) (q (ReplayFast.packedGroup 6 0x50490a9293007e4c4a0a5c97b05b628ec5e8944704064c4c0078abb161a2aac0a58b16840716644fc41e1855a0a9a05fc78b00be007c00d807305f601541ee83d9079a0f2c1e3877705b602fc099820d15762bdc577825f0e021d5c0f0820304aa48c4aa28b0d040e5674339845b07f210d2101cac515de1c043bb8769162e18441d488910a420afc1038db90f4a2c320f0c20d15760b6c101861102821d9c949931308ea2c5c128898d06060c0455583ad057e2c343398a652a163b24016853d03320782106c00f02931da40a04133803e0f7492b8140817f0f7490a801f028101c603882bf157a1e6c55f4071961e1e6c588405f80aa0f341ee801b00e6007c0a094c705f60b6c90a92932bba1da44c6800f162e2aac55d8afd075a0afc2e38b0d026629943a18b04803f01cc00d805507ba0f641e683cb078e0f843c3805f24ae485494981570ed202fc6cc801f131a003c59b807104c257742ee8149041a1f545af85170b8e476a106c2fb075a083441f8c80841b4bcc42483ad05f6050c38d8fbd0c5604ca0a4c2fb16ee32545d58ca917ae1d5c0a1851712d101c616d820d0c2225ec3c686472b0e1bb403887c7075a0522106cb3705f60b6c106821b02fe0e4c425881900e20eb43709587050e16b40f190550c560a0a038cb5700e22c9210dc22321fa2e9c0a18f9319fa0e52106cc791756082644c8a98829301c48bd8c7510960844b44407184be566c8bd406f8d8216ac3c6405f879a258c1f083c707960f641ee801b00e6092c02f867905b6531c03882fb04be4c944258849103e47ec9788149041208341088c750e0619bc161806e841b0bec16d8071264a21248fd825f1096207c9788209031e06747ec420998fa1d2c103820304360d120a4c5c305f64c94425881f109a1fdc44e818f0bca47143539183033a3f741a181c680e30bec5d18c6f04be4bc4331881a80bf092c4b1801b00e60bec1e684070e12017c5d18c85195a58bc35187572b2645ec42491fb25ee01c4651841712f61774b43407185f64bb497b82070ce6328a02fc05f080e258c00d807305f60f341f082db031e01c45cf8c99264a212c40f8149001e32520a4c7090702272c26c8c950dea57fc8c192e7192101c60c782fb028617dc28b850f0fe2071a02fc5c30496258c1e683cb078e017c65685e50521017e2e1824b12c6006c03982fb079a0b6c02f85810b0e16145cf89b1135a321412f85e5264a476c425884d0a36147440f889d238a1a9c23991831aba0824106914280bf101c384824b12c6006c03982fb07b20f341e383e10eee1bc45cf8c85264a213444e85c50ebe017c0ce8a7700e214f40a446f180e61d2c125896300360bec1e681430bd61bc45d1818f102a145c28788828de301cc0a1874b080e1c24125896300360bec1e683cb05b61bc428a85170d46157420b8f1719461bec10892f72a82460a351c0730496258c00d82fb0d451bc600d807302861d2c125896305f6156c351c8830cc7441cac98b3c880f0f841e383cb079a092c8c88611033a19240ab92dd0106511c4fc424b87b2006c039896304961774304860b07960f8416d86a30de205fc87e84070cc51bc612f82fb167a212c426881f0fee4bc488a8c628d470f344b18679928e2eaa331cc6314da050c0028185036e3df2203c25f11324bc4530882123aa4baa125c4072bba0f2c77d850912f60f741f089f90cc6092c6228d788cc74b74a5b95ea880f0f34aee919085671a2c159424bab02092c3ae84072b2d0a6614c8a7c899b1d5c4c243618f3628621a4c4ad24010bce1ee925680e722bc00d83dd079a0f2c16d80cd00e62e2c56c825f06922fe412f82f317e22ecc978964b1fe10d2637a95dd17e2033c97888210f5e47544688bb30bde1334351927d0e310a960c785fb08e25a5a039c3cb0df1006e1e583c700362f9c3ce8be480df51244e5401b87ba0f641e683c707c201bc00d8073054a0d248c8836104cb495c132436195be2e345a38bbd182a0ecc0678ed88693531c130860b0bba09945a38c1b177a4b9461183b30dc21d5c3a285170b8e0d82152c06f07ba0f1c61982a505e7531c13242a5878e0f841e6807318662e3c5708bd12322511c60b80cf09fe3b7a039c06f00aa0f740394265801e1da2039c7670ed2119c90a898c803701bc02a83dd07c24c4c3b38467003648543a0401b80de0f743b39313079a09444ed936f0cea1ddc24f83d9078e0f8416d8265066e006c17a8a65185a0a940078adf171a01cc60d42a5a98e0a9442282ca854b22e43d782cb04220a92132d31324ae0992165cb8f0f3a2e32161c97b0e0636f2152c6fb0586216c12c82cb019e2d0a132c00f0a7e2b7c60d853d0972050c1328c1084871e6c528406f92c601ba101c2430fd101c61ec83e107ca001c378805f040501be1e38c37078e1e7c6194055878e26441ee83d9079a0f2c1f0805500de26041d7890880df5adc03882db054a0d241d483ad075e1eec12f806f13a2259c4a28a970fe623ec98289c480df0d24035806f00e20bcc3f986630f322592331c053260a1e644e789c3042219e4818434993aa257c12f82fb0eaa084437d885b103a206c8fd910706922cf44988053009e198a152c2fb2d6e014c02782a513aa24c44af875504221bec12f885b103a206c8fd910706922cf4331c1bf1da5) (q (ReplayFast.packedGroup 6 0x18e431a806302de016431b86331012201c409883b0b7e100c1b58ddf089a1d642b495391be9016e668823100b5019609085632abd018e10b805b9b420d6420d40599ae2019403186370c66047402c82831a5a05740af8d191b92053c40288610d8d016608e80591b92058c0af8d19186234b202ccd4f00b234640ae8d2d02ca37a408e8cd10691016608e806519a218dc31a872910ca01646968e8f291e1534192842309d6377a02cc05b00b2019403186390c6e18cc0b081111bd2202c0a087fb100a1e84430808f011a33dc6729507091610041a9480b99a21dae08d8f0a8e53019403186370c661ff44098141291e34b4363c161080637a41a9c53f1bb1050631c86330281047603186390c6a18cc19f811d1bd205940b081671a3234b46e483531b42085c40487fd291e0506188833102811166047808d19ee12cc672414f8c7218ccb2f88ab029d047608e8d2d02ba34640ad8cd10d8d053e188814183da364208ec33f00b6016403186390c6e18d40a08cf7029e042c08e81151a9e346404781630f4637244048353042e36820a7c33f00ca018c66886390c6e18d4a0f93d10a9a377c211886b101e085c0a7414180ca018c66886370c6a03dc0a0941f27a215346ef842310d6203c394814f9b420d4c1ac8dc9014e058c68c414180ca018c0ad86390c6e18d40188029029e324c08a80df056e346426181631b920d4c6d08215102221642108ddf08b2050444547298c7218d410a8217056e0cfc06e802924010ca6194852888fb266c23e46978e5632cc2a2440d830a2eda133c77b0a3e1634429929b0fd21564133948f1e16104c20680811a521a5c3b546d7832e008204ec09d0b8112562ce880b0e521b5c2458777101a0a443b48815079a0e143dd8529083a0ff440d85c3092a21c428d887925d5206e3b4848b0a120f7c4e54815901a13461489312883b152c2a385210bb5032e26881430c021074065480b8f3a29b2394c48b14ad0a9e29387770cfa0a9a393c1b321291c8e539879d14ed14be29780348e3b11c42fd818f2b7a1c9c38e87230e5256623ecc77308e21f623d3c7a72941169e2fb85a68fe75a9c96847e98a4a0c3420d47d799c243a2266ca2b099a292a3eac1870b9e16820d3c1a720ad1abe05b86ae8f9b1394217812905591f1e27e89dc85d31c3417446bb8e0a59e2241c26b09061092219c46d05550066219801889131b0c35d80fb09111f163bc953329fa1eac290841b01420082013d0fd032e009c01047c38bb211ec4058aad0f311efe28f925704ee214a28dca050f3a2802010c0210a35143e010850e87ff00841ff42e580420b921abc02106ad1ed601089bc8e9300843a447a58042334a058c02101611a8601086a08f3300844d0477f8042252a260c02109810dfe010837e81c30084070475d80423aa23adc02113c91d2e0108cea8c8b00843224631804218c23a0c021111107a601081e88e570084aa54239804208e2392c0211711102601084088e4300844e3471b80422702385c021137d1be601089b88de300844db46e18042532229cc0210a711abe01089a88d4f00844d346a38042268a33cc021133d15ae010899c8aaf00844c4454f8042261a043c02112fd01b6010897880d700848b24035804200d2029c021010d0146010875a809f28347cd402388ea176a010c0210f8a24b2010c825078e2094b5b854f004600840cc804f00da01ac0e780510796006c1e6847f0ad6155c0c2805305763b1a331c4df05a1191e80d8717200917161ef87688b0f0f6c5dc4585814e0cda2abc02300420664036806b039e155c0294581878e0662029c053009e01447c68ed3037e3f622b5c9590f3a257a02ac14300a9155e6168971042225322a7c9190f3a244a28ec755164d146e09187d70331091e39c873103ee0dbc33d8338843b59cc58b4019a65e119c8d382470e0a56ec28f962502de021c00c84ef01b222f200cc51f2c4a05bc99791a7048e087400c870b0691143e4db841a899b33a425b43a598662f6c1d28b76894f1b94aaa4473a5d621ec8838b3c888b258c5ef440785f61d4466443f9831e145c17d84cd0efe11121f3c5571c190e4e0cb8ace868b1ad41a441e583ca495a021c54f00850b6e07b801485870264ac342ad8c9218f43e142a7895a4ac2148c58d001d087e1dc82ff1659087610f821c850f17741e88af4850704749584255865615aa129c16b04a330c4a9b81508497119403d8881155a345426f8424846f1ed49d68223805232c210dc3290835083627087be8407119460541e183664de4439418d894e57d20a5c4d917dd052601993748283094c4b740c982860322099c7cd0e41032617b8838817f08c499d4017831a005c51f87250e56227454586af0d4e5802039c751147e227454586af0d4e213c531403f8eaa00fa038c3e71275017e386870722e101567de8e4b1f8100fe37d8211230d007e7e790d70686429200dc01f07b20f341e383e100be02fc01f801b17a2511c11b887c803700fc05f83cd00be007c00d83dd07b20f8417881330292003cb618abb162e2b1443e822f0f0224ca01fc0bf12f6017c00f807300360f741e683cb078e1ddc01f9257096e0c0c02a82f105de01c40a880c880e3163c09c8c0080ab0b6c03881e11e9d00fe05f805f003e01cc00d805507ba0f341f0814b05e2) (ReplayFast.packedGroup 6 0x2d1c1db8c32811305440ab852b023e17b2035c06b1ac1016e044805b096601ae3bd87770ef2015e13e80570f1e01f202bc05700d5022602d8d610965016e044899707ae02244cb808f0026016c3b4408f81120e0402dc0891b06265c33d805a811b11aca5a408b89c618fc24484d681130b6c02d407d8ea658cc611406b8c362bfa02dc38d00b60f6c5e18c530356390a02dcf2b1cba04a405281b117860f6c1c6405981fa5402024c0872b890026225800880771984024841300b21cc42a384670eee1afc01d85d90dca50d423b869b295e165c03480532bb203d430984f280b3016c02c808300f619843728413286a1a6c1bf921480b7016403d8083009200ec2ec86e5082650d4330849d195e2d3c02d802b0d3644e4a5785972bb22bd412582c91e0607a449d4059809200ec2ec86e5082650d4330849d00d25764a6680592b562d3c02d802b227209c4a57953d0c2613ba033c37b1541016620986e50cc250d403495d9299a127423b81f500ce016420986e50cc250d403495d90092014c05a80b10ec6129a034c4650a0e014a033c6e5082650d4aec8067114a1b82033c4130dca5764a66866108ee019c02cc45b00b1019e20986e52bb212740fa943500a65bd405a806d00cb19041f5404980761b9420994350cc20124232850700a604e40b880650ef60f041598d7480cb127433084650dca104ca1a850700a604e402d943d156232bc0b8816900d6176423b86f709ae12dc125870d15ea4dbc1f583c10e6a1924569405b88ee1ddc38486f68093104c24e86e5286a576402489e90cc2016c07f80fd06620ccc1f5405ba99a11dcb7994ff00b31a3c2788709199d012603d8139170a44e201dc6e5082650d43308477097e46e4080913908ca5bcc015869b0b2e554409c854a801b01946ec805b00d2346403e8de900ce35c40468ded001a33940c6810b1a9d003603e8de900d234640468ded00b635c40828067001a34b4086803b0092016431c86370c6a06cc39387a70fa20224045886319ee09ec07680de811b016c6b880651bb2117425192be80fb016c6988d7080d335c4a81805a80cf153402d80651bb200340338d2c8077016c0328dd9007200ec01b8d191b22339427a8d7080cf15442a98def0296377a02dcd7100ca37640348de908be378c0068d2d0092016431c863702f202ec6a7811100b6339401b808d0f421f440338cf701ee014c03e93771a31019e0068d2d022206fc033407d8c6e18e40068d2d0176353c088805b19ca00dc024808d0f4620246f180f100ca37640348de908be016403e822b0f6603542288df480b701a46f480651bb2016c0328dd900d237a429d8ded001a34b405d8d4f0222378c02480590c7218dc01c81a90f4e02240478cf702161534087861d1bdd043e0328dd90a7603f427683cd01b9042e0068d2d0092016431c81a9022200e431b87a7011e33dc09787d110c6022431a934d1bde57bc15a80ed8986109c6ef40bb80d237a40bc810f00d237a40328dd90a7637b40068d2d0a7e3464086817908be378c02480590c7218d407881b303c204bc67b87d101ee50b44038053056e08ac10a94a31b4211445548df480d318b46f1406781da01946ec800d1a5a012402c86390c6e1e8c03387df098613140a38ddf0a9a2fba033c6390c6e48e2032c6370c6601940338acb1bd1019e03286370c66100c05d8de308c635c40bc810500a608ac0338d19089a11040348df51bbe20243d294ff0ffa372408a8d908177019431b86331b4d019e03286370c66019c5998df480cf019431b86330806119c0ba86390c66019c22484411bc6377c29c8db51ae201a4082880900a653fc3fe8d9103da07ac188827904fe02ec672406580ca35c206ac00d1a5a18e431a81750472302c6e48ca71b41019642f880f00ca01a60068d2d0c6a112c224844d088237a46f18df51bbe05e408282030f4a53fc6d08dc9045a3642032c8610fb6215c431803d001a34b402486390c6e18d40328d19021a42543d0808901aa353c0348ce5011633dc90580f7098610846ef94b104f637bc6f186210c8637a2034c06510c21f6c0068d2d1a32425431b803d10ae012431c810d0f42224c06a8d4f00b2334425990ff19ee11b40bb8dc9062e364414d8db5047603ac03440d59a320034668817f034a023c67288a919ed019642b803d001a34b40248cd10c7218dc032810b022e1e8422c8d4e80cb00f44309439001a34b40248059002a03540738db500d208ec11a8dc906623642006cd71001a4484958811f00c9043e2368ce480cb3344295841a80c702440c0405b8a7e3462006c35106b6368402d8de9067e18e431a8dc90462085c4048813001a01946ec400d867e37241ad8da1046218e431a821710121f4c403883b00b637a4408886f00c637d40068d19264e1ff408a8d91023a19449ba802f005609349c1804b00b204ac097810f0282353a095d37500665344328802f005609349c180390c7218dc319812b0f4605046a793c921fa062c0c48c20828311d40cd411d80b20da43ac937e822b18e4319831703d900366e4835b1b4208c4668811502d204746ec813b04aa003208ec33f0c7218d41ad8da1042e2024409805b1bd2019631b86331595018e31a86330ec208fc229868280b7334402d85330d69016e1a88dc91bb2019402d833f19a2))))) (q (q (q (ReplayFast.packedGroup 6 0xe7e17d8517224a169c28b95f8872b07040e18ec48723123451141b7a9aa4ca40db417b82f61d8ca9c43838ac619f2033c0670bb50dfe26985b108490dee95884cf07d50dce56f80cf18290a063e584ab13e903be077828105bd0d6e12d80692365010e386804284eb55f40d8957a84e71b3413a82730eb50c662c688530c7a4c6a105c55905ca143a0a4c14929a1080657d8717125107e65ad8c48838b3b340e28f88810b021485940df8fae3db40d98e9e817b1acc4f740859d0a06cc7a94059ad8a422c18c90cc805b0d6c2e2835b049e03f4134877b00b255e41d086cb06e602f401680df010a082c0fc82008417021413483a12a461b9c100c415098d037e12780fd06e602f4016835b04d201641d083c3061a4ac435095790ef61b2c39083df078e0f14a4f93c901be548c37384c70e3e04b4a37882916da082a06fc0fd017a00b439c820106f6037c34b437ba9a2131a1b9c35b04d201641d095790ef61b2c39c9423049d0166963824f01fa09a4a7c83df2bea0d6c02c833b06e600bc0928d0b0401082e10585bd152d0dce12780fd01262c8c0cd435b8a32093a1a9c605069d093e1e38ccf06b6093c1be857506a654721adc2690786333c62882ab07d6495c1e2912102164fec1ad836981a20d865c98c9686b70fac45292bf01fe0b242f58143003e3f0c728862d0c5606c47e98fd50a7a3c7a1a9c721064b0e7423a41a79b0e3fac0d382ac856b0ad463585df18c10ad62f385e11901035608b8011129102ce06a80b3064a184c4298cce816715c423a87770a9605e48be88a5258e1cac25c83e10ae23d6c1e3819d1d4a55c438b80b3096e107c1ed91188167067453783db016503562a5817922fa2294963872b09720f842b882b50eee1e341e383db07be1b0470785850f56067406a42b58a9605e48be88a5258e1cac25c864301ee0f841928f5b056a13bc9c48ccf10a62bd42a488cf185638942928f0326e215aa192c57108e90ad625c8f5b026643bc86284910e2e24dc14cc79118ad0a2e7de87171f55096e33084130dca46cc25f84652755079e0f3824386a6286a102c5210ef21b943ff41e784860b24033829904b60c948f788b304fa146c2908efb0c162a1c0f3835b121e2abc69f8e7f06e64a7c15a8499040a2a3c14583ef05660f04849435b864a47bc4598a8704fa146c77d860b21fa05fc29081292866523c476927b17fe293c5f7828b05690c968f788b31df6182c87e800f121e49ec5ff91552cbe2fbc94f95a7155a2a14313425b853209f403391ef1df6182c87e817f08f61de43e18475004e0bd478e82b304b6003c48791550d962ab44e4425b950e293c12d839122461b7214cc5210a36019c8f78efb0c1643f40bf85dd095e0a6423a8ce90e46096c5208a691806033c07687ba856b29045348a73150e4a7c24c8143151e0fbc7e54299a1fa019c8f78521095e46bc28d8efb0c16003c92c927b17fe2fbc3cf829914ea4a7c24c8a6b14862a4454281431f950a6603391ef1055090e1218a8084b350f411f4243853229f45408737150229f4509806705221da43b2867505221ddc1e69313070a1eec13e85290766152c40b841314f5019e2ec806715021e7453e421f8a621da2033c2590486019c3bd892306fa0ee490d821f0fd61a62033c32504fa1d141218773056a170c12c806711c622541ad8a790a2e230c35587bd0786291a1adc2b504b2170c121832504fa287444680670f362a7c473882f0e8a1dec25b82f506162d3c546864b03ce0ff418f8129295d0d664658718864b0ad45508259878e090e15a85c304862a8412c87230a36177c28b8a531436096c8ed83cb1489096612182b515420964a638a6c84b3147c1218a531436096c15a8aa10b8611c412c83cb0a364bd452242599436294c15984af148a146c8e2888517ad090e12185c3064a0d4a121c243056a170c5078a5514921e6c52882590e461a9444e88eb25a209f44158a4e84b311c43bb8a0f0a9a147c2f684cd19d20ecc96883c111d2003443688228487096412185c304b20c941b0425984b20d4e3ce8a1684b30ad412c8353100629521a9c5c3051e0d4c3a183ad10a2238c44a91230cbe146a12cc28f0b8609641a9ca4d064b445c28d4259851e170c3a180ed0f76338c12c83ad13050ad63c382c8851f097401d4027804e11d2141c517167509f61c18a3084f711ec3cc859724b109565308495153108fe339951f0cdd08d6924862b07e908c611880eb0fc908c677780ef1c5d08b684e90af05763c02115c5310165085e2f98f8e842b0bec12f86fb042221148fb8839117206fcb2442038db607b6b4c851a83d714b41fd41e98a7a27e20f0c7031e2d06a659c839e831b11dc252418b811e0e5206fc08501bd010e2698042802f178c00b40738bc601ca0c4c0330d75060e29a86ce82830c9c0a0418188f24fda0b4c77b0fd1006600c941282cb03bc4ab41618cf638b20a7c28f0cd1052e043863082831ccc32b412f830629e2095c5950b2e014a08ecca918665a5463c411596c62f72085c7e1019902ee0478797017503fe07f810a821f25843c88797074904363cb879d198d042e58c879d163d03fe3c88797162d03c63ce8797187503b61e682c881bf1044a98865881ab1a2c9aa80b381662f0a05dd6f716960ebc5bf408f811e0ebc1d58b76811f) (ReplayFast.packedGroup 6 0x5c4201811b0d9619f40aa85890a6a190c29e80fd020a14fc25c8403083619ec08181610306040c07e8105060212e40768411021603fc05d80550f3a1e5c145817d193501561b08055053110463b1800f079a0334047929908221754b0c44119866315c58b8ad716ed03b60768ce905921eec007803f1531100e3bb87791eb601ac16443fd9f9a25747e343fb984630cc5a38bbd1852171c3f943f992c630ca14cc29918b10fd63c8879d007e30d21f6c69f17561e445d6438f878630ca0fcc5ef0be207e20f3c5c703cd0d4661982fb18090c760268bf312750c6e572905685f31de4297850e85c33c3421942c58b661c92161c3e50f8e383215fc7790a5a36e2140c77909fa06642d682c2847b08f4342409d91760394293809c846b340c5374215a5d25354993405980b20fb20d6cd45035a336a107cf7d035a391a035d1df00d5081623892d111d2238c8e3886c80b7016c924420396821e4459f41ed8bb208120c8c5f10bd6326a0becb1f028630320a3c35102da173208cc48f0ebd022e045820e8227046ca7a841a82230a041f240ebacfa2de2046c16f0cd900fe17c82b70712002c1ea400d909a050c2f5818527e1002e17c879d019a097c3ce82f912c6002c006808d104e19d41888b0d05f61e6c12f86fb107247448fb803f042221140af823b06da044445888b91076441c3d787c90fba1f9cb2182c5028e0ebc075931901b60642046c8270d0e2c1406686db0e860bec0f6400d811a1974006408d80160be43ce808d0df6097c15b83890ede0334493892b158a0bec10887550e8a0ea499193bf02320afc425884902be08ec40f88b526020b14422851d022603ac2aa8447242500364b1800b05f21e7412f808d019a2b1417d800d14ca1d141018b04801b1e7417c808d019a0bec0058ac50036258c5f6835f001a1d9434383df07ae2c143a1817c811b002c3ce8b0c801b258c00582f90f3a0adc3b1858d161a0d7c3bb876f2b3a0f5c10381dd019a2b1457b841b26220bec3a287570a2a003446a400b92c61ddc17c82b707120b841c285cd00161d8c10a8bed12f65674aea83df03ba2c7423a841b00664e9c298808d29da08d210ac2e112c6002c1be835f0f3a0be4066858d26224bfc17d825f2396581442488351919002e170835f0f3a0be406689630eca19d410a800b0636078c18e849d0d0e315436f85d112650c7600582e106be1d141d4879d05f2033417d9323109220bc18e812904be258c3b28675042a100c2ee83fb071e4a34650846116610e3e005874505c20d7c3ce82f9019a0bec4b18bed00360f7c1eb817c8017258c170837d0f3a0be406687650cea085420183850eee17340058bd507be0e3ca63860907ea2f321c7c5dd0f3a0be4066896304be0adc1c4842117962f340a18475009e2dacaa1819282fb097c1d4831b137649a40be81e3112e4eb415542e192c61da417083fd0bba1e7417c80cd07f219d410a82fb12c6097c1c784210846050c3ab841100162f545e695dd178e1c0406787f517f631da208c79d05f203344b183f905c219d410a83fd071e097c2ee842108461d5c0a1857d056e4c8c42491d70aba156c20b851503c23284aee841118e5108e64095dd08223182210c79d07f60b043d8438f85f21e7415b94c707ea1082170c3fd0bba1e7417c80cd05f6258c17090d90582495c39142e18eee0be44b1931306920ff42ee879d019a0fe433a821504be0adc1c48421071e5774640819d14fa006c0a1875705c20ebc03e873d0576300a210c6090aca15840f08ca0871f258c98983fd0bba0fe43ce82f9019a10446308a6902860ebc0c28b15071d104633a821505f6097c3808899019e29cc54781430eae31dc53287030d1a1fd410384172da50ff63ce82f9019a0fe433a821504c225ec1fe440392f61e7417c80cd04c20ff66398899151d0fe63b3896287eb1e7412f85e507f61e041d4871d178d0be61e583fd12c61e743c8825f07ea04543a282f9075220fc65583f90803276436f8c5904f7176413d43f592c64c3c17e879d0f220d841fa847519550fd61fe83f505910ff63ce879107962c621fdc5c711890fe6b4c82c887eb0ebc12f85cf1de10fbe38d847484b31274ad5825882e705cc90a43598de61f641ac428d896e184a141c79d19961e7c14183c7186d0a0e3cf8ccb07f21e7c1468c990506330c1fe8ccb16360f2c60482fb07dd0a363cf828319860ff41fa8ccb298e31f458d82a5195a1824aed95eb0a4e098c2d486b302fe30248b88cdf23ee195442a428387fa332c3cf897b079a0f2c5d78c0916360a0c64c94c70c1231f41528cac85070bec12f897b0bba1c0c3ab814307f632b499282830a2e212410391d7051a19ca1fdc1430eae1c0caee83fb18fa105c0678673040e31da1fecccb0f3e1bd41fc43f599961e7c1fa83cb18110fd63cf8ccb07ea0fe61e68bae87eb1e7c2228ccb16360be41fa8c990eae050c1f78cc312f61c0c2ee83f9040e19cc20b83fb195a4c9428b91d910910feeaee8bb118f90fe60a1875704be11141c493bf074e28ca1f7d2f7042a08441f7883687eb1e7c66594c718fa0a9465686092bd63bec0bf847318b50fbe3899688876f0ebc1a043ab8b9e061c8bc85a0873f0a6c4ed42c18bee1d5c3b783f90efa0e7a152c2c11096226c15242c184be0b021d2c3cd0595)) (q (ReplayFast.packedGroup 6 0x5e40e783c501ee03f401b807f22fa182c29080ed0dda2d3405981970b5a03bc963822707c203fc1f1807881df106c67f840b004101e60bf80cd22160a641b081430ff22eb403c82111f5103b60198481078605e40e783c501ee03f401b807f22fa13c446785ad01670f7c03f833b01530f6c13f403995e61b64079823b0a0200e48a68363040500e605483b1111d00de0c48169078e184c240847506160e4c01a403382f2073c07e80f7258e45f403f8037078e00e40198af501661c140b484f30d0211dc2ed8c2a816705e48be81cf01ee13bc452807f0872233c5a685da806703dc277938907c20f143bd808d07860f7c03f833b078e0e2407e8f570f6e510477d80332a6606241f986c301fe03b4a9882af0166181406692c307b60462059c3e1016616f2076ccff04265044aa840b38f3a064201cc039006e023e1e380fe807301fc01c85310165011e1ce841a807300dc0bc81cf01ee011c03f917d01fa0f1c01c808f2a1603b41ce877b083503b6615853b0bb6266c23e80ed07b60e82076c30b0305023e0238037078e00e43bd808d078605e40e780fd22fa01fc1f0919506b2042c1b081431ca23c7c0d28f8a808f00dc3bd8521008e1214a9983570a7607ac21d839d2a2d011e29080370ef6106c36b8678806f107c0bc81cf01fa03dc8be83e107be011c433819d2b221edc290950b006e1d9c00783cd07960f6c3c6929903c2383c0be808f0572181401f8b9681bf1f3c61e403782f2073c07b917d008e56440ce87b7006e00e64508aea806f011c52d8179039e03dcac8917d033a1edca858efb0a42477c433841f0eb203f4073807f07be03b412080370882106c1ed83d509fa1f1418782b7120e1f840d187170a760c4410081191d723a9c0b180ee806f01fc12080ff1a8e01fc1ef80371c8a39447538ea31d2a00e40ae84430476331486d40379a8e1d6403f83df006e0f6c1a9815f01be06c47b18f771ee6110c0b240df81be438c86790e70a76110c11d811922e50d4e78f81b11f85057e0af815d1ec509061f08f591d1a06c41ed90b481db011cac88179039e03dc8be819d0f6e542c29091df08ea0f6c076420198ca434a076c67d07c20f241aa80ed15261a7c15c40ed94de1e5c54a404782f2073c07e917d00fe0f841ef80470ef253f41ab96b11eae3bec046853b00de121c1f780ed0882228410040ed86a6033407f83db02321ed4537404782f2073c07e92c722fa01fc1f083df06b2011c3bb897b07960f34130808d044e01f406680ed1ff6403409fc3431f15011e1f0807f02f245f40e780fd06b2107c3ac80f701ce0f7c57a8c2b15f624a47188be9048214ec023808d193e01f407f8361202e3e2c09f8449028648221acc00f15ea08021a9c5ff084502ce29980b285732a4c78390e721c613145cd42918bb6143208ccfc321ce437c74f814302310a1e079811484ff4f2496383e10aea0f1c66783df0522495c143827f16721e5c961427f84fe2efa143c54f09da0a1c6154291878e0f7c69889d684ff0e2462e871701fe0d4c0de8bb884bf06f407f42318462021467680591d3a423cb428b6104fe0b7a11fc6cd2c19087607f80898eee2c5c1e682830112087412f8af9001e20ac564829116221c0c1e583c715b247fc5708b090eea08fc42487150a2a145c0f08db915fe1d94aee951e847f2c5c14183cd04be20ac56483cb078e2b8456c8abf047e590a148cb1705060f34044825f10562b240078713157e0f2c56c82f723a20d7c3b4425f8796097c58894c7162e0a0c1e680890e262afc56c8845083222dc8ea88b104be2c4431a94c708662c5c04487170e1e0f3455f86f50bba182457f877308e20ae4460425fa98e10cc58b8283079a022438b821d0e1e2afc37a87770e0625ec1e583c72bb617748ff8ae124962bfc584825f08e218cc460887b09960a4428f81e5082e15da11fc3a70a35022658b8283079a2afc04487650ece489c007835f15b208fc5889231078e2b8211fc7772b3a57544bd81dd08d5022658b828305220f1c58b828325f61da41c2808906be2b649898ac90cea0f3455f8ae104be48c4588868712f62c2431986d30e8e08fc57c860d127210cc57f84ff06b108fe58b82830ed20d7c97d8ad9079a2afc5709231162225ec381825f26262b2417b86f50a9a1d5caa28207047e577457f86ad0a3508fe30882bf047d11161e5873b2bd511063ce8797163d10ce578879d15dd109e57b85df15f908be117907888472c6464b860118f5045608a83958f3a1e5c5f1425584aa1c8a0e2c90d072a0712210cfe91dc6070c83c441184aa509c391421585fa0dd410a835c88071ba494e86af00690bee01a81370eb90956164854d06020c54007825505f60f343dd803f25f6291217dc2830629095618a879d079a146c18087bb05f657742f582fb04be29b412a80cf2d52300a17dc25f05f6100a18ac3151531100e54095931722237218ac823007e0c02186c3ff19790c066718a5285c3104c18a87410a850a2e23785a283cf050c2f596e5237d060e39c830d13d600d20becc95019a2c5c5d58c79019632fa0a4c1e71eb501562cb852100aa0b8491381490a91058618196a08197084437d80ca82ab30443ce8c12820703fc2f28caa81db2db400782b480ff190c03f81710b32015629e864301fa041429f84b90a6a) (q (ReplayFast.packedGroup 6 0x23c488380ff18661de418284b681ff0374666801b080e0ef4602826317b5037600d94c7078e30cc1e580cd003618244bb8bab162e082463c40bda98e31e2013c7050ce5006e54c80dd195202f46668c950bd21d3c0138bab0036301407f8c3311a62f6c17e847481ff0374654801b180a03e6182847481bb02f4666801b180a0f0c6198017153102f600d969a804f28bc00dcb17067e009c66683c70035009e01380f9192a02f406e8baa81f332543018757017a2eac9a388f1220e0cfc619835101662cf205ecc95067e0f146198351153206149e987f90fe21aa4a934027992a180c5ed82f7004e32fc1bb8a2911e647ec97b8bab078a30cc6478a98804f32545c18bdb05ee180c0a1875701fe2eac9a380f911ea23cc47888f70a2e20648fd91070fee32a48df8a992a3202f461981cb03ce2ddc9618027057a1b8c62b40bd8c061d5c9a388f1220e546461983bb017903fe5c18c9517b60bdc30181430eae1c1c07f8673082e04c41a3835f0206475ca02855c82072124479962318f2040c1e282e918664ffc5bb413194ce32d4383866f0cea20dc8fd921f11e64cacb118b7718f20ba408140ff97b60bdc10391bf1066441c1e28c332a322a6206ec0dd077202f207cc2f70c061dc40a18757067e4d1c47991fb23ae1c5497b855f196a19c465f40dd99522a6406e8bab192a10fc98f40dd995232540c389410e5902f605e817f0a9e0d9439040bd8dfe1fe2059c1851531006e64a8b17186603341a8801b2bba32a40c78b91079a2cf45d5401b80360f340be401b92f618441e680cd162e30cc5d58a992bba264a003c01b199e02cc00383d907ba037407c83c324ae02f207cc3dd07b2006c00380dd01f2333c1ea931305fe1dec05340f9a64e0cec1ea40dd8036333c00382ed05d604ac98940bd87aa06dc0fb821502c60dc2059c0070036333c989801b05de333c178812a80c702cc05e4007800e006c667400782ca0bcc00d83d907ba0f8408a82c9000e523c3e585f50262057c1e48156800f006c164816502ba03fc1ec83e11a2603e4166806301ba001c014817302750596179815d01fe006c1ec83dd07c2210c0bc95870c2616b4070943302c905e617991af299e4bea0b2c11505920f9c2fa416394ca1a520afc3dd053604c4a5583c9005e164c0ac415d87ba1da40ae82f105de04aa0aec15f02ba1e5c9618a9882bf006c0d4415d803606a43c78145a58609f41d98a1681ff006c07f413184920e7a08cd5fb25921d9a06dc2cb185a308c60a8c1b01b62f92087cba1001632a2081c1310856014490a805281fb2bd41e5815681df0f6c390402589660c6c01287ca81db03b429e80fd13f103b61ed807f804a0b6c29e80fd17e9009616d83a3096603b44cb8099022e06640cd807f004a497c1e985b921f214d407040ed85b60e8c07785fd229e03b44ff40ef81de03f692f821901e712a404540ef85b6320c16d84b3035639d43128e6e81db026408b858081bf1f2c12a408da84e023498b40bd81e230d205dd2571a6902ce3cb8791186502be3cb8b768113140c27f8c46810b09ec147860e807303fc08580391f3e11540c8879d06c101fe0a2822e80f3019c1c040598b1a333a02ac7e30205010e007969b0286325201cc0ff0216050c1b44037806609541e382c8806700cc01b8617078e107c01980370c2e0f2c1e68d350c2214841ef841b03ba003c066808d0bba05e40e780fd01ee4b1c8be807f07c200e416283db00aa010c13d80ab1d910156574805506e608b41d78089019e31e202ac2cb173a2eac55d8143075e3ef2021c7cf176e0614021805509f62e6a02ad17b109a1fdc8979653038d010e6218b95076e315a01cc41f006600dc30b83cb079a003c69a86110a420f7c20d81dd019a02340bc81cf01fa03dc8be807f07c2303c96b82bf004243f41ed80df15e601e42068c5c806f107c0198d35011a1d640bc81cf01fa03dc073917d00fe0f841ef80370166148401c833f0cfa010c9388055091609ec1678dad07820acc6c68c7f010a33b45b0823b24120dac1f8883d0f821f4c02c80af0366223c44940af9d6a38f47a480ae80b33dac02c889280ab010c01b8039083e02cc03f8521006649c42a495911a6a19f4305808d02f2073c07e80f701ce45f41ef8e0700aa2994467405580fe14842a48475060e0cfc240875907c20f7c278882926f61c148d183db244e015461c810f04620a1c6768b610c5608b434f8ba8808700e420f80b308ea14840198d350cfa182c01b808d02f2073c07e80f701ce45f403f84ed21fa14ec19f875907c20f7c1ed835515e635dc0838dd1177e31745b0871724120b5c14c84491d2d00e605985210066182c2408037083e34d4046875902f2073c07e80f701ce4b1c8be807f07c20f7c0768d7707b60f5415b82e926f602f4021826d01de13b487e853b1ba202ec1888b4903fa0a1c62e871700720a6205dcaf301762efc62e8b6104760db48fe82e281df5644010951081db02cc019860b090200dc20f8179039e45f41ef80f707aa4dec8a58766816700dc20f80331a6a02340bc81cf01fa03dc963917d00fe0f841ef8613033a0f6c1e5800f079a2bcc03e80cd0166076c0ee92d70456106a059c07914de062c0f883370df20c0c85680ab0522340203ccf8506863fd201bc033271e00cc69a808d0786) (ReplayFast.packedGroup 6 0x1a4c024871106061494256812680cb01642ec910f00620064330849d0dca126c23284ab012a0ad4368807300ca028c2e480df064e1b1498940a38eee02146c340658cc2119402c80950a2203ec3688a1100321764255849b0062127435f80a30a6205ec03240a38d8612740fa80b1033a028a039c66108ca016404a86d1155a00642ec84ab221e019c018849d03ea0934372869b29f6342c05887310036134c03980de812b0164330846509f21764887806700620064209849d0dca0a3c01d8705012a151c9d0817b01660c9c6ab8cce81670cdc3148110812b443c01d8705051e016433084f90bb2019c01886e50e62172403987eb0f4a0442039c01312f6333a02cc49d03ea198412684130dca01649f3854b0e6214940368467010e46cc25f8101012a04ac0298dd722b22ab202cc49d03ea198412681370272021c1ad40318062443c147849d03ea05a42ac808700b20cb410f825a80b312740fa803104ba0064330910f051e4e940b4874b0826021c2ac827b0dca1a8c04984bf0092019c3f585370f4a0ad4308807080631dec00c86610dca0164344803107ee199c2ac86a7084900c600c866108260ee40398031005204dc9ab817b0eb901ce372849d0826198400c910f03ea22cc02c83b905fe1dec04382730e9615ac21283a10e06024c2ac84bf00920d3c30c853700ce1fac3d28b2880b30bfc24e81f50cc20934209869b1bae119422d9357009209cc3a580932d19006600c877b00b20bfc25b405980321dec28f841300b252bc29482770b25016600c84130a3e01642a3948f0ef61984939816908364c6c041830b094e199c0a540598ef6147c24e8661049a104c372858b0b1e375c029816908360c2c2ab92770812052ca1880b90e0a59a4a08869107362b3a00cc0190097258c00b40198096006428f86610cea104c24e858d295e097413d929b291e2ff4089931b0bba1afc3648777221601640ce861509b2035c274913b002a34ac58c405984ba1274330824d03fa0a3c21b404b8a3e104c24e804b00b21a64a57405980b21274330824d08261a6c65d832b108e333a02cc04b093a07d4887851f0cc2093420986e5284a190434c81ed06064f9c6858409010e019c11992db016a3cb2025d10f0032104c37287770316012c6438cce80971ddc24e9137199e153424e8661049a104c3ac858d295e103c09c83310666014c6e68ddd1bd63694073803d02ce112c02580be8033006402c80c10b1a4c5a02cc0190eee1ccc24e8661049a104c02c943d199e52bc0a689e880b300643bb8059093a00643bc87770e66147c330824d08264a6c2a3948f17fa4c6c22d8073026a014c06b861480e7523c785813b06ba164c3354019882617e400c8073110e52ba039c49d0bf21984126851f083649dc184893f010e104c039854724e6523c041931b0d3610c4333830c80e717e424e8661049a147c20d9277061224fc04386e51bae1024135842500371c0c66740198a3e104c9f3864d2535005e54c8017180a00644a080b31952006c58b818700e630cc1e283c71756333451f8751113a1fdc8ba828b038e31e462b813d017a0d941338cce817b006c0cf8cce80e72a6458b80191952005c602801b071201cc66683cd1756531c08e4017803232a41e183cb1866005c6664019803202ce58b801b0be217bc05e8ccc8033006c05982630032181c63c8b1701aa2eac00d85d7018903561e480b3803600643038c7901ba333437e80cd225623d443f87790a4e02cc06c817f11e2441c61992cf16022ddc2038bab2b4a095c3ca8a9701aa315ca0784170b5a0c6206ac2e707461ba4b1582b101aa5644537832301261d7206cc0dd199a006c00c860718f22c5c0668751016605fc8ba88c68167006c00c860718f203746668b1701660d94998892108d22e041e180cd0ea21e2446340b381b22eac1e480b281b3006c0598263162e00643038c79018b30cc54c8a6f068102ce06e8ccd003600643038c790dfa033489588f1220e1e5454b8c3301664b3c00d942714dd02ce58b80b31865006606e8ccd162e006c293801918f21bf406c80cd0ea244ac47a88f310fe47ec07f85c10d9a1b0423d8aa318ae2e0480d837925d603140df8bab000e0f1416c83512c8903fe06e8ccd003231e437e80d9019a44ac478910702fe03fc5d5810318661e5458092cf152e2ddc00d83a30a4e1de41728a6f041613f404982e703f6100c5668be08207231c07fc17f01b2037466680cd0ea2006463c9175162d03661c7801b04c62f6c58b801918f20f245d580cf0a4e03642e0817f0d6103663bc86b90d8211ec551809b17023c4200cc0dd199a006c2939111003205fc65f8103186628a4478910701b2098c5ed8a6f12f9036606e8ccd0036149c00c8cbf162e040c6198a2911ee1fdc478910711ea22d407f8bab0e1a44440bf84810ef203343ca8b01152e2ddc2c88a7118ae139c09884f3069a031406c8417085204b40e6866506860144100413180362c2c8bb819e820703fc5d5870d01ba333400d852700320ddc888817f09022c5c3bc81970206033489588f70fee072406284f7085a008425b410381fe0f3c5d540ff8206006c888817f01ba33342938019197e1d349a388f1220e03fc61988f5116a033428e8417115a174a081c01b222205fc06e8ccd0a4e006465f874d268e)))) (q (q (ReplayFast.packedGroup 6 0xc600b801b0092002c00683cb019a0b041fc401b8032306c0068017007e0f345ce4019801a1ddc024800b0b36005ca6383cd12c60f2c2c69257262612dc1ef83d7028e017460780e514de344a006c0170016006400685cf11ad006600b801b00320ebc46b401b802e006c0188059002e235c024800b0b360f0c06681870f060d3c1b0814324ea51da029d28501390146292816080971ccc1944019803630d2006c01b1536014c00d80490016166c00b818700aa003464b86130faa0eac44f87450e861fbc5ee8cb7037206ec00c8129014a03ac2ed83bf0fad003600d801729d20124005859b00aa061c029805100b2495c944858d019a04541af86750e8a15e42e582f7009623a4a06800c80a7006c00b86df0db60032025d29b24a6170c1504049811e2b7c00b8791163200fc98a400d98b2006465b400b80960184290800d0016014c1e380490b7606f433c847480930184192800a801b023c005c00b00c6012419f8061079a5774029800d183630541658757028611d438080cf0196077461687030ce6105c3fa400d802e00fc024800b00c60f340298017001a2e72005c063079a005c56f800b1575018e031804900a6005c00d8c971632003612a800d2639018600b879119560f1c032405380a60f1c030405380a60184032cc23079a043a030c053003632aa02cd4e913fe495a029c04900c2014c00b94e900b2014c032825f10a501960b485270ab21634a0340618092019400d806108ea0bd402980590c0e005c58c8c5918f630d42008a9b0baa0ebc0c292b90fda212c094887519de52ba032c0610ef217643df406180a6018202cc053002e53a419f805922221cec0cf4061a9d2005a02cc053002e01642c694e880b3014c00b8059033e53a202cc33f00a6005c61894e91df634743b240538056012a028d30f29d101260248bf7002e0f2c9834049819a0f2c1e480f9002e0fd41f64041800e0faa01dc00700e900c600b92fd153500ae1e395dd088a149c304893912f615ec172865a80371e4400b40198dca127433084130032010401d802b03e601242ec82b500361494291806d010e0ffc05b84bb08ca28443688c510776014a00dc03b0032010401580490bb20ad424e81f30062198412684130dca151c00d825d02564e9405c818100a202ac96d943101f6014c0b48575006a193c856405384aa0674308893a80a300ac24e8661049a104c0208547003604ac05c825d009200640bd803b0bb20ad40f986c9010e12b427e816900c2095489b861100fa03345f4813f1ff5006e01d80410056012433084130a8e006423393a1093a375c2ec82b503e600c4029801b00a1014e3648087094213f40b48255000a24ea028c03b0056198400c9539155a104c24e80c10d79012624e81f30e824f9a015c6610cea0064018803b0092014423d8065056a1b04364849d049a07f40158caf0082104c37280530a96119c6eb812b00b25334a1d9525142a01a47818611085d01a6034801680b307f400b84b914221b4407d8a1500b201a61218a6914fa052410287ba80b33c0c1c64053856a00bc033849725860dfc308858712750146024849d0cc2093401881fd005e00ac01d8041003219d420986e504b6170c2ec8067056a3c0c3088051081e014ca669525227201ec0a9864915ee10cc57e832f1619014e25d86d11275014637284a704e2119448e40498076006401884130dca321c051403b809211dc018849d0cc20934028803b0e0a0212028c019009222cc23b8041093a198412686e503e60144041869b0e0a167c12a8053052a120c14980b127423cb2029c7310e660162028c49d03e6198412684130dca54e403480b1016e5762024c49d0cc2093420986e5081e0a3c024921500f60142024c05300d202e4aec4041808201cc147849d0cc2093406b812b009208e43b440738082198424e824d00921a6c3828019116611dc01880850b3e0674039408581821cba039c031291e0104330849d049a012434d8705003222cc23b80d70b3e014c537825502ea05c400282e100fa14dc02c81410636109c80a4059a282333a024c0310cc2020c34780c10a51010601880190cc2016445980410092116c15a80948093198424e824d00b21a6c02081f3003222cc0188413056a021404380730cce04ec3228aad14de095402486bd000a0a8c6f9404180320164018849d0cc20934020869b0147333c381825880831274330824d0062010202cc01904f60ad400c866104ba4e9413d803100b202560398085822e046c0b4877704aa183c03e8d6480e712740f984130efe3424024406580ca005a02cc031002e0514018866104f6097400c8675002e0164032cbcb179a2f545e3832f0b9e09f202cc059093a198413d825d0032078c00b8745025219d43b783c7221618d41b083c302160bdc18f8831105a22d43de88df0a2e31aa02cc031002e016450f83a9075a2cd202cc49d0cc20934018827b00320f044f4817502e22ab43088bf48063006424e910f006201642ec818b00ca14dc19986990eee333c1478085056a37ca032d10f00ca0a3c025406580960064330825d274a01cc00c910f00ca1ddc04281ee80e700c402c85d900ca01cc24e81f50cc2093420980950a8e06041918641025602d417d4095881e016424e81f500da14c405a874880e712740fa84130dca) (q (ReplayFast.packedGroup 6 0x64004803f003612cc32483d70506127c3b4401b803600640f7401b8016019400c80530012015400d801d0966139422b877715ea0a24141401d807e0194004801900a6006c024800b00aa1924a4783d7003a10ba024cf5b2a0e108200dc4ab0bb5006600485dd00060f0414f806500aa00fc00c948f0036016c3bb804880b70a7c01f8043009312cc47e800a8087004c2ee803f0e621de469a86150b1a15dc2748d2a80370064a4785dd00060154009800907820aa414b804300361cc43bc8d350c2a163426c8576803700242ee800307820a5c154804300320b4411b86c109be4cc430a40198bba000c00483c105520a5c00c801b00871ddc3c582d0803700242ee800307820a5c15480550026006400d8d350cc6185a00dc00928ce52ba00cc00b0bba000c02a80130782002414f8065007e3abc00c87790b5612cc37588fd0a0a1e2c032803f00aa03c40c2838680330aa42ed84a1096202e4a578d350c22184c384814e8013019402a80190f96002400d805500ca00643e5838d00a624ec1eb80070bb601d4005801d850600741328507026500762ee8283003a03f457a82611559006e032801b00de177402a80190f96001c02983c1071a176c37480750116128c39887770a8e2bd401ec0450015006e02a806500321f2c01f864900131774004807c80330154032948f007e006402d801b0c3e01ba00dc05500ca523c01f801900b606b44cb8649041e0f5c02a8013007e01243df84ed00861da200cd48f00ca003c02a803f0a7a006400d8d130c920f041ec801307ae09e4074847f0eb212d40ef800b047623f42a084d91d9e351c34e803d2376482415b833f04ca0f5200dc0650a7a523c007803f00de2b9400583d700d10066032801900de038c2ee8053079a04ca00cc06500aa523c007803f1a2619241ec801307ae002c47e850904ca4f72004c00300aa004c3ac806500de0f640748073078200fc1c6923f00fe21741eb8da9165649bc76d81bf010a006c02e885d24de3b6c0df83d9247e0f5c595823b1b520e34009875901d2002c3c581b500321424149867f0916128c7eb8ecf062e002200dd26f037e09e426a84df09b20a4c1b38fd7062e0a1400d82df108207440e982b70cee48f494c8a88810b000c02a83c100ca003c01f83cb00160f240788019072a1a7c18b83411fae068c26f829280ff01cc2828055000601cc3c2801280e701bc001806500aa00fc39887770ef206b46c3806b0c2a004c69a85db0b1a34ac2bb8ca5291e2f02037c00300ca015403787310eee1de46c3861509c2004c69a84e90b1a15dca47807c80df019402a806f099203b449d406f800601540328073071a01bc33d89ca80e70f64032805500e648fc03e820d08ca0424005407d87b201d603b800a80e70154009853d18d1000e032800f00aa00fc036905700061f2ca47853d1a2649a4037c20d044609ba001c03f00aa01940079057000a35d40018d1300820dd40f29416800703d4259949f0122000c21e877700ae354a036c065001e015401f899707ca06bca4784b31a2501a63b4828280cb0184031c283001501861ef876907be495c01b405da4ae185a02cc3e1007e00dc321856701ee228c38b89cc801f002c02a803f00c6016402e8061001e2a742fd8feb0c2a08d4a2583cd11365a0c4f6400f820e015414183a300c601041c2805900ba1ddca63800f0a520e1c1f284c10bb5018e1ef810704ca0a0a030c06116a62f3a030c3b5074e309202ec313007d01661d1877900aa014c083860b153a001427f8041070a14a414e83e5080a307a029c7791eae53f402c8779007e014c259805d0c91014e3bc803f00c20ab4094805280c35ac4a7e925f03d2014e1d1805500a624ea02cc05500b212cc03f87ca80b3015401f81a700b217bc54e4059807e2b740d3405380a6177402a8f572d6253f41ed806f007e17bc2f88059030a3062029c5dd00aa00fc3bc805302520ab4b5894fd24be07a2029c5dd007e1de40298649096649bc312862303823f947f390fd1eae0682029c5dd00a601763bc8b230202127c4fc40538bba00fc3bc80531db6070c5018fe70a420d12029c5dd0ef23d5cb58805324be0c741e4834880b300fc7ef83e10bba43f47ab96b10d721b3431d82b103f2396202ac00b04aa01542ce802b050501561808255007e16743ce94c7079a2a0453682a50f7501263ce800a807f002c3ce821c8063149cafe941480370a14b4093de80332a8c24d85da802f3ec480281bf1ded00360ab815900f6324a005c00d078e0034024800b002e0f2c066801b05820e9400d80490016003400c83cb019a050c00b82c10eee0adc0188877009e00fc08c8c2d04223e32027c3df006e1da201fc00b0092003400c83cb056e00fc018818914ba098438480170036033416085c70eee21dc0a18055296a527c10681e10326013c29884930a6a3d541fe815480ab002c2cd8049001a00641e582b70062005c00d80cd0b8e001c3bb887702863aec02a8faf24920aec9d38b1d1f510156024800d0016166c00c83cb003603340a182b700621ddc43b80170582171c75d80c714ba19740038759131e262c02a857d0b0615fc50687690eca4c4c7c78217047a4eb41eb868727f60aac1fd405592160c5201fc01700360124005859b001a00641e580cd05820adc308897b01b5) (ReplayFast.packedGroup 6 0x219cac8800f062244641be8303013e02641ea800705020944590802501d23ce40ad823b20a61d941b6949110820b6463687b900be136c227401b873a17640114019807e1de400680930966003cac38195000e0dea00ac01307ca44443e5840513ea1764044878f058d004e0158002801b00e4009800d265205c41e183cb14b245f400a819d000a1854309851f0cfa1adc364801b012e12f200ac039001a4ca41b78779168a18f400c4013801a0dbc020400d87b60034031803f07860004002819d04c6219cac891df262e19f404682f90b5e02640498014801b002400983c306ea000405d82fd262600341e4841b06ba091c34a8a6522c500b601f801111fa12cc03b4029802253540ac815719e61f2a013d31300010096008803f2cde2774a5b827505010086030838a803f1e3c057401d821a1f841ca80d101921a7a00bc5ad05190046005859d05060f1c00840158c92219c12a80d30a6a045c385400f84160002002c00f000a00049898062801f00140008015002e00360b7800f0cd9001600e8015002e18f401083c7001a00240028af50786055c0ac92dd00f600a489c893b00f10016006800b07ae0012006c3c7078a0f0c00f801d002a008401f8af52c2a4b7400683a101c2069c1348066803f0f44031401d802a005c0b5801d0786173200ec01502d6005c00e851f0cd9007600a80170d6a005400083df07b6094a00bc0210ef61cc400081ef002e00fc16a8777004200740998d86803b07bc26e8d8703de13e43bb8731004200fc47f8af50ae6006c0058045035e14f4088401b8bb63d6c0354017a2fa34c409c85470036151200ac01d002a0004010801f002e45f4698813902ee0cdc8d884c70037128c2ed4017803e007445283e1258e00540008021007e0f7c005801b004e009416d801726260a0a012c015000200741ef803f07c2006c19b833d004a00dc0cf8282804b4c4c01240278e5629649898337067a00969bf84c6803f0f6c00ec0150002008401f8649003a001c005801f0506067c208800315ea015c27280f30c8d007e01f864900421cc43bb81ef08ae15ec57a8d86803b176c7ad80ac802b0f0c00a819f00c5005e29e853f038a12e47ad4015878e1dec010803f003a001c00a8649096600941278067004d00561e3801d078a001c9e4802f00422bd401f92c7006e0f7c1108035002e0054082800b0fc21c5c00f4015800e00b41ef92c727920f1c0108015067607f401e83a1254600ca01ec3df067646c40338cb3015100d601692c727920f1c3bd84b305b60cec0fe80338e7e1da44b9401d87720f6400483c70ef60f141ed83d7003a002a017c6a300420f1c57a877b007e0f6c00486490966009c03385371275009e0108af5007e1f34097845519b90086b5880490066120424383570ef24b1c1f095ef01de0004378802726b20a9c1319425004200bc112823f07a9009e07780010902121c45283e115460d5c21a8035004e448201ac6f10d821b3401f805107be0f6c01a800b066a006c0ea81f50da900ce01e804b04aa00cc024404b81de012201ec04b000200f4390404ba2d614f402483db07be1ed2024caa309021de402980490d821ae401f8649096632e4931800b0136562403d801b050625dc38b87630b3a0134020804b014d014e55189f880931de401080270692047c240847b096e1734890850b13f100e61e18000804f008409087790d6900863bc863d090e0d5c01a80210072000413181532abe020c0b6802680730f0c010c357090e00d43bc863d090211ec26781512402020c285802700420002013c47b090e1bc419c89e10839008607789f8803b00fc34f859d01a20e5400e84550fc1007601f94d502b200340ab802f00520ab4040807b044207f489c923d165648fc15d83171da1000e005882b0005006e2de8ba503821bba004c3bf001100661e482fd0f2607da008c4110001003e1c1834880130eec0004003878e00060058001000600dc1ef8005a4ae0a0a001c00107be01a2000c00b00060004020914f00aa0a0c1ba8005033a477c20d85af0585001677f80028003002c141800f07ae00241ec80050002000c02a803f0f3a099407883952a3221343d680110afa0114a6781911ac6034c38b85c30c5d0046141925725f646bc01c400f800659bc092812323be106a004c00500aa0f640008003033a16b46fe85b70b6a002c1e0959123be1c5c38983210696002402281b529da106c30b802103b20d5426f809f004e0a4c65e83e913bd0026001819d0b5a0914002c003033a00242d6915500f6020c169943323be49ec0028aad031a144a002c00300120154002819d286616b493d83d9022e0664050915501060b4c00083c12b2237fc20a86e7055e534448b40098006455403d80832866067477d851313f1000600583c10546000cb30800f07ae004449a803f23be06740ff84b3052e0aa44ee8125001200043c58394801f00fc00191df033a0f040ff84b3052e598415489dd024a0f5c00480010f161ea4433800b001e15bc0eb84df07aa45146a5835c801f00fc00191df033a0f040ff84b3052e598415489dd024a0f5c00480010f16015402e80128013358c0048d790e2e002a004c3910ca65952001c0650032014c004800f007e002c00d806d00060c6c2ed948f050612c4a578af525d2099200dc00b00ca))) (q (ReplayFast.packedGroup 4 0x143bb80428007005401f8007001a0f64004801700061de4009802d003e241491f82dd0d3e0f1400080f1284e061400c8f7c8007001c1ec8015000a176c0018045295e147c65984a300ed000e0018612802f001c1ec8015000a0034400856d002e01dc00d8bc10bb5007e00f879d16fd006e00a80050ef200344008784802f0054002800d0ada2004003800919661de42ec800d018601ec2e6401582fe001c1d180090732000401f942700061e5c3ce800d19362dfc61d8c0d172221a2003c061000e00ec000400780c2001c020400f89d2038a003c77b000e0df43b5400780c2005429080070ef201041be80470001001e3e583e5002a003c2908d2f183e001c114401580c200541e3801b073a1dec25b861315ea01c4453841a802b00040ce84d10035003e0078015007e003401d80010ef60f1c00d839d002e12dc57a91af00e212ccac340178036005c4298612803700141f287cb183a184a00ac00f004200040ce8005262634c402c400f8ef2003401f800f002a006c3e584b31a2606dcb0a80292516000200dc015001e00fc009800d235e3e4c00cc7e10286034200ac04f001f00340078021114a0f7c000825310a6005400291110da201643b440158b5a067a007c853002a149c01f80130ef21d6400685ad00620064563801b0002) (q (ReplayFast.packedGroup 2 0x6d40134001800e2d74000801509da0012000c00707b6001c00a800d000630c400985370012086c0004009800e00241ec8015001a000c6188013000a00fc1e383b9078a14f41eb83970eda19d40078617002e13a42d295e10039005e23f801f05ba1a7a007c53d000a14dc01f85770a52003c12588fc8027) (ReplayFast.packedGroup 0 0x1100160a0c0008007078e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36527 : (runProg 6 (evenMask 217) (s36527,get4 s36527 0) p36527).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3625 := (m.bitC 32 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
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
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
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
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h16 h48 h64 h78 h79 h95 h96 h106 h112 h120 h122 h123 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36527 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3493,Z7337,(R u1 Z5 1)⟩,⟨Z914,(R (R (R Z4747 u78 78) u79 79) u120 120),Z914,Z914⟩,⟨Z1735,Z5500,Z1735,Z1735⟩,⟨Z2419,Z6618,Z2419,Z2419⟩⟩,⟨⟨(R u68 Z171 68),Z3686,Z7502,(R u68 Z171 68)⟩,⟨Z1090,(R (R Z4881 u78 78) u126 126),Z1090,Z1090⟩,⟨(R u117 Z1911 117),(R Z5792 u120 120),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2677,Z6812,Z2677,Z2677⟩⟩,⟨⟨(R u68 Z373 68),(R Z3984 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1270 121),(R Z5035 u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u48 Z2041 48),Z6078,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u53 Z2822 53),Z6995,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z600,(R Z4364 u126 126),Z600,Z600⟩,⟨Z1436,Z5194,Z1436,Z1436⟩,⟨(R u48 Z2248 48),(R Z6334 u16 16),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u64 Z3173 64),Z7176,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3542,(R Z7399 u16 16),(R u65 Z24 65)⟩,⟨Z964,(R Z4773 u78 78),Z964,Z964⟩,⟨Z1788,Z5560,Z1788,Z1788⟩,⟨(R u48 Z2459 48),Z6682,(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨(R u65 Z219 65),Z3756,Z7594,(R u65 Z219 65)⟩,⟨Z1118,(R (R Z4903 u78 78) u126 126),Z1118,Z1118⟩,⟨Z1959,(R Z5828 u120 120),Z1959,Z1959⟩,⟨(R u53 Z2723 53),Z6860,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4060 u79 79),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1315,Z5061,Z1315,Z1315⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6146,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2918 57),(R Z7053 u16 16),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4506 u126 126),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1498,(R Z5288 u120 120),Z1498,Z1498⟩,⟨Z2318,Z6409,Z2318,Z2318⟩,⟨Z3317,(R Z7200 u16 16),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3585,(R Z7432 u16 16),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z999 68),(R (R Z4809 u78 78) u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1822 4),Z5657,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6742,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R Z279 u78 78),Z3803,Z7674,(R Z279 u78 78)⟩,⟨(R Z1153 u31 31),(R Z4938 u79 79),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z1976,(R Z5865 u120 120),Z1976,Z1976⟩,⟨(R u117 Z2744 117),Z6910,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z506,(R Z4174 u120 120),Z506,Z506⟩,⟨Z1344,Z5101,Z1344,Z1344⟩,⟨(R u106 Z2180 106),Z6226,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z2950 57),(R Z7078 u16 16),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z718,(R Z4678 u120 120),Z718,Z718⟩,⟨(R (R Z1551 u78 78) u126 126),Z5339,(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨Z2347,Z6474,Z2347,Z2347⟩,⟨Z3373,Z7253,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3641,(R Z7466 u16 16),(R u4 Z154 4)⟩,⟨(R u53 Z1039 53),(R (R Z4847 u78 78) u126 126),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u68 Z1860 68),(R Z5721 u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2634,(R Z6779 u16 16),Z2634,Z2634⟩⟩,⟨⟨Z330,Z3868,Z7748,Z330⟩,⟨Z1205,(R (R Z4977 u79 79) u126 126),Z1205,Z1205⟩,⟨Z2012,Z5982,Z2012,Z2012⟩,⟨(R u53 Z2762 53),(R Z6941 u16 16),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z555 4),Z4252,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1396,(R Z5163 u126 126),Z1396,Z1396⟩,⟨Z2216,Z6280,Z2216,Z2216⟩,⟨Z3072,Z7124,Z3072,Z3072⟩⟩,⟨⟨Z859,(R Z4720 u120 120),Z859,Z859⟩,⟨(R u96 (R u95 Z1640 95) 96),Z5416,(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨(R u48 Z2403 48),Z6542,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3425,(R Z7299 u16 16),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3500,Z7343,(R u1 Z11 1)⟩,⟨Z922,(R Z4751 u78 78),Z922,Z922⟩,⟨Z1744,(R Z5506 u126 126),Z1744,Z1744⟩,⟨Z2439,Z6638,Z2439,Z2439⟩⟩,⟨⟨Z175,Z3722,Z7516,Z175⟩,⟨Z1100,(R Z4891 u78 78),Z1100,Z1100⟩,⟨Z1919,Z5802,Z1919,Z1919⟩,⟨Z2695,Z6823,Z2695,Z2695⟩⟩,⟨⟨Z384,(R Z3992 u78 78),Z384,Z384⟩,⟨(R u121 Z1277 121),(R (R Z5045 u79 79) u126 126),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2077 u112 112) u120 120),Z6090,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u117 Z2846 117),Z7016,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z607,Z4398,Z607,Z607⟩,⟨Z1447,(R Z5218 u120 120),Z1447,Z1447⟩,⟨(R Z2266 u42 42),(R Z6342 u16 16),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3237 u31 31),Z7184,(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3547,(R Z7411 u16 16),(R u65 Z28 65)⟩,⟨Z969,(R Z4783 u78 78),Z969,Z969⟩,⟨Z1796,(R Z5573 u120 120),Z1796,Z1796⟩,⟨(R u64 (R u48 Z2466 48) 64),Z6702,(R u64 (R u48 Z2466 48) 64),(R u64 (R u48 Z2466 48) 64)⟩⟩,⟨⟨Z248,Z3775,Z7639,Z248⟩,⟨Z1122,(R Z4915 u79 79),Z1122,Z1122⟩,⟨Z1964,(R (R Z5833 u120 120) u126 126),Z1964,Z1964⟩,⟨(R u53 Z2729 53),Z6872,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z440,(R (R Z4106 u79 79) u120 120),Z440,Z440⟩,⟨Z1320,Z5074,Z1320,Z1320⟩,⟨(R u121 Z2123 121),(R Z6174 u16 16),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2927 57),Z7062,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z659,(R Z4546 u126 126),Z659,Z659⟩,⟨Z1507,(R Z5307 u120 120),Z1507,Z1507⟩,⟨Z2322,Z6422,Z2322,Z2322⟩,⟨Z3327,Z7223,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3593,(R Z7439 u16 16),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1008 68),(R Z4815 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1831 4),Z5662,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2582,Z6752,Z2582,Z2582⟩⟩,⟨⟨Z290,Z3823,Z7685,Z290⟩,⟨(R u95 Z1160 95),(R (R Z4950 u79 79) u126 126),(R u95 Z1160 95),(R u95 Z1160 95)⟩,⟨Z1995,(R (R Z5869 u120 120) u126 126),Z1995,Z1995⟩,⟨(R u117 Z2749 117),Z6920,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z517,Z4194,Z517,Z517⟩,⟨(R Z1367 u31 31),(R Z5113 u126 126),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R (R u106 Z2187 106) u122 122),Z6242,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u57 Z3002 57),Z7085,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R Z729 u16 16) u31 31),Z4690,(R (R Z729 u16 16) u31 31),(R (R Z729 u16 16) u31 31)⟩,⟨(R u96 (R u95 Z1584 95) 96),(R Z5371 u126 126),(R u96 (R u95 Z1584 95) 96),(R u96 (R u95 Z1584 95) 96)⟩,⟨(R u48 Z2352 48),Z6493,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3382,Z7272,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3647,(R Z7472 u16 16),(R u4 Z158 4)⟩,⟨(R u117 Z1058 117),(R (R Z4855 u78 78) u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1871,Z5727,Z1871,Z1871⟩,⟨Z2646,(R Z6783 u16 16),Z2646,Z2646⟩⟩,⟨⟨(R u4 Z335 4),Z3877,Z7763,(R u4 Z335 4)⟩,⟨Z1211,(R (R Z5000 u79 79) u126 126),Z1211,Z1211⟩,⟨Z2021,Z5998,Z2021,Z2021⟩,⟨(R u117 Z2789 117),Z6953,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4306 u126 126),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1418,Z5171,Z1418,Z1418⟩,⟨Z2224,(R Z6294 u16 16),Z2224,Z2224⟩,⟨(R (R (R Z3101 u122 122) u123 123) u128 128),Z7132,(R (R (R Z3101 u122 122) u123 123) u128 128),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z885,(R Z4730 u126 126),Z885,Z885⟩,⟨(R u96 Z1649 96),Z5443,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2407 48),Z6549,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3451,(R Z7303 u16 16),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3506,Z7357,(R u1 Z15 1)⟩,⟨Z935,(R Z4757 u78 78),Z935,Z935⟩,⟨(R u106 Z1752 106),(R Z5528 u120 120),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R Z2449 u79 79) u112 112),Z6656,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩⟩,⟨⟨(R u65 Z202 65),Z3729,Z7528,(R u65 Z202 65)⟩,⟨Z1105,(R Z4895 u78 78),Z1105,Z1105⟩,⟨Z1939,(R Z5809 u126 126),Z1939,Z1939⟩,⟨Z2707,Z6829,Z2707,Z2707⟩⟩,⟨⟨(R u1 Z398 1),(R Z4032 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1288,(R (R Z5049 u79 79) u126 126),Z1288,Z1288⟩,⟨(R (R Z2081 u112 112) u120 120),Z6114,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u64 Z2876 64),Z7024,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨Z621,(R Z4408 u120 120),Z621,Z621⟩,⟨Z1472,Z5234,Z1472,Z1472⟩,⟨Z2276,Z6361,Z2276,Z2276⟩,⟨(R u64 (R u48 Z3267 48) 64),(R Z7191 u16 16),(R u64 (R u48 Z3267 48) 64),(R u64 (R u48 Z3267 48) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3568,(R Z7421 u16 16),(R u65 Z32 65)⟩,⟨(R u4 Z978 4),(R (R Z4795 u78 78) u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1805,(R Z5581 u120 120),Z1805,Z1805⟩,⟨Z2507,Z6728,Z2507,Z2507⟩⟩,⟨⟨Z253,Z3786,Z7647,Z253⟩,⟨Z1126,(R Z4923 u79 79),Z1126,Z1126⟩,⟨Z1968,(R Z5855 u126 126),Z1968,Z1968⟩,⟨(R u53 Z2736 53),Z6888,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4116 u79 79) u126 126),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1328,Z5080,Z1328,Z1328⟩,⟨(R u106 Z2163 106),Z6196,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2940 121),(R Z7069 u16 16),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z669,(R Z4615 u126 126),Z669,Z669⟩,⟨Z1517,Z5311,Z1517,Z1517⟩,⟨Z2330,Z6442,Z2330,Z2330⟩,⟨Z3341,Z7235,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3613,(R Z7447 u16 16),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1015 68),(R Z4823 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1837 4),(R Z5685 u126 126),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2602,Z6761,Z2602,Z2602⟩⟩,⟨⟨Z302,Z3832,Z7695,Z302⟩,⟨Z1167,(R Z4957 u79 79),Z1167,Z1167⟩,⟨Z2003,Z5914,Z2003,Z2003⟩,⟨Z2753,(R Z6932 u16 16),Z2753,Z2753⟩⟩,⟨⟨(R Z540 u79 79),Z4220,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u95 Z1373 95),Z5133,(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2196,Z6254,Z2196,Z2196⟩,⟨(R u57 Z3012 57),Z7107,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z811,Z4700,Z811,Z811⟩,⟨(R u95 Z1592 95),Z5396,(R u95 Z1592 95),(R u95 Z1592 95)⟩,⟨(R u48 Z2362 48),Z6510,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3412,Z7281,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3671,(R Z7477 u16 16),(R u68 Z163 68)⟩,⟨(R u117 Z1065 117),(R Z4871 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1885 53),Z5731,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2663 u123 123),(R Z6788 u16 16),(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u4 Z347 4),Z3882,Z7838,(R u4 Z347 4)⟩,⟨(R u96 Z1222 96),(R (R Z5010 u79 79) u126 126),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2026,Z6022,Z2026,Z2026⟩,⟨(R u53 Z2808 53),Z6975,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z583 68),Z4316,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1424,Z5182,Z1424,Z1424⟩,⟨Z2233,(R Z6309 u16 16),Z2233,Z2233⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7149,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z895,(R (R Z4735 u78 78) u79 79),Z895,Z895⟩,⟨Z1680,(R Z5462 u126 126),Z1680,Z1680⟩,⟨(R u48 Z2411 48),Z6558,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3462,Z7310,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3531,Z7384,(R u65 Z20 65)⟩,⟨Z942,(R Z4765 u78 78),Z942,Z942⟩,⟨Z1773,Z5541,Z1773,Z1773⟩,⟨(R Z2453 u79 79),Z6666,(R Z2453 u79 79),(R Z2453 u79 79)⟩⟩,⟨⟨(R u65 Z212 65),Z3737,Z7576,(R u65 Z212 65)⟩,⟨Z1113,(R (R (R Z4899 u78 78) u120 120) u126 126),Z1113,Z1113⟩,⟨Z1951,(R Z5814 u126 126),Z1951,Z1951⟩,⟨Z2716,Z6842,Z2716,Z2716⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4044 u78 78) u126 126),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1305,(R (R Z5053 u79 79) u120 120),Z1305,Z1305⟩,⟨(R u57 Z2097 57),Z6129,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2882,Z7041,Z2882,Z2882⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4417,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u95 Z1476 95),Z5263,(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨(R Z2293 u112 112),Z6382,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R u64 Z3275 64),(R Z7196 u16 16),(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3579,(R Z7427 u16 16),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z986 4),(R Z4799 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1815,Z5585,Z1815,Z1815⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6736,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z270,Z3792,Z7661,Z270⟩,⟨Z1132,(R Z4932 u79 79),Z1132,Z1132⟩,⟨Z1972,(R Z5860 u126 126),Z1972,Z1972⟩,⟨(R u117 Z2740 117),Z6898,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u106 Z482 106),Z4130,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R Z1338 u122 122),Z5087,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u106 Z2171 106),Z6212,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z2944 121),(R Z7074 u16 16),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z675 u16 16),(R Z4642 u126 126),(R Z675 u16 16),(R Z675 u16 16)⟩,⟨(R u96 Z1527 96),Z5329,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2342,Z6456,Z2342,Z2342⟩,⟨Z3355,Z7249,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3633,(R Z7451 u16 16),(R u4 Z145 4)⟩,⟨(R u53 Z1027 53),(R Z4841 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1853 68),(R Z5704 u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2610 u122 122),Z6769,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨Z317,Z3840,Z7724,Z317⟩,⟨Z1178,(R (R Z4964 u79 79) u126 126),Z1178,Z1178⟩,⟨Z2008,(R Z5970 u16 16),Z2008,Z2008⟩,⟨(R u53 Z2757 53),(R Z6936 u16 16),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4240 u120 120),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1381,(R Z5146 u126 126),Z1381,Z1381⟩,⟨Z2210,Z6270,Z2210,Z2210⟩,⟨Z3052,Z7115,Z3052,Z3052⟩⟩,⟨⟨(R u65 Z845 65),Z4708,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 (R u95 Z1634 95) 96),Z5411,(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨(R u106 Z2379 106),Z6537,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3418,(R Z7294 u16 16),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3680,(R Z7483 u16 16),(R u68 Z167 68)⟩,⟨Z1076,(R Z4875 u78 78),Z1076,Z1076⟩,⟨(R u117 Z1903 117),(R (R Z5748 u120 120) u126 126),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2668,Z6796,Z2668,Z2668⟩⟩,⟨⟨(R u68 Z366 68),Z3886,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1242 57),(R (R Z5027 u79 79) u126 126),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2030,Z6062,Z2030,Z2030⟩,⟨(R u53 Z2818 53),Z6980,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4354 u120 120),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1430,(R Z5189 u120 120),Z1430,Z1430⟩,⟨(R Z2240 u123 123),(R Z6322 u16 16),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7161,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z903,(R (R Z4740 u78 78) u79 79),Z903,Z903⟩,⟨(R u65 Z1700 65),(R Z5486 u126 126),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2415,Z6602,Z2415,Z2415⟩,⟨Z3467,Z7328,Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3495,Z7339,(R u1 Z7 1)⟩,⟨Z915,(R (R Z4748 u78 78) u79 79),Z915,Z915⟩,⟨(R Z1736 u42 42),(R Z5503 u120 120),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2420,Z6622,Z2420,Z2420⟩⟩,⟨⟨(R u68 Z172 68),Z3718,Z7506,(R u68 Z172 68)⟩,⟨Z1093,(R Z4882 u78 78),Z1093,Z1093⟩,⟨(R u117 Z1913 117),Z5793,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2690,Z6818,Z2690,Z2690⟩⟩,⟨⟨(R u68 Z377 68),(R Z3986 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1271 121),(R Z5042 u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u48 Z2044 48),Z6080,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u117 Z2843 117),Z6996,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z601,Z4366,Z601,Z601⟩,⟨(R u96 Z1438 96),(R Z5204 u120 120),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u48 Z2249 48),(R Z6336 u16 16),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u64 Z3174 64),Z7177,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3543,(R Z7400 u16 16),(R u65 Z25 65)⟩,⟨Z966,(R Z4779 u78 78),Z966,Z966⟩,⟨Z1789,(R Z5562 u120 120),Z1789,Z1789⟩,⟨(R u64 (R u48 Z2460 48) 64),Z6690,(R u64 (R u48 Z2460 48) 64),(R u64 (R u48 Z2460 48) 64)⟩⟩,⟨⟨Z225,Z3761,Z7619,Z225⟩,⟨Z1119,(R Z4905 u79 79),Z1119,Z1119⟩,⟨Z1961,(R Z5830 u126 126),Z1961,Z1961⟩,⟨(R u53 Z2724 53),Z6866,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4064 u79 79),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1316,Z5067,Z1316,Z1316⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6158,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2920 57),Z7056,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z651 u79 79),Z4520,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1500,(R Z5290 u126 126),Z1500,Z1500⟩,⟨Z2319,Z6410,Z2319,Z2319⟩,⟨Z3319,Z7204,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3586,(R Z7434 u16 16),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1002 68),(R Z4810 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1825 4),(R Z5659 u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2560,Z6744,Z2560,Z2560⟩⟩,⟨⟨(R Z280 u78 78),Z3805,Z7675,(R Z280 u78 78)⟩,⟨(R Z1154 u31 31),(R Z4944 u79 79),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z1977,(R Z5866 u126 126),Z1977,Z1977⟩,⟨(R u117 Z2745 117),Z6911,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z512,Z4178,Z512,Z512⟩,⟨Z1349,Z5104,Z1349,Z1349⟩,⟨(R (R u106 Z2183 106) u122 122),(R Z6234 u16 16),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u57 Z2951 57),(R Z7079 u16 16),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z720,(R Z4680 u120 120),Z720,Z720⟩,⟨(R u96 (R u95 Z1580 95) 96),Z5352,(R u96 (R u95 Z1580 95) 96),(R u96 (R u95 Z1580 95) 96)⟩,⟨Z2348,Z6478,Z2348,Z2348⟩,⟨Z3375,Z7254,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3642,(R Z7468 u16 16),(R u4 Z155 4)⟩,⟨Z1044,(R Z4850 u78 78),Z1044,Z1044⟩,⟨(R u68 Z1862 68),(R Z5723 u126 126),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2635,(R Z6780 u16 16),Z2635,Z2635⟩⟩,⟨⟨(R Z332 u79 79),Z3873,Z7751,(R Z332 u79 79)⟩,⟨(R Z1207 u32 32),(R Z4978 u79 79),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2013,Z5986,Z2013,Z2013⟩,⟨(R u53 Z2763 53),(R Z6942 u16 16),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4298 u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1397,Z5166,Z1397,Z1397⟩,⟨Z2219,Z6282,Z2219,Z2219⟩,⟨Z3098,Z7125,Z3098,Z3098⟩⟩,⟨⟨Z864,(R Z4722 u126 126),Z864,Z864⟩,⟨(R u96 Z1643 96),(R Z5417 u126 126),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2404 48),Z6545,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3427,(R Z7300 u16 16),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3501,Z7349,(R u1 Z12 1)⟩,⟨Z924,(R Z4752 u78 78),Z924,Z924⟩,⟨(R u106 Z1746 106),Z5507,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2441,Z6642,Z2441,Z2441⟩⟩,⟨⟨(R u1 Z176 1),Z3725,Z7518,(R u1 Z176 1)⟩,⟨Z1101,(R (R Z4892 u78 78) u126 126),Z1101,Z1101⟩,⟨Z1924,Z5804,Z1924,Z1924⟩,⟨Z2700,Z6825,Z2700,Z2700⟩⟩,⟨⟨Z387,(R Z3994 u78 78),Z387,Z387⟩,⟨(R u121 Z1279 121),(R Z5046 u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2078 u112 112),Z6094,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u117 Z2847 117),Z7018,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z608,(R Z4405 u120 120),Z608,Z608⟩,⟨(R Z1469 u31 31),(R Z5220 u126 126),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u106 Z2270 106),Z6350,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u95 Z3257 95),Z7185,(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3550,(R Z7415 u16 16),(R u65 Z29 65)⟩,⟨Z970,(R Z4785 u78 78),Z970,Z970⟩,⟨Z1797,Z5576,Z1797,Z1797⟩,⟨(R u64 (R u48 Z2468 48) 64),(R Z6716 u16 16),(R u64 (R u48 Z2468 48) 64),(R u64 (R u48 Z2468 48) 64)⟩⟩,⟨⟨Z249,Z3778,Z7644,Z249⟩,⟨Z1123,(R (R Z4917 u79 79) u120 120),Z1123,Z1123⟩,⟨Z1965,(R Z5834 u120 120),Z1965,Z1965⟩,⟨(R u53 Z2731 53),Z6878,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z446,(R (R Z4107 u79 79) u120 120),Z446,Z446⟩,⟨Z1322,Z5076,Z1322,Z1322⟩,⟨(R u121 Z2125 121),(R Z6176 u16 16),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2928 57),Z7064,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z660,Z4604,Z660,Z660⟩,⟨Z1508,(R (R Z5308 u120 120) u126 126),Z1508,Z1508⟩,⟨Z2323,Z6426,Z2323,Z2323⟩,⟨Z3331,Z7228,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3594,(R Z7440 u16 16),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1010 68),(R Z4817 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1833 4),(R Z5676 u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2585,Z6754,Z2585,Z2585⟩⟩,⟨⟨Z291,Z3826,Z7691,Z291⟩,⟨Z1161,(R Z4951 u79 79),Z1161,Z1161⟩,⟨Z1998,(R Z5870 u120 120),Z1998,Z1998⟩,⟨(R u117 Z2750 117),Z6921,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z523,Z4198,Z523,Z523⟩,⟨(R u95 Z1368 95),Z5114,(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨(R (R u106 Z2188 106) u122 122),Z6246,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R u57 Z3003 57),Z7089,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R Z730 u16 16) u31 31),Z4692,(R (R Z730 u16 16) u31 31),(R (R Z730 u16 16) u31 31)⟩,⟨(R u96 (R u95 Z1586 95) 96),(R Z5386 u120 120),(R u96 (R u95 Z1586 95) 96),(R u96 (R u95 Z1586 95) 96)⟩,⟨Z2356,Z6494,Z2356,Z2356⟩,⟨Z3384,Z7276,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3649,(R Z7474 u16 16),(R u68 Z160 68)⟩,⟨(R u117 Z1059 117),(R Z4856 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1874 53),(R Z5728 u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2649,(R Z6785 u16 16),Z2649,Z2649⟩⟩,⟨⟨(R u4 Z340 4),Z3878,Z7805,(R u4 Z340 4)⟩,⟨(R u96 Z1213 96),(R Z5003 u79 79),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2023,Z6002,Z2023,Z2023⟩,⟨(R (R Z2805 u120 120) u126 126),Z6961,(R (R Z2805 u120 120) u126 126),(R (R Z2805 u120 120) u126 126)⟩⟩,⟨⟨(R u68 Z577 68),Z4309,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1419 u32 32),Z5178,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2226,(R Z6298 u16 16),Z2226,Z2226⟩,⟨(R (R Z3102 u122 122) u123 123),Z7133,(R (R Z3102 u122 122) u123 123),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨Z887,(R Z4732 u126 126),Z887,Z887⟩,⟨(R (R u96 Z1658 96) u128 128),Z5449,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u48 Z2408 48),Z6552,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3452,(R Z7304 u16 16),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3521,Z7358,(R u1 Z16 1)⟩,⟨Z938,(R Z4760 u78 78),Z938,Z938⟩,⟨(R u106 Z1755 106),(R Z5530 u126 126),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R (R Z2450 u79 79) u112 112),Z6658,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩⟩,⟨⟨(R u65 Z206 65),Z3732,Z7529,(R u65 Z206 65)⟩,⟨Z1107,(R (R Z4896 u78 78) u126 126),Z1107,Z1107⟩,⟨Z1942,(R Z5811 u120 120),Z1942,Z1942⟩,⟨(R Z2713 u120 120),Z6833,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4036 u78 78) u120 120),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1299,(R Z5050 u79 79),Z1299,Z1299⟩,⟨(R (R Z2082 u112 112) u120 120),Z6118,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u64 Z2877 64),Z7025,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨Z624,Z4410,Z624,Z624⟩,⟨(R Z1473 u31 31),Z5247,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2278,Z6362,Z2278,Z2278⟩,⟨(R u64 Z3269 64),(R Z7192 u16 16),(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3574,(R Z7423 u16 16),(R u65 Z33 65)⟩,⟨(R u4 Z980 4),(R Z4796 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1808,(R (R Z5582 u120 120) u126 126),Z1808,Z1808⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6733 u16 16),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z254,Z3787,Z7648,Z254⟩,⟨Z1127,(R Z4925 u79 79),Z1127,Z1127⟩,⟨Z1969,Z5856,Z1969,Z1969⟩,⟨(R u117 Z2737 117),Z6889,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4118 u79 79),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1331,Z5083,Z1331,Z1331⟩,⟨(R u106 Z2164 106),Z6202,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2941 121),(R Z7070 u16 16),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z670,Z4618,Z670,Z670⟩,⟨Z1518,(R Z5312 u126 126),Z1518,Z1518⟩,⟨Z2332,Z6450,Z2332,Z2332⟩,⟨Z3351,Z7236,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3620,(R Z7448 u16 16),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1016 68),(R (R Z4824 u78 78) u126 126),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1838 4),(R Z5696 u126 126),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2605,(R Z6764 u16 16),Z2605,Z2605⟩⟩,⟨⟨Z303,Z3833,Z7709,Z303⟩,⟨(R u95 Z1169 95),(R Z4960 u79 79),(R u95 Z1169 95),(R u95 Z1169 95)⟩,⟨Z2004,Z5958,Z2004,Z2004⟩,⟨(R u53 Z2754 53),(R Z6933 u16 16),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z541 u79 79),Z4224,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1375,(R Z5136 u126 126),Z1375,Z1375⟩,⟨Z2198,Z6256,Z2198,Z2198⟩,⟨(R u57 Z3013 57),Z7108,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4702 u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u95 Z1594 95),Z5407,(R u95 Z1594 95),(R u95 Z1594 95)⟩,⟨(R u48 Z2363 48),Z6514,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3413,Z7284,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3674,(R Z7479 u16 16),(R u68 Z164 68)⟩,⟨(R u117 Z1067 117),(R (R Z4872 u78 78) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1891 53),(R Z5743 u120 120),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R Z2665 u123 123),(R Z6789 u16 16),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u4 Z353 4),Z3883,Z7840,(R u4 Z353 4)⟩,⟨(R Z1231 u120 120),(R Z5011 u79 79),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2027,(R Z6042 u16 16),Z2027,Z2027⟩,⟨(R u53 Z2809 53),Z6976,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z586 68),Z4322,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1425 96),(R Z5185 u126 126),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R Z2236 u123 123),(R Z6310 u16 16),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7155,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z897,(R (R Z4736 u78 78) u79 79),Z897,Z897⟩,⟨(R u65 Z1689 65),(R Z5477 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2412,Z6560,Z2412,Z2412⟩,⟨Z3463,Z7314,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3538,Z7385,(R u65 Z21 65)⟩,⟨Z950,(R (R Z4766 u78 78) u126 126),Z950,Z950⟩,⟨Z1779,(R Z5555 u120 120),Z1779,Z1779⟩,⟨(R u48 Z2455 48),Z6674,(R u48 Z2455 48),(R u48 Z2455 48)⟩⟩,⟨⟨(R u65 Z213 65),Z3738,Z7582,(R u65 Z213 65)⟩,⟨Z1114,(R (R Z4900 u78 78) u120 120),Z1114,Z1114⟩,⟨Z1952,(R Z5816 u126 126),Z1952,Z1952⟩,⟨(R Z2717 u120 120),Z6843,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4046 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1310,(R (R Z5054 u79 79) u126 126),Z1310,Z1310⟩,⟨(R u57 Z2100 57),Z6130,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2914 57),Z7043,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4419,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1479,(R Z5264 u120 120),Z1479,Z1479⟩,⟨Z2295,Z6394,Z2295,Z2295⟩,⟨(R u64 (R u48 Z3276 48) 64),(R Z7197 u16 16),(R u64 (R u48 Z3276 48) 64),(R u64 (R u48 Z3276 48) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3581,(R Z7428 u16 16),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z987 4),(R Z4801 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1816,(R Z5586 u126 126),Z1816,Z1816⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6737,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R Z275 u78 78),Z3799,Z7662,(R Z275 u78 78)⟩,⟨Z1135,(R (R Z4933 u79 79) u120 120),Z1135,Z1135⟩,⟨Z1973,Z5861,Z1973,Z1973⟩,⟨(R u117 Z2741 117),(R Z6902 u16 16),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z487 u78 78),Z4134,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1339 u122 122),Z5096,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u106 Z2173 106),Z6214,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z7075 u16 16),(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨(R Z676 u16 16),(R Z4644 u126 126),(R Z676 u16 16),(R Z676 u16 16)⟩,⟨(R u96 Z1528 96),Z5332,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2344,Z6462,Z2344,Z2344⟩,⟨Z3357,Z7250,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3635,(R Z7461 u16 16),(R u4 Z149 4)⟩,⟨(R u53 Z1032 53),(R Z4843 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1854 68),(R Z5705 u126 126),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2611 u122 122),Z6773,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z323,Z3854,Z7730,Z323⟩,⟨Z1182,(R Z4968 u79 79),Z1182,Z1182⟩,⟨Z2009,(R Z5972 u16 16),Z2009,Z2009⟩,⟨(R u53 Z2758 53),(R Z6938 u16 16),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z546,Z4242,Z546,Z546⟩,⟨(R u95 Z1384 95),Z5147,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2212,Z6272,Z2212,Z2212⟩,⟨(R u64 Z3069 64),Z7116,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4714 u120 120) u126 126),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 (R u95 Z1635 95) 96),(R (R Z5413 u120 120) u126 126),(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨(R (R (R Z2398 u78 78) u112 112) u126 126),Z6538,(R (R (R Z2398 u78 78) u112 112) u126 126),(R (R (R Z2398 u78 78) u112 112) u126 126)⟩,⟨Z3420,(R Z7295 u16 16),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3682,(R Z7484 u16 16),(R u68 Z168 68)⟩,⟨Z1082,(R Z4877 u78 78),Z1082,Z1082⟩,⟨(R u117 Z1905 117),(R Z5749 u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2669,Z6800,Z2669,Z2669⟩⟩,⟨⟨(R u68 Z367 68),(R Z3978 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u57 Z1248 57),(R Z5028 u79 79),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u48 Z2032 48),Z6069,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u53 Z2819 53),Z6985,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4355 u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1431 96),(R Z5190 u126 126),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2241 u123 123),(R Z6326 u16 16),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7167,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z908,(R (R Z4742 u78 78) u79 79),Z908,Z908⟩,⟨Z1706,(R Z5495 u120 120),Z1706,Z1706⟩,⟨Z2416,Z6606,Z2416,Z2416⟩,⟨Z3488,Z7329,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3496,Z7340,(R u1 Z8 1)⟩,⟨Z916,(R (R (R Z4749 u78 78) u79 79) u126 126),Z916,Z916⟩,⟨(R Z1738 u42 42),(R (R Z5504 u120 120) u126 126),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2421,Z6630,Z2421,Z2421⟩⟩,⟨⟨(R u68 Z173 68),Z3719,Z7508,(R u68 Z173 68)⟩,⟨Z1095,(R Z4889 u78 78),Z1095,Z1095⟩,⟨(R u117 Z1914 117),(R Z5794 u126 126),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2691,Z6819,Z2691,Z2691⟩⟩,⟨⟨(R u68 Z378 68),(R Z3987 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1274 121),(R (R Z5043 u79 79) u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2057,Z6082,Z2057,Z2057⟩,⟨(R u117 Z2844 117),Z6997,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z602,Z4368,Z602,Z602⟩,⟨(R u96 Z1439 96),(R Z5206 u126 126),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u48 Z2259 48),(R Z6338 u16 16),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3183,Z7178,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3545,(R Z7401 u16 16),(R u65 Z26 65)⟩,⟨Z967,(R (R Z4780 u78 78) u120 120),Z967,Z967⟩,⟨Z1790,(R Z5564 u126 126),Z1790,Z1790⟩,⟨(R u64 (R u48 Z2462 48) 64),Z6692,(R u64 (R u48 Z2462 48) 64),(R u64 (R u48 Z2462 48) 64)⟩⟩,⟨⟨Z228,Z3762,Z7620,Z228⟩,⟨Z1120,(R Z4907 u79 79),Z1120,Z1120⟩,⟨Z1962,Z5831,Z1962,Z1962⟩,⟨(R u53 Z2725 53),Z6870,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4104 u79 79),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1317,(R Z5069 u120 120),Z1317,Z1317⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6162,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2921 57),Z7057,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z657,Z4536,Z657,Z657⟩,⟨Z1505,Z5302,Z1505,Z1505⟩,⟨Z2320,Z6412,Z2320,Z2320⟩,⟨Z3321,Z7205,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3589,(R Z7436 u16 16),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1004 68),(R (R Z4811 u78 78) u126 126),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1827 4),Z5660,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2576,Z6745,Z2576,Z2576⟩⟩,⟨⟨Z281,Z3806,Z7682,Z281⟩,⟨(R Z1155 u31 31),(R (R Z4948 u79 79) u120 120),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z1984,Z5867,Z1984,Z1984⟩,⟨(R u117 Z2747 117),Z6913,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z514,Z4180,Z514,Z514⟩,⟨(R Z1363 u31 31),Z5109,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R (R u106 Z2185 106) u122 122),(R Z6236 u16 16),(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨(R u57 Z2953 57),(R Z7080 u16 16),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z723,Z4684,Z723,Z723⟩,⟨(R u96 (R u95 Z1581 95) 96),(R Z5359 u120 120),(R u96 (R u95 Z1581 95) 96),(R u96 (R u95 Z1581 95) 96)⟩,⟨(R u48 Z2350 48),Z6480,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3376,Z7255,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3644,(R Z7469 u16 16),(R u4 Z156 4)⟩,⟨(R u117 Z1053 117),(R Z4853 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1863 68),Z5724,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2639,(R Z6781 u16 16),Z2639,Z2639⟩⟩,⟨⟨(R Z333 u79 79),Z3875,Z7755,(R Z333 u79 79)⟩,⟨(R Z1208 u32 32),(R Z4991 u79 79),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2014,Z5989,Z2014,Z2014⟩,⟨(R u117 Z2785 117),(R Z6943 u16 16),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4300 u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1398,(R Z5168 u120 120),Z1398,Z1398⟩,⟨Z2220,Z6284,Z2220,Z2220⟩,⟨(R (R (R Z3099 u122 122) u123 123) u128 128),Z7126,(R (R (R Z3099 u122 122) u123 123) u128 128),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z873,Z4726,Z873,Z873⟩,⟨(R u96 Z1644 96),(R Z5427 u120 120),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2405 48),Z6546,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3430,(R Z7301 u16 16),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3503,Z7350,(R u1 Z13 1)⟩,⟨Z928,(R Z4753 u78 78),Z928,Z928⟩,⟨(R u106 Z1749 106),(R Z5508 u126 126),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2444,Z6646,Z2444,Z2444⟩⟩,⟨⟨(R u1 Z180 1),Z3726,Z7525,(R u1 Z180 1)⟩,⟨Z1102,(R Z4893 u78 78),Z1102,Z1102⟩,⟨Z1935,(R Z5807 u120 120),Z1935,Z1935⟩,⟨Z2701,Z6826,Z2701,Z2701⟩⟩,⟨⟨(R u1 Z389 1),(R Z4008 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),(R (R Z5047 u79 79) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2079 u120 120),Z6106,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u117 Z2848 117),Z7019,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z609,(R Z4406 u120 120),Z609,Z609⟩,⟨(R Z1470 u31 31),(R Z5231 u120 120),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u106 Z2271 106),Z6354,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R (R Z3258 u123 123) u128 128),(R Z7189 u16 16),(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3563,(R Z7417 u16 16),(R u65 Z30 65)⟩,⟨(R u4 Z973 4),(R Z4793 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1802,(R Z5577 u120 120),Z1802,Z1802⟩,⟨(R u64 (R u48 Z2471 48) 64),Z6719,(R u64 (R u48 Z2471 48) 64),(R u64 (R u48 Z2471 48) 64)⟩⟩,⟨⟨Z250,Z3780,Z7645,Z250⟩,⟨Z1124,(R (R Z4919 u79 79) u126 126),Z1124,Z1124⟩,⟨Z1966,(R Z5835 u126 126),Z1966,Z1966⟩,⟨(R u53 Z2732 53),(R Z6886 u16 16),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z461,(R (R Z4108 u79 79) u120 120),Z461,Z461⟩,⟨Z1325,Z5077,Z1325,Z1325⟩,⟨(R u121 Z2126 121),Z6193,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2929 57),Z7065,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z661,(R Z4613 u126 126),Z661,Z661⟩,⟨Z1509,(R Z5309 u120 120),Z1509,Z1509⟩,⟨Z2325,Z6430,Z2325,Z2325⟩,⟨Z3337,Z7232,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3595,(R Z7441 u16 16),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1012 68),(R Z4820 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1834 4),(R Z5678 u126 126),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2598,Z6758,Z2598,Z2598⟩⟩,⟨⟨Z295,Z3829,Z7693,Z295⟩,⟨(R u95 Z1163 95),(R Z4954 u79 79),(R u95 Z1163 95),(R u95 Z1163 95)⟩,⟨Z2001,(R (R Z5871 u120 120) u126 126),Z2001,Z2001⟩,⟨(R u117 Z2751 117),Z6928,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z529,Z4200,Z529,Z529⟩,⟨Z1370,Z5127,Z1370,Z1370⟩,⟨Z2189,Z6250,Z2189,Z2189⟩,⟨(R u57 Z3010 57),Z7091,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z731 u31 31),(R Z4694 u120 120),(R Z731 u31 31),(R Z731 u31 31)⟩,⟨(R u96 (R u95 Z1588 95) 96),(R Z5393 u120 120),(R u96 (R u95 Z1588 95) 96),(R u96 (R u95 Z1588 95) 96)⟩,⟨Z2357,Z6496,Z2357,Z2357⟩,⟨Z3385,Z7279,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3651,(R Z7475 u16 16),(R u68 Z161 68)⟩,⟨(R u117 Z1062 117),(R (R Z4857 u78 78) u126 126),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1877 53),Z5729,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R Z2660 u123 123),(R Z6786 u16 16),(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u4 Z341 4),Z3879,Z7812,(R u4 Z341 4)⟩,⟨(R u96 Z1216 96),(R Z5004 u79 79),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2024,Z6006,Z2024,Z2024⟩,⟨Z2806,Z6965,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z580 68),Z4311,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1420 u32 32),(R Z5179 u120 120),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2228,(R Z6302 u16 16),Z2228,Z2228⟩,⟨(R (R Z3104 u122 122) u128 128),Z7134,(R (R Z3104 u122 122) u128 128),(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨Z888,(R (R Z4733 u78 78) u79 79),Z888,Z888⟩,⟨(R u1 Z1663 1),(R Z5450 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u48 Z2409 48),Z6553,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3456,(R Z7305 u16 16),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3527,Z7359,(R u1 Z17 1)⟩,⟨Z940,(R Z4763 u78 78),Z940,Z940⟩,⟨Z1761,(R Z5538 u120 120),Z1761,Z1761⟩,⟨(R (R Z2451 u79 79) u112 112),Z6662,(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩⟩,⟨⟨(R u65 Z207 65),Z3733,Z7568,(R u65 Z207 65)⟩,⟨Z1108,(R Z4897 u78 78),Z1108,Z1108⟩,⟨Z1945,(R (R Z5812 u120 120) u126 126),Z1945,Z1945⟩,⟨(R Z2714 u120 120),Z6836,(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4040 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1300,(R (R Z5051 u79 79) u120 120),Z1300,Z1300⟩,⟨Z2083,Z6122,Z2083,Z2083⟩,⟨Z2878,Z7031,Z2878,Z2878⟩⟩,⟨⟨Z644,(R Z4414 u126 126),Z644,Z644⟩,⟨(R u95 Z1474 95),(R Z5254 u120 120),(R u95 Z1474 95),(R u95 Z1474 95)⟩,⟨(R u106 Z2282 106),Z6370,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u64 (R u48 Z3270 48) 64),(R Z7194 u16 16),(R u64 (R u48 Z3270 48) 64),(R u64 (R u48 Z3270 48) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3575,(R Z7424 u16 16),(R u65 Z34 65)⟩,⟨(R u4 Z982 4),(R (R Z4797 u78 78) u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1813,(R Z5583 u120 120),Z1813,Z1813⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6734,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z258,Z3789,Z7649,Z258⟩,⟨Z1128,(R Z4926 u79 79),Z1128,Z1128⟩,⟨Z1970,(R (R Z5858 u120 120) u126 126),Z1970,Z1970⟩,⟨(R u117 Z2738 117),Z6891,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u106 Z470 106),Z4122,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R Z1336 u122 122),(R Z5084 u120 120),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u106 Z2166 106),Z6206,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2942 121),(R Z7071 u16 16),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z671,Z4632,Z671,Z671⟩,⟨Z1519,(R Z5323 u120 120),Z1519,Z1519⟩,⟨Z2334,Z6453,Z2334,Z2334⟩,⟨Z3352,Z7238,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3625,(R Z7449 u16 16),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1018,(R Z4825 u78 78),Z1018,Z1018⟩,⟨(R u68 Z1848 68),(R Z5698 u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2607 u122 122),Z6767,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨Z304,Z3835,Z7719,Z304⟩,⟨(R u95 Z1172 95),(R Z4961 u79 79),(R u95 Z1172 95),(R u95 Z1172 95)⟩,⟨Z2005,Z5962,Z2005,Z2005⟩,⟨(R u53 Z2755 53),(R Z6934 u16 16),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z543,Z4236,Z543,Z543⟩,⟨(R u95 Z1378 95),Z5142,(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨Z2204,Z6262,Z2204,Z2204⟩,⟨(R u57 Z3014 57),Z7112,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4704 u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u95 (R Z1605 u79 79) 95),(R Z5408 u120 120),(R u95 (R Z1605 u79 79) 95),(R u95 (R Z1605 u79 79) 95)⟩,⟨(R u48 Z2364 48),Z6518,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3415,Z7287,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3675,(R Z7480 u16 16),(R u68 Z165 68)⟩,⟨(R u117 Z1069 117),(R Z4873 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1893,(R Z5745 u126 126),Z1893,Z1893⟩,⟨Z2666,(R Z6790 u16 16),Z2666,Z2666⟩⟩,⟨⟨(R u68 Z361 68),Z3884,Z7844,(R u68 Z361 68)⟩,⟨Z1235,(R Z5021 u79 79),Z1235,Z1235⟩,⟨Z2028,(R Z6044 u16 16),Z2028,Z2028⟩,⟨(R u53 Z2810 53),Z6978,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z587 68),Z4346,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1427 96),Z5186,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2238 u123 123),(R Z6312 u16 16),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7159,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z899,(R (R Z4737 u78 78) u79 79),Z899,Z899⟩,⟨(R u65 Z1692 65),Z5478,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2413,Z6561,Z2413,Z2413⟩,⟨Z3464,Z7322,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3539,Z7386,(R u65 Z22 65)⟩,⟨Z958,(R Z4767 u78 78),Z958,Z958⟩,⟨Z1782,Z5556,Z1782,Z1782⟩,⟨(R u48 Z2456 48),Z6678,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨(R u65 Z214 65),Z3739,Z7591,(R u65 Z214 65)⟩,⟨Z1115,(R (R Z4901 u78 78) u126 126),Z1115,Z1115⟩,⟨Z1954,(R Z5824 u120 120),Z1954,Z1954⟩,⟨(R Z2718 u120 120),Z6844,(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4048 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1311,(R Z5055 u79 79),Z1311,Z1311⟩,⟨(R u57 Z2102 57),Z6138,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2916 57),Z7047,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z4494,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u95 Z1485 95),(R Z5281 u120 120),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2299,Z6402,Z2299,Z2299⟩,⟨(R u64 (R u48 Z3278 48) 64),(R Z7198 u16 16),(R u64 (R u48 Z3278 48) 64),(R u64 (R u48 Z3278 48) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3582,(R Z7430 u16 16),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z989 4),(R Z4802 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1817,Z5654,Z1817,Z1817⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6738,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R Z276 u78 78),Z3800,Z7663,(R Z276 u78 78)⟩,⟨Z1141,(R Z4934 u79 79),Z1141,Z1141⟩,⟨Z1974,(R Z5862 u126 126),Z1974,Z1974⟩,⟨(R u117 Z2742 117),Z6904,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z493,Z4166,Z493,Z493⟩,⟨(R Z1340 u122 122),(R Z5098 u120 120),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u106 Z2175 106),Z6218,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z2947 57),(R Z7076 u16 16),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z678 u16 16),Z4674,(R Z678 u16 16),(R Z678 u16 16)⟩,⟨Z1531,(R Z5336 u120 120),Z1531,Z1531⟩,⟨Z2345,Z6466,Z2345,Z2345⟩,⟨Z3359,Z7251,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3637,(R Z7462 u16 16),(R u4 Z152 4)⟩,⟨(R u53 Z1036 53),(R Z4844 u78 78),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u68 Z1857 68),(R Z5707 u126 126),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2613,Z6775,Z2613,Z2613⟩⟩,⟨⟨(R Z328 u79 79),Z3861,Z7742,(R Z328 u79 79)⟩,⟨Z1186,(R Z4971 u79 79),Z1186,Z1186⟩,⟨Z2010,Z5974,Z2010,Z2010⟩,⟨(R u53 Z2760 53),(R Z6939 u16 16),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4246 u126 126),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1391 u123 123),Z5159,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2214,Z6276,Z2214,Z2214⟩,⟨(R u64 Z3070 64),Z7118,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4716 u120 120) u126 126),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u96 (R u95 Z1637 95) 96),(R Z5414 u120 120),(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨Z2401,Z6540,Z2401,Z2401⟩,⟨Z3422,(R Z7296 u16 16),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3683,(R Z7486 u16 16),(R u68 Z169 68)⟩,⟨Z1087,(R (R Z4879 u78 78) u120 120),Z1087,Z1087⟩,⟨(R u117 Z1907 117),(R Z5750 u126 126),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2671,Z6803,Z2671,Z2671⟩⟩,⟨⟨(R u68 Z371 68),(R Z3980 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1265 121),(R (R Z5032 u79 79) u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2033,Z6070,Z2033,Z2033⟩,⟨(R u53 Z2820 53),Z6986,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z595,(R Z4356 u120 120),Z595,Z595⟩,⟨(R u96 Z1433 96),Z5191,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2242,(R Z6328 u16 16),Z2242,Z2242⟩,⟨(R u64 Z3170 64),(R Z7173 u16 16),(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨Z911,(R (R Z4743 u78 78) u79 79),Z911,Z911⟩,⟨Z1712,Z5496,Z1712,Z1712⟩,⟨Z2417,Z6610,Z2417,Z2417⟩,⟨Z3489,Z7332,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3498,Z7341,(R u1 Z9 1)⟩,⟨Z917,(R (R Z4750 u78 78) u79 79),Z917,Z917⟩,⟨(R u106 Z1743 106),(R Z5505 u120 120),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2438,Z6634,Z2438,Z2438⟩⟩,⟨⟨(R u68 Z174 68),Z3721,Z7509,(R u68 Z174 68)⟩,⟨Z1098,(R (R Z4890 u78 78) u120 120),Z1098,Z1098⟩,⟨(R u117 Z1917 117),Z5795,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2694,Z6821,Z2694,Z2694⟩⟩,⟨⟨(R u68 Z379 68),(R Z3988 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1276 121),(R Z5044 u79 79),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2060,Z6086,Z2060,Z2060⟩,⟨(R u117 Z2845 117),Z6998,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z603,Z4374,Z603,Z603⟩,⟨Z1444,Z5207,Z1444,Z1444⟩,⟨(R u48 Z2261 48),(R Z6340 u16 16),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3211,Z7182,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3546,(R Z7405 u16 16),(R u65 Z27 65)⟩,⟨Z968,(R (R Z4782 u78 78) u126 126),Z968,Z968⟩,⟨Z1791,Z5565,Z1791,Z1791⟩,⟨(R u48 Z2465 48),Z6694,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z243,Z3763,Z7633,Z243⟩,⟨Z1121,(R Z4909 u79 79),Z1121,Z1121⟩,⟨Z1963,(R Z5832 u120 120),Z1963,Z1963⟩,⟨(R u53 Z2728 53),Z6871,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z436,(R (R Z4105 u79 79) u120 120),Z436,Z436⟩,⟨Z1319,Z5072,Z1319,Z1319⟩,⟨(R u121 Z2121 121),Z6170,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2926 57),Z7058,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z658,(R Z4538 u120 120),Z658,Z658⟩,⟨Z1506,Z5306,Z1506,Z1506⟩,⟨Z2321,Z6418,Z2321,Z2321⟩,⟨Z3323,Z7217,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3591,(R Z7438 u16 16),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1006 68),(R Z4812 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1828 4),(R Z5661 u126 126),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2581,(R Z6749 u16 16),Z2581,Z2581⟩⟩,⟨⟨Z289,Z3808,Z7683,Z289⟩,⟨(R u95 Z1157 95),(R Z4949 u79 79),(R u95 Z1157 95),(R u95 Z1157 95)⟩,⟨Z1986,(R Z5868 u126 126),Z1986,Z1986⟩,⟨(R u117 Z2748 117),(R Z6917 u16 16),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z515,(R Z4182 u126 126),Z515,Z515⟩,⟨(R Z1364 u31 31),(R Z5111 u120 120),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R (R u106 Z2186 106) u122 122),Z6238,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u57 Z2955 57),Z7083,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z728 u16 16) u31 31),(R Z4686 u126 126),(R (R Z728 u16 16) u31 31),(R (R Z728 u16 16) u31 31)⟩,⟨(R u96 (R u95 Z1583 95) 96),(R Z5369 u120 120),(R u96 (R u95 Z1583 95) 96),(R u96 (R u95 Z1583 95) 96)⟩,⟨(R u48 Z2351 48),Z6486,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3378,Z7268,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3645,(R Z7470 u16 16),(R u4 Z157 4)⟩,⟨(R u117 Z1056 117),(R Z4854 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1864 68),Z5726,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2645,(R Z6782 u16 16),Z2645,Z2645⟩⟩,⟨⟨Z334,Z3876,Z7756,Z334⟩,⟨(R u96 Z1210 96),(R (R Z4998 u79 79) u120 120),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2018,Z5990,Z2018,Z2018⟩,⟨(R u117 Z2786 117),(R Z6944 u16 16),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z566 4),Z4304,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1415 u32 32),(R Z5170 u126 126),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2222,Z6286,Z2222,Z2222⟩,⟨(R (R (R Z3100 u122 122) u123 123) u128 128),Z7131,(R (R (R Z3100 u122 122) u123 123) u128 128),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z882,Z4728,Z882,Z882⟩,⟨(R u96 Z1646 96),(R Z5429 u126 126),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2406 48),Z6548,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3441,(R Z7302 u16 16),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3505,Z7356,(R u1 Z14 1)⟩,⟨Z930,(R Z4754 u78 78),Z930,Z930⟩,⟨Z1750,Z5521,Z1750,Z1750⟩,⟨(R Z2448 u112 112),Z6654,(R Z2448 u112 112),(R Z2448 u112 112)⟩⟩,⟨⟨(R u1 Z186 1),Z3727,Z7527,(R u1 Z186 1)⟩,⟨Z1103,(R (R Z4894 u78 78) u120 120),Z1103,Z1103⟩,⟨Z1937,Z5808,Z1937,Z1937⟩,⟨Z2706,Z6827,Z2706,Z2706⟩⟩,⟨⟨(R u1 Z392 1),(R Z4030 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1282,(R Z5048 u79 79),Z1282,Z1282⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z6110 u16 16),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u64 Z2874 64),Z7023,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨Z615,(R Z4407 u120 120),Z615,Z615⟩,⟨(R Z1471 u31 31),(R Z5233 u126 126),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u106 Z2272 106),Z6358,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u64 Z3266 64),(R Z7190 u16 16),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3566,(R Z7420 u16 16),(R u65 Z31 65)⟩,⟨(R u4 Z976 4),(R Z4794 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1803,(R Z5579 u126 126),Z1803,Z1803⟩,⟨(R u48 (R Z2476 u16 16) 48),Z6721,(R u48 (R Z2476 u16 16) 48),(R u48 (R Z2476 u16 16) 48)⟩⟩,⟨⟨Z251,Z3784,Z7646,Z251⟩,⟨Z1125,(R Z4920 u79 79),Z1125,Z1125⟩,⟨Z1967,Z5836,Z1967,Z1967⟩,⟨(R u53 Z2735 53),Z6887,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4114 u79 79) u126 126),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1326,Z5079,Z1326,Z1326⟩,⟨(R u121 Z2128 121),Z6194,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2939 121),(R Z7068 u16 16),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z662,(R Z4614 u126 126),Z662,Z662⟩,⟨Z1510,(R Z5310 u126 126),Z1510,Z1510⟩,⟨Z2328,Z6434,Z2328,Z2328⟩,⟨Z3339,Z7234,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3596,(R Z7442 u16 16),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1013 68),(R (R Z4822 u78 78) u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1836 4),Z5681,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2599,Z6760,Z2599,Z2599⟩⟩,⟨⟨Z301,Z3830,Z7694,Z301⟩,⟨(R u95 Z1164 95),(R Z4955 u79 79),(R u95 Z1164 95),(R u95 Z1164 95)⟩,⟨Z2002,(R Z5872 u126 126),Z2002,Z2002⟩,⟨(R u117 Z2752 117),Z6929,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z535,Z4212,Z535,Z535⟩,⟨(R u95 Z1372 95),Z5129,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2194,Z6253,Z2194,Z2194⟩,⟨(R u57 Z3011 57),Z7101,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),(R Z4696 u120 120),(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨(R u95 Z1590 95),(R Z5395 u126 126),(R u95 Z1590 95),(R u95 Z1590 95)⟩,⟨Z2358,Z6502,Z2358,Z2358⟩,⟨Z3386,Z7280,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3670,(R Z7476 u16 16),(R u68 Z162 68)⟩,⟨(R u117 Z1064 117),(R Z4868 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1879 53),(R Z5730 u126 126),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2661 u123 123),(R Z6787 u16 16),(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u4 Z346 4),Z3881,Z7837,(R u4 Z346 4)⟩,⟨(R u96 Z1219 96),(R (R Z5008 u79 79) u120 120),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2025,Z6010,Z2025,Z2025⟩,⟨(R u53 Z2807 53),Z6972,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z581 68),Z4314,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1421 96),(R Z5181 u126 126),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2230,(R Z6306 u16 16),Z2230,Z2230⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7135,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z890,(R (R Z4734 u78 78) u79 79),Z890,Z890⟩,⟨(R u1 Z1668 1),(R Z5460 u120 120),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u48 Z2410 48),Z6557,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3458,Z7308,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3530,Z7374,(R u1 Z18 1)⟩,⟨Z941,(R (R Z4764 u78 78) u120 120),Z941,Z941⟩,⟨Z1765,(R Z5540 u126 126),Z1765,Z1765⟩,⟨(R (R Z2452 u79 79) u112 112),Z6664,(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩⟩,⟨⟨(R u65 Z208 65),Z3735,Z7574,(R u65 Z208 65)⟩,⟨Z1110,(R (R Z4898 u78 78) u120 120),Z1110,Z1110⟩,⟨Z1948,(R Z5813 u120 120),Z1948,Z1948⟩,⟨(R Z2715 u120 120),Z6840,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4042 u78 78) u126 126),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1302,(R (R (R Z5052 u79 79) u120 120) u126 126),Z1302,Z1302⟩,⟨(R u57 Z2095 57),Z6126,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u64 Z2879 64),(R Z7038 u16 16),(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z645,(R Z4416 u126 126),Z645,Z645⟩,⟨(R u95 Z1475 95),Z5259,(R u95 Z1475 95),(R u95 Z1475 95)⟩,⟨(R u106 Z2284 106),Z6374,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u64 (R u48 Z3272 48) 64),(R Z7195 u16 16),(R u64 (R u48 Z3272 48) 64),(R u64 (R u48 Z3272 48) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3577,(R Z7426 u16 16),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z984 4),(R Z4798 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1814,(R Z5584 u126 126),Z1814,Z1814⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6735,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z264,Z3791,Z7650,Z264⟩,⟨Z1129,(R Z4928 u79 79),Z1129,Z1129⟩,⟨Z1971,(R Z5859 u120 120),Z1971,Z1971⟩,⟨(R u117 Z2739 117),Z6895,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u106 Z476 106),Z4126,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R Z1337 u122 122),(R Z5086 u126 126),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u106 Z2169 106),Z6210,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z2943 121),(R Z7072 u16 16),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z672,(R Z4634 u120 120),Z672,Z672⟩,⟨Z1520,Z5324,Z1520,Z1520⟩,⟨Z2336,Z6454,Z2336,Z2336⟩,⟨Z3353,Z7242,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3632,(R Z7450 u16 16),(R u4 Z144 4)⟩,⟨Z1023,(R Z4838 u78 78),Z1023,Z1023⟩,⟨(R u68 Z1851 68),(R (R Z5703 u120 120) u126 126),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2608 u122 122),Z6768,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨Z306,Z3837,Z7720,Z306⟩,⟨(R u95 Z1175 95),(R (R Z4962 u79 79) u120 120),(R u95 Z1175 95),(R u95 Z1175 95)⟩,⟨Z2007,Z5966,Z2007,Z2007⟩,⟨(R u53 Z2756 53),(R Z6935 u16 16),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4238 u120 120),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u95 Z1379 95),(R Z5144 u120 120),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2207,Z6266,Z2207,Z2207⟩,⟨(R u57 Z3015 57),Z7114,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4706,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 (R u95 Z1633 95) 96),(R Z5410 u126 126),(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨Z2368,Z6526,Z2368,Z2368⟩,⟨Z3417,(R Z7293 u16 16),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3679,(R Z7481 u16 16),(R u68 Z166 68)⟩,⟨Z1070,(R (R Z4874 u78 78) u126 126),Z1070,Z1070⟩,⟨(R u117 Z1900 117),(R Z5747 u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2667,(R Z6791 u16 16),Z2667,Z2667⟩⟩,⟨⟨(R u68 Z365 68),Z3885,Z7846,(R u68 Z365 68)⟩,⟨(R u57 Z1239 57),(R (R Z5025 u79 79) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2029,Z6061,Z2029,Z2029⟩,⟨(R u53 Z2817 53),Z6979,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4353 u120 120),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1429,(R (R Z5188 u120 120) u126 126),Z1429,Z1429⟩,⟨(R Z2239 u123 123),(R Z6318 u16 16),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7160,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z901,(R (R Z4739 u78 78) u79 79),Z901,Z901⟩,⟨(R u65 Z1698 65),(R Z5484 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2414,Z6562,Z2414,Z2414⟩,⟨Z3465,Z7326,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3540,Z7392,(R u65 Z23 65)⟩,⟨Z961,(R Z4772 u78 78),Z961,Z961⟩,⟨Z1787,(R Z5557 u126 126),Z1787,Z1787⟩,⟨(R u64 (R u48 Z2457 48) 64),Z6680,(R u64 (R u48 Z2457 48) 64),(R u64 (R u48 Z2457 48) 64)⟩⟩,⟨⟨(R u65 Z218 65),Z3741,Z7593,(R u65 Z218 65)⟩,⟨Z1116,(R Z4902 u78 78),Z1116,Z1116⟩,⟨Z1957,(R Z5826 u126 126),Z1957,Z1957⟩,⟨(R u53 Z2722 53),Z6845,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4056 u79 79),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1313,(R (R Z5056 u79 79) u126 126),Z1313,Z1313⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6142,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2917 57),Z7050,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4498 u120 120),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u95 Z1487 95),(R Z5283 u126 126),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2316,Z6406,Z2316,Z2316⟩,⟨(R u64 (R u48 Z3281 48) 64),(R Z7199 u16 16),(R u64 (R u48 Z3281 48) 64),(R u64 (R u48 Z3281 48) 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3583,(R Z7431 u16 16),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z990 4),(R Z4808 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1818,Z5655,Z1818,Z1818⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6740,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z277,Z3801,Z7667,Z277⟩,⟨(R Z1151 u31 31),(R (R Z4935 u79 79) u126 126),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z1975,(R (R Z5864 u120 120) u126 126),Z1975,Z1975⟩,⟨(R u117 Z2743 117),Z6907,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z500,Z4170,Z500,Z500⟩,⟨Z1341,(R Z5100 u126 126),Z1341,Z1341⟩,⟨(R u106 Z2177 106),Z6222,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2948 57),(R Z7077 u16 16),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z716,Z4676,Z716,Z716⟩,⟨(R u96 Z1537 96),(R Z5338 u126 126),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2346,Z6470,Z2346,Z2346⟩,⟨Z3372,Z7252,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3639,(R Z7464 u16 16),(R u4 Z153 4)⟩,⟨(R u53 Z1038 53),(R Z4846 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1859 68),Z5717,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2623,Z6776,Z2623,Z2623⟩⟩,⟨⟨(R Z329 u79 79),Z3866,Z7745,(R Z329 u79 79)⟩,⟨(R Z1203 u32 32),(R (R Z4975 u79 79) u120 120),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2011,Z5978,Z2011,Z2011⟩,⟨(R u53 Z2761 53),(R Z6940 u16 16),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4248 u126 126),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1394,(R Z5161 u120 120),Z1394,Z1394⟩,⟨Z2215,Z6278,Z2215,Z2215⟩,⟨(R u64 Z3071 64),Z7122,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4718 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u96 (R u95 Z1638 95) 96),(R Z5415 u126 126),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨(R u48 Z2402 48),Z6541,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3424,(R Z7297 u16 16),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3684,Z7501,(R u68 Z170 68)⟩,⟨Z1088,(R Z4880 u78 78),Z1088,Z1088⟩,⟨(R u117 Z1909 117),(R Z5752 u126 126),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2675,Z6806,Z2675,Z2675⟩⟩,⟨⟨(R u68 Z372 68),(R Z3982 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1268 121),(R (R Z5034 u79 79) u126 126),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u48 Z2038 48),Z6074,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u53 Z2821 53),Z6994,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z599,(R Z4362 u126 126),Z599,Z599⟩,⟨Z1435,(R Z5192 u126 126),Z1435,Z1435⟩,⟨(R u48 Z2247 48),(R Z6330 u16 16),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u64 Z3171 64),Z7174,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z913,(R (R Z4746 u78 78) u79 79),Z913,Z913⟩,⟨(R Z1734 u42 42),(R Z5499 u120 120),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2418,Z6614,Z2418,Z2418⟩,⟨Z3491,Z7333,Z3491,Z3491⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36527 ok36527)
