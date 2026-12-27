import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s26194 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 139648581017726) (lf 90117) (lf 90117)) (node (lf 127005338443943) (lf 9371873829932193398836) (lf 127005338443943) (lf 127005338443943)) (node (lf 15638012101) (lf 140752723689542) (lf 15638012101) (lf 15638012101)) (node (lf 2007267) (lf 855775194974240806) (lf 2007267) (lf 2007267))) (node (node (lf 7379454317793767374980) (lf 10604118044) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 7010555477762724118670) (lf 1144027563506221134) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 48933972254741) (lf 1153030365653811212) (lf 48933972254741) (lf 48933972254741)) (node (lf 14093884496544902529118) (lf 120959030509630) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14161191059) (lf 102265185501242) (lf 14161191059) (lf 14161191059)) (node (lf 12416614568) (lf 1022413881831981068) (lf 12416614568) (lf 12416614568)) (node (lf 53332690034775) (lf 990893083023835156) (lf 53332690034775) (lf 53332690034775)) (lf 3227941)) (node (node (lf 33537319477275) (lf 117655261069356) (lf 33537319477275) (lf 33537319477275)) (node (lf 4228358177) (lf 1022421579755667488) (lf 4228358177) (lf 4228358177)) (node (lf 614443) (lf 140747823890458) (lf 614443) (lf 614443)) (lf 3408231))) (node (node (node (lf 1204363) (lf 95666572230702) (lf 1204363) (lf 1204363)) (node (lf 7046897705) (lf 12080382004) (lf 7046897705) (lf 7046897705)) (node (lf 1679437) (lf 1152999579327774732) (lf 1679437) (lf 1679437)) (node (lf 8389566549) (lf 1153024870511509552) (lf 8389566549) (lf 8389566549))) (node (node (lf 42333143965709) (lf 954862082686615580) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879645328) (lf 139652204838996) (lf 11879645328) (lf 11879645328)) (node (lf 8117540287063797563540) (lf 1153009475066789902) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17249059068) (lf 140753059414120) (lf 17249059068) (lf 17249059068))) (node (node (lf 810731505810817156) (lf 14362591318) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015911211163) (lf 1022424877082640398) (lf 105015911211163) (lf 105015911211163)) (node (lf 843875) (lf 1044956069761974292) (lf 843875) (lf 843875)) (lf 3424567)) (node (node (lf 87421577519247) (lf 139646433361964) (lf 87421577519247) (lf 87421577519247)) (node (lf 13624729795) (lf 140752723410980) (lf 13624729795) (lf 13624729795)) (node (lf 1941613) (lf 7969822190140798730272) (lf 1941613) (lf 1941613)) (lf 3359091))) (node (node (node (lf 122887) (lf 1135009369605242938) (lf 122887) (lf 122887)) (node (lf 12550791339) (lf 963872580879171642) (lf 12550791339) (lf 12550791339)) (node (lf 1695823) (lf 1153006176397639692) (lf 1695823) (lf 1695823)) (node (lf 974951) (lf 140749300285488) (lf 974951) (lf 974951))) (node (node (lf 96217938927759) (lf 963886874261880860) (lf 96217938927759) (lf 96217938927759)) (node (lf 31339638464533) (lf 786522) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116066455) (lf 1153030365788028942) (lf 135804116066455) (lf 135804116066455)) (lf 3260681)) (node (node (lf 2214797335) (lf 17046945918) (lf 2214797335) (lf 2214797335)) (node (lf 8389107765) (lf 124809334915092) (lf 8389107765) (lf 8389107765)) (node (lf 57731273252903) (lf 1153024868766679062) (lf 57731273252903) (lf 57731273252903)) (lf 3227973)) (node (node (lf 88521290481808) (lf 927837188266770478) (lf 88521290481808) (lf 88521290481808)) (node (lf 8412670170696942895236) (lf 1022435874480783408) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7584211023) (lf 1153029267484344352) (lf 7584211023) (lf 7584211023)) (lf 3441023))) (node (node (node (lf 598057) (lf 15301640199) (lf 598057) (lf 598057)) (node (lf 26941189316623) (lf 9371909871923351961676) (lf 26941189316623) (lf 26941189316623)) (node (lf 113263389507728) (lf 6936804511016068513804) (lf 113263389507728) (lf 113263389507728)) (node (lf 1711436586065690684) (lf 140749837156408) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 10805715087) (lf 15301640220) (lf 10805715087) (lf 10805715087)) (node (lf 9002857885867424759956) (lf 138553766936676) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311374647496) (lf 990879888884105236) (lf 119311374647496) (lf 119311374647496)) (lf 3326229)) (node (node (lf 12416458905) (lf 1144013269854748716) (lf 12416458905) (lf 12416458905)) (node (lf 1040447) (lf 140752723296278) (lf 1040447) (lf 1040447)) (node (lf 62129454243913) (lf 6789194537325686030362) (lf 62129454243913) (lf 62129454243913)) (lf 3342681)) (node (node (lf 55528894341157) (lf 11677859886) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486466154191170060422) (lf 1022424880169648188) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13577312605488510992432) (lf 7231952429390097743908) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 126452897726492)))) (node (node (node (node (lf 548871) (lf 102263507337260) (lf 548871) (lf 548871)) (node (lf 1035920284480454790) (lf 963869282344288308) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1663051) (lf 140752723837016) (lf 1663051) (lf 1663051)) (node (lf 2023651) (lf 140748629196838) (lf 2023651) (lf 2023651))) (node (node (lf 1812062219) (lf 95660598984732) (lf 1812062219) (lf 1812062219)) (node (lf 8781505959783715618958) (lf 138552290541646) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 119311307530389) (lf 1044956069225103372) (lf 119311307530389) (lf 119311307530389)) (node (lf 115457101795695841518534718) (lf 140752253911108) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12013756563) (lf 13691502668) (lf 12013756563) (lf 12013756563)) (node (lf 101716906541208) (lf 1022425976460066828) (lf 101716906541208) (lf 101716906541208)) (node (lf 69825498701911) (lf 7231970434992514236436) (lf 69825498701911) (lf 69825498701911)) (lf 3227943)) (node (node (lf 18143888187405) (lf 126450683035692) (lf 18143888187405) (lf 18143888187405)) (node (lf 4094107697) (lf 124809335013408) (lf 4094107697) (lf 4094107697)) (node (lf 2056429) (lf 990883188224344096) (lf 2056429) (lf 2056429)) (lf 3260777))) (node (node (node (lf 1597587) (lf 1144009971790233646) (lf 1597587) (lf 1597587)) (node (lf 15637749927) (lf 9298194940028278063156) (lf 15637749927) (lf 15637749927)) (node (lf 14832738507) (lf 6936642381429482881036) (lf 14832738507) (lf 14832738507)) (node (lf 7852433461) (lf 855780692532379696) (lf 7852433461) (lf 7852433461))) (node (node (lf 81000834017446539126980612) (lf 1144013269854748700) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 483379) (lf 117655261151318) (lf 483379) (lf 483379)) (node (lf 9003002018649834291348) (lf 1153012773601722382) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3195139)) (node (node (lf 954862087250813060) (lf 1294426) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9224218816401005428890) (lf 140752723230734) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1859747) (lf 5903651740395191353366) (lf 1859747) (lf 1859747)) (lf 3440955)) (node (node (lf 7010483411371519295630) (lf 7896017207143898185774) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 46734412161093) (lf 1022421580158320678) (lf 46734412161093) (lf 46734412161093)) (node (lf 7584194605) (lf 7969840204539308245024) (lf 7584194605) (lf 7584194605)) (lf 3187075))) (node (node (node (lf 1171591) (lf 116557158940756) (lf 1171591) (lf 1171591)) (node (lf 837765199679471754) (lf 102261024571450) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12322920488879339945998) (lf 7969714092754625363980) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577781975) (lf 990895284463042616) (lf 16577781975) (lf 16577781975))) (node (node (lf 113811198828687) (lf 117653784674332) (lf 113811198828687) (lf 113811198828687)) (node (lf 101716973740181) (lf 139646433362010) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076770979996205891734) (lf 1153049057485979662) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3195149)) (node (node (lf 3825410069) (lf 963865983540641836) (lf 3825410069) (lf 3825410069)) (node (lf 68723570810909) (lf 1022405086409916438) (lf 68723570810909) (lf 68723570810909)) (node (lf 131407277777095) (lf 1153040261929697302) (lf 131407277777095) (lf 131407277777095)) (lf 3211591)) (node (node (lf 10805772432) (lf 963865983809404974) (lf 10805772432) (lf 10805772432)) (node (lf 47834058006599) (lf 140749300326448) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449927727) (lf 972865486751203360) (lf 7449927727) (lf 7449927727)) (lf 116557158711303))) (node (node (node (lf 1384583) (lf 1144040758250029158) (lf 1384583) (lf 1384583)) (node (lf 91277957943849737030778894) (lf 1144026463994773580) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1728595) (lf 990893082486964236) (lf 1728595) (lf 1728595)) (node (lf 141304224719037) (lf 1153029269363392572) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 11879456909) (lf 138546787516444) (lf 11879456909) (lf 11879456909)) (node (lf 4228325415) (lf 139653412798566) (lf 4228325415) (lf 4228325415)) (node (lf 119311374549144) (lf 990882087907393556) (lf 119311374549144) (lf 119311374549144)) (lf 3277079)) (node (node (lf 50031738724379) (lf 102262098051116) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823216705583) (lf 1022413882771505178) (lf 69823216705583) (lf 69823216705583)) (node (lf 1049465172316979368) (lf 6936804518712649908250) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3490139)) (node (node (lf 810740302977712260) (lf 7896044232040197341236) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 4899528773) (lf 140754334220348) (lf 4899528773) (lf 4899528773)) (node (lf 974965) (lf 8560145024297365651492) (lf 974965) (lf 974965)) (lf 139646903238684)))) (node (node (node (node (lf 548883) (lf 1089580) (lf 548883) (lf 548883)) (node (lf 2751782949) (lf 9298122882434240004148) (lf 2751782949) (lf 2751782949)) (node (lf 6107553867) (lf 17181925596) (lf 6107553867) (lf 6107553867)) (node (lf 2056403) (lf 7231952435987167510576) (lf 2056403) (lf 2056403))) (node (node (lf 13624254603) (lf 6040158236) (lf 13624254603) (lf 13624254603)) (node (lf 62125695688749) (lf 14227816532) (lf 62125695688749) (lf 62125695688749)) (node (lf 134705007239381) (lf 6124985643284297842702) (lf 134705007239381) (lf 134705007239381)) (node (lf 1153061709118619886) (lf 140752253927494) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 46731190542357) (lf 1144027565653999694) (lf 46731190542357) (lf 46731190542357)) (node (lf 94905178124558541550600218) (lf 1044959917515800588) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 69825364451407) (lf 1153024868632461332) (lf 69825364451407) (lf 69825364451407)) (lf 3440941)) (node (node (lf 10478020867438799962132) (lf 7516979244) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1441185969646010416) (lf 1022408385884373028) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 2056431) (lf 7010555469509138186272) (lf 2056431) (lf 2056431)) (lf 3285391))) (node (node (node (lf 172037) (lf 98964972896308) (lf 172037) (lf 172037)) (node (lf 12416589993) (lf 138550545711156) (lf 12416589993) (lf 12416589993)) (node (lf 15906480325) (lf 5903633720499123699724) (lf 15906480325) (lf 15906480325)) (node (lf 16443547861) (lf 1153029268558086192) (lf 16443547861) (lf 16443547861))) (node (node (lf 112159649513604) (lf 1144016568389681180) (lf 112159649513604) (lf 112159649513604)) (node (lf 12148170915) (lf 125358687682646) (lf 12148170915) (lf 12148170915)) (node (lf 48934106488855) (lf 1153018271159943182) (lf 48934106488855) (lf 48934106488855)) (lf 3449251)) (node (node (lf 118208171548823) (lf 138549069316192) (lf 118208171548823) (lf 118208171548823)) (node (lf 4094124077) (lf 1022405086275698708) (lf 4094124077) (lf 4094124077)) (node (lf 130307766132933) (lf 1153009475603660822) (lf 130307766132933) (lf 130307766132933)) (lf 3350935)) (node (node (lf 855771900802154638) (lf 9371756733043346669614) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 97926681115943860034904068) (lf 124809335062566) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 8389500973) (lf 1153024869437767712) (lf 8389500973) (lf 8389500973)) (lf 3416479))) (node (node (node (lf 139271) (lf 14362386518) (lf 139271) (lf 139271)) (node (lf 33538124849165) (lf 12483035194) (lf 33538124849165) (lf 33538124849165)) (node (lf 16040714439) (lf 7231862344203410636812) (lf 16040714439) (lf 16040714439)) (node (lf 1007675) (lf 990896383974686776) (lf 1007675) (lf 1007675))) (node (node (lf 1187857) (lf 1144031961552699420) (lf 1187857) (lf 1187857)) (node (lf 103916265447589) (lf 15435874400) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287348821) (lf 6493947549655459119124) (lf 53332287348821) (lf 53332287348821)) (lf 3211535)) (node (node (lf 5973155865) (lf 1144009971319816236) (lf 5973155865) (lf 5973155865)) (node (lf 138551150198964) (lf 1022418280549646358) (lf 138551150198964) (lf 138551150198964)) (node (lf 135805189808295) (lf 6493974574551758274586) (lf 135805189808295) (lf 135805189808295)) (lf 3457357)) (node (node (lf 11476967587) (lf 95665028546606) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821732469624815622) (lf 1022420481854636088) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 17114718439) (lf 140752253616160) (lf 17114718439) (lf 17114718439)) (lf 112159112134684))) (node (node (node (lf 1384581) (lf 17046683655) (lf 1384581) (lf 1384581)) (node (lf 97318524477583) (lf 963883575995449422) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430150867) (lf 7969840193544191967244) (lf 14430150867) (lf 14430150867)) (node (lf 139104664395965) (lf 1153040264479834172) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1450129) (lf 95668115193900) (lf 1450129) (lf 1450129)) (node (lf 4228177943) (lf 139654889193596) (lf 4228177943) (lf 4228177943)) (node (lf 12765696389844702937114) (lf 6789194534027151147028) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3277083)) (node (node (lf 102815008776331) (lf 113255738097708) (lf 102815008776331) (lf 102815008776331)) (node (lf 140200551866527) (lf 124809334964250) (lf 140200551866527) (lf 140200551866527)) (node (lf 909421) (lf 7969840201240773361690) (lf 909421) (lf 909421)) (lf 3408225)) (node (node (lf 1026919682362613892) (lf 9371783757939645825076) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 7047028805) (lf 124809335308356) (lf 7047028805) (lf 7047028805)) (node (lf 974931) (lf 7010555472807673069606) (lf 974931) (lf 974931)) (lf 102265185689658)))) (node (node (node (node (lf 1204357) (lf 837765197128482862) (lf 1204357) (lf 1204357)) (node (lf 3288670245) (lf 12080332852) (lf 3288670245) (lf 3288670245)) (node (lf 13758980235) (lf 5903597691702104670220) (lf 13758980235) (lf 13758980235)) (node (lf 1728691) (lf 7231970450385677025328) (lf 1728691) (lf 1728691))) (node (node (lf 11476885643) (lf 138546786959388) (lf 11476885643) (lf 11476885643)) (node (lf 97318457376912) (lf 126458065109076) (lf 97318457376912) (lf 97318457376912)) (node (lf 134704738771093) (lf 1153006176531857422) (lf 134704738771093) (lf 134704738771093)) (node (lf 1148555360443678910) (lf 140752254074968) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 83418980840614172431630340) (lf 1144030864188883028) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103916399648939) (lf 1022407284896333838) (lf 103916399648939) (lf 103916399648939)) (node (lf 1585320401457315872) (lf 1153030366190682132) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3440943)) (node (node (lf 105014166282395) (lf 1144039658134208556) (lf 105014166282395) (lf 105014166282395)) (node (lf 1597507) (lf 1022424878559035428) (lf 1597507) (lf 1597507)) (node (lf 1859755) (lf 1153018272367902752) (lf 1859755) (lf 1859755)) (lf 3457393))) (node (node (node (lf 1220741) (lf 1135006071070359604) (lf 1220741) (lf 1220741)) (node (lf 3154485291) (lf 927843784262795322) (lf 3154485291) (lf 3154485291)) (node (lf 15906480269) (lf 6789095450437302304780) (lf 15906480269) (lf 15906480269)) (node (lf 8523800679) (lf 1153040263674527792) (lf 8523800679) (lf 8523800679))) (node (node (lf 9961448974183116652550) (lf 113255738097692) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 837768498751226002) (lf 1144031961552912470) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 135804250415303) (lf 990896381156114446) (lf 135804250415303) (lf 135804250415303)) (lf 3383707)) (node (node (lf 963853893275631750) (lf 15436333158) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 68723570860077) (lf 1022420479438716948) (lf 68723570860077) (lf 68723570860077)) (node (lf 8707908163813707907236) (lf 1153018271696814102) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3473729)) (node (node (lf 6509830169) (lf 7896134300734210031662) (lf 6509830169) (lf 6509830169)) (node (lf 125907840344261) (lf 1022420481317765168) (lf 125907840344261) (lf 125907840344261)) (node (lf 16980484301) (lf 1153025968949411872) (lf 16980484301) (lf 16980484301)) (lf 3539325))) (node (node (node (lf 204817) (lf 1106016) (lf 204817) (lf 204817)) (node (lf 90673421238059478307602444) (lf 12483166266) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13893214409) (lf 6936768482219049484300) (lf 13893214409) (lf 13893214409)) (node (lf 2072701) (lf 990910677626060856) (lf 2072701) (lf 2072701))) (node (node (lf 2214731789) (lf 138546787336220) (lf 2214731789) (lf 2214731789)) (node (lf 103915996881045) (lf 126459138850916) (lf 103915996881045) (lf 103915996881045)) (node (lf 12691792317210438467608) (lf 6493974571253223391252) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3178773)) (node (node (lf 14563877015) (lf 98962086723628) (lf 14563877015) (lf 14563877015)) (node (lf 516155) (lf 1022435872735952918) (lf 516155) (lf 516155)) (node (lf 9076870067985174806694) (lf 7969714100451206758426) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3178841)) (node (node (lf 12013887651) (lf 11677728814) (lf 12013887651) (lf 12013887651)) (node (lf 127008023044291) (lf 124809335210040) (lf 127008023044291) (lf 127008023044291)) (node (lf 17114718383) (lf 6936768495413189017636) (lf 17114718383) (lf 17114718383)) (lf 125353251864604))) (node (node (node (lf 1646737) (lf 113260301500444) (lf 1646737) (lf 1646737)) (node (lf 105015105904807) (lf 9371909873022863589454) (lf 105015105904807) (lf 105015105904807)) (node (lf 14430134419) (lf 990896381021896716) (lf 14430134419) (lf 14430134419)) (node (lf 9445872513900345000124) (lf 140750105591868) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1812127763) (lf 1294380) (lf 1812127763) (lf 1812127763)) (node (lf 466997) (lf 1022401787203895308) (lf 466997) (lf 466997)) (node (lf 14832795852) (lf 1153018271562596372) (lf 14832795852) (lf 14832795852)) (lf 3244321)) (node (node (lf 102264984453258) (lf 14227767340) (lf 102264984453258) (lf 102264984453258)) (node (lf 139650796044446) (lf 1022408385615937568) (lf 139650796044446) (lf 139650796044446)) (node (lf 909411) (lf 1153025968546758682) (lf 909411) (lf 909411)) (lf 3514795)) (node (node (lf 6912598055) (lf 9371864822732938641460) (lf 6912598055) (lf 6912598055)) (node (lf 14564270279) (lf 1022435875957178438) (lf 14564270279) (lf 14564270279)) (node (lf 679987) (lf 990893084231794726) (lf 679987) (lf 679987)) (lf 1294469))))) (node (node (node (node (node (lf 155653) (lf 139648581034110) (lf 155653) (lf 155653)) (node (lf 127005338427555) (lf 8412670159695316156468) (lf 127005338427555) (lf 127005338427555)) (node (lf 1777865) (lf 124809335472216) (lf 1777865) (lf 1777865)) (node (lf 2007251) (lf 8560145025396877279270) (lf 2007251) (lf 2007251))) (node (node (lf 1138699) (lf 1294364) (lf 1138699) (lf 1138699)) (node (lf 8781505959783715651750) (lf 13825212494) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12544308436063486623764) (lf 972854491634925580) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 14093884496544902529086) (lf 140752253861950) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10403111059) (lf 12483543098) (lf 10403111059) (lf 10403111059)) (node (lf 12416614552) (lf 1022420478901846028) (lf 12416614552) (lf 12416614552)) (node (lf 53332690034767) (lf 8560117993903508357140) (lf 53332690034767) (lf 53332690034767)) (lf 3309861)) (node (node (lf 15944730714125) (lf 14362001452) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228325425) (lf 1022424878290599968) (lf 4228325425) (lf 4228325425)) (node (lf 109412288176133264657432618) (lf 1153049058291286042) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3424615))) (node (node (node (lf 1335435) (lf 11678031918) (lf 1335435) (lf 1335435)) (node (lf 11342766245) (lf 1144013269855109172) (lf 11342766245) (lf 11342766245)) (node (lf 42336231399437) (lf 5682263784414951669772) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389566517) (lf 7305766433879904206896) (lf 8389566517) (lf 8389566517))) (node (node (lf 42334217805837) (lf 1035926877187244060) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466419) (lf 117654187360342) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406036) (lf 1153011674090078222) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2105598) (lf 140753058463838) (lf 2105598) (lf 2105598))) (node (node (lf 954846693886673028) (lf 1144031963700510806) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9224227824150620029098) (lf 1022435872199081998) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876195) (lf 140752253517844) (lf 1876195) (lf 1876195)) (lf 3473719)) (node (node (lf 105014032031895) (lf 16912449580) (lf 105014032031895) (lf 105014032031895)) (node (lf 14161600707) (lf 1022413883576811558) (lf 14161600707) (lf 14161600707)) (node (lf 7584194661) (lf 990893083829141536) (lf 7584194661) (lf 7584194661)) (lf 3424627))) (node (node (node (lf 188423) (lf 13691297868) (lf 188423) (lf 188423)) (node (lf 11745452171) (lf 963872581281824826) (lf 11745452171) (lf 11745452171)) (node (lf 43435743043599) (lf 6493974566855176880140) (lf 43435743043599) (lf 43435743043599)) (node (lf 974935) (lf 1153049059767681072) (lf 974935) (lf 974935))) (node (node (lf 113810124972175) (lf 116555749425180) (lf 113810124972175) (lf 113810124972175)) (node (lf 33538661720085) (lf 139646433230938) (lf 33538661720085) (lf 33538661720085)) (node (lf 1108004270019068102) (lf 1153040261392826382) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3293449)) (node (node (lf 3825410071) (lf 1144052854421438588) (lf 3825410071) (lf 3825410071)) (node (lf 4094009373) (lf 1044959918052671508) (lf 4094009373) (lf 4094009373)) (node (lf 108203214782563847118798918) (lf 990896381692985366) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3260741)) (node (node (lf 10805821592) (lf 113261375242286) (lf 10805821592) (lf 10805821592)) (node (lf 8412670172895966150788) (lf 124809335144496) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7584210991) (lf 8560181050895361425440) (lf 7584210991) (lf 7584210991)) (lf 3473791))) (node (node (node (lf 79791760605869320014184452) (lf 15436128358) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 34637904994319) (lf 1144026463994593356) (lf 34637904994319) (lf 34637904994319)) (node (lf 13826097296) (lf 7010591487311040937996) (lf 13826097296) (lf 13826097296)) (node (lf 14020088513050675347516) (lf 1153049060304551992) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11879456911) (lf 15435874332) (lf 11879456911) (lf 11879456911)) (node (lf 9002839869819446395028) (lf 139653278580836) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 977398781112287384) (lf 1153009475469443092) (lf 977398781112287384) (lf 977398781112287384)) (lf 3162391)) (node (node (lf 14563942553) (lf 927843783054671916) (lf 14563942553) (lf 14563942553)) (node (lf 8523341871) (lf 140754333909014) (lf 8523341871) (lf 8523341871)) (node (lf 13282128667113555558440) (lf 6936768489915630878746) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3359067)) (node (node (lf 88253503491431971867082756) (lf 1144009971320356910) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486466157489772093574) (lf 1022435875286089788) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 13577312605488510992432) (lf 1153022670682914852) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 7516422151)))) (node (node (node (node (lf 155659) (lf 116557158711340) (lf 155659) (lf 155659)) (node (lf 1035923583082487942) (lf 963869282746941492) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5302231115) (lf 15235514462) (lf 5302231115) (lf 5302231115)) (node (lf 2023635) (lf 1153049059096592422) (lf 2023635) (lf 2023635))) (node (node (lf 9597722763) (lf 98959536521244) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 139651802185806) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510330785941) (lf 140752253452300) (lf 121510330785941) (lf 121510330785941)) (node (lf 141304358953199) (lf 140750642462788) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 14161240211) (lf 113260301598798) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 1022435872064864268) (lf 1531963) (lf 1531963)) (node (lf 69825498701903) (lf 990895282047123476) (lf 69825498701903) (lf 69825498701903)) (lf 3309863)) (node (node (lf 33537319477269) (lf 7516930092) (lf 33537319477269) (lf 33537319477269)) (node (lf 4094107681) (lf 124805307940896) (lf 4094107681) (lf 4094107681)) (node (lf 1941707) (lf 1153012774809681952) (lf 1941707) (lf 1941707)) (lf 3359083))) (node (node (node (lf 1597603) (lf 1144009971924451374) (lf 1597603) (lf 1597603)) (node (lf 11879653541) (lf 9371981916323250487348) (lf 11879653541) (lf 11879653541)) (node (lf 13758980237) (lf 7231790286609372577804) (lf 13758980237) (lf 13758980237)) (node (lf 16980549861) (lf 8560145030894435418160) (lf 16980549861) (lf 16980549861))) (node (node (lf 81000834017453136398098436) (lf 954865381221548060) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 3959840803) (lf 14362083414) (lf 3959840803) (lf 3959840803)) (node (lf 1761367) (lf 6936768483318561112078) (lf 1761367) (lf 1761367)) (lf 3260675)) (node (node (lf 1237015) (lf 138549069316186) (lf 1237015) (lf 1237015)) (node (lf 9224227823600260169882) (lf 140754333843470) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876069) (lf 6936669408524805292054) (lf 1876069) (lf 1876069)) (lf 3473723)) (node (node (lf 720663361889681550) (lf 810743597954924590) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 97926090784102505085681668) (lf 1022424878693253158) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8389501029) (lf 990895282852429856) (lf 8389501029) (lf 8389501029)) (lf 3219847))) (node (node (node (lf 1237127) (lf 14228168788) (lf 1237127) (lf 1237127)) (node (lf 33538393350181) (lf 102262098313274) (lf 33538393350181) (lf 33538393350181)) (node (lf 100949364644899552838074382) (lf 990879888347234316) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1024123) (lf 846777891324133432) (lf 1024123) (lf 1024123))) (node (node (lf 6420178585566483398790) (lf 117654187327516) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 103915996995749) (lf 16912449626) (lf 103915996995749) (lf 103915996995749)) (node (lf 1108004270018969750) (lf 5903633724897170210836) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3244301)) (node (node (lf 5972893717) (lf 95663551791148) (lf 5972893717) (lf 5972893717)) (node (lf 68723570745373) (lf 1022407285433204758) (lf 68723570745373) (lf 68723570745373)) (node (lf 131407277777063) (lf 140752253534230) (lf 131407277777063) (lf 131407277777063)) (lf 3227975)) (node (node (lf 1335331) (lf 963865985285799982) (lf 1335331) (lf 1335331)) (node (lf 56630687948871) (lf 140752723509296) (lf 56630687948871) (lf 56630687948871)) (node (lf 8523735119) (lf 1153040262600785952) (lf 8523735119) (lf 8523735119)) (lf 1089543))) (node (node (node (lf 1646727) (lf 138547391594608) (lf 1646727) (lf 1646727)) (node (lf 105015240155307) (lf 139651667968076) (lf 105015240155307) (lf 105015240155307)) (node (lf 5839167571) (lf 8560117989505461846028) (lf 5839167571) (lf 5839167571)) (node (lf 141304224653533) (lf 1153030368875036732) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1187981) (lf 139646433361948) (lf 1187981) (lf 1187981)) (node (lf 4228325399) (lf 9372081023002843512934) (lf 4228325399) (lf 4228325399)) (node (lf 119311240331416) (lf 1153011674492731412) (lf 119311240331416) (lf 119311240331416)) (lf 3326231)) (node (node (lf 10404224881745549475850) (lf 12482723884) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 8523341871) (lf 1022420479841370138) (lf 8523341871) (lf 8523341871)) (node (lf 1049465172316979368) (lf 990893083426488346) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3539291)) (node (node (lf 1026913085091496068) (lf 837768494254080052) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5973286983) (lf 1022424880303865918) (lf 5973286983) (lf 5973286983)) (node (lf 958563) (lf 140752253648932) (lf 958563) (lf 958563)) (lf 10604306476)))) (node (node (node (node (lf 548899) (lf 138547391594540) (lf 548899) (lf 548899)) (node (lf 3288670247) (lf 9371909858729212428340) (lf 3288670247) (lf 3288670247)) (node (lf 5302214667) (lf 17181728862) (lf 5302214667) (lf 5302214667)) (node (lf 2056371) (lf 990893084902883376) (lf 2056371) (lf 2056371))) (node (node (lf 10403045515) (lf 126450682658844) (lf 10403045515) (lf 10403045515)) (node (lf 7583703087) (lf 1144030862041104468) (lf 7583703087) (lf 7583703087)) (node (lf 121510599237781) (lf 7010429358823966933006) (lf 121510599237781) (lf 121510599237781)) (node (lf 9445881521099734106302) (lf 140750776680518) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 46732801187861) (lf 1026937273877037140) (lf 46732801187861) (lf 46732801187861)) (node (lf 94905178115550791936065562) (lf 140752723214348) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 69825364418639) (lf 8560145015501272629268) (lf 69825364418639) (lf 69825364418639)) (lf 3457325)) (node (node (lf 10478020867438799962124) (lf 786476) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1441185969646010400) (lf 1022413883442593828) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 1958091) (lf 7969786161343779700768) (lf 1958091) (lf 1958091)) (lf 3375473))) (node (node (node (lf 303109) (lf 12080685108) (lf 303109) (lf 303109)) (node (lf 15637815465) (lf 139650057355316) (lf 15637815465) (lf 15637815465)) (node (lf 13758931085) (lf 1153003977374351372) (lf 13758931085) (lf 13758931085)) (node (lf 16443547829) (lf 1153030368069730352) (lf 16443547829) (lf 16443547829))) (node (node (lf 112159850864772) (lf 112157702848540) (lf 112159850864772) (lf 112159850864772)) (node (lf 12148170899) (lf 1035945569556414550) (lf 12148170899) (lf 12148170899)) (node (lf 52232641372183) (lf 990893082621181966) (lf 52232641372183) (lf 52232641372183)) (lf 3482023)) (node (node (lf 118208171532435) (lf 139648580960352) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094124061) (lf 1022407285298987028) (lf 4094124061) (lf 4094124061)) (node (lf 134705543946405) (lf 1153011674626949142) (lf 134705543946405) (lf 134705543946405)) (lf 3375425)) (node (node (lf 855771350710796430) (lf 7600896323561772761134) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 117111747289283) (lf 1044959919260631078) (lf 117111747289283) (lf 117111747289283)) (node (lf 7315497005) (lf 7969849211738563002400) (lf 7315497005) (lf 7315497005)) (lf 3441021))) (node (node (node (lf 204807) (lf 14362402902) (lf 204807) (lf 204807)) (node (lf 90671650296583557193433100) (lf 125356808634426) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13893165199) (lf 1153011673955860492) (lf 13893165199) (lf 13893165199)) (node (lf 2072827) (lf 1153025970560024632) (lf 2072827) (lf 2072827))) (node (node (lf 1140973581) (lf 6443188252) (lf 1140973581) (lf 1140973581)) (node (lf 103916265447573) (lf 917600) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332287332425) (lf 6936669407425293664276) (lf 53332287332425) (lf 53332287332425)) (lf 3244303)) (node (node (lf 10268893333) (lf 837768490630152236) (lf 10268893333) (lf 10268893333)) (node (lf 16912982202) (lf 1022420479572934678) (lf 16912982202) (lf 16912982202)) (node (lf 9076870068535266394310) (lf 6789122479731647971354) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3490125)) (node (node (lf 12013838499) (lf 11677679662) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768226848774) (lf 1022421581366280248) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16040911055) (lf 140748226543648) (lf 16040911055) (lf 16040911055)) (lf 116553869918213))) (node (node (node (lf 1646725) (lf 98966650126364) (lf 1646725) (lf 1646725)) (node (lf 105015240155279) (lf 963883576398102606) (lf 105015240155279) (lf 105015240155279)) (node (lf 14295916739) (lf 990895281510252556) (lf 14295916739) (lf 14295916739)) (node (lf 139104127525053) (lf 120958896291900) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1204243) (lf 102265185058860) (lf 1204243) (lf 1204243)) (node (lf 11437512784544570687526) (lf 1022395190134030348) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 12765696388194831515674) (lf 6936768486617095995412) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3375389)) (node (node (lf 86871821664394) (lf 1035941170838618156) (lf 86871821664394) (lf 86871821664394)) (node (lf 140200551768223) (lf 1044959918455324698) (lf 140200551768223) (lf 140200551768223)) (node (lf 893027) (lf 990895282449776666) (lf 893027) (lf 893027)) (lf 3440993)) (node (node (lf 1368103) (lf 7896125296833490157620) (lf 1368103) (lf 1368103)) (node (lf 7047159881) (lf 124807723860036) (lf 7047159881) (lf 7047159881)) (node (lf 974899) (lf 990888686185218086) (lf 974899) (lf 974899)) (lf 117658348478550)))) (node (node (node (node (lf 1335429) (lf 954858787440328750) (lf 1335429) (lf 1335429)) (node (lf 7046766629) (lf 1135006070466101300) (lf 7046766629) (lf 7046766629)) (node (lf 13893198019) (lf 6124958620587021942796) (lf 13893198019) (lf 13893198019)) (node (lf 9224480056518695862450) (lf 7969840213335401267248) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 13624369291) (lf 139646432804892) (lf 13624369291) (lf 13624369291)) (node (lf 11879694504) (lf 14227996756) (lf 11879694504) (lf 11879694504)) (node (lf 121510330671253) (lf 6125039686479826386958) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249059068) (lf 140751984640088) (lf 17249059068) (lf 17249059068))) (node (node (lf 83418980840616371656237060) (lf 117658348109910) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 103916399648923) (lf 1022413881966198798) (lf 103916399648923) (lf 103916399648923)) (node (lf 193520556818464) (lf 972858889681436692) (lf 193520556818464) (lf 193520556818464)) (lf 3457327)) (node (node (lf 88521357582479) (lf 15435874348) (lf 88521357582479) (lf 88521357582479)) (node (lf 4765294659) (lf 1022435873675477028) (lf 4765294659) (lf 4765294659)) (node (lf 2056395) (lf 6936804522011184791584) (lf 2056395) (lf 2056395)) (lf 3482023))) (node (node (node (lf 1351813) (lf 102263507648570) (lf 1351813) (lf 1351813)) (node (lf 3959791659) (lf 113262180548666) (lf 3959791659) (lf 3959791659)) (node (lf 121509793800333) (lf 6936669403027247153164) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523800663) (lf 120958090985520) (lf 8523800663) (lf 8523800663))) (node (node (lf 9961593089371192508422) (lf 113256140750876) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1482805) (lf 138552827412566) (lf 1482805) (lf 1482805)) (node (lf 119311441649815) (lf 8560145012202737745934) (lf 119311441649815) (lf 119311441649815)) (lf 3178761)) (node (node (lf 963857191877664902) (lf 1144040759793533030) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 68723570860061) (lf 1022424877485293588) (lf 68723570860061) (lf 68723570860061)) (node (lf 9003056068993060733092) (lf 6936804516513626652694) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3522881)) (node (node (lf 6509830161) (lf 927837186790375470) (lf 6509830161) (lf 6509830161)) (node (lf 125908377247941) (lf 1022421580829409328) (lf 125908377247941) (lf 125908377247941)) (node (lf 1957999) (lf 7305793446681575456800) (lf 1957999) (lf 1957999)) (lf 3359103))) (node (node (node (lf 335889) (lf 139646903238752) (lf 335889) (lf 335889)) (node (lf 1433647) (lf 138550948364346) (lf 1433647) (lf 1433647)) (node (lf 13893214353) (lf 7231916387398939181068) (lf 13893214353) (lf 13893214353)) (node (lf 1711436586065756268) (lf 1153040264211398712) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 3288473613) (lf 139646433181724) (lf 3288473613) (lf 3288473613)) (node (lf 134702322458773) (lf 9371981942711529554020) (lf 134702322458773) (lf 134702322458773)) (node (lf 12691792317210304249880) (lf 6789122476433113088020) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3195157)) (node (node (lf 10805780629) (lf 98963563118636) (lf 10805780629) (lf 10805780629)) (node (lf 4228341807) (lf 124809334931478) (lf 4228341807) (lf 4228341807)) (node (lf 1908841) (lf 990879889286758426) (lf 1908841) (lf 1908841)) (lf 3211609)) (node (node (lf 8338730055520019054755) (lf 8486529190285791756334) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023109831) (lf 1044959920468590648) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040714415) (lf 7231916400593078714404) (lf 16040714415) (lf 16040714415)) (lf 125351036682247))) (node (node (node (lf 1384601) (lf 116558836432924) (lf 1384601) (lf 1384601)) (node (lf 96218744414351) (lf 113256140849230) (lf 96218744414351) (lf 96218744414351)) (node (lf 963886882651390098) (lf 8560145011103226118156) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 9445872513899808129212) (lf 1153049060572987452) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10134659219) (lf 11678236718) (lf 10134659219) (lf 10134659219)) (node (lf 466969) (lf 1022405085738827788) (lf 466969) (lf 466969)) (node (lf 16913244372) (lf 6936804515414115024916) (lf 16913244372) (lf 16913244372)) (lf 3277089)) (node (node (lf 837756402512576650) (lf 1144030862041055276) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 139650795946142) (lf 1022413883174158368) (lf 139650795946142) (lf 139650795946142)) (node (lf 909387) (lf 1153030366593335322) (lf 909387) (lf 909387)) (lf 3539297)) (node (node (lf 88859811084653856798556166) (lf 7896134304032744914996) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012103) (lf 124809335324742) (lf 15638012103) (lf 15638012103)) (node (lf 111830139851395718072385586) (lf 1153022670817132582) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1294471))))) (node (node (node (node (node (lf 90119) (lf 95666571690028) (lf 90119) (lf 90119)) (node (lf 783718705347707014) (lf 116560312827956) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1908937) (lf 124809066037336) (lf 1908937) (lf 1908937)) (node (lf 2007219) (lf 1153025969352065062) (lf 2007219) (lf 2007219))) (node (node (lf 1006739467) (lf 138549069316124) (lf 1006739467) (lf 1006739467)) (node (lf 8781442908838841073806) (lf 1144027563506270286) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121510599237843) (lf 1153040261258608652) (lf 121510599237843) (lf 121510599237843)) (node (lf 14093884496544902398014) (lf 140750239809598) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12013723795) (lf 1144016570537721914) (lf 12013723795) (lf 12013723795)) (node (lf 101716906541208) (lf 1022421578413490188) (lf 101716906541208) (lf 101716906541208)) (node (lf 69825498701915) (lf 1153022669609173012) (lf 69825498701915) (lf 69825498701915)) (lf 3162407)) (node (node (lf 33537051025429) (lf 1144031961552699436) (lf 33537051025429) (lf 33537051025429)) (node (lf 4228325409) (lf 1022425977802244128) (lf 4228325409) (lf 4228325409)) (node (lf 1958125) (lf 6789140497428692369440) (lf 1958125) (lf 1958125)) (lf 3457383))) (node (node (node (lf 1597579) (lf 11678048302) (lf 1597579) (lf 1597579)) (node (lf 11879653543) (lf 125356405981236) (lf 11879653543) (lf 11879653543)) (node (lf 1495254455082893324) (lf 5903624713299868942348) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 7852564565) (lf 7969849220534656024624) (lf 7852564565) (lf 7852564565))) (node (node (lf 80999653353768227677749252) (lf 98963563118620) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 434227) (lf 117655261102166) (lf 434227) (lf 434227)) (node (lf 9002984002601856041108) (lf 6936723447322287325198) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2105596)) (node (node (lf 7822230218758660702340) (lf 10603987034) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9224227824150620029082) (lf 124809334865934) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892579) (lf 140747421237268) (lf 1892579) (lf 1892579)) (lf 3359035)) (node (node (lf 105014032031887) (lf 17046683692) (lf 105014032031887) (lf 105014032031887)) (node (lf 8338874188302428700867) (lf 1022418281623388198) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8389533805) (lf 1153022670414479392) (lf 8389533805) (lf 8389533805)) (lf 3252619))) (node (node (node (lf 319495) (lf 13825515598) (lf 319495) (lf 319495)) (node (lf 12550758563) (lf 963872582355566650) (lf 12550758563) (lf 12550758563)) (node (lf 52232104501263) (lf 6789122472035066576908) (lf 52232104501263) (lf 52232104501263)) (node (lf 17114783975) (lf 7010609525898806263864) (lf 17114783975) (lf 17114783975))) (node (node (lf 96217938911371) (lf 14227767324) (lf 96217938911371) (lf 96217938911371)) (node (lf 93091568025198314593337364) (lf 1144039658134208602) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 972895731106496662) (lf 140752253468686) (lf 972895731106496662) (lf 972895731106496662)) (lf 3326217)) (node (node (lf 5972893719) (lf 927837185984806956) (lf 5972893719) (lf 5972893719)) (node (lf 8389107757) (lf 140752723279892) (lf 8389107757) (lf 8389107757)) (node (lf 108203214782563847118798886) (lf 1153029266813255702) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3342661)) (node (node (lf 10805821584) (lf 954858786031042606) (lf 10805821584) (lf 10805821584)) (node (lf 8412670172896167501956) (lf 124806381682736) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 8523735143) (lf 1153030366995988512) (lf 8523735143) (lf 8523735143)) (lf 3506559))) (node (node (node (lf 1187975) (lf 15435874311) (lf 1187975) (lf 1187975)) (node (lf 34637770711055) (lf 13690994764) (lf 34637770711055) (lf 34637770711055)) (node (lf 13826064528) (lf 7231952416195958210572) (lf 13826064528) (lf 13826064528)) (node (lf 141304224719085) (lf 7969849227131725791292) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1187983) (lf 1144040757645852700) (lf 1187983) (lf 1187983)) (node (lf 9002857884217955877012) (lf 15435956326) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311374647448) (lf 6493992585651732906004) (lf 119311374647448) (lf 119311374647448)) (lf 3211543)) (node (node (lf 14564139161) (lf 102260621656108) (lf 14564139161) (lf 14564139161)) (node (lf 4228341807) (lf 1022405086678351898) (lf 4228341807) (lf 4228341807)) (node (lf 128108541542600) (lf 990888685379911706) (lf 128108541542600) (lf 128108541542600)) (lf 3391835)) (node (node (lf 88255274378863047984037892) (lf 138550143057966) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466157489704943750) (lf 124809335242812) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1657386792662171696) (lf 990895283120865316) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 1089564)))) (node (node (node (node (lf 548875) (lf 8926265388) (lf 548875) (lf 548875)) (node (lf 1035923583015338118) (lf 963869283820683316) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6107537483) (lf 127558584336488) (lf 6107537483) (lf 6107537483)) (node (lf 2023603) (lf 6936804530807277813808) (lf 2023603) (lf 2023603))) (node (node (lf 10403029131) (lf 102258474057756) (lf 10403029131) (lf 10403029131)) (node (lf 1450033) (lf 117661971955796) (lf 1450033) (lf 1450033)) (node (lf 117112149942421) (lf 140746884366348) (lf 117112149942421) (lf 117112149942421)) (node (lf 141304358953151) (lf 1153049061109858372) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 7748434236364146507923) (lf 113260301647950) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550665770) (lf 124809334849548) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 52232909938767) (lf 846758100114833428) (lf 52232909938767) (lf 52232909938767)) (lf 3326247)) (node (node (lf 33537319477261) (lf 737324) (lf 33537319477261) (lf 33537319477261)) (node (lf 4094042145) (lf 1044959918857977888) (lf 4094042145) (lf 4094042145)) (node (lf 1941675) (lf 6789194540624220913696) (lf 1941675) (lf 1941675)) (lf 3391851))) (node (node (node (lf 7158066364012550996100) (lf 954862085975212084) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416524453) (lf 12080513076) (lf 12416524453) (lf 12416524453)) (node (lf 121509793849485) (lf 990873291277369356) (lf 121509793849485) (lf 121509793849485)) (node (lf 16980549845) (lf 1153025970023153712) (lf 16980549845) (lf 16980549845))) (node (node (lf 79174300680324) (lf 102262098051100) (lf 79174300680324) (lf 79174300680324)) (node (lf 3959840787) (lf 1144031961552781398) (lf 3959840787) (lf 3959840787)) (node (lf 52232775721031) (lf 7010555459613533536270) (lf 52232775721031) (lf 52232775721031)) (lf 3326211)) (node (node (lf 10256777027746147745798) (lf 139648580960346) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1548349) (lf 1022399588717477908) (lf 1548349) (lf 1548349)) (node (lf 57731139018789) (lf 1153006177068728342) (lf 57731139018789) (lf 57731139018789)) (lf 3506491)) (node (node (lf 855771900802187414) (lf 98967723868206) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 97926681079912863791333380) (lf 1022425978204897318) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693613) (lf 846764697184600096) (lf 7315693613) (lf 7315693613)) (lf 3375485))) (node (node (node (lf 1368199) (lf 14227767303) (lf 1368199) (lf 1368199)) (node (lf 26941055082509) (lf 1144016568389943354) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198023) (lf 1153009474932572172) (lf 13893198023) (lf 13893198023)) (node (lf 1040507) (lf 8560136028093227171896) (lf 1040507) (lf 1040507))) (node (node (lf 7600770206283894702214) (lf 1035945568885194780) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 103915996995733) (lf 17046683738) (lf 103915996995733) (lf 103915996995733)) (node (lf 1108003719927611542) (lf 1153003977911222292) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3260685)) (node (node (lf 3825475609) (lf 95663954444332) (lf 3825475609) (lf 3825475609)) (node (lf 139100906021045) (lf 1022408384944848918) (lf 139100906021045) (lf 139100906021045)) (node (lf 128108608413863) (lf 140747555454998) (lf 128108608413863) (lf 128108608413863)) (lf 3260743)) (node (node (lf 2617548835) (lf 117659421818926) (lf 2617548835) (lf 2617548835)) (node (lf 98530627489893313900199942) (lf 140749300523056) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8523735087) (lf 120957017243680) (lf 8523735087) (lf 8523735087)) (lf 8925839388))) (node (node (node (lf 1187973) (lf 16912523388) (lf 1187973) (lf 1187973)) (node (lf 97318524510351) (lf 954876378217087054) (lf 97318524510351) (lf 97318524510351)) (node (lf 6107603027) (lf 1153022669072302092) (lf 6107603027) (lf 6107603027)) (node (lf 141304224653501) (lf 990910677894496316) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 11879587985) (lf 16912449564) (lf 11879587985) (lf 11879587985)) (node (lf 3825524759) (lf 16912449648) (lf 3825524759) (lf 3825524759)) (node (lf 12765696389844703002698) (lf 7010510426915794632724) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3162395)) (node (node (lf 10404368996933625331722) (lf 1144016568389681196) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 105015911243935) (lf 1022424877887946778) (lf 105015911243935) (lf 105015911243935)) (node (lf 128108541313192) (lf 1153022670011826202) (lf 128108541313192) (lf 128108541313192)) (lf 3318163)) (node (node (lf 8412526037914533249156) (lf 102266661453876) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047028807) (lf 1022425980218163268) (lf 7047028807) (lf 7047028807)) (node (lf 958547) (lf 140748494979108) (lf 958547) (lf 958547)) (lf 95668115922990)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139646903238700) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825541159) (lf 98962489688116) (lf 3825541159) (lf 3825541159)) (node (lf 13893214411) (lf 17181925470) (lf 13893214411) (lf 13893214411)) (node (lf 1859795) (lf 1153022671488221232) (lf 1859795) (lf 1859795))) (node (node (lf 11476787339) (lf 7516553244) (lf 11476787339) (lf 11476787339)) (node (lf 7583703085) (lf 14227865684) (lf 7583703085) (lf 7583703085)) (node (lf 134704738771141) (lf 1153002877996924942) (lf 134704738771141) (lf 134704738771141)) (node (lf 1153061709118619838) (lf 1153049061244076102) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 83417800140907063963435012) (lf 116558836662356) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105016045559979) (lf 140754333827084) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332690018337) (lf 1153025968144105492) (lf 53332690018337) (lf 53332690018337)) (lf 3359023)) (node (node (lf 88521357615255) (lf 139646433230892) (lf 88521357615255) (lf 88521357615255)) (node (lf 1441185969645944864) (lf 1022418281489170468) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 1958059) (lf 990888685782564896) (lf 1958059) (lf 1958059)) (lf 3408241))) (node (node (node (lf 565253) (lf 12080021511) (lf 565253) (lf 565253)) (node (lf 15637881001) (lf 9372080995515052818484) (lf 15637881001) (lf 15637881001)) (node (lf 15906611405) (lf 5903651734897633214476) (lf 15906611405) (lf 15906611405)) (node (lf 16443416757) (lf 990910677089189936) (lf 16443416757) (lf 16443416757))) (node (node (lf 1171471) (lf 13690830876) (lf 1171471) (lf 1171471)) (node (lf 12550824099) (lf 126458199326806) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748167) (lf 1153022669206519822) (lf 119311441748167) (lf 119311441748167)) (lf 3514795)) (node (node (lf 711652314142883974) (lf 1035953269224816740) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8389107771) (lf 1022413882368851988) (lf 8389107771) (lf 8389107771)) (node (lf 9003074085041039229124) (lf 990883187553255446) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3408193)) (node (node (lf 1318945) (lf 102266258800686) (lf 1318945) (lf 1318945)) (node (lf 125907840311491) (lf 140752723427366) (lf 125907840311491) (lf 125907840311491)) (node (lf 16980484325) (lf 990896382364074016) (lf 16980484325) (lf 16980484325)) (lf 3473789))) (node (node (node (lf 335879) (lf 1089626) (lf 335879) (lf 335879)) (node (lf 90673421238059478307651620) (lf 9371972912422530613306) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16040714383) (lf 7010510422517748121612) (lf 16040714383) (lf 16040714383)) (node (lf 2089211) (lf 990899682509619256) (lf 2089211) (lf 2089211))) (node (node (lf 2214731791) (lf 7516930076) (lf 2214731791) (lf 2214731791)) (node (lf 101716973625493) (lf 16912449632) (lf 101716973625493) (lf 101716973625493)) (node (lf 103971162662587912732344344) (lf 990876590349172756) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3260687)) (node (node (lf 10805780631) (lf 927840484519739436) (lf 10805780631) (lf 10805780631)) (node (lf 16912982196) (lf 1022424877619511318) (lf 16912982196) (lf 16912982196)) (node (lf 9076870068535266394278) (lf 6936696432321592819738) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3457359)) (node (node (lf 11476983971) (lf 1144009971320176686) (lf 11476983971) (lf 11476983971)) (node (lf 127008023060679) (lf 1022424879901212728) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911023) (lf 1153049058693939232) (lf 16040911023) (lf 16040911023)) (lf 116553869918215))) (node (node (node (lf 1253521) (lf 102265185058844) (lf 1253521) (lf 1253521)) (node (lf 131404458762415) (lf 8486466157483194499150) (lf 131404458762415) (lf 131404458762415)) (node (lf 14295916691) (lf 846753702068322316) (lf 14295916691) (lf 14295916691)) (node (lf 9445872513900345131228) (lf 1044956072446328892) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1543675923) (lf 116558836432940) (lf 1543675923) (lf 1543675923)) (node (lf 11437512784544167936022) (lf 1022398488668962828) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 104576584825607806998102042) (lf 7010555462912068419604) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3178785)) (node (node (lf 102265185853586) (lf 13825065004) (lf 102265185853586) (lf 102265185853586)) (node (lf 105015844126878) (lf 140752723329050) (lf 105015844126878) (lf 105015844126878)) (node (lf 893003) (lf 846761398649716762) (lf 893003) (lf 893003)) (lf 3473761)) (node (node (lf 3154452519) (lf 918833287546896436) (lf 3154452519) (lf 3154452519)) (node (lf 13490512069) (lf 1044959921273897028) (lf 13490512069) (lf 13490512069)) (node (lf 811091) (lf 792724800190939174) (lf 811091) (lf 811091)) (lf 10604306522)))) (node (node (node (node (lf 1138823) (lf 963865986829303854) (lf 1138823) (lf 1138823)) (node (lf 3825606697) (lf 1144013269855060020) (lf 3825606697) (lf 3825606697)) (node (lf 13893197963) (lf 6493893502061884063756) (lf 13893197963) (lf 13893197963)) (node (lf 2007157) (lf 990895283926171696) (lf 2007157) (lf 2007157))) (node (node (lf 7453250302387237781643) (lf 11677319196) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11879694480) (lf 1144030862041284692) (lf 11879694480) (lf 11879694480)) (node (lf 134704470204565) (lf 6493974567954688507918) (lf 134704470204565) (lf 134704470204565)) (node (lf 17249059068) (lf 1153049062452035672) (lf 17249059068) (lf 17249059068))) (node (node (lf 117110136283283) (lf 117658348159062) (lf 117110136283283) (lf 117110136283283)) (node (lf 103916399583387) (lf 1022418280012775438) (lf 103916399583387) (lf 103916399583387)) (node (lf 193520556769312) (lf 1153040261795479572) (lf 193520556769312) (lf 193520556769312)) (lf 3522863)) (node (node (lf 105014166282391) (lf 1144040757645852716) (lf 105014166282391) (lf 105014166282391)) (node (lf 13356277955) (lf 124809335046180) (lf 13356277955) (lf 13356277955)) (node (lf 1663147) (lf 7010591498306157215776) (lf 1663147) (lf 1663147)) (lf 3506545))) (node (node (node (lf 1613957) (lf 12483338298) (lf 1613957) (lf 1613957)) (node (lf 3959808043) (lf 116560715481146) (lf 3959808043) (lf 3959808043)) (node (lf 130306960629901) (lf 7969687071156861091852) (lf 130306960629901) (lf 130306960629901)) (node (lf 1040503) (lf 1044956071641022512) (lf 1040503) (lf 1040503))) (node (node (lf 81605370723237347941498886) (lf 13825064988) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 33538930286629) (lf 9372081014206750490710) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804250415255) (lf 1153025967741452302) (lf 135804250415255) (lf 135804250415255)) (lf 3211529)) (node (node (lf 1253401) (lf 1294448) (lf 1253401) (lf 1253401)) (node (lf 4094074925) (lf 1022425976996937748) (lf 4094074925) (lf 4094074925)) (node (lf 9003074083391570215076) (lf 990893083158052886) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3547567)) (node (node (lf 10625756950164750401552) (lf 927837187193028654) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 7822338331541218279556) (lf 1022424879364341808) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7584211047) (lf 990899680899006496) (lf 7584211047) (lf 7584211047)) (lf 3383707))) (node (node (node (lf 598033) (lf 1035953267547095140) (lf 598033) (lf 598033)) (node (lf 26941189349391) (lf 139650460008506) (lf 26941189349391) (lf 26941189349391)) (node (lf 13826097352) (lf 990888684440387596) (lf 13826097352) (lf 13826097352)) (node (lf 14020088513050675347516) (lf 120958627856440) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3288604689) (lf 786460) (lf 3288604689) (lf 3288604689)) (node (lf 6936804533563976614036) (lf 15301738596) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441764553) (lf 6936696429023057936404) (lf 119311441764553) (lf 119311441764553)) (lf 3227925)) (node (node (lf 12416393365) (lf 12080021548) (lf 12416393365) (lf 12416393365)) (node (lf 8523341883) (lf 124804636852246) (lf 8523341883) (lf 8523341883)) (node (lf 62129454243941) (lf 1153009475872096282) (lf 62129454243941) (lf 62129454243941)) (lf 3227993)) (node (node (lf 1351717) (lf 125356003328046) (lf 1351717) (lf 1351717)) (node (lf 7896134315035445444742) (lf 140752723574840) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1144045712428351662) (lf 990888686051000356) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 125353386082332))) (node (node (node (lf 1646745) (lf 10603937820) (lf 1646745) (lf 1646745)) (node (lf 105015105904783) (lf 1035941170838716494) (lf 105015105904783) (lf 105015105904783)) (node (lf 1744981) (lf 1153025967607234572) (lf 1744981) (lf 1744981)) (node (lf 9335178535360133824700) (lf 990910678028714046) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10403094675) (lf 954862087652933684) (lf 10403094675) (lf 10403094675)) (node (lf 3825639465) (lf 1022407284762116108) (lf 3825639465) (lf 3825639465)) (node (lf 16913244364) (lf 7010591491709087449108) (lf 16913244364) (lf 16913244364)) (lf 3178789)) (node (node (lf 18143888236565) (lf 117653784674348) (lf 18143888236565) (lf 18143888236565)) (node (lf 4228358201) (lf 1022418281220735008) (lf 4228358201) (lf 4228358201)) (node (lf 909355) (lf 120956614590490) (lf 909355) (lf 909355)) (lf 3391845)) (node (node (lf 96218610196643) (lf 927840486801653812) (lf 96218610196643) (lf 96218610196643)) (node (lf 1646789) (lf 124807858077766) (lf 1646789) (lf 1646789)) (node (lf 2023669) (lf 1153024869840420902) (lf 2023669) (lf 2023669)) (lf 138549069389948))))) (node (node (node (node (node (lf 155655) (lf 98964972404780) (lf 155655) (lf 155655)) (node (lf 8486285992611741450374) (lf 9371900851529957670964) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638143177) (lf 1044959922616074328) (lf 15638143177) (lf 15638143177)) (node (lf 2056439) (lf 1153040263003439142) (lf 2056439) (lf 2056439))) (node (node (lf 1812045835) (lf 139648580960284) (lf 1812045835) (lf 1812045835)) (node (lf 8781505959783715651726) (lf 13825343566) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119311307530437) (lf 120955675066380) (lf 119311307530437) (lf 119311307530437)) (node (lf 14093884496544365527102) (lf 1153030369411907652) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14161207443) (lf 1035940075085283404) (lf 14161207443) (lf 14161207443)) (node (lf 12416516248) (lf 1022424876948422668) (lf 12416516248) (lf 12416516248)) (node (lf 53332690001999) (lf 7010609506107596963860) (lf 53332690001999) (lf 53332690001999)) (lf 3211559)) (node (node (lf 33537051025421) (lf 6443188268) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228259873) (lf 1022435873407041568) (lf 4228259873) (lf 4228259873)) (node (lf 1941731) (lf 1153011675298037792) (lf 1941731) (lf 1941731)) (lf 3539303))) (node (node (node (lf 1335443) (lf 1135002772535476270) (lf 1335443) (lf 1335443)) (node (lf 12416524455) (lf 126455917625396) (lf 12416524455) (lf 12416524455)) (node (lf 13758980293) (lf 6493920523659648335884) (lf 13758980293) (lf 13758980293)) (node (lf 7852564533) (lf 990896383437815856) (lf 7852564533) (lf 7852564533))) (node (node (lf 81000833945388945089052676) (lf 12080021532) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3959857203) (lf 1144031961552732246) (lf 3959857203) (lf 3959857203)) (node (lf 9003002017000365523092) (lf 990883187016384526) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3162371)) (node (node (lf 954862087049461892) (lf 10604118106) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9224227824150619963546) (lf 1044959917650018318) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1859779) (lf 1153049057888632852) (lf 1859779) (lf 1859779)) (lf 3391803)) (node (node (lf 105014031999119) (lf 6862999539014284247086) (lf 105014031999119) (lf 105014031999119)) (node (lf 1613893) (lf 1022420480646676518) (lf 1613893) (lf 1613893)) (node (lf 7584194637) (lf 7010609512704666730528) (lf 7584194637) (lf 7584194637)) (lf 3449251))) (node (node (node (lf 581639) (lf 1026937272199315540) (lf 581639) (lf 581639)) (node (lf 12550758539) (lf 9371909862027747311674) (lf 12550758539) (lf 12550758539)) (node (lf 12322920488879339946054) (lf 6936696424625011425292) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 17114783959) (lf 7969840217733447778360) (lf 17114783959) (lf 17114783959))) (node (node (lf 113810124955787) (lf 1144030862041055260) (lf 113810124955787) (lf 113810124955787)) (node (lf 103916265447603) (lf 917594) (lf 103916265447603) (lf 103916265447603)) (node (lf 1108004270019068054) (lf 140747018584078) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3178765)) (node (node (lf 2214797333) (lf 954858784151683116) (lf 2214797333) (lf 2214797333)) (node (lf 8389107741) (lf 140754333892628) (lf 8389107741) (lf 8389107741)) (node (lf 108203214782563297027211302) (lf 1153030366324899862) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3162439)) (node (node (lf 88521290481808) (lf 116559910174766) (lf 88521290481808) (lf 88521290481808)) (node (lf 1630279) (lf 1044959919931719728) (lf 1630279) (lf 1630279)) (node (lf 7449927759) (lf 990910676015448096) (lf 7449927759) (lf 7449927759)) (lf 3539327))) (node (node (node (lf 1253511) (lf 1144040758115811430) (lf 1253511) (lf 1253511)) (node (lf 91277957943850287122169894) (lf 13691125836) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13691846800) (lf 7305739392490930634764) (lf 13691846800) (lf 13691846800)) (node (lf 141304224719069) (lf 1153025970828460092) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10805715085) (lf 917532) (lf 10805715085) (lf 10805715085)) (node (lf 9002857885867424645268) (lf 138553901154406) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 977398781112287384) (lf 6936714443421567451156) (lf 977398781112287384) (lf 977398781112287384)) (lf 3227927)) (node (node (lf 1269787) (lf 102261024309292) (lf 1269787) (lf 1269787)) (node (lf 8523341883) (lf 1022407285701640218) (lf 8523341883) (lf 8523341883)) (node (lf 128108541542568) (lf 1153018271965249562) (lf 128108541542568) (lf 128108541542568)) (lf 3473755)) (node (node (lf 125906229469349) (lf 139649654702126) (lf 125906229469349) (lf 125906229469349)) (node (lf 1646665) (lf 1044959920737026108) (lf 1646665) (lf 1646665)) (node (lf 1657386792527921200) (lf 1153024869706203172) (lf 1657386792527921200) (lf 1657386792527921200)) (lf 1105948)))) (node (node (node (node (lf 286739) (lf 125353251864620) (lf 286739) (lf 286739)) (node (lf 1384489) (lf 117659824472116) (lf 1384489) (lf 1384489)) (node (lf 5302214723) (lf 17181728988) (lf 5302214723) (lf 5302214723)) (node (lf 2056419) (lf 7010591507102250238000) (lf 2056419) (lf 2056419))) (node (node (lf 11476770955) (lf 116553870049308) (lf 11476770955) (lf 11476770955)) (node (lf 3288719405) (lf 9371909876321398472788) (lf 3288719405) (lf 3288719405)) (node (lf 121510599237829) (lf 1153049057351761932) (lf 121510599237829) (lf 121510599237829)) (node (lf 141304358887615) (lf 1153040265150922822) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1220629) (lf 13825720398) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550665754) (lf 124803965763596) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825364451415) (lf 8560136008302017871892) (lf 69825364451415) (lf 69825364451415)) (lf 3391789)) (node (node (lf 33537050976269) (lf 139646433181740) (lf 33537050976269) (lf 33537050976269)) (node (lf 3825606689) (lf 140752723378208) (lf 3825606689) (lf 3825606689)) (node (lf 1958115) (lf 6936768493214165762080) (lf 1958115) (lf 1958115)) (lf 3457387))) (node (node (node (lf 106501) (lf 954862082686615559) (lf 106501) (lf 106501)) (node (lf 15637749925) (lf 1144013269855240244) (lf 15637749925) (lf 15637749925)) (node (lf 14832738501) (lf 1153002877862707212) (lf 14832738501) (lf 14832738501)) (node (lf 16980549813) (lf 990899681972748336) (lf 16980549813) (lf 16980549813))) (node (node (lf 918813498284261508) (lf 12482723868) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12550840499) (lf 8486529212276024311894) (lf 12550840499) (lf 12550840499)) (node (lf 52232775720983) (lf 990888684574605326) (lf 52232775720983) (lf 52232775720983)) (lf 3416479)) (node (node (lf 118207768879251) (lf 1294432) (lf 118207768879251) (lf 118207768879251)) (node (lf 4094124085) (lf 1022401787740766228) (lf 4094124085) (lf 4094124085)) (node (lf 107598678076773038304280612) (lf 990879889018322966) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3522875)) (node (node (lf 855771900802187406) (lf 9297969756748374245422) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 97926681115941660810297348) (lf 1022435873809694758) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8389501005) (lf 8560136014899087638560) (lf 8389501005) (lf 8389501005)) (lf 3391869))) (node (node (node (lf 1630343) (lf 1035945571099918422) (lf 1630343) (lf 1630343)) (node (lf 33538393350157) (lf 102262098362426) (lf 33538393350157) (lf 33538393350157)) (node (lf 13893197967) (lf 6936714439023520940044) (lf 13893197967) (lf 13893197967)) (node (lf 1007707) (lf 1153024871048380472) (lf 1007707) (lf 1007707))) (node (node (lf 7600842263877932630150) (lf 14362001436) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 99517816152213) (lf 15301640288) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777753) (lf 5903651739295679725588) (lf 1777753) (lf 1777753)) (lf 3162383)) (node (node (lf 5972959257) (lf 11677319212) (lf 5972959257) (lf 5972959257)) (node (lf 12685099188) (lf 1022413882503069718) (lf 12685099188) (lf 12685099188)) (node (lf 131407143297191) (lf 1153049058022850582) (lf 131407143297191) (lf 131407143297191)) (lf 3342663)) (node (node (lf 11208532131) (lf 9371909855430677545006) (lf 11208532131) (lf 11208532131)) (node (lf 98531217785703672605851654) (lf 140754334122032) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449731119) (lf 1044956070567280672) (lf 7449731119) (lf 7449731119)) (lf 102263507337244))) (node (node (node (lf 1253509) (lf 17046741118) (lf 1253509) (lf 1253509)) (node (lf 105015240155303) (lf 9371900865823608832078) (lf 105015240155303) (lf 105015240155303)) (node (lf 6107619411) (lf 7010609501709550452748) (lf 6107619411) (lf 6107619411)) (node (lf 141304224522429) (lf 972880879913992252) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1319057) (lf 17046683676) (lf 1319057) (lf 1319057)) (node (lf 4228276263) (lf 17046683760) (lf 4228276263) (lf 4228276263)) (node (lf 12765696389844703002650) (lf 1153012774004375572) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3244315)) (node (node (lf 102815008776339) (lf 1144026463994478636) (lf 102815008776339) (lf 102815008776339)) (node (lf 140200551866543) (lf 1022435873004388378) (lf 140200551866543) (lf 140200551866543)) (node (lf 128108407095464) (lf 7010609509406131847194) (lf 128108407095464) (lf 128108407095464)) (lf 3375457)) (node (node (lf 1026919682161262724) (lf 9297996781644673400884) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5973286981) (lf 1022435875822960708) (lf 5973286981) (lf 5973286981)) (node (lf 958515) (lf 6936768496512700645414) (lf 958515) (lf 958515)) (lf 98966650806324)))) (node (node (node (node (lf 1138821) (lf 810743599364210734) (lf 1138821) (lf 1138821)) (node (lf 7046766631) (lf 98963563429940) (lf 7046766631) (lf 7046766631)) (node (lf 13758980291) (lf 140753059471464) (lf 13758980291) (lf 13758980291)) (node (lf 1859763) (lf 7010609521500759752752) (lf 1859763) (lf 1859763))) (node (node (lf 13624270987) (lf 360476) (lf 13624270987) (lf 13624270987)) (node (lf 7583703081) (lf 125358553464916) (lf 7583703081) (lf 7583703081)) (node (lf 119311307415701) (lf 1153003977508569102) (lf 119311307415701) (lf 119311307415701)) (node (lf 1153061709118554302) (lf 120960775340120) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 83418980732527781374738436) (lf 14228373588) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105016045559963) (lf 1022405085873045518) (lf 105016045559963) (lf 105016045559963)) (node (lf 193520556818520) (lf 1153029266679037972) (lf 193520556818520) (lf 193520556818520)) (lf 3408175)) (node (node (lf 88521357615247) (lf 15301640236) (lf 88521357615247) (lf 88521357615247)) (node (lf 1441184869865881632) (lf 1022420480512458788) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 1859787) (lf 792721501656055840) (lf 1859787) (lf 1859787)) (lf 3441009))) (node (node (node (lf 1155205) (lf 12080701492) (lf 1155205) (lf 1155205)) (node (lf 1400875) (lf 9371864826031473524794) (lf 1400875) (lf 1400875)) (node (lf 14832738445) (lf 6493947545257412608012) (lf 14832738445) (lf 14832738445)) (node (lf 2023543) (lf 972874282844225584) (lf 2023543) (lf 2023543))) (node (node (lf 43433863553039) (lf 954876376337989660) (lf 43433863553039) (lf 43433863553039)) (node (lf 12550824083) (lf 14362214486) (lf 12550824083) (lf 12550824083)) (node (lf 119311441748119) (lf 1153024868229808142) (lf 119311441748119) (lf 119311441748119)) (lf 3547567)) (node (node (lf 7895918115861830975622) (lf 15302115428) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 33539064504365) (lf 1022418280415428628) (lf 33539064504365) (lf 33539064504365)) (node (lf 9003074085041039229092) (lf 990888685111476246) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3440961)) (node (node (lf 6509830173) (lf 9371783754641110941742) (lf 6509830173) (lf 6509830173)) (node (lf 117111747322053) (lf 1022418282294476848) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676941) (lf 8560145022098342395936) (lf 15906676941) (lf 15906676941)) (lf 3506557))) (node (node (node (lf 598023) (lf 1089632) (lf 598023) (lf 598023)) (node (lf 90673421238059478307651596) (lf 126456320278586) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1071970524325265550) (lf 6789194529629104635916) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2056379) (lf 891813887597920312) (lf 2056379) (lf 2056379))) (node (node (lf 3288473615) (lf 737308) (lf 3288473615) (lf 3288473615)) (node (lf 134702591025301) (lf 17046683744) (lf 134702591025301) (lf 134702591025301)) (node (lf 12691760790363645214744) (lf 1153006176934510612) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3326223)) (node (node (lf 12416393367) (lf 963869282075574316) (lf 12416393367) (lf 12416393367)) (node (lf 1564735) (lf 1022425977131155478) (lf 1564735) (lf 1564735)) (node (lf 9076843046387410583718) (lf 7010483408616565243930) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3424597)) (node (node (lf 12013854883) (lf 95665028595758) (lf 12013854883) (lf 12013854883)) (node (lf 118211393151171) (lf 1022435875017654328) (lf 118211393151171) (lf 118211393151171)) (node (lf 17114718415) (lf 6789194542823244169252) (lf 17114718415) (lf 17114718415)) (lf 117656804573212))) (node (node (node (lf 1384593) (lf 112160789856284) (lf 1384593) (lf 1384593)) (node (lf 131403519221903) (lf 117661569302606) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430134467) (lf 1153024868095590412) (lf 14430134467) (lf 14430134467)) (node (lf 9445872513900345131196) (lf 140752253845564) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1812111379) (lf 10603937836) (lf 1812111379) (lf 1812111379)) (node (lf 1515577) (lf 1022399588180606988) (lf 1515577) (lf 1515577)) (node (lf 139103053717709) (lf 990888684977258516) (lf 139103053717709) (lf 139103053717709)) (lf 3211553)) (node (node (lf 102265185853578) (lf 116555749425196) (lf 102265185853578) (lf 102265185853578)) (node (lf 139650796044462) (lf 1022407286104293408) (lf 139650796044462) (lf 139650796044462)) (node (lf 892971) (lf 1153024869035114522) (lf 892971) (lf 892971)) (lf 3490145)) (node (node (lf 3154436131) (lf 112162266251316) (lf 3154436131) (lf 3154436131)) (node (lf 1646791) (lf 140752723673156) (lf 1646791) (lf 1646791)) (node (lf 811059) (lf 1153018272770555942) (lf 811059) (lf 811059)) (lf 10604306544)))) (node (node (node (node (lf 1204359) (lf 95666438012974) (lf 1204359) (lf 1204359)) (node (lf 7046832169) (lf 98963563479092) (lf 7046832169) (lf 7046832169)) (node (lf 927853687049044106) (lf 7010402336126691033100) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8389566565) (lf 846773493277622320) (lf 8389566565) (lf 8389566565))) (node (node (lf 1155085) (lf 837768490630152220) (lf 1155085) (lf 1155085)) (node (lf 97318457376912) (lf 138552693194836) (lf 97318457376912) (lf 97318457376912)) (node (lf 9003002018649834406084) (lf 990879888481452046) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17249059068) (lf 17181671518) (lf 17249059068) (lf 17249059068))) (node (node (lf 117110136316053) (lf 1035945572643422294) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015911276699) (lf 1022421578547707918) (lf 105015911276699) (lf 105015911276699)) (node (lf 827491) (lf 120956211937300) (lf 827491) (lf 827491)) (lf 3424565)) (node (node (lf 105014166282383) (lf 917548) (lf 105014166282383) (lf 105014166282383)) (node (lf 13624713411) (lf 1044959919126413348) (lf 13624713411) (lf 13624713411)) (node (lf 9224444023323630321834) (lf 7231952427191074488352) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3539313))) (node (node (node (lf 1105927) (lf 12482723847) (lf 1105927) (lf 1105927)) (node (lf 11745452195) (lf 9371900854828492554298) (lf 11745452195) (lf 11745452195)) (node (lf 8707854107422429315212) (lf 990876589812301836) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986798679) (lf 140752253747248) (lf 7986798679) (lf 7986798679))) (node (node (lf 96216999387275) (lf 1144027563506122780) (lf 96216999387275) (lf 96216999387275)) (node (lf 33538930286613) (lf 7516979290) (lf 33538930286613) (lf 33538930286613)) (node (lf 118211661586583) (lf 1153029266276384782) (lf 118211661586583) (lf 118211661586583)) (lf 3227913)) (node (node (lf 1677910037) (lf 16912728188) (lf 1677910037) (lf 1677910037)) (node (lf 4094074909) (lf 1022435872601735188) (lf 4094074909) (lf 4094074909)) (node (lf 1892455) (lf 1153022669743390742) (lf 1892455) (lf 1892455)) (lf 3195205)) (node (node (lf 88521290481808) (lf 8486430111093989425198) (lf 88521290481808) (lf 88521290481808)) (node (lf 8412634141899923931268) (lf 1022425978875985968) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8523751535) (lf 8560172043696106668064) (lf 8523751535) (lf 8523751535)) (lf 3408255))) (node (node (node (lf 335897) (lf 15301910628) (lf 335897) (lf 335897)) (node (lf 34637904994343) (lf 116561923440716) (lf 34637904994343) (lf 34637904994343)) (node (lf 113263389507728) (lf 1153018271025725452) (lf 113263389507728) (lf 113263389507728)) (node (lf 1711436586065756220) (lf 140752253812792) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 9731956877) (lf 139646433230876) (lf 9731956877) (lf 9731956877)) (node (lf 9002857885867424759972) (lf 1144039658134306916) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441764505) (lf 7969714097152671875092) (lf 119311441764505) (lf 119311441764505)) (lf 3277077)) (node (node (lf 14563877013) (lf 1135006070465789996) (lf 14563877013) (lf 14563877013)) (node (lf 516143) (lf 1044959918186889238) (lf 516143) (lf 516143)) (node (lf 57731273498665) (lf 6936714446720102334490) (lf 57731273498665) (lf 57731273498665)) (lf 3277145)) (node (node (lf 55528894308389) (lf 126455514972206) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486430125394151096454) (lf 1022421581634715708) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1657386792662171752) (lf 1153018272636338212) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 126450682527751))) (node (node (node (lf 1646761) (lf 10603986972) (lf 1646761) (lf 1646761)) (node (lf 131404458746023) (lf 13825163342) (lf 131404458746023) (lf 131404458746023)) (node (lf 46734814781461) (lf 1153029266142167052) (lf 46734814781461) (lf 46734814781461)) (node (lf 2089087) (lf 1153040264614051902) (lf 2089087) (lf 2089087))) (node (node (lf 12013707411) (lf 12080889908) (lf 12013707411) (lf 12013707411)) (node (lf 101716906541208) (lf 1022408384273760268) (lf 101716906541208) (lf 101716906541208)) (node (lf 138553297895628) (lf 7969822183543728963604) (lf 138553297895628) (lf 138553297895628)) (lf 3195173)) (node (node (lf 18143888236557) (lf 117654187327532) (lf 18143888236557) (lf 18143888236557)) (node (lf 4228358193) (lf 1022420480244023328) (lf 4228358193) (lf 4228358193)) (node (lf 811051) (lf 140752253567002) (lf 811051) (lf 811051)) (lf 3424613)) (node (node (lf 127004935774371) (lf 113261777895476) (lf 127004935774371) (lf 127004935774371)) (node (lf 14564270277) (lf 1044959921408114758) (lf 14564270277) (lf 14564270277)) (node (lf 2056437) (lf 990896382766727206) (lf 2056437) (lf 2056437)) (lf 138549069406332))))))
set_option maxRecDepth 524288 in
private def p26194 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1abc3b284ef09e211b42068a0513ee13dc2dc8ea49eab132c18b83631d0219bc74244e58c9e16c41a5866109ca1eb42f886b90ec613ba7a1c241135a25745108a190c9e132c7aa8a330b9a18f41b586890f761ae43998f429eab09044d682450b2a132c41b83711ea61914513820d1c0307e41af8e009e87071445344e58b623d0c34044e189c201f4272447388e611d40164f538cae0dc434c429d836e229a14dc29d00ee0a6a265c4cb141e28642808a20899723fc2658a330c8e195c1b886990bae27fc50c85031441132e50c850514411316265860b09893d462e6864d0c7a0dac3414f4f856a176c0ff8457051608941ed82089e9b107420d802c9e97193432d871b1e93193431c85c50d053d1e119856a9e8b14942e983db0c9215627a1c71b0cc13d061b786929e7f08a411185368a73165c03f8229044614e279ec5250a52081a757ceaf0d013cee35c878b0b051e362c182670f1a1ec438b4f398d6a1da279bc7ad0cb53cd6288864d1e6a196c3d686b90ec61eec7634f358a2210442e5864d0bd217b4340846309d93cce3d887649e63106420b802c9e5f1024326816714321444278868108c7118c3b24f2d805205ca795c26f053d3c9e14a85e09e4715742a24f158be21a02789c5270a5200b23c1c5b90b6e28c43c18a248ea31e6c3a84f098c7a1a02711c5bf195b193431e86828f07187c32e47818bc21c9e3d787b10f291c762d48f170bc21c543de87928d6716fc358c64d0d0514e62c58415083614dc29c86310779151e14a85e484d3148c31585b50a6d08060eb820c83ff0324120836d050d07f61348a330d6607f41b589ac83fb3c241348a330c7a07f45188223045216ec0f982010bb6289c4ff8a2d03fe3c4c34086af0f821ebc35887830a8d1ace0fe8a310d6616c44ae471b9e1a1eea359c5850b1e3c24114822303fa28c43598269146618f432585bb0d061eec35c87ad0cba25741a588a68d67187430f85371449151e2d2864b0b76163c2c285210a8a157451285370c3a196a134c1fd14623c24112807f00ee16ec0f988370bae17642e889ff145a26b451385a5041a008c01580cf07be0d7c13489ed0a8e0dc447f4547945a17644d685d713fe0a4c6568e23088a38a2134c6410c9608f41548269061a110e19c895c84d31484393872b0d5e1acc38b87810f1e09a42a384430b051ade35b871c83fb20dc0fe871b146617642e8820c8e373c5431e836103fa20dc38d820d03fe176c4ff4f158c7a0d842e9871b03fe27fa38dc64d1e12088c1148f15144a147c2dd81f30d121f043e186b10d661e0c38d8f23135a08045138a2d1e4e1512791cf23145907f60fe8a2c83ff144450c41fd9e1207f44d6835f03fe289c320822304523c54512851f0b7607cc7938f230a8a1c6638c8f298f4e1e0a791c5bb03e63c8a78cc23d04cd3c5e11c829104cd3c260f98f17039e286478489ad0406176c2ec89ff146610442888f189e4f156c2ae8f1514493c665168a271e261abc3b286390a4216ec3408ead0f82281435887830a8a157451286311e313c2641b825b1e1228cc2e8820a86070c0c2c14f258796151a784c25b143220dc784851113fe174c1054f09943218f47844f239e42099c11c895c9e430a444ae4f098c9e16ec0f9895d047228b4149836b0d123c241334f1f8f361e3a78ec64f09da17b432f4f1b85520c3212ec5770b02179412e84489e33163c2c28f189e2b163c2c28f148d0319343404f198a6e3adc29e4f17906e3c1a789c6390c9a16ec7894f158c5614da789c7bf0d013c4627786611e1f1d8c786c7bd0f593c2e3cd871a9e131c6c3cd87c29e0f08142ea82088d831e443604f05873a0f7a173c03b0446073c0f642dd85ba18141734f0381da0722780c04d044a09bc1024eff8db63bf63d586f68203040407f861a9df70abc1914ef98c1a18642614ef78a9a0fec775454f8a4a153c2cf4dc3839e07aa6dfc5230a4e0efa6ddcdbb1b860fa46df4dbb87da0fc46dd4ef58ba63bce20a859e9dd701347754ef1809a089c0404eef81fa0482776c0fd02ba0482775c20900560f82774c5250caa191430d4ee781fa0b5409040ad806e02b237fc7ab0dfd001602680049dcb088c02681cf04110016104801b0101000600680050002018c1e686bb0e8f1ea43a346638d721eb43314ee38c961c9439686b90d6a1eb43b484ef09e217b42ba86629dc3194c2da862b0ced3b7e20280808ae715cc33187ad0d721c943d0830d0afe17ea2b9c5730aee17ec1868edd8f461e9c3944edb81f6049a76cc1b70a313b5e2ed84569dab1ef43924ed39d86145a768c7bd0edd118e35787be88bb117403c8462838b0a3c0e24ecf85f20e4a766c2af05c93b2e0d68273035514d629185349d931b9c3d286d29d8f19342e584110d0217c42764ec58f8e0e5439dc6b70e753b0e753876e9d83148c1dd853c9d7f193431e86849d7b1efc75dc7b10e4d3ae6153830c9d6f10042b64eb58c9a1d8c3b286b90d5e1eb43df865b0ae21a02759c64d0d0a1efc3578765081a16cc75885f509d93ac632685cd04721a0c757c5830f7e0c0e3d8878c86030c0c03d83009d5b193c23684ec9d570a3c2e6836307221a0c754c7331d4f1ef43dd4ea58c5a19f20e2c1b706860e520e1c1c300ea07121f2c3a107c9159e03a807b054115962b2807f0acd) (q (ReplayFast.packedGroup 6 0x3e6e0be8189187d3e6668f8189190d3e5e00e801f02e5198e32586629f2b14842e486411f293d8628e87af9ec21eba7cac1f90a891a0e32586829f27187c2d5865d8c961972389c79b0e253ab62088eac9eb7060c5b247159eb61c527c8cd5119b2060c6214ea99d520e4a7c7c23d1edd197e325865e9d7308f475c4f8d99c6060c6264f0d99c631340c18d5c8d07197478686828eab1e6c3aa4f8b86c60d7440c4c478a1e1a0261dc725188e060c6aa472582fa062461d46638cc61c92388c1e10e213e2615c861a8eff08ec1988f6e8e23189c28f85ad051e08e419e852f04aa1dfc3d387109eff0a3c7bf4f879e161caa76ecedd0bf53e161088bb2950b2a140314f8380c62a140554f819daa1cca7bfc23904cd3df60db8dd28177010405d46bf8f4a1afc0314aad84de081a3acc7590dc71ea43714aa38f0a1d9a36dc7ab0db52a167bb86bc94f703d40964a7394e61404281850514f129ce5398a850a1a2ab2539c50f0a2229ca289ca7b0a262a8a540caa70a0e2a02538c5090a1629c277ec15902691b2677e86c89ef70f8422b47c18f821c863d3872092bf0cfc1a1895e8f471e9c3d185fa8ebb1e943ae4f798dea1b3e3d486ce9eef1eac3644f7581da02027b4c0ef01011bfe36487ab0dc9079603181e50dfe1af27a0c4db0d83018c360875e9da3012414547018f4a1c02757c0e5010128c675483908ed3059404041778c76143c23784ef0ed21de439687c5062215f4344417582ee00840ba44a99d5a18842ba865a843308640f144a18942180c254495d81de071c3c5c07d08c91d8e2d883450cc11cf632a85d91e811cbe397873d0ed51a1e32a86450ba21a4a2d0ced10ec5110e327850506ba1a1a0c8c443032227b22c1c0ed038d110e50c8443146216e44fb840d12ba08ec2da8a250a3e28b43288f690b4216242c285830aba289c3c58a0f1d5e28cc32286908f17110c5188a2d0b6a28942c1855d144e156c2dc8f690b12161c2c288330eca192451985550aa60b9c1ed83d907aa27fc1df85111d1614b46f64583888628c42dc89f7081a257411d85b5144a147c51686511ed216842c485851eea283c3b28a330b7e160c3c587bd0f26177a7bac443146216e44fb840d12ba08ec2da8a250a3e28b43288f690b4216242c28eaf14661a447ba86450e56289c3cd85bd0f1d3abe2df850f0c763aba7bac95d047619447b485890b0a1a5c1ab82a906620c327b9c0f101013dc639e872e9edb100c26247858f361e1278fc5831e3e1caa78dc65106ce3c6a3ddc3611c451a0e3dd87250be7193434185f306193da60c889ed1ed228c4221c4430f5a1ef439283351eda3dbe32883591e353db611d895c888719442d084430cc13dae237850109d93da60c889ed0b7219ac3368a2d12ba0cc414a8e1d1ecf03c42338f6580fe0a827b1c5a90a8d3d863d887709e4b14847924f5f8c72171434046b583261ad27aec23106113d6e3de87328ddb1ea43764f598d82018a7abc22f0ad93d5632b836f0d2d3d0e2a6856a9e6f1ae43404f1d8b7e1a023c7c78f0b051d9632386908d5f1abc3d746b98c9e1eec3df86b90d5e1eb43b28f1d0aea1982797c2410b3d3c5632b824106de176434c860d06551dde32781930eee1ad2788c6050c32128a3c1c65704820dbc2ec83230c1a1a623bbc7630d021ae42f48f368de71ef43b146b58c9e13c4277857b1e2906460c888fe8b5f193434344cb80f201f40e044698ee2146a14ec7af0f621cd20c9c64b0f761efc35c86af0f5a1d940c941fd8d6a1dda0c9c4f109de15d42f6865a8323288426581930812164c2ce81fd053a1e0c518869f0c9611a47a981670bfa182c3238a19114e283c0db834709e21d8c35c86f30ede1eb40c885190cc2043c26784d10b5616bc5028a2513ee0eec25247838b3a132c3c1866f1e2211a451983611d013c4645381b70812132c0b38a190c9e13c4784c7630d7220de3b7851a8f0716742c98657106e20cc193832302de183415a8f531e9a28cc4ff863d0b963cba272c5bf1e110a760fe81930b26195c34b829c83fb2884265835706e228cc326863d0d0a1eec35c873306da26b445381c512b9064e0c9824702e207f20c9cf43032607f60fe84e508d228cc50c84cb0cae3c441ab836d060226b431e8e611826167c3c183291cf20ad41c4838b1c82374c780819d1d6738241768d4c8f07132c32786850f761ae43d685a1065a1e0c4fb8eb312b93c46234829d9466132c14e41fd88d228cc51084cb09ca07f414ec3611d0907f60fe84cb0602398470482ed1a9a067414e8dd289cb1a8c234c4cb0cae0dc4195860d1ea607f42ec85d1135a380451341939e86288450c864f0996195c41b883302ce05bc78988a7032628cc1b884690b3e3d4c34b85a10c1a191c1918a0f065a19b42378f11146111a632784cb0bae27fc20884f106d71d8c35c876f036e146a0c9ca211432229c0b384cb032628c41b584e512b9064e0c9836b8b7e28b20c9c8a702ce286432784cb06d60cb44ae81b703260d8434341938c9e1eec3df86b90d5e1bcc3b787650326064428c84ef0146043c267846908da27dc50284f71e9f18b4251436b94320dac4d6836d02ce193c2658657106e0c8c31e86810f7e1abc3b284ef09e211bc2088a0f13fe03247a7436b82ce193c26586571eaa18f41b586890f7e) (ReplayFast.packedGroup 6 0x2340b9505981be02ca82bc62f069a0abc33b858d0651415608982c4a0a7086c7ac505186de090439e860d0655413e36686dea09b0ccc1a18968a09701d414f447b84820caa1d1c3a308f541267ac875f09ad14663b98518a08f2adc2688a9aa08b040c09b45f18be215ec27650438c6a186a820c5d30c920f6c2a94627880e15ba297c1e10c4e14ba81fc62f0ced40f623684eea07717641b786989f6b0abc7da8efaa0730c6c30d50379b720c5c6ae50358cb61c6c342501b867605a480d50339f6a0ca2818c6330a6940be045802c82ef05a40bb502d8c921562815c153026940a60fc8266a04f0abc192419383261a123dec5cf0f7940961238326a047156c2aa43498692188c32f45fb8bf61eb2810c6bf0da5407e03f807b09d54076154830ea0373b8c187501982b204ea80bc07700f6070280ac161060d404e1d9849ea02301d4233500f855e0b82806c31702e9402e0aa8134a01301d42755007869a19f2802c2a70625400e198823b062140062ed859e9fff0abc30d4ffd84820dea7fdc7bf0d5e196a7fcc5ab0c3e196a7fbc245048e11ca7fac08f015912a623684a89fe319142e886909d6b16c41a2865c8d033ad427685750af6196c38d8680895318842548eb509da1efc7f84ff39d4e13b47f8c57b0d013fbe01182b89fdb3ce42774feb8e361972121c1d303d102fe12180bf050d3fa611482049fcf0b240904fe5890234927f1cf3309d93f861d5873100c53f7e2da862b0ce90ee62db83b90a693f76120828a9f9716d47e54fdb8126032a7ecc2350ad13f5e11a856c9fab0a1c144823f04113f4e12083229fa304040904fcf9f4e3902254cf330d5e12a27e6c6e30d593f2e31585349f9316e433a4fc7812603327e2c40d0f1d3f0e2ec87649f83176434b45a18b4214627dfc5b70c620eec29a4f838eaa1d9a7bdc5b90ced3dae2eb87649e2f16e427b86749dcf03bc0e04ec7881a13b275cc22b03e13aae20884ec955b08cc2b64a7b8bae1a423dec2390ead1ec670385411d1d1eae1ce83e08f5300bc7c1425d8b9e09722b9c64b0ae5025e02480968f4f00747bd41778ca205da254c64b09511c76148871c8f4b193475547a18a223b1a392c18b0e491e6e3288eb88f33010c53d4791809a2ab23c7c64f1ed5086601982188ec7192c3b147898b863c5a3bec15d1dcd1de607482a0862319441884115806204522a1c5210a85078e01981e2875b00d41d643ab806a0eaa1d7c035075d02a601780a8814b00bc05240a7805e029a055c02f015504b6021812c823300c408c40b9808202e205ec041017907ee02281fa823700c408d43b1806a0ec208bc031022d0f3e02383ce87a3011c1e843cd808e0f321e9c04707a51a1632686848a8b14842a2470f8f621c3a3b6c7b10ef917ee3de85fa8d571e4435547438f221d0a366c7910d991d863c887888dab1e4436a474d8f221d323a0c7a50e811c263d287088dcf1e9437346dd8f4a1b723a5c7a50e951d4e3bc87528eaf1e6c3c7474f8f361e6238fc7a70e3d1d163d387568e631cc43a2473f8e621d82385c7310e9d1c163b6870a8e071db438146a98f561aa2362c7ab0e7d1a9e3d486a68d871ea438245fb8f4217ea031c6c500c51af636180628d771af403146ad8d76018a00ac6ad00291aae35580148d531aa400a4f238b7a1484791430d8ca20c32187c651061d0c4e32883128cb7192c32d46618c961982344c64d0d1113c632784f089eb193c27a44ed8c9e13b2277c64f09dd13ce32784f28a5f147c29743a1809e0e8277ec04b1df93d562ec8f548ecb19543b24201809a0802783c04d1e0d3ef607480ac9d4b194c7524f3f8a463cfa29cc0710a713c160278f0483ff176c0ff4efb8cae3bea6e1c2231b853bb601c8eec9def08a477b4eef80723bba7ddc08d015908160268204840f01341034209809a0822106c04d04190f8602783e087bf013c1ef43dd809e0f721f1c04f07c50f9602783e48d2b195434a46938caa1a4a34bc6550d2d1a4632a86908d33195434c420b809a082a0f5c03b03d50cae32b832a8cf3194c33c40b1806e02c20edc52903b50e9629383a4824f00e409341238072048a090c0390241033e02480ce8ab314942ac4edb80723b6a09bc04b026d04e602581388277012c09d40cb8092032a066c049019902be01b80ae816700dc05941258072049209ac04b026904a601c81288a6f148c29b453b8a4614ea2abc5250aad155629285548aa714942a941e9807607a20f8c03b03e107b601d81ec83df00ec0f743bf807a0efa1dec03d07790f0e01e83c2878300f41e043c5807a0f12191c65706450c9632b8324864f195c19343298cae0ca229ec5230a7919f6329867c8cf7194c33d46778ca619da33ac6530ce93eb60248fac9e7b013479e4dbf807a36fa7dcc56d1c85314e127824b18a51a9e3538014812f032c04a80970b3d34a64f2829315d9332e1f085270746186a618cc311996060c6944fb78c3604347d84fb58b32091c122861b1f6711dc23c802c9f6316642cb809d1e253ebe6d88e4f071e38827d6c0e5089e3eb21d0c44d07420f7a7d6c09701993eae2d681e104a924ae498850512553ea602784c49f4f39841c78dd29c0b32f41308e049f4b3e841c78fa39ace05fc62f4fa19a0a05f46b64f7b804a10747bd4f9f88e212927cec1630391))) (q (ReplayFast.packedGroup 6 0x42c61dd84a6a05b0cd43304fb58cae3ed2759c45d08ce039422b412f804e0084097906c9d3b04e4747c107020a186a704c08b01be02b26f6c3cd0daf1c2c36b4203840617541414d8b89261c3209bc159097604da6a4c0f50231280e21e842d0b3d241e15a824506511c360ad8122860b055c113830487a715040fd83d30e161c32381c4e109d601ec816856c8a6314c421883be8dfb0364017804301ea1aec36d81de8dc3009c01181788ac3062405541df8312045a030c0f702fa045a02fc6c50db6018402f8117023600440ef83ae88b318cc29e42198e161baa0f2c10f0582120425282e31405072e2e886988373116437081b900fa01fc0e58e41060e3e9a0e5c1b900fe01f403c86e10ac20a7c2ec8983060e1a5c09d8e6104de3aca0dcc6e1182619540dc8e41156a03c423285d7082a1a5c74f84350b3e09ac14d41bb84b60a6a0dcc4590dc2374c0dd81b90ac23fc41498297052a3e9c1c68fd71cf23a8c18082bb05a237b401981e51c12089c77582091d26072c02383ed0e0608620f2c045039a08640f290b10df91b863708295120e260c47c490793721b823d8cda521b634c2370c4590ac21b8428387b11a92260c49047b18dc211042b08ff107c6119407880e51c66111465846e188b2158437084210f62241c6a4c07900fe0a7c6cc8515123f100c71c47b188b215844c18d8b00fa04ec201840507ee1ec471c85151b311ec62ec869713063fc413787b10a2a34c425789208f633a746a48e8f0f62247a6c5c6e1084211642b08907920e2ad60788466920f366428a8467211a38e2370c4590ac219543708d8b0a2a43742ec86910d2e18244838ab509d201d42b390e0956b38e4074826b1569241e2ec86910c121a5c4c18ff10caa100c71c826f04d610ac20283f7120e1ec474e50dda1ba100c274807b00ea0a7c870ce3f21bf10dc23350dd853638e286bc0eb08c9362e6c58d989f7301fc03d84e8923f12cc48f4d8b81d22e3c7f88655053617644c1869704de09ac6c5842b08ce10141fb84031baa37146e58541095a247a55ac42b08cd1b8622c85611fe21b8406881bb1b3231340698ca11f720a7c85d807f00f608cc112845309d237546c58dc5156a372a370c4590ac21b8486b90d921ba3692825c07b2095437614d85670bb2260c09d86971a6209bc86dc2ed1b1543661188567060d435e86b8561036e145486d909921b2330a86dcc8521b3100c2b384e8a1af0a6c7dcc5d904e61a5a370c4590ac23fc462f8d99037206dc28a8e391c7e100c84c8cb101ca11942338453085e13842748e331c6211f4249815907360fa467c8d391f7203d43708116a1ab05840e44ab5895a150455a50d38bfa182c2514e5b82c6434c703c079039126e61498295129d260e2ec83730d2d11662b08ff11376175c53d86970bfa182c22c8373038520964bc84d11305116686a829308b203bc41290d3039201ec0b081550416396c6a482ed1c0d2096077807d07ee100c0e38e8f1d3606744e684b31a91116607784591372119a22cc45901de431426780ef139a13444128823138e02040ad84a5085e128a86ac0ef218e070c0e4819d00f6058469c820b1c2a1cc61768df68dc31cc437050d382c613a27dcc3ab075a11f429584e10aca38e472184d11edb157455a49bb81de11944dcc07d039125764ae85010a0e26ea4aec9c90a0626e22b0cf6b0c8e1a547dc895d01de067423283f71ed90e4e76a87330725079601985610aba0792868c4070ad9433e0b28306a1971b8c3cc4fb99f720a4c7e18f6b2196374c4e985031385433603f807708c9432e7dc81b7052a0a4c7e18888a17b15741d64fb98c8e1a547e18f6b1fe2117485d84211c8242f471c840308ca01dc06880ef01ca03ac6cc8cb118be06dc04280a70d8e1b3c05d80b9088a38cc1ef802b040e3ee2864c1031df9431e076829f218b01ec0e450c381ce3e72860c49309d51e062d28780a17f0fb435f4fb98526117421090bb1bee01140fa90bd1c72100c232807701a203bc07280eb1b3232c462f81b9036e021401780a71c7e1b2c21786bf1c620fc47dc50bd899e14546cc895d01de067423283f7098942ee0788465217301fc14f50b78b4a188c1a0865ca16b1d3c39c442b885610e42cf50b3846a189a24ac487092a186a858c6c303f542be36e86d28213042430d50ad81ea045a855c1d303d942a61118204a14f125c09150a5822a002c05250a3897604e2850c4ab09c5427e07e8122a13b0234057509b813205ca84cc0850176029c84bcf770da1425608a905d0259424e1ed856c817b021405e50918926048a847c465211b01d4274508b8116037c06645f39d4e3b542f950898d62421e75e830c8f031e0432d5085845a07aa0c9c5050325420e0a0907b01f21b4c373812ca10318d423984a4a0ff3b743cd507d82ba0b4c184507b811202ea83cc15d05c941de5fc8baf0a82301a381c7030d7941d603e807f060d41a603b9068a0e701dc03a8308a0e3055c183506fa0de268c19a896aa0df0d141988a5aa0db3ecc263506b8c1a1864263506980ea0c1a833c07d060d1eae1fa87aa83c707340f1488d865e0cf419f888c9d873b0c28d4ffd855e0ca47fe8324a0cb0d2c2d88660a0c7057c094471b8e361982241c4d1022611ac241506181ce02ca82fc1550275417636d86e4a0b7) (q (ReplayFast.packedGroup 6 0x2ba83cc30120f20c1a899c21b042e2e42898c03500662e62852c6db214944ae018803516751d6e3ad8b0303122ce23adc18b22550b5616a875aa25f08c4183512d8116033a895c18d15e944a68948bc704262eca894c21f042e2e8a893c6e9025944965c1817d16d92cf659e84b11659448e5208c16a24301f48904b3f8282051c5ac8053167d448603f8308a23f055488ec19d037d445e4628a9102d228f288ac15b0251437e291852515362a6654b855d15311356096875909a9428e07e8126a11f1574516405382a6014a364c6c903791d6e29185290eb53dd62968b829e9305040964f43808e010c5ab4f01871e2ef2775c6090c2a131a76dc5250a5208226dfc5230a4a1592661c4070ad608d43e54cbd8a4614a411781ec99471404602c46f09dd2ff6291852707823c5c6df4b5d8a46149c24783c08e87148c2928fd91e8e1d0a595cebb0619292621783fd077d290e1768b4894330be450c453b807214ea520c5230a4a21c647088e70aba238a432c403211d21860ae8128909b0ff4075843308cd0c3e3df8ebb061d20fe5868189168120d65ed838f178d20be5ca852d17a91f2e5c48bd9071e2f0a3e4cb89161a06240bf8b4122122dc23e0c0eb21bd1d86075845e8eb708b40f646fd828e085c37e45138cfe29cc2894743971e2f741c78bca8d832ff460284b116b9158e0d284568aa308d417f453b81fa023478945338a46149403e807b0ad1139e03b81c889b7124c83144c1882213c223ac0f108c90f56315867c860b0d643bf813b9f020e5202bc50f0a0a290a02aca410a122922003c043000e325a004c6c109a9001e003852b008a32a45948b2b008e330409d855100123a3c2a68cc90a7e015c02a85630ec21d7c1ea84750271001e003804519520c1465a8b291656011c660813b0aa2002474782e7194620d488a82c10242325217ac1d7057100260238cc1008a32a409d854d1992001c0048631060a0b9c65a82f5194504ee0228ca9008e33045958b290276082401381d7098212fc77581388983011c6608045195204ec7728ca3000e00243188305196a0bd466483fb0ad50bd63188861197e20d424e82c119290b6e0ac90a2827701146548ee5194601146548227196a01ec003883505823254029c0fb0241001e00480451952011c660812b16562ca431a8007097e0a8c0eb82af00a608347e1883f10e2219431e836705ea1f047a44053808e33040038ff116522cac0048635097e3c04650813b197a0d84438400780120aec23e800700a60b6c08f8475192a1d6c36d811885b70b6c0048635008a32a40238cc116562ca42604475801211f4029805702aa05646508cc3222e136a1eac00908fa011c660805300ae12ac25d84d719850e8e23a813885b7002403f807d00f218d41ea40098746011c66084e70976330c3e582db192a002465f839d109a18cc299400985b632543e580471982139c25d8cc3198e12ac1d18045195212043e48009105e1d0c29d852b05ce328c160830519691d0e02585151942055407780811de2088c65a82c1194500262408009000e014c02b82bb0c5e046436f87430756108427f8cc485b71f2c0238cc1074601146548edb05b618cc651884d197e218466482291e8521361ce83c08f97011c1fb8cc08a770024029805709aa0ebc3a1875e89cf011c66084e719861f2c03e83f5027232fc07d853b19291f2e2738cc3008e33043e5813902a632544268481197e33141ce842f07791f2e1d1802901f632542998633078232fc29dc481109914ce1d1804519520c1465a884d106a12041608cbf194614cc1e044e7808e33040ac83f909cd130609c80291d1e15441f0413b82aa067409d8135020a12fa1eac0451952011c6608b2b16520f54104802703ae12fc09c43d5808a32a40238cc100962cac59485511d1e04e43e583d501010e8e1d18ca102aa011465480471982012c5958b290a7615447478139026a0f540ce8cbd0982405465a838319621f2c7ba453b808a32a40238cc116562ca429d8029004e041410484bf00fe0f8229dc155008a32a40238cc116562ca409c8135097e06740eb8cbd04121306112822719620e0c65a43a3808a32a40238cc116562ca478084bf0a76154474783a30c3512fe25f84c10c353c060228ca9223a075c780907119693c061c7838519623c0465e511d844a089c77bccb1071e32d229dc0451952011c66087ab197e3b9477b8ca30a763324430c52d10c13bae03e807b1dd5446e1138208a23303ec0a98138a22f1454663511582a6055c64a82c11969444e0e781e89e2f18b478b4def84ca37ba888c2250466155a887c2b5048a0c8a886c5591fd2154a885c53d045e14d26afcd5f189e060c673510982be3bba883c0e11fb5441602580490365440e0768f9ca20311bc27a50ff82b213aa87ec5250c92410a87dc6d50de140fe1a6903ea08711c4821468188de18ec34050f98cb63c3c75550f78bae3d4a87ac3db0c92130a623c63b188d3a9627b8ea49deb149477a4fe59d163f9474d4ec18c623b02879c55d0b7a3c9a878c29504a943be32485529e4f16a479350ed9d5643ae79c87b70cc11e767c083908ea71d4c3ce50e9852a0e42873c23b061943961dd85b70a7a0b6425350e3855e3b3416f815d02451db63b68794a1c311c427450dd82c63b9a86dcea70d61) (ReplayFast.packedGroup 6 0x35440c38c42a42f31640bf8d62a42b22a419e889a9ad7365467b817d1ac9278e6b58da302fa34024a8c9e312a22682909cd011ad6060c63451af85f228ca1ecc04f07b200b2879c33d235d1db60758fba8a5f168c2ae90f30eda14ba908c2330541278e14a828f13c5483e08481729cab396468084811ca9483623684f29dfb012c02481b087f70fec88549518526254277ccef91dfa1332905c04d1da1442e885856d0a6914de900807f080207a429b52098b52095a75bc5371d6e14f2903c30705c5481612081ff23d20894901c0f10541480629e910b03d13f8e120836d0655311e623846f0a1e3f8c3df51ffa1ce47e28fec08d01613cee79d8792a3f70cc4199888ea3f30abc8fc80fd1d9a421417051f9855e438c0f5807b045a048c170472385e6099c7858722a3ef090477d457d8c7a3a9c76a86b10afa3dba8fac8c514be028c4bc51f382fe0e528f8c03b00e200e4037830705b941e683c82de920f439c48351ef8b7e0cf414a85629f570cf414782391f55479e17c835f1c89479619a865d0f5a3b541ae863d1ede15f47f550e78046009c0b94ec58b9a0a4c76285ae9fd73fac3584337854e0cdc8734703880e1c0a819c657206532b62d28caca3c316948f243a9828e0ea277fc1471dfd0b5e1f482d6824b0574092490586c22412876c50321d90f4e1f683d2a1270fec8494ccb809e332a8ddc32f23c145962d291ba8be70cc42f940578112459202ac05700a904be037812ea05703ec81550e58c664392868c23521a11c762e1871ca3b30aa48f351d782b2475a7b4c04b1ed1453e0a4914e8f17036c3c5516387e2458a8a8c14522a12cfe0a78b3e83bf051c0ef509981a642628dbc15923b114c620285308a930fec2a4518d869a46da840c11d2101429e0af90a6842308a48c641e38422078a89ec17f227902f606980bca3db08ac0f54799827e1e623c8c2250f211df601c877ca3d7056c84f40078082001a896c0df22592d761ff8b5c839719140e54ea58b723a921d0c3f707413c161fa8f049b8700ec6e151e98bb6032414551e784760d9c1864ffb865e0a4c8f04cad9ff632b2854c2b3215147967f58caca3c7062467d51e186b61e7451851df82d213c28eec57509e1476e3978312a11315c42bb90888ed308c43b451d9897a04e28ebc4b7027146a61de91a90781475607580b2891b123424e861a8aaf19242ab503183d240c40f551d380fe01e415051d181d23eea8e7c5950b3a115a8e6c0ef03914276075909ca397076412451c981de3e728e3c15f09d53b7e1198edea38b026c04c859ea38710bc24791849113098444451c181de119a2a4c54908a20f7a8dfcf3f041142a6158802c839f073c85451bd81ca117a7b4c1551ed13ffe32b8ffe8d2717641b986929e9b0ac41598f4c81c709b40718096a3770a5475a87270bc946e61fb83dea11b19542ec86910c12167a144c07921190a06144859505010f562da83d4a36f3bec31791b58b1a19f28d9c5270a460f028d8c0e71f7546be0f08dd8a15b04fc8564109821604228d5c085235546b62b28ec18b6e3b02273c07b09cd46ae06980a6a35316dc29b51a787e23d62364c6c9014d469621791848ebf3d643af84d8a323464408a51a39eb21bec0de513581d644d28d0c47d09d5467e0b28550a33b058c275519b8602383284ec4372139466620384eaa32f056425d84e8875302140c4805d1eee1b6c05383a903bd4206010801f0032009c840519584320f428c9c16522e9464615d8300a31f0084056518d8a9a08228c5c4050ad546260c19182a30f039c0565185873a0fd41de5183810e029a8c0c64722a545fe11a8080a2fb162c22b5045832a41128bdc08522f3034c05d4803820604e2400c803100202028bbc5d70d2d45d620184e8a2e703f484850bf808e42fa8b8c019003e02028b7c1d3057145b600b801d010145ae0808122a14b3ddc852516980ea01e4274847109d53f8620180ef08bd0e7e1cf83be85af011c1cd8fe0824b049416482d70c3501860a3806081230b4c776408f811e02442cf516784ca02e2889c2232225459613080b8a27f00c489f5163873615041e75161834a3f6a853c0fd214d457e3168678a2bb0564822515b88e213328acc03701ce02028abc44f08aa167a8aac40308cd0eae1f4839b079a0eac3628748a2a7175c34c4a31865e0d6c3cd45f386ba08ec2f945638c7a0d8417c8a310d6109de2eb85630d2d09b613682770b3d4546258812ca29f03dc16081148f170934054425980ea1e2a129c2530aee09628a6c66f0d3d452e01280cea123057c8484eff837a3bfc08b4edf81e23b7a611c08901711c963928c23030230a25b5cb6b031a060457c514989622d7a2b0c0d90ac1451e0498f12a10703548414b3997ce06045b9490586b2241259bcb39172a2f441618b36a28b124c0a95143857e052408a514188062ad2899c74f0ecd28962918a249f0b44cc7c28b9ea27f3d6436f811696d72dac0bf8b02a197432c356513d81b244ee04380a4a18343045e8838d176d43061c5838f17713db60af90c09c0f01f47034b7d8a46149455b8f6d1561054e0a980fb0245290e5bc8a4316f944e6076815b0391423e1b98698944f423c5134b39a2722ce415e8b32a2730afc1608b96a26f2df45bf838916f5419e2928523046a419c2b55135886e)))) (q (q (ReplayFast.packedGroup 6 0x170c14987810aba3fc45684add8d4a2b1c0dc8ac08ae718cc5708573068e23822b9c5730c662b8431785fd23c24aac3da874f0d4a2b7439e85a524a227728f0c63315c21874571836123c22b722b9cae10c66187452983350ae62b8c31e929c8ae718cc5708a530c6a2a5c2b988e0a5572b8430e865e8ae70cd41ac92ab0ae61eb45588ed5126e3e3c93989dc9e1f3c3c94d52b5a08243d495a92c08277400c198828f02752b86319862f15c14c562ae8ae0a6270fe41f0531181da0a82987d04f21591c9e3939250a2ff10148bf4f1d8a1218ec78e47af86c63b1232dc5a50a2e1ebc32d530d8b3e076415c530b87fa3aca254c50509514c263dd83470e354c1e357866088f311e40bc5305810a02e2981ce3919f2120471853019b82372c2408ce2a5ff056c7774e53870e394a97ec0b1016647f490e9061004201d40908d6aa5f702c48fe824706514be60108075024140061209000a5ef11bc2868eaaa5eb05a4260c50309814bce3ba8516a5e3156c13445df9b3619bc6d143b7833e0a12004c5df0e9e1caa001c3b70006002296bc33325ad4bbe07a913ea553185c95452ab8c424aaa911c189244548b619a922c80af035c02b46818a0a1a02097c067025d475e3238694820f041c8eb41e585ee0792976c07708cd4bae03b856e9f333e646e642f385520bcc7c752e98806117a93cc64524f14b9e11782dc9f9318bc7e452e583aa0832971c189213149be2da926ea5c301d422f500980f2402296fc0c91dad4b762e085dea5b7056496cce8f0269425607a9094a5af0cc444d52c18c924b0296ac6a31dc14076199901ca5a70e741df52d18b4e179281ac5bf0bbd13562829034876f051426a411f8c6a127c25183b7023d4b3e2c9843ea59b19442e6823d0ead19e63178678a597194411d85a90ead172e1ff84a688c7172c2888462823f047c04052c9874e129a963c3f30d7d4b1670481aaa03b05a480e52c385760d3a960c3db0999172e2e585110d114a76154836725394afe6308d9b02fe35a2798c18718990f667d98f3107b200b295ec153098d4aee27c91fea1df175487751e18b7e478295cc13109d54ade2c2843f07fa119284dc5990b2a195c94486470212426a871c2af05ca03f487145fb8a3e17ec7fc472987ae0e92390c4eb09910bce0fc87290e420bca060c07701823f5295ac131233132b62df8caca5670d3477d858d207d3ed6317834d1f694ac68e28178a55f02d41455259882249621ecc3d9076b0ed41d252ad8a1e2472955c33b0cbd4aa630085231b860b7a953c6470c354a963378d5a9cab00f401c8e548aff0b2c30d43039d7615fc18152a38d4a1a52814c239051e40a2886c3db0c92174c886478d8c9240ca290c5210b9207e43c652578d4619e24ebd25705bd26464a68991051e275a950c23120294a7e729866f1ca1490e351903e9d7b3af4921529da112479286dd0db0f594a6e1a3865e99d333ac3378ce888c7118c75552998cde355294bc1b1035a024c067490d92662494288890ca52b39c473484811a213fae2d883451fd54a4e1ff84eaa523131c262847707bd4a3e6e88e5f071e38fa797c6550bb23cba0bdd1c502f542e603c90b8a51b3744691818919154a2e18e859ea513191c7a945a182d21682779c5d71de54a1e1b99152a3ef0d348fb52858ace3c0a91ed1c524794a0e0c78c34a50341a486a494d852a0a4c4a6527f8536363a93ecf9d02c601e427545a18b4240f28ffc34d07aa18bc1a6918d055e19f41b8858d23fd49ee0b181c6a47346642039238a4f317442a95277852648021e2c3ff078949d61478e270cde385a939c647211d49c63a787748a7b16d429e525185264942937c03d007614f28fbc36f23ed49b619e91e6a4d7191c2614ead8a063ab2847c5d9211d408e2d88eb5051e08e481187b4a4d30e3c6b44c79811e02c22fbc0a318e60c5c63c4573855218842b9457f8afe17dc186457388d615ca353c6a70d8d499e1958327055e0d52932c35f1139498e9228e12a4c30d7c4ea525f8306312a92ec24106da0c9a92dc2af1fc549662e787568ae7190c2b9525783ba09528f9c23b052a400c8f9920889e73b54379846d02d213ca92ac04d009e1562929c9ab051e256a4c5c98b051e2742922d2451c4d49462e185e4a1d3059c78a429d9d6a0a74874524f9ef206f2364c08701b205fc364524d87060e3c6da524b8b6e14d2924c0f7022943a61a290e8a45f48bc13341018202049a7c4c02900563e22923c65105521dfc3218edca48b0e146ca431186b608f41884dc78902371a921c359203913ce2798581062149060468178a47f06640df4daf87120e3c6d7523d821205e291dc07d247301ec2b750238e26095a3cec3310f3a0cda3c4c37303951c662e18f0b0e9e1e248118f268a8b099c38c8544a46f3c2c3a782670bc2408e0f99022a46b17443228554a4670a541825231852a0e521c9c393203948be0f98554a45b0ccc198889882f704240bd522b9c1206ba914c35f0729489e6858c73031236aa912c2310531488e0c78daaa44317042f2507180ee41c290fccf71aca060c62e447b86de11ea722ce451c1e0e346ce521d81d202ca8ffd1ff0651485e1ff83c0a36b46d41945215a42a0d0c19f8960a403170c2f04537a42e363a1ded2010a6e0ef2796c0251e59486e1b691f6a433) (q (ReplayFast.packedGroup 6 0x111e2e684468cc70d1c33186608897104497b8f830895198e2d8899e8b77191c55b81cb15ca1a5c7e085bb0bae2784543835f03f215643c386b71efe267a31fc3f707c115d6146828084a7094c56045598c7e268a179c64105e5094e2ba8ad7132618f41298a510aea2b5c1ae88dd02d2400c7b887c70d662b4a17ac5250c920f6c2e992c10c36156474782f48b8b05a48024575932617142ba857b04a6294456982950efe17be395874f0bc917161298a510b8a2b542f786630e561dfa331c74f0e26094c528833104762b4c2d492cb21e23c9c28f81dd0ab609a456745ef95a624bc2e185bd13b21e2456845c584a629444c987630f5a3b543bf45398cc60c4a276c5250a4615aa223c683088e17bc84344478d6217a4341436586ce388a133c3651f1e07e47c3826687cb09740e78205044e0b7a17dc2b5048a0caa129c3e5125e094c1b684ed1fc60abc1808a2105f20904193929f06a9094e4c989d9051e1714129844715ae173429c834d05f518e60478fbc8a732b5c31e85cd13260f9456a86b10f7e1abc3b1444784a624bc2768371088e0abc1a6832b11ba2b542ca892f25122aac4c9892f15820dc43b187ad0de64bdc541853921ed111e5108301125e0dc44c989d9051e0f9417c829b1c1d094e4ec85c513260a3c49784ed07ca094c1b883251c2e0abc8258f5d23ce2882129c5c513260a3c56b85cd04a60bee2b18a2084a72b5c2e6863d0b8a264c147823907ca0974157825315aa16c435887a50f860bdc38989d684a713b4157832504ba2b5c2e6892f0c7a17144c9828f04720f9442c8857088e1e943e187c705ee0bec3898f0b0e760b7c8078267072a07740fc82ed04a6095456885b30f1a1b2434481531a5517164c9834311b913b656084ed15ae1e4c2e28ad5132623741a183e515a60a5431c8e17069a288418082f91c1d18e62768ad70b8a2b5446e83e5053647442b390d923ee3bbc7818a2105f2318c67e81891b39171646e84ed15ae19649518539932616c41a190eb0c8e2aac32c92f7150611ee2eb847a89db193c4c985390a1e24bc55588dd09da171431c8a6523fa13e42d980a3081a18b423888dd10ae21640b781711e260f944c983430cf60c7c18d8c6e8cf70f944c986570c361924568867b13b20db47e9834d14420c0417c8c628cf708e414785208c7316e427b88dd13260d0c54a867f07ca1a8c81f8a212146044c68883171a29171627688dd132618e41a185c48c7319fc1f285b90c721a8c7414639862e17de351867a89db14e449788dd0a1e2aac2888a830cfe0f944c98ad5069613b434d8e83062e39da2e2c8dd07ca264c53291fd0bed13b656a83e509fa13ec20a847109da2b442e2863921b6237483289928a730f9475f87bf1e6619fc0b386b509e240f456a840d152a2994297c6a31e2d0f961b08ad706be27642ec835707ca28848fb847b8d4a1a5a1f2c859125e215c1b08ad715820d7c4ec9273121e09041ab899305760be41808355127211ec0b781711e26072c4c18ad10cda2b4c797852f159e0f948f481ff0a72480a1f2cad115562a0c1f2850d0796395a4d1c5c71e4924e61b08ad706be2764306903a921f0d7c4ec83610f062b5a47dc3710d45111e1b6844691e31a8c33bc6770cf618b427c479386e224ba3c2c08d00591a265558ac1069a195c157878508de143c3c98f390f8a1a244ec921b125d1a262e683630d111e4e1a68ea51d8e29923c2c6390c762b4487e8aaa8f0306b404981b08e4f097401d803905c51a4e5398a808c6b0974038803b007201bc9034633852a23c2317d0b50729187635281b88bf7074412445739c6214b46ef44ed8ba60f6c96081a108ad13963798ff289530d8475f44479ea2276219ac6030bfa1332137c64d05523b7478d425d84ba2b1c13783350c3a1a4a177c55d127109be12e862f1595097619a863504ba09bc54d8ad30c7a12a2137c33504ba15cc2d5864d0c6a1874301826f0a0a1444287892f15062a54555846d256a3fe456887b50c723d2c3c285fb05de3c8a137c33504ba15cc7fc87ad1d4e139212ec3350c9a15cc28f862f0c6a2a7c5768ad50b4616fc282826f151210447568c470ece3ce455d87550e9e1d5c3e2844725ba09747af83c70ab627948778ae684df0cd43178aed0ae618d433f869b0c6609bc2b28ae70aba13ec750426f8ba60cd43178ad50a0a2bb42df85730b4618d454f846d0cfe1a6c30285fd09da268c14a826f1e4e1e543c98f330be640f452d81671fc624fa137c5d315aa2a7c2ad87270aaa2aec27084d11c720d841378e7e89db2bb42df89e51a520d8c2d787c30f7e3c2c3a78f3324ee13b42ad8581245d1c9e2ad855d20822b9a349c361195913ce2df85ae866b13cc3498335121e18bc2fe86a514f51a4e19a8929066a1a4c279872711f6176431785fd0d4a1a42393c5730b561e0411c88f88d270cd4317893e89e7250419ac69315de18bc578872713ce2b7452e83350ae63e4c3d6835911de18d455084f315992b763178af10c6a2a842b9861d0c0a486c7f1832d159a059c7c989a50f5a1bcc906857b22c91c9e3498aef0c5e2bc42b985a30c3a23bc393929a8f03192c28f92590f6a3fe2349c5730c5e18d430e85fd0d4a2b7453d8693150e2a6c5768ad30a0611b42d590f88d2717f434985730c5e18740dc8ad513b2) (ReplayFast.packedGroup 6 0xba45f582ed16aa03b488f477d81a2279c5de877d17060bb45aa82e902aa44745f549e781ba035c1c18b83164226de5f5819f0385267617682e916aa2fac0aa819d026924be0cf85828efb035406c8b21160e1c060458fbc83c7051c08a409f9642027c497877d03462d545f980f516761c0436981e3133a2eaa380c0850a4a149c8bc8441088a46e45f641e38e020bb40f18bd4934b332c5f6477d81e62db407b80f916762d5401c804b1f61078e0488be10efa3bb45cc82bb04a2078a4cec92f01e6027c2928529009a082455b886900e22f545de8fb1033226661c78b82925f2fac494c6090b1e1a641b0837891bb1494294825b04ca08345d5482b81aa037458d469d8aba07f21bcc3790d3a2372393c2f116a10de649783790e4e0d3452e437986f20d5c49485990c2e148c294832314aa25b41af89b7133207bc41589f09333163c2cc86170c024aa416f88e7050524be1ac837986f2237629185250aca2b3a434c5250a52219e11282088f4b1e94026858f0b320db476887a486f30de434e47a58c2e21a22f1c0390a52149c04980fd005916b618b835086f30de4393834d0a4614945658ae314ba269457481fd0b5a1dfc2de82950e561d3c2f14727a35e1c9c29189990a4a2674494852903de2e5446e855d0aca2f6a393d1af0a4624a429481ef172a237414a8bb7076e24a44978bda876f15a4908437992521e945e88bdf0e4e1804494858f0b32185c1bc8377235e0b7c95488e7076e243a393c7a512522f448d786170b320ca45e889e70a4a180439382df05c22a24772886694570be45e849e78096013456847a58f4a4852472cb4d16be15045ab47a58c0224a430b82df0a4614a43d2806903d51e9630b85990f4a239419485250c0224a416f8ee50b1e4b5c4db88e7121e0a14141819f06f1239696b89290c2e1c9c2cc88e5136e0c8c544837a91cb24a430b87270c020b8407e8f130126149416f8ee50b1e1664473828490cf40ac56847a58a4a14a412d820d0f4a0ddc4f38ba890570be40f08b948f4b06ec12d89290a4a2b5441581f910ce2394544837b0f4a2eec8838261163d2396292852303f22b6c12d89290b32185c194832b065a0dec56b8bb716d20bb417c8b4f145606741a68b7b133a2bac472817f15012b5e29281f9051e267256ac5250a52096c1068ba3051e2692569c53b00ca3eea568cb5305da2e9a4f3cae903f2279a494d07512522b443518bfc95832b045c24ad1a0ce1a7c567cc17159724bc0fe4ac787da0fac6034a498a46149c5244ac196f215045c64abb87e20fcc5f74ab78a4a14a488d4aab973612045994aa982ca0c1c03f84ea90d32a247f1482b90d207e441549298a52148c842892895470b4c1804a9f85a62182494c6a312512a6e60b8bf70a5a2e8254ac9d9171924a68338c1717ee2e842968928951305bc0b88f129347268c5e048dd95be23745174a87880e08ca532ca65031205fc5974233846613b2200c5230a4a08d4200856a95072bec5bd824d16ed2a0630f902294cf2d9c5b4824d15f129967ad8b30853301c4036829894b72f0c5ce824d161929661d384a494a310cc1df4a2d8a4a149c25d83e094432e442968baa93cb125c49c49e182aa06fa4eccf7516ed275e196818b16722d0c8b98c0c93472cd42408bbc933f2e845e5824d1625264e30486150c2e183c300819d03323eda2b4c5230a4a01e42b4492f8a4a24ba49ec225054124e61ff91b2925f24a42ae8ae89253148c571490fa18244da473c5230a5247b246ec1e1134121665ce852d17e1077e00581de903f040c8a347a597a62eec1c78b808ad301dc2b44793857e0b046f2478fa0121e3620184648f1303b4912478788063aba3b5cd87189a09346cc47639c7e3a0c1c38dd08e6b2c4c5a28189171d1cb61f88fcc8d6f0a3c14a881e8d6b11c47a746b38b0a45f2358c5d70d2f105422b46959e2e13aa344c06700d613a2317c2930c5e4942343c33f036e3b12341cfc514963c74526466387f20b6c25d802907b917362e685090a1e2afa2e6caa90a0a2a922e3c04b009e13322ddc60d1df1156633786a488970e341c38e66879710541d98728862324a4282894083fb2b1c12988e703fa2bbc35185050b9a1efc3e38f330d5e1cec3318aed0ab2059c0b48a5920ae267c516836106861a0a0fec8e704a606dc0fe85030a022a1c49e8ab70bae49cc8c0928913c20d5c52c81690276267a0fec8e708960c440fe8a5902d20aa480e901b0b8e1cb20fec31103fa27841b7868715ca0f2c49e431183fa278422586a50b7629648fb8a2d0d121cd479990e906211a26473833f0d07094c0db8ece8b771a9422588e702d20c443b58f712006267a188c1fd13c2239c12981b709de1a0c23781c324e62ada0fec8e704a606dc2dd8a5902d20ccc188872d03fa146a2ddc5bb0d4a096c22588e70d12070c8638371133e0d0c93a468991ce094c0db893d06e236d43378da70686267a341d03d09e22a6c2068a6709ee37322ddc68314b216ec49e468391ce05a419983110e5a3b8c2e3cf3915da1566278903d081a2a6c78b8a668897112c1ac8a5888970d5c1af89e1127a0f2c0e58ae4879749cc55b82410bb2094c9028a870b8e0f2c2ac844b03e64aba33dd07321a91566208878f154615622e6c2530a0a12a22ddc3710b761a52133c5c904cd))) (q (q (ReplayFast.packedGroup 6 0x41dc5d788930ef92ba605391ab010e2c8c2f18b6e91272c2c2928b3f15d20b4c16a8be3173609444494aed95022c2c5908ac7180e2fe402389b701b200bc291852700ae0ff41df84210c2a18048d984a3007a01345998b2301ca178c0dd8b6f1782021c10f80a715da1b2c0298b2f023d2cce06c802f0a4a14a48d586cb04122cbe107822715d242fa590c5230a4e015c1fe83bf084214947828add088242645914b1f96e205f45a0479180961e42583c06909d92bbe06e80d916012bb657686bb1eee029c5864ac7958e2fe41f98bfe95db053c0a08b5895d7011c0228bac953f2a7c5fd4ae9829e05345eb4ae5806600bc57e4ae3a49e308a570cc0722922ffa393cba50e4e2f4a56fc19f0d312b762298f04944f185430b819b032e0432512c525144e289256dcdbf22452b5e1b3837895ab04fc84a4ad18882142c48645138882142c2894acf961211145874acb827e4bba54fcc0309622d6a1e1c6150a46149c30083c3077e0ffc25149b780ae26dc02b8a49153d2aee03381c8953f0ff40778f9d0c2a46cc300863f09452a0602b8a518a46149c1fe8a5094e30da41bc4a5d94e2144a360c6c114ba12b42578b5694bb2fe42598b5893cf055482246c38096040c36149b794922e224d2c2091761266684b80a4925343ec0b648dd87f228b2264c6090c2a012c02784c891470124817486782be45d23c8c0fb1e251e262498a9e8d9b10dc8ea405797e2015c59d86cd0f0b100c7b646cd84a62fcc02b8b3b17de14545c1863f82b647322f1c0490bc5071e29285270c7d027e21b84f880af071c5ea86cd177a26643668bbd038e2f543c2809f160e039c3668bbd038e2f540a485250a52070c0cc819d033e2db45aa8b2117e603dc451812d0dd2072436a807b0412015c5d5409f813e060c0c48b6d17061e240cc81c28f13071c3668bbd17aa1e161c18bea8ebf163c2cc85250a523b6c80b8199032e0a1c10646cd813e071c5ea85250a521b3458381890ebe2e0a366c1c717aa149429486cd0ebf279c4338baa8d9b027c8e891248d8714a429380370f0906ee11282711e79027e0e38bd50292043c01886170c022a0404f8b6d01ee06ec15d82e3022a239c36f8bbd0d862c8402080d71eb20e3c5c180ef0392058c0aa89288d87071c08786170c0206ec17188e7177a2f541c78383136e2e0a0ddc1c717aa1b0c5c18f010d862e0c04f8b6d038e2f543668b21011206ea366c38517d609cc14d41bb8d862e0c04f8b6d01ee071c5ea81490376045436c86cf01aa308c12d80bb088242ea361c1c717aa1b0c4f3886917551b0e3af8b99013e2db407b81c717aa05240dd81150dbe1b345de8789160e09343614789a3aa10dc5f8475f8a4614a40f746c3810e036c05241bb838e2f542918529058207bc5cc409f838e2f5404f82bb05822e6465e8788813f071c08786170c02027c1718a5d17aa1d7c5cc8b07177a0934445409f8a4614a40f781bb170629745838791038e2f540a486c3164226940cc8beb11ba027a4d2c1c70c2e043c30082e111ce06ec5c18bd513c22d5417589a517d5278607789e08d87071c01d8bd50292012440f86c28f23071c5ea80db01a62ef459089e7032e2eac13891068d872fcc5aa88a3212906ee0e38bd50a4a14a41c2838f17d62ef43c88bab03761b0a540c5230a4a083c110918b17e9269618b803b0b1e16642928ee517560bb45aa804b103e0a141ba478994822fd20e3c1c71eee43645de928117062a0406e8abb0f123eec3c490d9177a4a045c1838d17c20e1c5f5831701ba2a040a381c7160e269496190a4957703ac0728b071642269404280a495031e240c48b0714bb42745f8478995762a045c181c71eee2db452e8b0703062b2c5de816101ee1b6c2c78597022a01640a5813f23122fbc5aa842108063f8451684570f1203242c14abb838e3ddc5b68a5d160e060c5658abb17792b2e06d89a522752aee5408b83057605847ae4a8196da297458381c71eee44f44d290d91779297652e80eb21a929765b680f7038e1b6c5c19125028e464252ac40309d526962918529049a42145cc41e381ee078a0e3cab7038e2d54372879911462fca4cec4ab0f3124a61f386090c2e183c292860117de0fac77589a4838f071c4ce8bbc838f163c2cc828d14ba0a14072815712522fac2cc858f051a297414281a715022eac10980450062148c29281c71706051c52a41c782ae24a45f585990b1e0a3452e8285034e071a540c0d101ba071c5c14a5d92522fac52e80d101b6037406b8b0717062c84045819d019529765d5821320e224a45f58bab008a00c4291852514ba295635d83e714aa3f645fa4a5d82ae051c88e8b8292530d5c494499d82ae44ba451c4ab0a4a149c25784b317de4c4c5f6477d808a085c35d409f9642027c98290af02291d7e59d88691756185c292860105ee1b0c47381f917320b8c16088a28d871df43618215008a148c29482ed05d22d545f580fb205626740d381a317062c845b691ed029a1d7c611913120411df652e82ed16a91d7e06a80d916422c1c0d382730116034406546c393ce2e0c47382ed16aa2cec5cc81cd029244ac10a80450efa297435686c303f60edc5fa854117da0fdc292852707c228b42558bef17e614543af4a5d8a4614941f38a551e8e2fd252ac3e715760fb45168bec93cf) (ReplayFast.packedGroup 6 0x2e1417884b117022abc13989d922c20b5453288cc83bf06ec06280d300ba21a41db8eeb038e290c0f283ff11ce148c292821916be23940ef8ad884330f0c10c43ff90d22c7449787268787015c1d3852305da2eb45d98a2109622ac20f2c869076e056c77588e7038e0f0c02b83a70c2a185c291860116b22d7c5968b4b16a2077c0f243c38c2a015c1d38601094a08641e186c115190f0e02b8523155612045a18b3d0a5a2ac210ccbd705da2eba0ddc0d11f3a06ea0efc057074e14b4510882f05da2d2a0ddc0c501b6034c02e8b1716f6157c02e83b703762b045c68b851692015c1d386090c2a148c2928b8b099a12cc55788e713b103160ef80c51612017457d86090c2a149429381c7098e08641fc83df07862bcc06b910316010f0e027805d15f618242c785990c2e14a4293819f032e289c06380c9160a0cac34c802d1f160de210cc05d15f6056c06881c883bf0314584805d15f60344304861503be49ec26341df8c12185c30785250c02132c66540c595ee182430a83c7018a2bd407a8b0f099a077c25980570736016448e85031235077e259805707360f1c02e8afb0c12163c02c8acf15e6067c08fc6990a260de2062caf7078603145878af3078e18242c785970c2a1114266845714ed031602e8afb02b6015c1cd83c715ee0344304858f0c2a178c57c80f900b22c3c266851303822b7c1bc405d80ba015c06c80d5023e0ffc57983b703762c4457f855f16120e6c2a080c515ee077c57c80f90d860f4410c8f488d87157c58483c389662c3a0efc0570abe2c241cd85e315ea2c3c25991950f31031606c83ff023e0edc58880d515e606ec57f855f161215040ef8049103e03120efc0570a46149401d885d0a5a2bf2062c1df00721e441ff80d9023e035457981bb15fe0edc588855f1612150402b85230a4a239c57e852d018a069c49a40c58c12163c2cc86170a461494582832b14ae24d4062869914e2276a0efc0d907fe2be408f80d515e606ec57f83b71622157c584854101a218242c785990c2e149447381df07862c141958a570d322b5a0efc3ff01b2047c06a8af303762bfc57e81cd00ae0edc5888af501ee05f42af8b090a820e6c028805d006a020c00a86ab0e161bc48b183d102da1434587405980b201740ef43ff81aa0ffc3668b248abf114c292852723710ffe380811e8787069c13980ca83bf077c096423387360f320efc6e90e9a0f3208fc0dd10562bbc04591351785015e02b89b70466047c5288aee823f26dc3ed8147006208cc02b811f16ba27941ff81b5150220fc0ef86e51b7e30343e58165156e13a45d884ab0efa1e641f68b5b145a2fea10dc20f043e086c2af41df80ae047c49c847d0fb626dc36d806116ba27941e1842103be42b437e87d70d862d6a3ebc057023e2d745b846fd80ae047c5ae8b0c83bf3ddc36d81df014d08ce5408057023e2d744f283c3084224e423e89b70fb62c3406c86fd17f608cc3f08b708dfb015c08f8b5d15022c344f283c30fae10842928f0515ba110484c8b24846726dc02b811f16ba2a0458680d907fe27941e18233181a1f6c0a380310fae10841f686fd164a46ac3658f77217e1df41108bb1156e2f6237ec057023e2d741ff8a810466303458687db127211f44db803d009206ec40f8bb10dfa2d6a3f1c0d90fc3018482781ec8fbf03d477f47dd87da3d623edc057023e27945ae8b408faf015c08f8b5d13ca26dc41f91d100ae047c5ae89e5163e26da2afc5230a5207ac5c944018d763ddc0f6c17f2305047e02b8a49023e26dc0db811f0c2a180402b83fd2366128c23e89b703da00bc06c817f031a300c5b88be5029e178c0488b2517b201042008c0d07e608847a04401936e047c30a860100ae0ff48d984a302fe2dc40c68be5012206d411987ca83db2a04586411f9b7e2a042928529023e01dc07882090abd047e4db8401029e148c293805707fa0efc21086150c0246cc2518a810a4a14a408f8aef0fae08241078b0d178607b477587ab158e3d0c3ef85e315d107b64db8a810a46149c02b83fd077e100430087d7161a14947728ae50a520824107807b041a047c577814f084218548d984a3007a03ec3c881350106031405387db03d91f5e08f8a810abf2c3489489b715022bbc200814f0a46149c02b83fd077e108430a86012366128c01e85250a5200bc3f18eeb0f562b1c57586bb0f523ddc05391ab0106021c2af8f13023a03f40f78a668abf0124592411f88022a04291852510d2047c025804f09921f843ee87d711ca2b84258855f11262c2208fc86900ae0ff48d985230a4e0efc540803d023e2c34449c869136e10040a785230a4e015c1fe83bf0842185430091b30946149401780d90fc63bac3d58ac715d61aec7bb80a72356021c59285e316e11f8e4db80d9005e053c02b803d0f22020c0538f77181a2ec41f9877c83db224c542411f8c2a148c294820f1f0a047c0f647df805e148c3d486bf049a1b2c6e1918316cd1f6e291852500821f6c3ef8b270aba1f8a449c3f311262c9a574c02f0a461afc3d486cb049a46ac6e18b189127148c293805707fa0efc2108525158e3c1422090988803015c1fe889304662f044db8057071e10045eb48938c2a180402b83fd2366128c2918527077e10845408b0b136e03645748f77164200bc6038aed158e)) (q (ReplayFast.packedGroup 6 0x16ac002c00504ae21ba002c0051046006c14981fc8037006c00b800500de01b4038829f0076209c435803d05fe0be41af8e0f06e23fec420403d802e1ff401dc1fd000a208c00d8039a16e1ed43a785a524a1006e00b80051072205c418835f0c4a1aa414e88068033388462f82511bbd005e408828b002e47c401d800500da01c414f86b710be43cc419401780de01b4039801b04ba072400b803d0cde1b0c2758857000a0a6401c86810fca157c40d880b06b60a3c09d81671ad5005e037806d003607240028299069a006400b8819107620243e781b7051e05e41fa42c586b20bca01ec2c500da01cc01e85d708c9099e0c4817d186d00f600d82c50c6a18343484037847a099a00dc34f00e201bc18482c50516001400d8073006e19bc334856f0d8613ac10292350d5215cc72a8a99109100de037806d0392001414c807106120a2c32c8037007600f4039864d0ad61aa473184471b1a36146228d9f049a14b423f444780e201bc1848005053201cc145864d0ad61aa4731803700761c441c3844718da09346f14711807200dc01d803d19e2315c7088dd7031214b43ec464d80e2001400d8205058a0a2c03985d10c8a15bc2aa4573807200f425080050d52395440d8847105a1c4440543f5807200dc7c8405180a239341618d02858b095c42d87e9036e01bc03681c9058a0014414881505320a3c1a18d8f0cde3652162c257102a0014414806f00da00e401b803b05320a3c67c8c5f0fd207240c4876a84af19347a882c50516217c32687c30e26095c41e88111f5620cc1a691f084af07f43268293058a0a2c42f800500da01c414f803b007a168c3e1874f24ee15cc3e3873b0f7e3aec389851f06c608f451892cd106647c4408832d0cda095c8f983f48efb060c6b342c5858a21b23bbc2c305823182204c25d1d990fd62048037007a19bc21f87d108460fd2223c7cd00de01b401c8037101a07240db8f8d206d014615e8050858b1ddc162436986d2111a3bbc64d0eee1df47fc803b10863b0442f477d80da01cc21084668eef1eb47538f508c9b00144114447847a111a312c623106518863e1874f206915e625d84e288ff204c145880e87eb00dc01d803d1bb6316c71782510cde38621c8c28d03fd09be0218aca800b001413783f5058b212c31088111d6a1ee439d87b30e3e0d142d8864d00de01c4183863d23ca0d8441e8feb0b5615e441986a9054a0b141c887a3051a11fc3be426f902221b43db826f03c20fd401c803b10960cf43bb87e5022633a2137c51f07ea001442588330c4a47c41a6832d107a08ec42a846d0c7a09ba3dbc28b10bd1dde425803900761ddc673477d806e00ec01e8de118ca0934708477782261f92340c1b70fc916ae157863487eb0fd4036807308cd0fd6002867f07ea1a7c00287770ab60fd401d8ec104a6217c436861f0b561a74431904110a21a0442a45ab87ea21b401d8ec110be21142d58f3510a91dde038807300763b042b78005007200dc6478d2704a6217c0fe85a30b7e0fd443688550fca14140c187768d8701bc01c803d00e61b0a1fac06f007200f4039862d09ee1b0a002c00507ea21ba361c4a121c2129a265c4cb087d0fd61fa86c3250e1fe2361c06f007200f403985fd0d850fd60378039007600f4039877d10da0fd423884e909422144422885525ee3ce43db8ff910be3b0427e43f58fae01bc01c803d00e612941fa84e88fb70d4c8f847d78bfa423c3fc477d8ff218b40378039007a01cc93984e9094a182c84747279e123f12383c1b71e124bda380c46f21d91bf62d286608d87182c32384e909491aa617c88328bc717f430584a68abf00e401e855e8b33338492f8d5a8abf36f46e38ce08a2706dc98044cb882a1192258c33124650016002886e87ff30a466e817f19a50a0e0a68cfe800b00144c187f8800b0014425883d0d4a0a0c42883f5a4e61fe2141c28b10be189428f846b248e2042002c86f0bb20dbc120806f00da01c403981cb000a0a0c036807105410f0e04280d313324c12145c62b24dd086602680490b3a164c14541e58736018c16b870b08fa42841e641df87ea4b4a0ddc16f056e3f8a08fc0e507ee114c8a583de818b097418040b794f63fc41f140a1a0c609748b540598912126430d40518582343a00ac05d002a2d2402c8051086e4182028cb5b002b00540688f9d00b2475421b8e090142034402880150a4614a477581c7039201f403d81eb1db613b4592821901ae2eda050c05923aa10dc0688051002a148c29491ed076e21a47ce8eeb038e08645ec405b886e13f2028c01501a2435200ac05d023e2d9407c80c500ba2d9402c803701a2148c29480a1162e035c0448b7b23da0edc5bb8869002a013c0e383f71dd61da4521401580ae01745c2839b171a014402d803516f22b040e680150d521c2c3839163016e07ea08fc05d00b242745c440c580ba016401091351711028601b85290a4e228a02cc0c501b606ec77581c703be2efc5a780db178212c402b839b01a62c6c02e8b7b01a218242c780a10bc6056c5b481c101f2067c02c811f1789028606d80d3163601745bd80d100ae0e9c30a8601094a2cd44d188c1030602845b483ab032e11047e341df83763bac0e380c501a601740688057074e148c29283b703be21a49508b49162e2e1c5c68b791582) (ReplayFast.packedGroup 6 0x34e462f87b5010a32c24a5c2950526252a557cc4d19c61ed469844cb8996119a555c29505262512533cd051a7e31b45338cb495130a347d7838d07123692542c7cf0b1e1a62540c24d015529ce13c837490d309344344a7181ae036c60c40cfa11e033a533c0850f6929966938a2d1a9d201614a829310091f7602387dc94bb0a54528c9970aba266a526c0e513b5292612f82631921290e0758466933b056409c48938a12140446d488991262222137c043006209bc356847d0dc626742714a2d89d213ac2558a2788fa288e3cc905d215928861fc9196942b05642744a0b81c207224f2c50514fd232662481871ab10b3e12e82cf0c35084e6fd82131c2917a6812802c87f718ac2da83fb1f9511b623685e88e4b0ffc0c68724913f223444f8331111522c60c2818718490ffe61d83fe910305fc0be8c2e801b111400647d790fe06e444047b5a61e029200cc01918a61f5a3bec77d18bd1d9e171834e8eaf1414464464b855e22ba2fac3b3005917b612d83748bd716c411c864b0822173c2f587570ece1ed475585ed1d6917ae2fa85eb21f121d693282af06b221d43068361211e22c24edc3fd08cd21d61ac82af10e9251e14a89468f4b1e943d9440182c203bc200457f84ba15fa4ecc47109ba12924dfc0fd20b51e1e0248786879f0e6c3a58741217a0f3a4dbc1d103d1268e3028619093d26660a5814f02a2336a04cc09301320a1a202c40508c90f061e083bf08fa264e21087e2930f03940248165080125fe07a8f488f3709748034571868e13943d68570865f0d6c197879a9273009c010824883b307642cf42b980460ae249ac1d7041124ce2c38674920305a448048cd8cfe24bc46640c19faa030403f8466919b23344c348cb9196143c469492f925e1414284897c925f263c2808984903723ac564881b1571242e5238501149921be084890a90c7218c4378932925b321c6be81831a3d249688281b3035a038404041d983b2092415cc0210571248e026822901012486692817d1ba5247676984f283a7074c0f7491b8212186c485cfef02f123962e185c10b7a26fa466c50f12fd228e2c585850092013c22b4893912614142848a08912728542878a0a9113288c50e8501142521be956892490db1834191486b84a221a6296899690c7218c49685011245218e28485051235217e2c685852415217601a8033005e3142425ca731095216e63d8e2b049a31ec7158cbb031222221e2c48f07891e8e3d185051215215e8b6917102f1215603f885180f6138a425ca5d0d262b0a424c27d1f5a167a3c8cebb1e6605a48ef84ef0b021e42423c25d055e0d348da4845856207aa421c25d069a495a383c61b093e0e9c02b450d8a1a1c1a0b7c2b702de0c92420c0fd02e5179e2d385e68a331d1428c483f8b72475463b866b18e515f62be90890f5a40b22e5c07d2021151e2d985468947172c251483d85a6014a3acc14509b21d6400d465f86c23aa425445e9906614147f645718cc2197c2b885e91e6d17c628288330d0a16bc79c85f090770ccc7c7483984560b7a419c5050f8a3afa418c3f708a646f2417c169036e20b6199882ba532356a414c5151c71209e764917a8f370e547c0879a904718b4252481f880a119a40dcfc502d2476a40cc29124011c6e2d2871b1e39118e1b084628f2317e4189402b8416083403f802b07bd001600287908f0f00143c34817800a207a3d2c0050f4920560028a88902700144c943d9800a0f62408c0051f69203e0028f68901b00147a6480b800a42a23b4c0050ed120260028ede900f00147fb47fd800a40ca3fcc00520d91fa60028fb28fcb00147d84473800a11ca3f0c0051e251f6e0028ef0805b00140164081800a02023ecc65702e907961f481e48faf31dc1268de68fa3185496480568f9f195495347cd85124552103c5d90ba2081a3dbc00508063dca343c3630d0d02860af80a08b7718642dd42578c22095a3d9c65720011e8e33f8ad0822b04fc08a45ab81ee16aa066c0e5019908ce1f4823283c705f40f1401787f2005a394c0d518451c8623b8728879711dc1e5471181a64c12361c25d201d1ade12e8ffe85bf097416f42e584ba0b92170c25d05c104962ff86010c0617f424c81248d5309748fc46818b264ada32cc25d21c5193631490548c6b4934922457d86c215f216bc03505ad0c16198830487a7085c1e9411581ea0452006c13f01ea12cc006912686830d1c1a044838c52120a312c067009e012c03585fd0c0618b439045ab830a450a2b9c35306aa0c6c171c25d05c515ae04480d50db21b6c36786ed0dee41ec0b685030379157e48b825309a22482244c43f07fa11fe0728464888f1104568890d0a0624b2200c00522fd01660af805901410fd60178400868b0354571434186820d14445400d8daa1d3405d800d07990ebe1cd83e9075d05760ae8fe6861300bc06986ac819b114c06642ff8cae0abc87e42f380f201dc2b6429d800a159c76f42998192176c1b68fdc83db03640f6428b806200bc612425782be1224050425584c609846ff413b995e329c12f8cb880e716a411c829104a900a6688818918ed0096012802902f101c60378db907063692037c38f1ca501b60199052807b097415982e480370514096401789760b6c01483e0800b006c00280170fb500ee98387948037))))) (q (q (q (ReplayFast.packedGroup 6 0x2b42538611011d2146334869a8f4f03bc8aa44618b4616a44cb443d9ba2322c0bf8d7e804f219c013442d880e442c2b240b7880646f2057ce3d15f23172013cb6916a2009c05780b708c210f421681bf15fd178e2038aac88c32d4490e80ae816f2d4405791d1016d06fe7e0826b211902de5b681bf004e2cca057cb51015e10dc3e640af804e3fc420180af016e1eac2f184e0815f009c5a880eb1fe2100c23085d71c121ac43d380ae88c3100c0138b51037e03ac5b68ff1211611844288b78890f121c6cc41bf96a2039c0b181bf16db009c4c191930536009c72d899d16a22db40138e5b16de0d4c78b84e096f310cc5bc4b6f93060dc45b78b0896f3348c7508dd11c7e33146a58e9f1d222d5406e800c96db2d4482c8b6d16a247f40d54b6fa2ee44b25b6d06116a12dae2c78495092229ca5a8cb5116d305648ba4b67a51a220a5a8c4e10f9a396c5b380271fe221447df8b5096cf2d9c01389831fe21f3442884e11f723efc867820b10e2353c73182ed1c152d9e5b38e5b004e1f3420180e509c2119478b917706e206941a983fe96972d2c6e74b679cb62c240d580271fe21f34144802526261ac43c64b659092025a014c0291b612ac6786888191022ac466b4b5f86e20d3a560cc3303123332538ca7115812d660c6818b185d2d5e0a3814119992d561f883ed1d0d2d4e0a3814d1a091a0686686190b261654340848f074a1e343c38b528d03164c2ca8585087e1a0424483b316a7019404e880a863f0c7c32a886e890b163c24a848495f338746ee886b1c5d0af615e8af8969f0bbc5a78c8e96a3220c1778c8f1baa2d3e0c48d26890b186c2428a72956f2adc5a6c18918bd2ce67df886490a3101c428856d045e46b2599c25511050f066478dd51a4e0f046c14ae583aa0812133c2671f212a265448e42857f36641c28e14857b0afc67882bd19c929c606e8a70958f060c0c28c76956306246204aaf991e349c6ea87e31b052a266fb85411c6529ce2c292ce92a722341a1895294cf0be48dd499d95123ebc6cc838b1c2921961778ea08fa3126402c472599c60e3c68245f59562299c1c78aae8b331c942cc42559a4637440be8d7e8277095409d8b331c4d121e67c817d1acd10661658242862b09ec04b402790ce138418a8027083205d4270841910ca175c32a8ae10d4a1f3420a8ea50b724a2a20cc4e1004e21942eb86550d4a18b41448fb908061f3427484151d4a16e427b806702b22b842cf8ff5087e0eec1d9862708320d3c24386b12626072c5399234890f2b8404b8095047e202c2fa44198632091c12285f4804f138443380268747387459c8d94804f009c18ac6a509ee1f3213ec27d0832309c0c68cf284fb363c621818f19b1009e2018865062a09f42eb865515c21a943e684e91f72105475285b900ce059421f859f238a0ecc1dd831d069e05e44058027158d09f613e83159c124724075899c84fb138443386a50c5a396c43285d70caa1f34752841509ee16e43e883a315ca167c0d581ad090e0c5413e868d0356012406385270c36472c2cf499d9f7602b4010899c883306240c58c58813b106404e4b21855e4bea4cec99d03552c7e58f8b2118e605fc6b94b2183022c8249acee5126a0b8a5a5cd21031232225a4c78102f206b259ec235219d2c8e59e8d9484cf2c8c133817f184d2cfe1b98882967b31740c48cf696770e0c6c748458b0e165c21f42dd85ba0b822f4d10f02de17a216ec84505b92ce60c68c5c966b0c5c1a94b3384ca37ca58bc65502122c5c91e45278c2e18542934b2f830a356a596c80b05c10b0e88c81ac857f2be416182bf1bad2c9e0af909e91630ac41714851880e21442b64387870e39422bfc57f03d11c967cd8cd502fe30b21ffc72507fe22c49418cce9647099c6684ae7829a0b5a330cae704a616947b0866080b301641668b0095bb2b741c7838d19f52c860c68c3e963f36ac62581871ab52c762eb8eb296372dac5c4425584aa04ea32dc6230cb52c66084831725612c5e1b88172961f023407e8178960b2c146e74b0d9d4a1a92585cb0b244e06340c58c2c961733849118c4a96130dc40d84b059cea063464443e387f20f8a580c15f1fa10e8e0ac84e90746128a57fd04b217213a201dc03b0bc9200e40181b095f3376470682c119e52bde24380df077d0cbe149832e95eb00b423983a495e749c42f24aef82b2200a576c6cb23552b9e98a8ae6935b3c844d64aeb880e3d5a184c031006a00bc61541e983d242ac1844ae9a19a480a572c403094e45a42654a95863e186a541ca951506265a571c05716022ee45e3886b17250bbe177893695c318043e847e185d60bc46fc4527821a1f8206fc5271f11033e06f808b019e422a319c2930c6514f62b68565045e14f256fc1cb0bb23f5256eccf1071633ca540d1810c8e072c78284cc87630fc429683b115011ea614a87a8817b0a5414983c2814b021401786bf017a1b2c14880a483a7074c0f783098a52186a05ec3090d9e02f23a0c04d044a02021d8c6cb0e820ec256cc58d047e40c2141c99905052b5e5e78bcb0c352abe6508c4d010a2aba568c04d01012b3e63587dd18cd2b2e115823105b92b065608c9d01a6310a2fac473094e04342fa4ac783d60b8a561c22b04620b8a560c0d901aa307255bccf119ea0e1466c4ab199f2) (q (ReplayFast.packedGroup 6 0x12d61778c0c8833191c32a92da818b0024062847103861a8c20c86550c8e038402c8883094e21342cc4447888e24343d18910818b100c27590090f1e057c2e5816502b210842208009038612ac35184190d4a19542eb8647230216e40628b1916ca16644a484b511a51d8e06a81bc8e43067c409465b844a3caa141c1470505026e04d817882bb16a440c40ff81fe057220bc13f1a910ed620b83b484af182c12b464b8092205a2cdc41b0e4105162e192368007051400143f581b20fd21e0c88710f221fc28583c0886721f4443850510fd0f06442887f0cb621ca070c65702e9031604780ac801300245518009018a0f0407090d4879737141d58dc087830024062859b0c960b2c23880e522aa0ecc4c390410796115426e8165060209742538433251a21c453281a10781192e57084710c95031600492810012166c2388763109a031425347638012166c2388ae10c964a3405e4725888241044388aff191d1c0e83484648c97106435187cf058e0c022cdcaa9001102f66458e3f017a33122b7c0710e4a069c5168d31013b0e3c69f40839d2a0eac74640098012430c94780092186020c20190d71486027420192b90012020c962439f8c0224ca004c0090106100c1cf91c122aa117403280e5035612f407d84bb0fca054c24c805908ef16442cd8456873f002423b849714e60e7c352876508fa10840af84ab239215bc16584530f0e1104064820f119a22fc71883ab1c6515be23b808300120e7c24b91c9108a11c40d584bd0a4f232c02944778012100c8e344278b12166c21f439f8806194c8e38499092e3c5c422860500b100268e48009251d0a8e4388a64820b030c2cc88bb1f4d030e6cc8c5f19f21f8c6b340098186020c57084dd08e2002408287a708ce01dc03280e5035606bc25d813308321a8c35284a70caa0dc458e87cf0cda20341cf916f05ea3ada082c45b1f3a027604e84530d46191c8a981a722b502760d584bb0d621a8a004cae109ba11c4196852705961194866845d0b3206bc03283b306ae15bc20c86a30d4a129c3e786550c8e423c0d5868f0cda109c15181050976167c04e9279046e192c472887108c2002418640c38106030c8e48403257206b2061c47701061e3c2558703033e030c0d391550842352c6bf8dd11a46322c4bf86ff03d91c0e04191c9040117fe09f826e88ef49f423b45278806132e077846488ef11dc2ff876288ef1a943b181a70092020c33682cb0192031c06185270d46191c34786530092100c2299157099613ac266807b08ee1fa4572921703a21c0c13447638106080649781aa8107020c0cb8201034a1d8a041c76d11b6080404186530c5a3c5c7ef86750b0a161c2c5885d08ae236c04182011e2e117242ec4710972077c02c84a68107236c1008a5511be020c0cc88928107137c7778471150629c485384df1dde0b6442e849901fa001c22081b1062e05e40418c11181e352c6e88cc51cbe38fc7448059028202ec10e84b90da61afc1f48e9091bf080452a84410956237c1008a551502068c0388e3e95031104255887494ab236c26e820114aa191c8eb8ff1062e068c8ad802507bd29568e488db14aa137c777847104022a04541c4bd181e232a540cb350361295652a80ef11b613742324a5584024a344a6c8bb1f9d236e8048fbb11b524be0988a548997100c23385b90995236e593820109561e3c22088db11bf065443a48db964e08049468dd1191624bc71f48d398ba34dc67b8827195d21d66458d23198a352c413c8270f3121be77b838f078631b242dce2d1a720bac70a42bf80e20afc71648359a722b5467c4201840206942ffc6a30c8e454c165c0e50f190806100819902c6106416591eb1dde11c416686a30c8e2a12165c201083206640ca82cb08e2129c54086a2859749f4100c20102be3bbc593825d059a11c42ff815f1dde2c9c59a84dd05b2097485382cb0a4a148c569853d150620d4428c1b704a520d6291852510e220d22ffc5ff150a1a8a302c6470d4517fe25e81b0883319a4352420188322b84165820123021a8a165c6a30d4a1954323868f0cd219b458c420188ba100c86b8419036212f410085ff0c0a2dac34c8850840306c425e90cd083211c422e83b30c4e100c86b8ae10cae1a8c32a908f03961f3c100886f0596216c5918a5d1695216e43a88711bd2380c6db885b1a25195e32b90388833100c20c878e896b0e3c4978c688637195c18d441989d6402435186a500f6172c334866d0d620f5c25a909308321db42654419a36646a420c87ce86370c6c40a861a917f25344a88505129515863cc80310dca1ba47bb8297052a0e3c2b08ace917722ec46988bf0a0a22e2469c5030a16236a45dc8df117614444694377963217541bb4b2f85d60ba469a4affa1323322573c26118a9265668b8d191a4a333425982329293327c84c8c4a925f0a54149838f078632ca466cdd31cc239047458e9301ba2b9a2faca71052a17d2465c6b706a50276309809d2619224e7418e5f070638fa24ac8cd125e26521d9c63121610c664418e0915590ade1498295129102761d98495056a0adc18c809d00591d5e3ab88df112623423abc8cb11261d5a496d0c312592be657c8aff19c2060466a4aff95f2062c5974af99a1636ac0be8d72955b321c6be817f1b9910ce57084390866) (ReplayFast.packedGroup 6 0x344247849108063db43e084ab087206c418b810d000201b2005c0970012004424784df08e2124423e81e508063db43e0832d095610847df84f7001e119486680d10046192404a806d001630cc6a78d391a8a2d8c56083b10afe34ca005c4030f82002a04ac6491442154c2ab8591020a1212011c32d00120794008847d09be123c04b8fbf09ee003c16590cd086a1084238849108063db43e084cf0956025405584bd144204cc0d18657019a05e48eb802304120a042ee91c5182a2c545a38189117502ae2018f6d0f8204f40364095955e0384330400f8842100c7b687c1099e12ac2209041015629c439280950cc2000425d800e815710842018f6d0f82114c05580e1034204f6151800f9582002e005800e81c32abc4408870812f004400481e508061f0404b915508ba03440728441208202a4004848f09be3db417784ab1baa02945a784bb14c902a62478fcb09f9025e0048011091e11c424881e508063db43e084211f7e02a404b813d01c2191c32482ef088e3a8a09ec00908061f047b681e5002212442108fbf09ee123c054809709be12ac09e84bd14423efc210847d099e080406692790aa622041e085910d02121209ec40300121f047b681e50022108424780a914e2137c255813c84030bbc557413d880601b411f83b2812f1104820809681530b2c22980828023079400484031eda1f0425590090f1e467427584670882056421a842f002202a41008a7103620c5c03684fb0ca619c4000810d8972114491e40a983ca1e3c00484032012119c2178435084213ac0ac8165027a4104220919d1eda1f04255845508a60cd4925810d047e13ec3299157063a4ac4079806d158202a47a486e90e9a2654119818918fd01b60368d30847f22040368c30821b21c414b4011880600243e0919d1eda0794804878f09d601ec033816502b20044233842f0842410422084fb1f96025e177809584de3752008c40308ce10bc21a8415012a00443ec8fdb0c1a455c3d98ad90ecd025622a842f0b3610d420a84fb0ca6455c04b80950f6608fc3f4802d069e0acc08642979c86353c6ea8d2701ba1582145c4f90011087e7048fbb036507962ac80088223123c94940cd94e236ec1458c4d19c637546cc8dd31b8a3704650821f088a018c1e583cf02222bb2055c787041e0b2c2208dbb051631346718dd51b3237146e083cb01b60f3c0f286cb029204446d280ab045a1daa031c0470d76018c362870b0199079602381e4800302940008c5f1c6638c414b8cb0814b323c74a8e8d052e3322000c30916aa087c0528001028e30bc68b8c95052f08cc04286d70175000600386bf00021ab43698747017608cc65f40a5800e346464080a91982051c052426f991e349c9718cc882f7051c14b83f4819b0e6c85e83d0815334640c48c8080db0a2c0218c4d19c637546cc8dc1027e1e6410f80db0e5900463ec8435059611540499157019a0c74266860302f5003e0a0804319f2317c7218e310f3203640c483f10dd220d4036826f0576377c10b82e71bed002e06e84210f82002c6478d270f3206243728f770785002e06e814100861f0421783090842087c2138497185e345c1f886bd0d761ab43828f770d8a1b8c096800b001e0044054878b075a0a44675855d1b8607ec67744978282010c3cc81890dd2469c63f4427843e03740a080430f8210842178427185e345c1f887a8884f087c06e81410f3209bc37283f11eee31fc1e1c29501550ece1d98427017a0f0c6b34439a2aa03940d540bd887202f2213cd2d16ae109a1d9cc3318be31040a080f91e921ba436a8297052630bc647826f0e520fb461083b3190102f607c8f490dca3ddc0f6842122aa1174072844101790f0e0a0829705260a546c18cd704de0f0c1f68c99076635ea21cc0f91e921b947bb82952279109e0f686c70d9e1b2c0178d4f1a72087c85f82931a8e1c4464b83b388a60b2a18cc7990dfe462217fc0f91e91095e495894283b3184c0ec410583ae3c1a004c7a30011031620384df0c62109a04cc4dd21ae290c8208b38801302645108105018a100c521815909d6095c00490dd097a12dc2938b66820b031404c8a2102b2100c275800900960414075884d21ae02040418703045e3b02041c441084211f42558fbf20820bbc04141058842031404c8a2102b2100c2758257097a12dc004852721920ecc381847d21ba2abc17790411fe2041212bcf170c5a11743d39154817b420c65840998012070c06280bd0132455403b907d251d026605e840302be13ac24b82570012031418c90e71e5a05d4884900d1f2e26fc07e802d21ca0bfc53980990e060bbc3198e42863302f4201815f09d6126424b8009018a070c2fa845b063210e4213853520822192213c42d12463d1218cc4151ed6125c5398427087a1f4425c845708660c622fac0bd0806057c2758497001203140e190d7219a109c21e907d0fa2191c4a640bd8fca11c40628009038602f41d987030bea220c3b6928c817b100c5219155251a039405e47038aca189c86682291e8917d60e1825508e20ecc26f84030bea435c82082a28beb070c12a84710766108423e840301862abc438904108ca0b2c83485f4820b070c23e84030e0604123f2c009018a100c0e184eb02ca4a3a3d3c67501ca1aca062c0c50f47002429285230aca))) (q (q (ReplayFast.packedGroup 6 0x9ac73b40f1900606ba071c0e3031203c2195c61906550e7e7408e3b070639721c4ca4f02d22afa1c3cd6f1a0e060c637421d98c233ec0c18d68842b085410e8df6870b180430a8a5900ad0e062398f4e8657201c19543778c02185c30a8706866b185c47382e4863330a43bb8c4e862b28142688a0e82f705ec6d38b3b1b350c262258e21070238b2177c2ef1ac60e2c6b042ef871a49a2173c473202600b2163c69b1cf10a8e25683eb09b10a5e7bc907a85171344467427581d647547fa842a84e738ec71a85151b2909c6305849e84df37440c68c8a84d737440c58d22847f08fc74042678c4213ca130c07925d5095e50384d1142508fe73e85151b6908ae4e384d1139908261fe83f70749077e0ef930a8407223c45091ef118508067368dab0a2a39ca0f2c07d25c105ee0bd837f06fa36320bdce450712364209ecdd11d32145474f410d8d3e39da084cd25191a06246e941059b0232340c18d2481e303c412f8263183503c65738c1e81c7292467682611925038631a8da30c6a0e1c93140dd80ae0fc41f48bfe81a30dc48eb40cd94621cbc75640c58c7a118a061c1b1062e06aa05ecea70f4102ae17c865e814b13943b740098f220d7400440998d7212a2004c7bf0be1000600080090a4a440c2f18099014a0a6c041927309ba02ac33785230a4a12d2055c29b11ce182430b839f0e7a3db41a790d905c502962c786a50ec902663518b8f04a606dc56d4097814a341204ad1ab212e1c42041c56720123d94275406fa13e06b2004c001080611d455a8415001216e403791810ace1a8c201869480df194c14d802384d609d42cf4009812e00042018475012a46043508023156a1054078832d0012114c22a806f0bc6159c275915b0c0e038c21880828013100c23a918121ba2ad420a809901e20022037c6491e8a4444138829e80130024350828d099e01bc01d87ff04ae1da46e983851cc102661ed85d308ad025e000840308ea0254011809701920a6a04bd1c90361025600080950d421a3414d903b06a50256000840308ea03c432d8f45051a133c04a8f6b06ae0cb40374095800247240118b351d960a6a037c0090076095c4a1891d126100ee2d2803a804700042018ab508ea12dc25e81590976008c32980630c363a3c2dd8415097601ba031c62d09d5008e000815900961edc11584bd097644444048403156a108423a806323021a848e48095012e008c275847d01323b048648200812f0004201847523021a840ac804b0976202455a842f010613aa04ac001080611d425d8ab5082a01be96f829a80c712ec0008403156a11d420a829b00b309cc76b4023897a054c24c8c1100b100262df85bd1275000600485590012000401184031eda015c01a84ab2392018c00a8c1716c22d145c7821b07e2010c0a090ca80c7000401180092392100c02b803516ba163c2cb84ab11ba451475984211796305c5c78b451802037410d8b55028e018a011c001080e14cc2b481c90e8500068e480008023381412f82631951002e3be8cf8800300242ac800900020044005400fa0123eea005c009001600042038f6d001e12442478023080e14f48688aeb0ae5008e0078009092211c400586490cae008c27e86530ce648f42e9845c8047002427b8352801f002427c800b001201bc3ec8001080e466403d856d0c9205640b292391eda16dc27d8671001e40348e285d50a96008a037c00909f20004203919900f615b47f8864902b2019c91c90090012002c2db84fb0ca619c4084806f0b6e1e040bc83d9063a3bd4101929680df192418b8376801700242ac800a8023101c3e0400b8002101c00487c100de11c4000840700160044233845d25820bca008c0090e06137c2038f6d09563b0400882d10aa1004620380970155002e000806f09be00242488011097a288400580a908ba11dc96c400b89221064381848f080e3db421085b70016116c062406f8002101c8cc807b0ada19240ac9239201200443c7915521263d142e985b700de133430883151de901be3c7900922aa0004203919900f615b42e990930d2d0046000840700121f04000840700123db4037801109be0254055cd5d19c634c47c68a2c812b0024008806f00022cf42038f6d09be06ac0558fa50add00461458001080e4664037816500123db4210801080df000420380091eda12f40ac8a212332044423e80bd00de36646ae8dc519c636946268dc11f1a03dc0238149043a036c1f4913e80df000425e81592332002408880bd080e02ac04a81a700dd025600084bd02b246640048111017a101c0558f6d1f4a0252055cf6d16a611f413380ab1ace390467c80f700c215ac0548ef6817b42cc8cf82d1058e11642c49042815711f421080c2815303948aa40a5831231b204ecb4d19f1004625580971b32313406d8010812f025c69c8c5f017a359a04bc09d071e31b405e8d6c812b0a54149886e80db1d1c1e8402380461ec43198ab6801712ec00540238fae10cc7e7401199c631346ae83191a61003e3ec920e8017111c6e98e8b1d260fa46928e41191a3a4c6c0804702f500068e4800903ca004400580a909fa194c22e90410882455407280d100ee123c238849108063db43e084ab001e12f4510857f000202943b58a50801f00240f28011012e002c27e86730ca61174220915501ca) (ReplayFast.packedGroup 6 0x7240aa821e86930be490942438caa0e14869834922a61a640d98593019e1222115ce5b060200e419f8009161a090c2ec82f9218e08ac7064243801200e432a82f904850e4e029815b141606ca1c8cd051ada060c6364243a22a139c33d833f1456090c2dc821d011e461a121c33f09f60e447248d0b064a090c3c9422b8726411c149822a8727391c1c18e6487230cfc1a884fb1ae6342c089911686d7056c7e8434982aa3a72162ccf318b2060c6b142a582ca138a01cc25308ba06dc01c833f00120c0415282f9065e06e48bb8ff113062acc1b889cb058a2912197c2570bbd0a960048039036e0cfc1528313837207f2152c2a504ae0a9a187c3010a02286472384af1a750a9e1808dad0aa2366a152c66f04ae09061808dcd0aa2368a04cc30106e243dc3068497053602643378325064605ec0cb91cf07ee470204cc29b06020e7c2808a191ca2384c1af84b880731174129800908f60dc41a881b7067e13f46d582f90cf63922004c039013209044f88009146a0d1c4448a1d088e0f42120c00904a606dc04c8039142628d41a38a1d145e1bf43d687b90de61cec651816702ee26c41b6824124cd05de14992288073002419f8527001202640bb8abd06921eb476a8aa7067e00e452385c50476261201cc0990012094c3498177157a2ae424b803882ef094c04c81770a022b320bbc00902ee00241aa4177867e0b1a04cc2a502ee00244448a1101322822152c25302ee0a941a384270e36285a152c63b0012094c0bb8889036e286c23784e5106d0a36199834713dd05de12981770a0a142424241778a3a094a004c00904a503160328aba80e713846d44055862a13842a54009836e002402a8073142628bc4448a1d0a1a077450089f9015626c42e1829312c216a42b8407380aa01cc55c8ac90a020314534836b1f89031602a807315922ae428081b70a3214bc54e4073867e015400481b700e603144e7817714c2169c1af862e82ef015403981b7001203144e78293067e0a9417c83970e6e1c7c326852f151d031606281ff01563d9a062c36d03762a9c3498a790b82104428d87750ee21d547998449098202d40b381af0366055409c4073867e01540db80c500e605dc53581dd8a021c9a0bbc1b713aa298c2d3817680e701540db80730a0214642978aa080e7031419f8055036e27541499261072a1ce44c785a90526170c389874f00e63eac2f081dd25e22b120bbd2610c5d031602a8009018a05dc24b869282ef0cfc0db851b0ef61cec17c8397051a07fc22e40c580aa0024055852f0ad1015600481b700aa22240628a0d141216fc05e89fb02ee26a43d7834312ad05de0ff828d015627cc2d38570818b0154444863b02ee285c23784e50e6603144d58363038a256a062c05502ee285c44480c513ea112c7e240c582ee015450b846f001216e41e780c513f905de02a8889036e1582055c5b9079d01560db833f00aa173405540558a8e0cfc00485bf0a3a141442581770b7e01520bbc9c90722158a02ac2930ac500260db81770012284c5238aa7067e0e4a004c17700aa28345228aa50b9a0cfc004405582ee16fc02a89e91112282419987910f7e110a02ac1b7067e0a9c02a80aa817b146c3b8876f1e6602f2153c33f0b7e05dc15384850a0a05a418742578b9647320bbc1b702ee095c4f88889143a0ccc3c8846884af05dc12b81b70a7205dc19f81b70ade05dc12b833f069e14cc19786930951095e0bb86a3036e3c5c18989f1140e095c44485a114390c4e0db8313090505de2a381768a73242c29c88368ae32bcc28d456f95920e4e0b483928ad306dc34985191526143453745478a1214760db833f01550e4e1ac82f9072505de0db851d02ee15a44f5451d8ad2285a241c90b0a3228fa189c33f036e0a9c189848309a21d143b9851c86272a4c189897a8a33120c2688518865f0cfc153832f134208ec40d432f86f20cfc0db8653065e12a424a850101460a544ea883f0bb631e47b38c588953169c0db851b0eea1dc43a8874f0f2212a44c784250af6151a299ca3712de14cc53145698a1215867618f1c8aaf059c2604553852200ea2a8c5011431152e7378e9b0cde3a5a29ece9b1906346c337818f1cdd14e675386f30d0628da299c2a7062708ec0b483130e5e328a254c4a9131d149e1aa82c6890b121455240b181624be405941218536159c090450f9b2a35940bf8c5c81c3474407044f39a02368c0c48c6889bb48ac26e44f1a43206040c68c3689df0a3c4c044df98c2478c6cd44dd835a014c1d844b99296274225ad0a3161512a60518a62892f0db406481ff0532159c112931101e112164be91ef141100e65098039139d11ae1af8e2888c70d7c2e4902888973ce43e284a8850f175414344479466188c57844398f861eea0bbc33306ba05da219cdb118ee05fc6bb4431804a06aa215c5a52611109e31d850f08de15c220cc46b083102661a3809888331944153862920fd0d961b283331d790f663cb927687a33c3c0b491dd07a10f0e1e18a3887a319743d686f302d213c427785810bf214e21e7c4150f490f2e7388d41095e39e21bbc60906ed0f0e7c789bc87830ec4558412183760482137c26f1ced0ece6888db102fa35da1d8c5990cde0ffa177cadd02fa0bba1d6cfa31b310c3e1ae830f0b5d0e964908d8084d7)) (q (ReplayFast.packedGroup 6 0xe493986550cde19ac333813b247a0a6c487413b80121a9409784f90c8e037c01c8437076104be3528009001e00e4323865508e218b4097813b00a6131c8848b01035638243e4413b8012195432390f708e218b47a784a3094e0d3c0d9412f80121954323800f21ee11c4352862d05ea01548c08039043e04bc337866b0346246c2638a2516ba10b45c689d717cd01560048647001e43dc01c86a502c604ec1a780548277191c06f83010bae1954337866b0cce05ec91e85230c2a04ea0bdc66f0c8e037c0ec41638d4a0024323800f21ee460401c865508e218b42e3816302f6068c48d84c715c214ec3e4417b8012191c0bd805322b6114c0d5417b88e23d3c04c8af882c71a94316800908e2003c180864721ee1954337821f03e204ba09dc1d3166d04be27b803923aa0ec2070c5030bd5003e01c800f0d4a0c0412980e106e206dc0b185df025e27fc50c866f0a0636b2070c00f0d4a00e4004927304a606dc070832d0cde04be18085df1b9a27fc2818a1881c30c0485d817a801f00e4004864703b6037c09d824101c20dc40d1834f16160234007812e81c3090409d80090c8e076c06f803901c1090609d80090c8e076c06f830100720e5a09dc13b0d4a19bc004864703b6037c01c8301067e0be484e84de82771a9433780090c8e076c06f813a83b30c040ec41db8d4a00e400486470caa11c431681db0482014c2639109160206ac06787c88483076c352862d001211c401c864715c21f3c120831f0c8e171c32a86990b0a246c18d867c84830c041cb421f80a6136c26341f192361b8429181ef166d04ee0048301007249cc14d833f0275076e35284f708b9038618082f901c213ca02ac301067e01520ecc33f05f235a467d817d1b3504ee1778384825f191c23c84c681bf04a40939063025d0146004864709f601440298af90b320d440678371035d01460048647035a06ac1b880cf06a22c7a01cc00924e6191c01c918121ee06640ce80510d4a431c0c880df222a49f4263860303b219bc27c843700e60b144d6925280a3002401c918103320c040ce864721ee49cc35290c709ce381c09d911524fa131426383db0c0618542b68051032207661a7867c832316e412b40518bae1954337866b09f2105421b842f0b3e14d44db80508277191c06fc4712392131a028c88d057a0c6410e8d5f049a014416089970a5a3422031c3f708c900e601c80090c8e018c1b8819d0d4a037c93e84c70c0604ec1a781910cf904ee01c806306e21a9406f8009033a49f40b18647098e185488a9273218e1a3c0cc83010caa19bc27c813b01ce07c20b1c33313d904ee115821d058a28644ff85031321037e3528e07001249cc031868f033a06641b880390c8e1954238862d22b6037c26383df02c614947748fd10276129c49681b30002285c4fe8503143d06ce3168ea507aa2bda09dc2b90cd613dc20f81d880e70ccc4a940638012072c2738e07101e018a01cc03906e206641808073222a0d3c19f82f91c9213e421b821c80e700e41b88199033a1a9470380090602191c32a84710c5a456c26380df21860f7c292836b00e6026600081fc80e70cfc17c821c80ab0be472440398012191c34c85950602015401c8073032a014c0d983270cde0d22039c0090396018e703864723924a4202ac3010012191c34c858f0caa00e42738e0700c619bc334836b00aa06540d9834880ab072c323929100aa4672031ce07001249cc27390c70602191c031819500a606cc446813a80c7191c0e5929102c613ac03180558c8e1a642c7865508e2456c263891b02c60fe449240398012191c951400984a60024189807300aa0cb412981b700721a940ed8ea50131076e180831509c236841538dc880e7139c03981db013300e41298055066600244f68343036e087c04c895683b7002402a83330072076c1b889ec83b7094c2738073007201541968ea5062a396c33d81db1cfa0df472c41db84a6139c039803900aa0cb47528315222a396c1a184370a7a2564280895680e701541a3832d04a600e4004828d14220dc488787831436072c10289af0a023804514405580aa1a94039866f04a600e40db8241141d0156187800904a61a94039866f1cb619b4334803900aa076c5af83930485015672d867b062a015472c82a78aa2283a039c253036e00e41538073061f1a9412980390cf606dc1978a0f143207744fb40738d4a094c0db803900e63a9472d8055061e0e060aa91cc861f0c3c50742a7854e283a18ecdef195508ae6ba8d0d030631d20d9c0e7019e07240aa81b2843f255c4aa850d12b101ce752831500e5082e07481f19fea280a09dc21d058a0e0c1c34039801200e4189825280731a9401c8253036e0cfc18082f90bbd00e6129821f0072002432a867b0332065c06284e7039608ac35285b90cde07c418e881526222b7c1058ef305f204ec72e41f1869e08aa09dc13b12b9076e97f81990396139c0628f1121a61284847869904160eec2ca834f02e207c40ed83808457087c4f382530cf6396c01c833f0d4a3a9488a822a843f094c004831306020cfc0048253036e087c1c286a516be13721cbc2f913c50e1617c8d9a843f002410f8371069e18fc10f819d1cb60c0401c86a51d4a0cfc115c2f91c9633ec18781131519087e180839304560d54337834901ce) (ReplayFast.packedGroup 6 0xb7c10f81c705361a8c57480590d3104ee0c1805b227204ec0f4866f036507a635281b3858e094a0c1c05b0c7e060a0c2c07f25d9060e0c181010cde1b340c2413b80b6182430a813b1eda0fe48a284cc8307016c31f8182830b36fc02d821d0a4608520c1c6a50203016c5c7878518260c3c604405b80b64a14080405b8202148c02d8183030a0924571824d04be185c12482e50482225a0c2c1e90201060e30b85230a52039c8d890d505c207bc59b81e9144a2f1c5f38b9f16862dcc1258185112d016e080805b0cde1b346df818280b70404304858f00b636fc0c1914d0426070a0c1c057006a18242c786150c2e1804348912303660de46098ad7168a305c5898bdd07e2086c12980db03060524285850916ea1d7c5da80450d7e3d6436986e922f61e64594864b16c1040615386cd076e0a0c08088e7066a436412842c798262e3c28a8c08854f148c6df82830d9a092410a42838ab236fc36687352245094659b8a4111162f9c5cf82511621092630b85230a5209240f741e99c0e139c27641b383d206ca124c24905c109ae2918a5b132d097e125824f15f906ce02b83a70a4606ca10ac21504be2b8a10ac0570a46085212fc38d049907a630486150c1e148c300822d05a207a2126c0570a462c0c5cb886917cd092602b83a70b0e14a41169030848300240e1421d85aa243a10acb7716fe2bec4358b8c84271c8434c411989020462106c06b00ca119a0f8c01f00ce048a0ecc541109d06ce54d899f132d06460358b06831f073c4588204831735e46dc817f18f9061e82e841682e312348b541638bf622c4124413b89261382098c2150425047e004811e825f18cc0fe412189e214da08fc2f911fd04160c392be82031d6c57d8b7f031e2cc2076c2a1057d038e1fb80df886e1d82067c0df019e06040c58cd081bf363c679817d1ac503460008026812f04ec464818d030230f2028c0df086500ae2f48171005900a6097831c801f098c12f80e280130c04028800f001200ac7b58441095600a40ca92ff032e46c404b824d0241025e6928cc71a9a209c646402980a2031470384e7001e00240158f6b0052025c88a927d020a45640c8813103e21b3433a4097801200ac028800f1ed600a478b90610c7e0412028c00f001200ac7b58051012e428c3b68100812f0144007800900563dac0148f1723fa0404777807500fa3c5c233402b9376003c004802b23ae00a406880ed012e474415f40eda1463c5c08f40d1801e00248eb81ad00a6058a015c051034a068c007800901da49cc7f880d1069e01cc01540ed801e03b208fc1e51ddd0146014800f0012047c0b18ab101a2014208fc00f001200a402980b1035610f406f821f09b60cbc3068649098a0d3c7f1811e812f04240ec809682c7003c18d824d074904866828c6d1a7e209c65a410d806200d468b40ed84a606dc6e982831b49037e06f8f311ab9037e0c0818d188101461a7807301620eca01ccda51ada05fc636402986aa00a401c80df033a066c0ca805101da002400780d100a609040b183271fea087206fc355001e00e4029805585de1b341354029801e002401c8029033a475c02a8351041900a6004800f007204cc029835100aa0ecc920802880730d5401c80510012037c863910306da49748878fd302e206ca06fc05500a200e40078009218e3f0c163403986aa003c01c816301bd0406084824d012d037e13582ef213a0eca01cc3550012014400780391ed60d04090810c8073003c1a082a70012040432380df098e442401c4341801e136c0b1832e854f0a9c72f4105801e04141268390865f0c546d8431f89f609aa18cc31b23a2025a086c35100aa0432153c1d91d3d083672782a71ccd06ce306820c812f025c6d24051801e0024028831924e63fc47b591d701a206740cf835103650c661aa8163001e0b1e163824d1c9d06ce02a802b9a8232dc7278e7905da06cc6fe8445005639aa028c051001e0c7c18c4051801e002419786471ed60344028835100aa00e410f83b2865f003c19791af04a628642828fce865f003c6d28d6d02fe31b402d8e5e863f16b415f431b9f42369218cc00f13390c5673c83139ce20c3e28a825285df00a45ac8c4d031e338a162c47107ee0ff426185fd13b106260c48d1c857b142c4f242b99a4635fc0c28e7684571b3409e41018c061844305861508e2040201bc96b129e00dc4cd4127959a140c54540b181623c5c093421f8456087a153c361235d049e094812700ea463a146c7e1165e34f2071c0e319350a0e8d7850b0365093650c91af0a0a094a115c47101bd061e1158187188908ae0c0818d1871061e0c38d52843b08ac0ec821c825f097c0974243937207f2120d1050bd20c9c1eb91ce841b131402787f8801f003c35141f18bfa180c26341db85f22812001c0430005076650c81b30a2246ba0e9c317069d06ce17c89fe819f033c6a8417b850626640bd413b9b5204ec6b8417b9b4205240a68cde82c70d044af413b82fe31c2097c2631949033e0c28cd880ab0cfc1464039801211c4323865515f2014c0d584c7019e126458d8b00801f002493986470072003c8c090f700aa0c0409780df04a606dc09d8da31432058c0d186e11a5e443410682ed1b11058e6ad829b02d235ac4f58293134d04ee3528009001e191c87b83010bae)))) (q (q (ReplayFast.packedGroup 6 0x2c6b3863f002d002e1c08d39095e0e0469c80f900361b9436d80ef02ce133c703863f001633e48568e3f260600ce21789da802f0664716819719620e0469c84af099e000c67c80f501de04640408ad1063637dc14082651039000e03b807b039201140018cf9002e00cc71c8151006a359c0cc81a3034a366469c8e411c7e32c4257851501aa25fc371909d0dea02740de4003806638e401a8d67041e01ec0888199034606946cc8d391c8238fc65884af0a2a427c24d80d508fa38c41f780028223005c17b84e7057d00ce01a8d6700f601fc71f917319f200cc69c84e909d628b4255847d00120aec0c34033806a359c019810305b500d601a8111086e38fa01ac1110842059c00b82f718be021c01a84e71b320eb40a681ed0d921b2c36386e70dda0afc0d38d391c8203e47a4850102d900d603d8077028632c462f8111084200cc03b80350882018a088c1670066005c107807700fe05040038cb109ce36640a680d508be290c2208c5f075a45ec720802f052e1b4c36885150d7e38fc71c8f6d0221050e0e48d98828320c40194111a38633e471880f7075100ce03f80770066119a048c1111c61011600b82f7057d00ce71f8017006636641c08d39028610dc62f802f084238cc2178e31008a359c07c809101a632c40cf82eb1c5902461f48047041e0b5c7ac847d0dd245440968e3909562152022c01707020bdc0cc885a806710dc62f84211c66011c00b820f00f601fc0a680d9085e38c41f482d707ea11f46b3909f09d64c0a00bc01700fe0df200bce1509ce006400b8e408033317c6cc809d075a06340488e20802f38542738d9918be03641168ddf006601dc03f807b0fb637dc02282351c86083c0e68e39002e0fc41f68e311c66470c71f4017841e385411a8e4300ee01fc03d87db1bee01141168ddf0066139c6cc8c5f01b2073471c801702820d5c7ac86bb0dbe1bc47bb8e3f0032359c0d191731a7217fc67c401998be3854043913d00321e2467c80f703c61e740b541419b3205040a78147073634e200bce2d06be005a0e6c14f07e614548d140179c5a01dc03f807b0fb637dc00b82f11a71005e107807700fe01ec3ed8235045a377c6fb81cd0066139c6cc8c5f1c5a0e5c65881a1075a005c0a78147073738e467c81fba28a38fa00bc20f00ee01fc03d87db046a08b46ef8df7039a00cc2738d991c5a0e5c65881a11ace390406c8e43002e1be436581bd03da145421091551c71005e02287090d7e42fc0fd83f31c6614fc00b8e38872f03646fb80451c86021413291670da61c240fd82f10a7e2a2469c80171c72053c963400b86fa002a08cccf907ce100c1fe83f71c7238c49818e3302960e6c22284ad079a1d2436d811702320aec004429781aa0a5c3b14393925202ea110c2210fb90e46081819520150e3606a878719610e1e0a081471a7240ac67c43859c1232c203ec07d06fb1f0471f4379991a313428a8c8486ef08e4148814486d7174c7a280731e7e2b921a8c16918090d26320869d0a850d1e31e84d48683022407a86f50dee1b3c37186ed0db6308c3cc816b022a42b43218418866b101c040823525cd0cbe0ec8172864f17240fc85448417082c90e431d87ee49e20c3c1870f310c6e0258fa883df11c431681ee85cb293422b42d586be385a168c61909160b82167c34310490b1e13588ee858b277434e89de850b024c14242a7843e06aa14cc25d20f10a0e2e1855284eb252c4c5426d8c9e07f445a88e3052610342d3852084d707f444b91ef114d097e149894684a33cb487383bc849b1d4c212417188e249aa002c00502e1082e002820a849700141674249800a09d2011c0050045087e0028e9c843b001458b421b800a2c6210bc0052479085600288488427001495841ff800a1eca0f7c0050f9d028600280a083d3001431c41d9800a47120e3c0051e5d06ce00286b6811f00140474191800a09b20bfc00522d504ee00284be8203001482140dd800a3a3a045c005140501ce002859e80db001430d405d853224f40ff405b800a19543468a948057443c0154059a43a2ac202bc00518f100fe20182c4806b05fc84c401580e6227a002c05b00b236fc606800522060014291852909ce430c0f581d8800b01645c480050c1e016402e81f106ee1a242558191009e03740258015009a00fc02c8057006a2d6c5d88bfb181a050410b839b0a8201b4356405d800a019c035805915c213ac08040058276016402b8035074e2e2402e81b308fa2b840af81c7181a0fc40f48421108a100c43380eb0a7612ac0408b71041e00145ad804302823f3417f40058956016402b88dd000a302c5fd808b0756111459241e9827645048ea8059027606cc57081c7181a076416a87ca83b3016402b83a710b209aa0e3c0590a4614945438cc2836704ec804901f0366100c04041b380b21494294816502b22f645ad82ed1349060e0db88c4827701641298b8918061454605410189920644027804d009601642928c0d17622fec54f81d880b7183c02c83770c12185402d8101257a071a080c059181614942918565181a300c304861509862fec2568b7c80b7149429185650c1e01641bb8057180630345a0848121bd016602c804f0096182430a85c70d121b0442940598306016c89c813b0306016c304858f0b2e185c08088e721b2) (q (ReplayFast.packedGroup 6 0x7fc1b888cf0536227446b835f0a0238a2088c5a90bae02d42dc8655082a01cc2de8237052a17bc7b7410784a6030e14a80c282070dc488786a9204d02d605a81fc81f320ec7c0817681c70974405806c819b387c70d85151b1d032e024804f0d620832061c1b7060902fe1218060816b187412940a78c820a4c7ca83271e5215dc1ec409d8b6e442a04ac50106a1024e07e821281230d2c141408b86e211ea042c8ff0012229a03ec45d07fa119423a80bf05cd018614d800a808b0bd47a2904105623fa200cc6a51ea9005e2fe82708017002c6cc80030385002e00b8d67001638e40018019219234e200cc00b1c7206d4022899d0806006400b8d671c7e45cc67c8165145901160058e39002e359c71f917319f2100c00c8a2d1c7e01f400c8003002e359c43b8435001638e4201804518be06d45e7807502ca0afc18b80611962024c23f8455042a032a03ec00b1c72108403e80a9196101f671f804518be005c6b3800b1c72000c03e8d3922ba040c0ac81371c8212ac719844522f61b4c3a58233012101f60228c5f010a10840058e39002e359c71f917319f2036400c8003070e03d403e808b095604b437486d50176110480492e88117100c0da84e3054a0794220899d057e0c5c066407d808a317c042800b1c72005c6b38e3f22e633e406c8019179a2f2423e848f0fbe42b451187b51c621b642d984230d9e02ec38885070f7a4bca030c5ed0129011671f8017213a359a00cc0171ace002c71c8e3f22e6022a00bc00b1c72100c1be801908fa002c71c801702be13ac005891e808312ac2704017801638e400b8403001638e40b291a10031005e67c8c5f002e006423e800b1c7238540209189084240248aa40418d961b7417c81e28033006400bc0d901aa005a00cce3f001638e400c80030926094c0db887a8033059c0058e3900060e1c0da8cf9090e03dc0308eff0db21bb471f8e410ad632c402480e508061f0462f80870fc605b42108501030a288c04081591a71005e1c28c5e801b37b483d400b861e3902001c09d04a6002c0068cb100061e1c0af81651c2a0afc67c80171a720034658800b1b3206946b384871c8238fc00c8831084210dc62f81ed00fa1b2a00cc0171a7238cc2598ad505760b046ef91130e61005e00c801719f10066720800b1b320064022800b1b32000c0ac838c803300640068cb10342359c0058d9902fa051c72081a7000606f415f851502ae1e1c71c4019801636640a3810f001a32c472081a11ace1bdc37c86db0eba018423e80191c724c0c28a8e3f054638cc8c2842108761b2462f4019801a32c400181590f0d00360058d990082359c05a800d1a72068c184400d9c8202d40058d990082359c04e8e3f22e633e400c80d5014e059451683e707f2003471940b5818612ac00580411ace027471f917319f2006405a80e31a7206c456a82bb03a5038e04e80411ace002c00181a3219e0afa061c09d0082359c0618aef1a71030e720812b04a601046b3809d001638fc8b98cf9003202d4061909d18be033422084450a0e142c71988d11fe20f8a066d17b0da61b741a782bb0229029e005899c813b390400580451b3100660058d991c8201140208d67003234e40058d991c7e4514045d09d013900660058e3f0082359c0458e15213a0062045c0411ace0bdc09580090016366471f8003179e0bb442d8df7014e02740c7827904fe022c8fe40a79c82002c6cc8e3f22e601161878e38808302d400581670356010400bce3f002e094a020c1670016366467c8487028e03dc020856b1c8101060208d3919f203dc0058d99028e059c24380d500c211f4022907b0d9e1bd472081bd0a2a38e408c90fe808b002c6cc8cf9028e059c243806108fa010469c80d5008a06f472084450a2a38cc71c83f702b215e2022ccf9001636640a38167090e492405a804506ae06ba022c00b02ce121c0448cf901ee1bd4376816d082201140b5823d0dee3ddc2e784411b322f345e48e41088a38cc71f80e318be07b489e85b31e3e0cda020ccf901ee002c6cc81470062059c24380450112035402080b5179204ac0d48357019a1bd437b86fb0d9e1b8c37686db01760bfc0b585cf0c860d0415480a7047a16ac39140cd99f203dc0058d99028e059c2438045011203540de807d0da61bbc05d816b02da03e437286db00c2033492440f9808a08f42e78167016a002c09581a906ae03dc6cc81470062022406a804105fe190c1548a6703c61b7c0538f190e461c5c1c58b2a814f12ac22081f503ee3d6435583e707920e641ee8e3280fb002c6cc8cf9028e059c24386dd0dce018492482ff08fa134415d82f9095638e470a81652242138a022c00b008a059c05a81aa808b002c6cc87290d9e1bd45e7804522323904255807d1c2a03fc0538e39029e14543b1883d03023882053c0fb024a041c8db806c80fb01f40fd8e3880fb002c6cc86cf0dea0534369875d02ce145471f876309b20eb41f387c0808b002c0b384871b321ca467c81470da61b74030847d068a390428a8e39006b100c87f4017801636648a288291c81002e720800b239238e2005c3811a7212bc0058d67032e0664658801702b6058467c87990dca1ba47bb86d5006a01f462f40359c5a34e4001808501a645ec38882f10882096c6fb81e50842029c0c78008802f) (ReplayFast.packedGroup 6 0x94c00a8a3b018625d200ec33310a203e2008c00904ba0dc48fb834d055e094c1928efb221e0a6c00a83e52136270c0088a7512e629f4280829108d500464e1829b12ea0a440fc8a7714fe14046fa400380ce01940e48011041a16e401d80030c4a007c00e8efd06361fdc000804b0cf900ee03380650092004400f801d041a070401d804b82e6020201dc049041a01940358465082a00442dc804b03fe1fb43f987f700ce01a401d88010fce094c2848003231a1a1c3f7404b80921fcc3fb806700d20194035803b10021f9c1298f1d0f7e3ccc3f880950fe90126001806700ca013c0e4806700ca0124025806900d6215c0d4404f8fce000c00880090076013635192b28077019403580cb08c90046033806500d201ac008803b0fee215c026403b802200ec00f801d02f2013600191048077019403584650022032c00187e700ce013402480690ffe20043f885a50b7e0cec1b4803b0aea1fb2008c06500d611943f3801100ee022c3fb87ff0fda02443f5401180ca000c026804900d21a84150828100160044402882080071f9c0338065009e01a403583570136059c0528465041a1054053800925be032c42b8317053e02ac3508003015e0154060848b03660114694899104ea18dc0c940c18fce01947dd826e815f1f9c0f8831e81570194034806b08ca026c05380670fce215c45180cb24860022053cf970135029604d806700ca48fa04dc0c50ff6012402581aa81031f9c00e913509ee07c41e0407f814a145a03bc36f0432217c0e3402d80ee4b040ac9041233219242e99255080e3d14114808108b61e1c3138eb308ee18c420d841d00da0374071802d056a0bd203bd04108e24664308860320823d142e9923b0b9610542db845700e609ec1b5404585362544005403785f20212015c28f1129005e27789ca802b07f405a80151ed649cc14d918106ae175c9448647006e19548ea802b008a005c44e81191e8a41040f9855b0e3a225a00bc00904ba095c00b406f85262272022c01524e626e2015c0370bae475405a80151ed649cc14d918106ae4a2432386550cde19ac33384f9042e11c40f780450232002401582570762126c12582c908b204142b28a5d1b5d00ae12b8120802f0e8c287866d0435005600b80370056039432a80b5006e005c015801504c216d42eb80ef0c8a172c315821f0356076410e81ca802b02d401b80171fe200ac07580ef00ee072c1b9829b06e2191401385d70caa155493c81cf15ca0814226854f04d2075c335866d03be0a6400a8991015d005600a82008057119c40f831c802f00dc2eb801706e603247b380c0802f00ac01b809b002e162c05a8253004e00dc2eb865504ae172c22780f106e21a34037866904360a9a037c67d0156080200bc0b5006e00ac04d8253004e175c32a8111014e454c2fe8017018e163433685b5019a095c2e5820101e20054072846700fe41d416e911900dd031e039867d04ae094c11f85cb01e20394063846720ea040c3cd800924c9040e49c834f0246058a053c5d7006e00ac04d825323aa19541ab83710d1a095c0538073046e04740818114823b0dc42eb8655014e00dc015809b04ae1a3412991d5113a040e004825d0536085c2878aad056e140413a40a7816a00dc015809b04ae172c34691d50caa199433685b5043e1594053889d058a2c12053c0b50b6a175c01b825706ae475408183f70d66069458f8871014e238a04dc0270136094a08cc1191139026e12b813c805702d401585fd0cce29ea015c037016a094c015859d013622740dc835f0cde0464066d0f706e221b204dc037005613e420e841b0b16094c06591d5016a002440680cd04ae026c33781b88137182c00484f90b3a162c01386770d1a0c8c04d82e120d2049204dd119023a026c0d6412593b6208a066c0090bae19547a98a7b01c6085c33782d1091641a486a83b0805700dc12985d7016a009c32a802b1ea629ec337866b04ae475414d8243019a085c09088af0662225a08cc8af047a045613688d6805700dc05a85d704a60444015866b037104463d582e48057182c01b802709f2129488c803704a6032c30580b50bae095c081820907ee00ac0d6868d037100ae2eb84570caa09dc0d280fd0cde00ac109410388ce3acc07283e1161210c2055c25d002900de2eb80ab1ea64a1c129803712d6253c44b8333036e03e201bc5a9016a02ac12992870486454c1ab85d71ea600dc2dc8655082a01cc11b81030222046408a89b5036e05dc0a28738823316a43bf80c30e560ddc44e411194ae030c47140ab806e02d42dc84150c8a266c129829503721a34055808511c6040c0618a5703fe0d3414d82d513bd02ae15d800911c500de29f80370156040e1988343022902ae05a832d1d4a16e4065889700120ccc12e896b0cfa43dc1b8816f0056040c217860b07f60ed201bc0b50bae116c2dc8655082a01cc7fa82530a7e04440dc8037129e49cc1b980c901563b5c013896b0f560d6421f84f70cde209473240378a7e096c149835f03f20a6c972803706e237c2088c25302220454004825d0b5216f429f8415016a175c14a81b70232049493980c901563b5c1fb83c70f56179404e879714a63ca41a44125853626d4944834d139a274c2808e1e8233118c38a8176822b02d42eb85b9082a094c45782952512))) (q (q (ReplayFast.packedGroup 6 0x2a463b8441020900c601884ab008e100c01a8d11001a350427581651c9e0be456a4047806a34440068a271a8100c601a80310087472402a4031a39239dc0838e6904a6427463b8e79001a350401a8d1101ea04fc02380311cd6140428384e108fa045c36c86cf22f632dc22988b8806336c406c800d1a82100c01a8d1101ea04fc01880431e92288c56a86e308fa0a94727899d05fa013c35683f11cf5011e6d880d9001a350420180351a2203d409f803109663d2451186e908fa0a94727899d0442013c73d40358c7e004a019c2ff0dca3ddc0f6842109f1004e6d88e7904a6145473b87851ce10036129800d1b6239e428a8e71080628540068db1062a00346d880350066004a01ac035096e12f40068db117d205340a38e4f1a22126407f806c802701dc01a847d097639ac02384b7097a12ac009800d17d239dc249848f0922344402a8e69021a01b411987490e8e1b6c36286ad02360ebc107805f057614ac8558de680ef00d425d8e6b07d239a42478e768067036406a8c768027094c0098077001a36c473c85151ce2100c0ac84e308fa00ca009c013001a01544414077801a36c473c8313088239e425d8e6b088a0b2c65b403380263444220800d1b6239e428a8e771ce2100c06f811918ee32dc0d080b7132635da009c25301f600346d88e790a2a39dc8488e70801b00cc0068e7101de0e446bb80891cee2784099870d1a2200a40a580f704a601dc08b86dd0026027c63b40898c7e00cc23e83911aee00347388d11007e052c07b8e77010e045c12986dd0111004e73c819b002502261c88d7702aa39e477387c1033631dc009c013196d021e3e08ac68067417c4f38d77001a39e40cd8cb72232344473b80ef005200cc03bc6cd158d00ce68880f71ce2052c04481170db21bb4088402980664a52009c0890da61bbc8bd850302d900360aa8087001a04cc773400d8806203c1c88d77010e12ec25581551cf204d40cd819d196e399c08c800d1a22362c73b400d996e022407784031cd6043c009800b04c6035c05c800d0da60fb436e8e7b00d601dc1178e4f0012453c6f3401384621d0472782e91bf900360188cb70112083c02380bb001a1b4c00986bf0292393c11a8231044e39ec01483d31bf9021e0aa81392032279c6bb80e718ee021c07d8d11158e03cc73c819b196e034c08a41199cf2110422286631cd5045612988cf0a0e14041c940e781ce05540e4411182da094c28088ce820f10bc1e2848f1dc213fa06ac0d51c1232da082d17b196d014e0a98053093a0b3409d911882070e742a48531042215340ea83a100e50036222800c81f32b0c15040f184a606dc44140e581222262071c0cb11dd0376048888e819b108422e40cb8122225a063c501117102562db8094812316fc21c874f1ec501a601690f4806f022c001c0c1000600dc004902711f6415a01bc00324ba00dc1b888eb113a0a4c14d8091113622a417c833d233500de001925d204e0a6c44e830100d201bc01b4069914a49b444a400383fa0d34004800306e223ba001c0c7019606ec17d80690c5a00542ec905101a219bc001849e81970d3400482c6818f0d34004889d00de0a6c180803786be00dc70740c18182002413540c387e64122060c67f01231a8c82b408b9522022c048834d0182486c06189c506c625dc12985f10f8e1cec0e288c28187030c379876f018202441a6825d01162a4454e8371002a094c8138efb14da230c84d8503208e3b62061c0c101220d340458a91153a0dc400a8253204e155c53640c181162452048c08b0182230a045c08b0122004421092ba8123231400480911226030c2108010818716d431580090116094478a829b04be13e4063408b8186022c46380091231022e06182030602076c065808b0191032e00485670b0604a4351831881931a8c00540c78012094497e850f222a487a062c82b1ab9030e0488a97015f0d3496a409181222a8454889790b460a54061836f0022108406291f5015d031629581cb1531030e14a89c70b8608e400885a30a3e193c2068f3b25a1025620a81fe81232a442d1851f12f202542068091069a245c90d89c706c218f475840c18012245205ac25305162312057c40d049a179a055cead2266488204dc5cd1592140455c4011812a004404d40a581a219bc139409b918a002448c81db0602002412981c3036e06e42ef833f11f9018612f80608023025400888c48103070c139401181360044157834d04a61a8c0db91f704be0a6c05380a50c8e1a340138325221e196435481e7015647ac04040aba4fe0b3c6c940a78b2a1a3c77d40a584be094c0db80a524fe0d0c4bc40a59ea6070a008ca3d013647ec12981b715221a8c0b480a50022070c0ba882a814b4bd42818f088137094c0dc8aa0812b297c33f86a304a625e42df8095147a0d742f983310e66060c91840958b7240fc048408b852a022a048d1ef0109022e447800911e9020680a86c280fb09d4030402d87b600b2001c00300f901de001833480d7000c200406980060caa033c003165901960018af4809f000c14e404b80062042024c003100d00ee00187fc803f000c239401d816a004600881cb06ae0dc41b985d10c8a0054555801f003a00ec3958739078606dc1ca401d928a00744b1403b8e32041c4d9401f86660d0c4b140118022) (ReplayFast.packedGroup 6 0xd44b640718046006c07591d50ca6092414a825d02d209d42ed85d90baa435c2028971131e26241dc850b06ba118406b899680ab015402bc373035d015602a8022808b194c01a89630bb6010c22d80568073011400d8023010e2ac402882d300720e3c0488d5d02d22632022c087008a006c0388295149e06dc02880918046006c55882d90ed501c60478023003625a44b38293036e26d4558805105a601c41b9896d0a0a374a043c08712d60114043828f136a1a8c00d806b0761023e4b282951495021e00d83b1008a1a8c129807f00d609d203fc82f003501ae93983730585017e00d81b7105501160788045003600a49528d5c808b006c0148c351aaa093c00d833311e5008e00d80090045010e32980b3015a16e4047402b8ca6024a00dc897008a006c04588ab017a231c01588c111861f543e98883002a49cc45b80431139006e00d80bd11dd006e01588cf03fa006c4418015014501563518040808b235c12981fd0b52032c14a88ef0156017c45e404386b6035201bc6a3008900ae021806b0056094c0fe88d7112e11bc2d482951106005445e922108221e547998ead09ea059c01b805480d7094c255875700be021a02ac359115d010e035802b91ae0154255802b00fe07f41298027012202d444b8043052a389c2b38f03047d024644b82951c4a159c7818db301e20054574407f80aa22d412981dd019a005407840558d4600ac12985011d0900ae44b802b00aa11bc129863b0a1201fc063802b0cfe094c02a88331e723f1404888b30b7217dc196863b0a121a1444187bf1d76034c06c8317018103662c080911ede22b2069c02b0cfe094c02a88331e723f1404888b3018e16e42fb832d110618ec28486850f7e3aec8808167006e22b411d8f6e818f00ac129805510663ce47e2825308de18ec28480c700ff134403f40c7818e010c45a405580aa00ae46b88ef04a614040698b3f09560a6c0158375002a22bc0fe802701b2225c0da84b081b3094c71b827308ba010c05a40d384a614041b8836f038603c414d80d281af157413340d584760cc432885c1052a3d8c2d487950f3e3aec38783030e76400c18692090816103c2098395055a0aac35381ec8047008c0fe40b9825e09f2010c0fd056600840338075007a41d47eb903080a70a6c05c401b88e207bc323865309ee3c5c75280d102e2131c00d80531345034e0158d96818f037446140bd812207f205dc333068625aa051c0cd1169021605d811308fa028c04240bb88fa094c0db80a30012070c6708861023e368a051d1ff10850206011893f0102250421588828103094c30e8023910623e414a8023121203c405181c323aa3d9c621402391f20a5401184f71106070c07883430176363c14d85670106020205dc2530cde374c0dc8310810303c40e188830ca600346d486a30cce157c2ec87830c8e082c0ba817f07fd008e47c82950b72194c05d86a30102008c04180d11d49008e2b385830536094c574841503fe008c4818359047d020614a85b904a602f412e80810cf902f614a8253010a0cf470e808181a2020205dc8f900823f7c0058085126e3ae40f08dea806741bc01940b98d46090c005401d83fa007445e40b7803a2702058c8fb0012486c05f40a984562ac204fc00109c101ce0e88072808f108427c8046812b3b840f5408984a60af409340878a0e031a03dc18d1ba501de0f5829880eb03f401e822d05c101962ce8247048a0192037c22704460b7a036c231107101ae1b088ee80670d4c006402980520a54019405591aa0244448404391ae010c02a88ee808701ac27b86a50032010a035c4f711da015447788af00d6094c44b85b1067201b446782530e0222f2036c88324e6227407088bc80d70154441801511dd017e00a888280ab225c02f8055113a3d443e187bf0e9e1abc7fc88e11f7e156c0ae81fc80ab017c2d8805506c2094c46b88af1e6a0d1c30f88bd012a238202fc4f711d213dc072405584a613dc02a88d91132017c1b385f10f7e3aec8ec405f89ee48b202ac30b09ee41bc1b382a90c7a15f2016c3db005a1312027c0230535011e2108041008e06d40278047036a4a3402381b5087a0104777807500f63bb42108047036a0154004900d01d90156020915f00aa12d458f4055808247f40588af8809f47f40588254808f374412080418cf23f2412b80470082094a023c253013204f2021c29b001600ae44e806f005501063e6813c802f0adc00b40358a2202f2019c901124d00c6018828d1bfd00c61468d4305da3942014c8f302d223da00dc66f0d69003601980311ce200346a080351a2203d409f8e790796145400d8db11cee1b9437580ef00521b6c39f84d7006239c40068d41006a344407a813f09a6010408b4033806200341e58033008200c4738800d1a8200d468880f50eb101060188e71006a0fbc1f983eb1cd239ec735805500d6393c0068d4117d20bb40818dfc806700c40208033001a13144674041806200d401980411cee4a5423e91a4808300346a0803514463442019c031001a0f2a018c031239236c2018c0311aee100c73b87c118ee010c0068d41006a344407a813f006611f408b87e30db2108436780468067100c0188d77001a350473b87c118ee010401940439aee00d46888087057100c601a80430061011e2018a4308ba)) (q (ReplayFast.packedGroup 6 0xa0400a40058d4600140008e5b000600240098011001e10bc840800d032e066407782af002e019400c92810c7e139c901800700160a0200bc0ef00c6017400340138d46000472d8003001a46c40cb81951d3e352c74c884b095e110431f8874801b004c001800924b60052001c1c30003094c006801700061a8c7be80170002000c00780070112116c02e40078006014a000c0010eda006a000c253000e007c000802310ce4a32003c0070279006e006801b000e10f200dc01b2455008e06886a2804307f400b800301c5002e00580f9050e24d200fc00704dd007600381b880370054006800706da0012009c013000900660328efa802f001c00240038006005600380be8007000c00c401380061a82008c00309f5003e00184fc801b02040fe400b80060d52003c0030d4900160198003804600141a682af0016001c82b8847204e0ca427c8049000606cc3468ffc800f002c002801b000e022c27c8084800f004c0078023000a006c1a680b106f60014011834d0036004c058800f0022218c0078023000a006c1a6800b1642001c351800d00f63232008c00500460d3400d80130162241c190800f00160abc32981010c0a02bc478801100ee1614420806d00de0a12009c00f00460134002400f801600c40118005069a003c00d800b048e1e0c14d8b21000e210405c400f800a008c1a6801b0f060a6c0058b21000e194c77d8371001e004c05381d90cd604bc1d14013800a008c1a68efb06e2241c00582af1dc2061403b4011804600141a686c3081208b404a400f800a008c1a68371120e002c95d82af04ba007c0b9805b01fa00f403a80948017008c002834d04ba194c2dc8f7b0022029c005800f03b23bec346821c801f002c0028023069a006c008878305363a940038247001e004c13e909f1082005412c4013800a0914011834d1d4a002c3548321002209742dc879b1f7610ec03c81cb0139003e0118005069a00443c182428017002c0118005069a3a9400884e10f0616e43cd86cd001d0046011800504ba0d343518f7a801f0a6c005800500460d34752808b000e006c0908097002e13444c8400b804600142dc834d1d4a09747bd82af0ca618140d9803b0216002c483832f0d52029c057400b804600141a6804b0162006a002c005000f139c9888e070386008c12b84cb239218fc210801501921a8c0208f17085e094c003801d1fca00440fe40078046097412b81c31c0e132c00a86a3008210bc07790d5082a16e4273880f0c7e4724329802d20d6131404e82e308a201cc0f54005800e004c002809f03f9001600286a31e2e004c00380990f99001e0098023000a1a8c020867300160094370800f1e2e47f4129800708ba00ac2ed8052800f1a8c00d81091e2e11f4011825d06f211747b3802f0192036c00e84ab1f3e11c401f83bf13b6293403491bf05e641a4003813102f600846ea80c31b95008628a8188803b125414a809a801f07f412980130046001435180410ce6002c0ba8167001e007407e802b02a62d242ed8357006e01f42368060803b1a8c00d82530046010427c842f0a261a8c00d80470021003e351801b004601043668259213e022408440058026002c0ba80050cde260c05f4005801e002c00d817504a6004c3b6801515d21e3400282891f322c8c93982750a060072007c01300460104336800b003605d4129876d002a1b8412e865315d2433412c8273000a003c10b83070d1a13cc1c1823e801f006c7cc801515d209cc866845d004601042c985d90d1e081c2448275047e003c28180b6800b05d400a825908ba008c020866d04ba194c166802b14e61a2c0024013801605d4009801515d200a400d800b02ea004c00a802700420e8c13e866b01fa00ac3478b4908ba3a940a940218016004c01286e10046097432980350b7219f412185d90426085c322842f004100d60058175002600c600a845c8053002c0ba8013002a008c12e8f7b08b9004e005801b004e1a8c17780bb0025009e0128023161e02347dd906900cd002e005829b004e00c42ec802901d2010a014c00b004e006c0148567004609743298b1f006a13dc0bf860d00da480a01acf67001500c6011825d00361a8c7bd921d00a100a6011801b07fe2b2c3bc402784a6002c00d8027005219bc05480831e2e0162014c29b0046006c32980410b3219b435185d903d1009e00580270536008c169806b205600a4020866d23a6194c7b3920308ea1054112804f006100a614d866f0ce606fc2148f66804f008c005829b0036194c35180410ce63d9c366842909ee06440278153035624140c5400b80520324014800b006a006c32980390242033c02280270c8e028475291d4808b094c3668272807302941294035806a413400d40358052006c01a8d8f1ac606dc1c4403584a6006c014800b0cde06dc6ca402980721b3400d8035007241347048023008201144b48a4f051e017c01489b4808b008c020801b00723824129807f008a09d4014c0550051011600d8035209a06dc062403580720a5401a804511e6006c078882d1ab9011614a801b1c12094c0db8d5d008a01fc13a807100ae263a038c3650035011600d829504a606dc6ae8293011e26d402f8d5b06fe19ac6ab804506e625b201ac293052a00e400d865304a606dc1248071011e26d42ed85d912c6) (ReplayFast.packedGroup 1 0x840fe8001003a094a000c005000600040068197033206540778009218a18fc9408e070392132c01689350ace))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26194 : (runProg 6 (evenMask 217) (s26194,get4 s26194 0) p26194).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h32 h46 h60 h64 h78 h86 h91 h96 h104 h109 h111 h112 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u40 := (R u104 Z2030 104)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s26194 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4118 u15 15),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z950,Z5372,Z950,Z950⟩,⟨(R u68 Z1860 68),(R Z6650 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u121 Z2932 121),(R Z7602 u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z174 68),(R (R (R Z4747 u15 15) u78 78) u120 120),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1176,(R Z5731 u109 109),Z1176,Z1176⟩,⟨Z2151,(R Z6868 u64 64),Z2151,Z2151⟩,⟨(R Z3232 u64 64),(R (R Z7791 u46 46) u111 111),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4975 u15 15) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),Z5982,(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2402,(R Z7124 u46 46),Z2402,Z2402⟩,Z3491⟩,⟨⟨Z655,(R (R Z5161 u86 86) u120 120),Z655,Z655⟩,⟨(R u32 Z1609 32),Z6314,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u53 Z2735 53),(R (R Z7396 u64 64) u111 111),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4240 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z990 4),(R (R (R Z5400 u60 60) u112 112) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1924,(R Z6730 u64 64),Z1924,Z1924⟩,⟨(R u57 Z2952 57),(R Z7651 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z243,(R Z4789 u78 78),Z243,Z243⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R Z5787 u60 60) u124 124),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨Z2184,(R Z6945 u64 64),Z2184,Z2184⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R Z7851 u46 46) u64 64),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R Z487 u78 78),(R (R (R Z5026 u15 15) u60 60) u124 124),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1487,Z6070,Z1487,Z1487⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7168 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3575⟩,⟨⟨Z742,(R (R Z5189 u86 86) u120 120),Z742,Z742⟩,⟨(R u65 Z1698 65),(R Z6398 u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2753,Z7439,Z2753,Z2753⟩,Z3833⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4414,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1064 117),(R Z5551 u109 109),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1977,(R Z6778 u64 64),Z1977,Z1977⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7686 u64 64) u111 111),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z315,(R Z4859 u78 78),Z315,Z315⟩,⟨Z1302,(R (R (R (R Z5820 u60 60) u109 109) u112 112) u124 124),Z1302,Z1302⟩,⟨Z2235,(R Z7021 u64 64),Z2235,Z2235⟩,Z3355⟩,⟨⟨(R u4 Z551 4),(R (R (R Z5055 u15 15) u60 60) u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1513 32),(R Z6154 u46 46),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2623,(R Z7256 u64 64),Z2623,Z2623⟩,Z3635⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R Z5264 u120 120),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1762,Z6474,Z1762,Z1762⟩,⟨(R u53 Z2809 53),(R Z7467 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3883⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4683 u60 60) u124 124),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1135,Z5679,Z1135,Z1135⟩,⟨(R (R u104 Z2079 104) u120 120),Z6829,(R (R u104 Z2079 104) u120 120),(R (R u104 Z2079 104) u120 120)⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z7731 u64 64) u111 111),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4891 u60 60) u78 78) u124 124),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1337,(R (R Z5860 u60 60) u124 124),Z1337,Z1337⟩,⟨(R (R Z2289 u112 112) u124 124),(R Z7078 u46 46),(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,Z3420⟩,⟨⟨(R u68 Z589 68),(R Z5087 u86 86),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 (R u27 Z1560 27) 32),(R Z6230 u64 64),(R u32 (R u27 Z1560 27) 32),(R u32 (R u27 Z1560 27) 32)⟩,⟨Z2672,Z7332,Z2672,Z2672⟩,Z3732⟩,⟨⟨Z882,(R (R (R Z5307 u60 60) u120 120) u124 124),Z882,Z882⟩,⟨Z1815,Z6538,Z1815,Z1815⟩,⟨(R Z2881 u64 64),Z7514,(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R Z4032 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4134 u86 86),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z967 u91 91),(R Z5382 u109 109),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1871,(R Z6686 u64 64),Z1871,Z1871⟩,⟨(R u121 Z2936 121),(R (R Z7631 u64 64) u111 111),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4751 u78 78) u86 86),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1180,(R (R Z5750 u60 60) u124 124),Z1180,Z1180⟩,⟨Z2166,(R Z6879 u46 46),Z2166,Z2166⟩,⟨Z3237,(R (R Z7814 u46 46) u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4999 u15 15) u60 60) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1446 u96 96) u124 124),Z6002,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2407,Z7129,Z2407,Z2407⟩,Z3501⟩,⟨⟨Z663,(R (R Z5167 u86 86) u109 109),Z663,Z663⟩,⟨(R u32 Z1617 32),(R Z6334 u46 46),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u117 Z2739 117),(R Z7419 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3797⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4250,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1006 68),Z5410,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u104 Z1952 104),Z6738,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u57 Z2956 57),(R Z7657 u111 111),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z251,(R Z4798 u78 78),Z251,Z251⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z5798 u112 112) u120 120),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2188,(R Z6970 u64 64),Z2188,Z2188⟩,Z3319⟩,⟨⟨(R Z492 u78 78),(R (R (R (R Z5033 u15 15) u60 60) u109 109) u124 124),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1498,(R Z6098 u64 64),Z1498,Z1498⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7173,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3593⟩,⟨⟨Z752,Z5199,Z752,Z752⟩,⟨Z1723,Z6414,Z1723,Z1723⟩,⟨(R u53 Z2757 53),Z7448,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4574 u120 120),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1070 u86 86),(R (R Z5559 u109 109) u112 112),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2001 u40 40),Z6788,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u121 Z3039 121),(R Z7693 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z327,(R (R Z4868 u78 78) u109 109),Z327,Z327⟩,⟨Z1317,(R (R Z5834 u109 109) u120 120),Z1317,Z1317⟩,⟨Z2239,(R Z7036 u64 64),Z2239,Z2239⟩,Z3373⟩,⟨⟨(R u4 Z560 4),(R Z5064 u86 86),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1519,Z6174,Z1519,Z1519⟩,⟨Z2645,(R Z7286 u64 64),Z2645,Z2645⟩,Z3644⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z5277 u109 109),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1770,(R Z6489 u64 64),Z1770,Z1770⟩,⟨(R u53 Z2819 53),(R Z7480 u111 111),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3935⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4708,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1155,(R Z5704 u120 120),Z1155,Z1155⟩,⟨Z2083,(R Z6835 u46 46),Z2083,Z2083⟩,⟨Z3197,(R Z7747 u64 64),Z3197,Z3197⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4899 u78 78) u120 120),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u27 Z1346 27),(R (R Z5867 u60 60) u124 124),(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z7091 u46 46),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,Z3427⟩,⟨⟨Z609,(R (R Z5111 u86 86) u120 120),Z609,Z609⟩,⟨Z1568,Z6246,Z1568,Z1568⟩,⟨(R Z2715 u120 120),Z7343,(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3739⟩,⟨⟨(R Z911 u86 86),Z5331,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u4 Z1822 4),(R Z6568 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 Z2914 57),Z7537,(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R Z4046 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4178 u60 60) u86 86) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z973 4),Z5388,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1885 53),(R (R Z6700 u46 46) u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u121 Z2940 121),Z7635,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z208 65),(R (R (R Z4760 u78 78) u86 86) u109 109),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1186,(R (R (R Z5765 u60 60) u109 109) u124 124),Z1186,Z1186⟩,⟨Z2174,Z6888,Z2174,Z2174⟩,⟨(R Z3258 u111 111),(R (R Z7829 u46 46) u64 64),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z453,(R Z5011 u15 15),Z453,Z453⟩,⟨Z1471,Z6022,Z1471,Z1471⟩,⟨Z2415,(R Z7136 u64 64),Z2415,Z2415⟩,Z3530⟩,⟨⟨(R Z675 u46 46),(R (R (R Z5174 u86 86) u112 112) u120 120),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R (R u32 Z1628 32) u64 64),Z6350,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u117 Z2743 117),Z7425,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4298 u120 120),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1013 68),(R (R Z5415 u60 60) u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u104 Z1962 104),Z6749,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u121 Z2980 121),(R Z7666 u64 64),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4825 u78 78),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨(R u121 Z1270 121),(R (R Z5804 u60 60) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2198,(R Z6981 u64 64),Z2198,Z2198⟩,Z3333⟩,⟨⟨Z526,(R (R Z5040 u15 15) u112 112),Z526,Z526⟩,⟨(R u32 Z1502 32),Z6110,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2598,(R Z7201 u64 64),Z2598,Z2598⟩,Z3613⟩,⟨⟨(R Z756 u111 111),Z5207,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1738,(R Z6434 u46 46),Z1738,Z1738⟩,⟨(R u53 Z2762 53),(R Z7452 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3875⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4610 u60 60) u124 124),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1093,(R (R (R Z5569 u60 60) u112 112) u124 124),Z1093,Z1093⟩,⟨(R u104 Z2009 104),Z6798,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7701 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z334,(R Z4875 u78 78),Z334,Z334⟩,⟨Z1325,(R (R (R Z5844 u60 60) u112 112) u124 124),Z1325,Z1325⟩,⟨Z2243,Z7056,Z2243,Z2243⟩,Z3384⟩,⟨⟨(R u4 Z566 4),(R Z5072 u86 86),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1549 u78 78) u96 96),Z6190,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2659,Z7295,Z2659,Z2659⟩,Z3675⟩,⟨⟨(R u65 Z843 65),(R (R Z5288 u109 109) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1789,Z6494,Z1789,Z1789⟩,⟨(R u117 Z2843 117),(R (R Z7485 u46 46) u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R Z4002 u78 78)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4727 u60 60) u124 124),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1161,(R Z5717 u109 109),Z1161,Z1161⟩,⟨(R u121 Z2112 121),Z6843,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3203,(R Z7762 u64 64),Z3203,Z3203⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),(R (R Z4904 u15 15) u86 86),(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨(R u27 Z1358 27),(R (R Z5872 u60 60) u124 124),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R Z2319 u46 46),Z7107,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3446⟩,⟨⟨Z639,(R (R Z5140 u86 86) u109 109),Z639,Z639⟩,⟨Z1595,(R Z6278 u46 46),Z1595,Z1595⟩,⟨(R u53 Z2721 53),Z7357,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3759⟩,⟨⟨(R Z916 u86 86),Z5339,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u4 Z1834 4),(R Z6614 u46 46),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 Z2921 57),Z7569,(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R Z4068 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4198,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z982 4),(R (R (R Z5394 u60 60) u109 109) u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1907 117),Z6716,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u121 Z2944 121),Z7644,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4766 u78 78) u86 86),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R Z5780 u60 60) u124 124),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2178,(R Z6931 u64 64),Z2178,Z2178⟩,⟨(R Z3263 u111 111),(R (R Z7845 u46 46) u64 64),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z464,(R Z5020 u15 15),Z464,Z464⟩,⟨Z1478,Z6046,Z1478,Z1478⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7157 u64 64),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3539⟩,⟨⟨Z734,(R Z5182 u86 86),Z734,Z734⟩,⟨Z1659,Z6370,Z1659,Z1659⟩,⟨(R u117 Z2748 117),(R Z7433 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4306,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1027 53),(R Z5535 u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u104 Z1966 104),Z6768,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u57 Z3010 57),(R Z7681 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4851 u78 78) u109 109),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R Z1282 u91 91),(R Z5813 u120 120),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2223,(R Z7005 u46 46),Z2223,Z2223⟩,Z3341⟩,⟨⟨(R Z543 u91 91),(R (R (R Z5048 u15 15) u60 60) u124 124),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1509,Z6130,Z1509,Z1509⟩,⟨Z2609,(R Z7237 u64 64),Z2609,Z2609⟩,Z3617⟩,⟨⟨(R u32 Z777 32),Z5259,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1750,Z6454,Z1750,Z1750⟩,⟨(R u117 Z2787 117),(R Z7460 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3879⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R (R Z4664 u60 60) u112 112) u124 124),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1102,(R (R (R Z5581 u60 60) u120 120) u124 124),Z1102,Z1102⟩,⟨(R u104 Z2057 104),Z6819,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨Z3158,(R Z7723 u46 46),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4881 u78 78) u109 109),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1331,(R (R Z5854 u60 60) u124 124),Z1331,Z1331⟩,⟨(R Z2267 u60 60),Z7070,(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3412⟩,⟨⟨(R u68 Z581 68),(R (R Z5080 u86 86) u109 109),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 (R u27 Z1554 27) 32),Z6214,(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩,⟨Z2665,Z7302,Z2665,Z2665⟩,Z3725⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5295 u60 60) u112 112) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1805,(R Z6518 u46 46),Z1805,Z1805⟩,⟨(R u117 Z2847 117),Z7502,(R u117 Z2847 117),(R u117 Z2847 117)⟩,(R Z4026 u78 78)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4740 u15 15) u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1166,Z5724,Z1166,Z1166⟩,⟨(R u121 Z2125 121),(R Z6852 u46 46),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3207,(R (R Z7767 u64 64) u111 111),Z3207,Z3207⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R (R Z4918 u15 15) u60 60) u86 86) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 (R u27 Z1395 27) 32),Z5966,(R u32 (R u27 Z1395 27) 32),(R u32 (R u27 Z1395 27) 32)⟩,⟨(R (R (R Z2396 u78 78) u109 109) u112 112),(R Z7117 u64 64),(R (R (R Z2396 u78 78) u109 109) u112 112),(R (R (R Z2396 u78 78) u109 109) u112 112)⟩,Z3471⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R (R Z5154 u60 60) u86 86) u124 124),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R (R Z1602 u91 91) u96 96),Z6298,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u53 Z2726 53),(R Z7369 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3763⟩,⟨⟨(R u27 Z935 27),Z5362,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u68 Z1853 68),Z6634,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 Z2928 57),(R Z7584 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R (R (R Z4110 u15 15) u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4120 u15 15),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z956,Z5376,Z956,Z956⟩,⟨(R u104 (R u68 Z1862 68) 104),(R Z6674 u46 46),(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u121 Z2933 121),Z7603,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z175,(R (R (R (R Z4748 u15 15) u60 60) u78 78) u124 124),Z175,Z175⟩,⟨Z1177,(R (R (R Z5735 u60 60) u112 112) u124 124),Z1177,Z1177⟩,⟨(R Z2159 u46 46),(R Z6875 u111 111),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z3233 u64 64),(R (R Z7793 u46 46) u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4976 u15 15) u60 60) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z5990,(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2403,Z7126,Z2403,Z2403⟩,Z3495⟩,⟨⟨Z657,(R (R (R Z5162 u60 60) u86 86) u124 124),Z657,Z657⟩,⟨(R u32 Z1611 32),Z6318,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u53 Z2736 53),(R Z7397 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4242 u60 60) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z999 68),(R Z5402 u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1931,Z6732,Z1931,Z1931⟩,⟨(R u57 Z2953 57),Z7653,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z248,(R Z4794 u78 78),Z248,Z248⟩,⟨Z1235,(R (R Z5789 u109 109) u112 112),Z1235,Z1235⟩,⟨Z2185,(R Z6958 u64 64),Z2185,Z2185⟩,⟨(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),(R (R Z7852 u64 64) u111 111),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R Z488 u78 78),(R Z5028 u15 15),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1495,Z6082,Z1495,Z1495⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7169 u46 46) u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3577⟩,⟨⟨Z743,(R (R (R Z5190 u60 60) u86 86) u124 124),Z743,Z743⟩,⟨(R u65 Z1700 65),Z6402,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2754 53),(R Z7440 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3837⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4502 u60 60) u124 124),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1065 117),(R Z5552 u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1990,Z6781,Z1990,Z1990⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7687 u64 64),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z316,(R (R Z4864 u78 78) u120 120),Z316,Z316⟩,⟨Z1305,(R (R Z5822 u109 109) u112 112),Z1305,Z1305⟩,⟨(R Z2236 u111 111),(R Z7030 u64 64),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3357⟩,⟨⟨(R u4 Z554 4),(R Z5056 u15 15),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1514 32),Z6162,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2634,(R Z7261 u46 46),Z2634,Z2634⟩,Z3637⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R (R Z5265 u60 60) u124 124),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨Z1763,(R Z6478 u46 46),Z1763,Z1763⟩,⟨(R u53 Z2810 53),Z7472,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3884⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4698 u60 60) u124 124),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1137,(R Z5686 u109 109),Z1137,Z1137⟩,⟨(R (R (R u104 Z2080 104) u112 112) u120 120),Z6830,(R (R (R u104 Z2080 104) u112 112) u120 120),(R (R (R u104 Z2080 104) u112 112) u120 120)⟩,⟨(R Z3183 u46 46),(R Z7732 u64 64),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4895 u60 60) u78 78) u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1338,(R (R Z5861 u60 60) u124 124),Z1338,Z1338⟩,⟨(R Z2290 u112 112),(R Z7081 u64 64),(R Z2290 u112 112),(R Z2290 u112 112)⟩,Z3422⟩,⟨⟨(R u68 Z590 68),(R Z5104 u86 86),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1562 32),(R Z6232 u64 64),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R Z2690 u60 60),Z7333,(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3733⟩,⟨⟨Z885,(R Z5309 u120 120),Z885,Z885⟩,⟨Z1816,Z6550,Z1816,Z1816⟩,⟨(R Z2882 u40 40),(R Z7521 u64 64),(R Z2882 u40 40),(R Z2882 u40 40)⟩,(R (R Z4035 u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4150 u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z968 u91 91),(R Z5383 u112 112),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u53 Z1874 53),(R (R Z6690 u46 46) u111 111),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u121 Z2937 121),(R Z7632 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4752 u78 78) u86 86),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1181,(R (R Z5751 u60 60) u124 124),Z1181,Z1181⟩,⟨Z2169,(R (R Z6880 u46 46) u64 64),Z2169,Z2169⟩,⟨Z3242,(R (R Z7816 u64 64) u111 111),Z3242,Z3242⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5004 u15 15) u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1447,Z6010,Z1447,Z1447⟩,⟨Z2409,(R Z7133 u46 46),Z2409,Z2409⟩,Z3505⟩,⟨⟨Z664,(R (R (R Z5168 u86 86) u109 109) u120 120),Z664,Z664⟩,⟨(R u32 Z1618 32),(R Z6338 u111 111),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u117 Z2740 117),(R Z7422 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4252,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1008 68),Z5411,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u104 Z1954 104),Z6740,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2977 121),Z7658,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z254,(R Z4816 u78 78),Z254,Z254⟩,⟨(R u57 Z1253 57),(R (R (R Z5799 u60 60) u112 112) u124 124),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2189,Z6972,Z2189,Z2189⟩,Z3323⟩,⟨⟨Z493,(R (R Z5034 u15 15) u109 109),Z493,Z493⟩,⟨Z1499,(R Z6100 u64 64),Z1499,Z1499⟩,⟨Z2560,Z7178,Z2560,Z2560⟩,Z3594⟩,⟨⟨(R Z753 u111 111),(R Z5204 u120 120),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1734,Z6418,Z1734,Z1734⟩,⟨(R u53 Z2758 53),(R Z7449 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3868⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4578 u60 60) u124 124),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1087,(R (R Z5562 u109 109) u120 120),Z1087,Z1087⟩,⟨Z2003,(R Z6789 u46 46),Z2003,Z2003⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7694 u111 111),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z328,(R (R Z4869 u78 78) u112 112),Z328,Z328⟩,⟨Z1319,(R (R (R Z5835 u60 60) u109 109) u124 124),Z1319,Z1319⟩,⟨(R Z2240 u111 111),Z7038,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3375⟩,⟨⟨(R u4 Z561 4),(R (R Z5065 u86 86) u109 109),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1520,Z6178,Z1520,Z1520⟩,⟨Z2646,(R (R Z7289 u46 46) u64 64),Z2646,Z2646⟩,Z3645⟩,⟨⟨Z811,(R Z5281 u120 120),Z811,Z811⟩,⟨Z1782,(R Z6490 u64 64),Z1782,Z1782⟩,⟨(R u53 Z2820 53),(R Z7482 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R (R Z3963 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4714 u120 120),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1157,(R (R Z5706 u60 60) u124 124),Z1157,Z1157⟩,⟨(R u57 Z2086 57),Z6837,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3198,(R Z7753 u64 64),Z3198,Z3198⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),(R (R Z4900 u78 78) u120 120),(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨(R u27 Z1347 27),Z5868,(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z7094 u64 64),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,Z3430⟩,⟨⟨(R Z620 u15 15),(R (R (R Z5112 u60 60) u86 86) u124 124),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u27 Z1571 27),Z6254,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2716 u124 124),(R Z7349 u46 46),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3741⟩,⟨⟨(R Z913 u86 86),(R Z5336 u120 120),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u4 Z1827 4),Z6570,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u57 Z2916 57),(R (R Z7563 u46 46) u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R (R Z4052 u15 15) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4182 u86 86),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z976 4),Z5389,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1887 53),(R (R Z6706 u64 64) u111 111),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u121 Z2941 121),(R Z7639 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4763 u78 78) u86 86),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u32 Z1191 32),(R Z5767 u109 109),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2175,Z6892,Z2175,Z2175⟩,⟨Z3259,(R (R Z7831 u64 64) u111 111),Z3259,Z3259⟩⟩,⟨⟨Z459,(R Z5015 u15 15),Z459,Z459⟩,⟨Z1472,(R Z6026 u64 64),Z1472,Z1472⟩,⟨Z2418,Z7143,Z2418,Z2418⟩,Z3531⟩,⟨⟨(R Z676 u46 46),(R (R (R (R Z5175 u60 60) u86 86) u112 112) u124 124),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R (R u32 Z1629 32) u64 64),Z6354,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u117 Z2744 117),Z7429,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3826⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4302 u60 60) u124 124),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z5416 u60 60) u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u104 Z1963 104),(R Z6763 u64 64),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2981 121),(R Z7672 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R (R Z4845 u78 78) u120 120),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨(R u121 Z1271 121),(R Z5807 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2207,(R Z6988 u46 46),Z2207,Z2207⟩,Z3335⟩,⟨⟨Z532,(R (R Z5041 u15 15) u112 112),Z532,Z532⟩,⟨(R u32 Z1503 32),Z6114,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2606,(R Z7214 u64 64),Z2606,Z2606⟩,Z3614⟩,⟨⟨(R Z757 u111 111),Z5224,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1743,Z6442,Z1743,Z1743⟩,⟨(R u53 Z2763 53),Z7456,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3876⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4612 u60 60) u124 124),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1097,(R (R Z5574 u60 60) u124 124),Z1097,Z1097⟩,⟨(R u104 Z2010 104),(R Z6805 u64 64),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7704 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4876 u78 78) u109 109) u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1326,(R (R (R (R Z5847 u60 60) u112 112) u120 120) u124 124),Z1326,Z1326⟩,⟨Z2253,Z7058,Z2253,Z2253⟩,Z3385⟩,⟨⟨(R u68 Z574 68),(R Z5074 u86 86),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),Z6194,(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨Z2660,Z7296,Z2660,Z2660⟩,Z3677⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5289 u60 60) u109 109) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1790,Z6498,Z1790,Z1790⟩,⟨(R u117 Z2844 117),(R (R Z7487 u64 64) u111 111),(R u117 Z2844 117),(R u117 Z2844 117)⟩,(R Z4009 u78 78)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4735 u15 15) u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1163,(R Z5718 u112 112),Z1163,Z1163⟩,⟨(R u121 Z2117 121),(R Z6844 u46 46),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3204,(R (R Z7763 u46 46) u111 111),Z3204,Z3204⟩⟩,⟨⟨Z387,(R (R Z4907 u15 15) u86 86),Z387,Z387⟩,⟨(R u27 Z1363 27),Z5954,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2320 u46 46),Z7108,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3451⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z5143 u86 86),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1599,Z6286,Z1599,Z1599⟩,⟨(R u53 Z2722 53),(R Z7358 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3760⟩,⟨⟨Z917,Z5354,Z917,Z917⟩,⟨(R u4 Z1838 4),(R Z6618 u111 111),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u57 Z2922 57),(R Z7574 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R Z4088 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4214,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z986 4),(R Z5395 u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1909 117),Z6718,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2945 121),Z7647,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4767 u78 78) u86 86),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z5783 u60 60) u120 120) u124 124),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨Z2180,Z6933,Z2180,Z2180⟩,⟨(R (R (R Z3311 u112 112) u120 120) u124 124),(R (R Z7847 u64 64) u111 111),(R (R (R Z3311 u112 112) u120 120) u124 124),(R (R (R Z3311 u112 112) u120 120) u124 124)⟩⟩,⟨⟨Z466,(R (R Z5021 u15 15) u109 109),Z466,Z466⟩,⟨Z1479,Z6054,Z1479,Z1479⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z7164 u111 111),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,Z3540⟩,⟨⟨Z736,(R (R (R Z5184 u60 60) u86 86) u124 124),Z736,Z736⟩,⟨(R u1 Z1663 1),Z6382,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2749 117),Z7434,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4394 u112 112),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1032 53),(R (R Z5539 u60 60) u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1968,Z6769,Z1968,Z1968⟩,⟨(R u57 Z3011 57),(R (R Z7682 u46 46) u111 111),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4852 u78 78) u112 112),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1288,(R (R Z5814 u60 60) u124 124),Z1288,Z1288⟩,⟨Z2224,Z7007,Z2224,Z2224⟩,Z3351⟩,⟨⟨(R Z544 u91 91),(R Z5050 u15 15),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1510,Z6138,Z1510,Z1510⟩,⟨Z2610,Z7238,Z2610,Z2610⟩,Z3619⟩,⟨⟨(R u32 Z778 32),(R Z5260 u109 109),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1755,Z6458,Z1755,Z1755⟩,⟨Z2806,Z7461,Z2806,Z2806⟩,Z3880⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4670 u112 112),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1129,(R (R Z5584 u60 60) u124 124),Z1129,Z1129⟩,⟨(R u104 Z2060 104),Z6821,(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7726 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4882 u78 78) u109 109),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1334,Z5856,Z1334,Z1334⟩,⟨(R Z2268 u60 60),Z7071,(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3413⟩,⟨⟨(R u68 Z583 68),(R (R Z5084 u86 86) u120 120),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1555 32),(R Z6218 u46 46),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2666,(R Z7303 u46 46),Z2666,Z2666⟩,Z3726⟩,⟨⟨Z859,Z5298,Z859,Z859⟩,⟨Z1808,Z6526,Z1808,Z1808⟩,⟨(R u117 Z2848 117),Z7504,(R u117 Z2848 117),(R u117 Z2848 117)⟩,(R Z4027 u78 78)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4741 u15 15) u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1167,(R (R Z5725 u109 109) u112 112),Z1167,Z1167⟩,⟨(R Z2131 u109 109),Z6854,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3208,(R Z7768 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4934 u15 15) u60 60) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 (R u27 Z1400 27) 32),Z5970,(R u32 (R u27 Z1400 27) 32),(R u32 (R u27 Z1400 27) 32)⟩,⟨(R (R (R Z2397 u78 78) u109 109) u112 112),Z7118,(R (R (R Z2397 u78 78) u109 109) u112 112),(R (R (R Z2397 u78 78) u109 109) u112 112)⟩,Z3472⟩,⟨⟨(R Z651 u109 109),(R Z5156 u86 86),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R (R Z1604 u91 91) u96 96),Z6302,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u53 Z2728 53),(R Z7382 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3764⟩,⟨⟨Z940,Z5364,Z940,Z940⟩,⟨(R u68 Z1854 68),(R Z6638 u46 46),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u57 Z2929 57),(R Z7587 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R (R (R Z4112 u15 15) u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4124 u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z964 u91 91),(R (R Z5379 u60 60) u124 124),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u104 (R u68 Z1863 68) 104),(R Z6678 u111 111),(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u121 Z2934 121),(R Z7604 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4749 u15 15) u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1178,(R Z5737 u112 112),Z1178,Z1178⟩,⟨Z2163,(R Z6877 u64 64),Z2163,Z2163⟩,⟨(R Z3234 u64 64),(R (R Z7795 u64 64) u111 111),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4978 u15 15),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1444 u91 91) u124 124),Z5994,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2404,(R Z7127 u64 64),Z2404,Z2404⟩,Z3498⟩,⟨⟨Z658,(R Z5164 u86 86),Z658,Z658⟩,⟨(R u32 Z1612 32),Z6322,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u117 Z2737 117),Z7400,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4244 u60 60) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1002 68),(R (R Z5405 u60 60) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R Z1948 u40 40) u46 46),Z6733,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u57 Z2954 57),Z7655,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z249,(R (R Z4795 u78 78) u120 120),Z249,Z249⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z5792 u109 109) u120 120),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2186,Z6961,Z2186,Z2186⟩,(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124)⟩,⟨⟨Z490,(R (R (R Z5029 u15 15) u109 109) u112 112),Z490,Z490⟩,⟨Z1496,(R Z6086 u46 46),Z1496,Z1496⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7171 u64 64) u111 111),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3589⟩,⟨⟨Z745,(R (R (R Z5191 u60 60) u86 86) u124 124),Z745,Z745⟩,⟨Z1706,Z6406,Z1706,Z1706⟩,⟨(R u53 Z2755 53),(R Z7443 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4542 u60 60) u124 124),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1067 117),(R Z5555 u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1995,Z6782,Z1995,Z1995⟩,⟨(R u121 Z3036 121),Z7688,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z321,(R (R (R Z4865 u60 60) u78 78) u124 124),Z321,Z321⟩,⟨Z1311,(R Z5827 u109 109),Z1311,Z1311⟩,⟨(R Z2237 u111 111),(R (R Z7033 u46 46) u64 64),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3359⟩,⟨⟨(R u4 Z555 4),(R Z5062 u86 86),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1515 32),(R Z6166 u64 64),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2635,(R Z7271 u64 64),Z2635,Z2635⟩,Z3641⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R Z5273 u120 120),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨Z1764,(R Z6482 u111 111),Z1764,Z1764⟩,⟨(R u53 Z2817 53),(R Z7473 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3885⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4699 u60 60) u124 124),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1146,(R (R (R Z5690 u60 60) u112 112) u124 124),Z1146,Z1146⟩,⟨(R (R (R u104 Z2081 104) u112 112) u120 120),Z6831,(R (R (R u104 Z2081 104) u112 112) u120 120),(R (R (R u104 Z2081 104) u112 112) u120 120)⟩,⟨Z3195,Z7736,Z3195,Z3195⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),(R Z4897 u78 78),(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨Z1339,(R (R (R Z5863 u60 60) u120 120) u124 124),Z1339,Z1339⟩,⟨(R (R Z2291 u112 112) u124 124),Z7083,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,Z3424⟩,⟨⟨(R u68 Z592 68),(R (R Z5107 u86 86) u109 109),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u27 Z1564 27),Z6234,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R Z2713 u120 120) u124 124),(R Z7339 u46 46),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,Z3735⟩,⟨⟨Z887,(R (R Z5310 u60 60) u124 124),Z887,Z887⟩,⟨Z1817,(R Z6554 u46 46),Z1817,Z1817⟩,⟨(R (R Z2883 u40 40) u64 64),(R Z7527 u46 46),(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩,(R (R (R Z4038 u60 60) u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4162 u86 86) u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z969 u91 91),(R Z5386 u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u53 Z1879 53),(R Z6694 u46 46),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u121 Z2938 121),Z7633,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4754 u78 78) u86 86),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1182,(R (R Z5758 u60 60) u124 124),Z1182,Z1182⟩,⟨Z2171,(R (R Z6882 u64 64) u111 111),Z2171,Z2171⟩,⟨Z3244,(R Z7817 u64 64),Z3244,Z3244⟩⟩,⟨⟨Z436,(R (R Z5005 u15 15) u112 112),Z436,Z436⟩,⟨Z1469,(R Z6014 u46 46),Z1469,Z1469⟩,⟨Z2412,(R Z7134 u111 111),Z2412,Z2412⟩,Z3506⟩,⟨⟨Z666,(R (R (R (R Z5169 u60 60) u86 86) u109 109) u124 124),Z666,Z666⟩,⟨(R u32 Z1620 32),Z6342,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u117 Z2741 117),Z7423,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4274,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1010 68),(R (R (R Z5412 u60 60) u120 120) u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1959,(R Z6744 u46 46),Z1959,Z1959⟩,⟨(R u121 Z2978 121),(R Z7659 u64 64),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R (R Z4822 u78 78) u120 120),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R u57 Z1254 57),(R Z5801 u112 112),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2194,Z6973,Z2194,Z2194⟩,Z3327⟩,⟨⟨(R Z515 u15 15),(R (R Z5035 u15 15) u109 109),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1500,Z6102,Z1500,Z1500⟩,⟨Z2576,(R Z7187 u64 64),Z2576,Z2576⟩,Z3595⟩,⟨⟨(R Z754 u111 111),(R (R Z5205 u60 60) u124 124),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1735,Z6422,Z1735,Z1735⟩,⟨(R u53 Z2760 53),(R Z7450 u111 111),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3873⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4579 u60 60) u124 124),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1088,(R Z5565 u109 109),Z1088,Z1088⟩,⟨(R u104 Z2004 104),(R Z6792 u64 64),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7695,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z329,(R Z4871 u78 78),Z329,Z329⟩,⟨Z1320,(R (R (R Z5836 u60 60) u109 109) u124 124),Z1320,Z1320⟩,⟨(R Z2241 u111 111),(R Z7052 u64 64),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3376⟩,⟨⟨(R u4 Z563 4),(R (R Z5066 u86 86) u112 112),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1533,Z6182,Z1533,Z1533⟩,⟨Z2649,(R (R Z7291 u64 64) u111 111),Z2649,Z2649⟩,Z3647⟩,⟨⟨(R u1 Z814 1),(R (R Z5282 u60 60) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1787,(R Z6491 u64 64),Z1787,Z1787⟩,⟨(R u53 Z2821 53),(R (R Z7483 u46 46) u111 111),(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R (R Z3978 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4722 u60 60) u124 124),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1158,(R Z5713 u120 120),Z1158,Z1158⟩,⟨(R u57 Z2089 57),(R Z6838 u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3199,(R Z7759 u46 46),Z3199,Z3199⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4901 u60 60) u78 78) u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u27 Z1349 27),(R (R (R Z5869 u60 60) u120 120) u124 124),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨(R Z2316 u46 46),Z7098,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3441⟩,⟨⟨(R Z621 u15 15),(R Z5114 u86 86),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1593,Z6262,Z1593,Z1593⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z7352 u64 64),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,Z3756⟩,⟨⟨Z914,(R (R Z5337 u60 60) u124 124),Z914,Z914⟩,⟨(R u4 Z1828 4),Z6602,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u57 Z2917 57),(R (R Z7565 u64 64) u111 111),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4056 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4186 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z978 4),(R (R Z5390 u109 109) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1900 117),(R (R Z6708 u64 64) u111 111),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z2942 121),(R Z7642 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z213 65),(R (R (R Z4764 u78 78) u86 86) u120 120),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u32 Z1197 32),(R (R (R Z5771 u60 60) u112 112) u124 124),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2176,(R Z6900 u64 64),Z2176,Z2176⟩,⟨(R Z3260 u111 111),(R Z7832 u64 64),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z461,(R (R Z5017 u15 15) u120 120),Z461,Z461⟩,⟨Z1475,(R Z6028 u64 64),Z1475,Z1475⟩,⟨Z2461,(R Z7144 u64 64),Z2461,Z2461⟩,Z3536⟩,⟨⟨Z732,(R (R Z5177 u86 86) u112 112),Z732,Z732⟩,⟨(R (R u32 Z1630 32) u64 64),Z6358,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u117 Z2745 117),(R Z7430 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3827⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4303 u60 60) u124 124),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1016 68),Z5417,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u104 Z1964 104),Z6764,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u121 Z2982 121),(R Z7678 u46 46),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z281,(R (R (R Z4846 u60 60) u78 78) u124 124),Z281,Z281⟩,⟨(R u121 Z1279 121),(R (R Z5808 u60 60) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2217,(R Z6991 u64 64),Z2217,Z2217⟩,Z3337⟩,⟨⟨(R Z540 u91 91),(R Z5042 u15 15),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u32 Z1504 32),Z6122,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2607,(R Z7223 u46 46),Z2607,Z2607⟩,Z3615⟩,⟨⟨Z758,(R (R Z5232 u60 60) u124 124),Z758,Z758⟩,⟨Z1744,(R Z6446 u64 64),Z1744,Z1744⟩,⟨(R u117 Z2784 117),(R Z7457 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3877⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R (R Z4638 u60 60) u109 109) u124 124),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1098,Z5576,Z1098,Z1098⟩,⟨(R u104 Z2013 104),Z6809,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7708 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z339 4),(R (R (R Z4879 u78 78) u109 109) u120 120),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1328,(R (R (R Z5850 u60 60) u112 112) u124 124),Z1328,Z1328⟩,⟨Z2264,(R Z7064 u46 46),Z2264,Z2264⟩,Z3386⟩,⟨⟨(R u68 Z577 68),(R Z5077 u86 86),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),Z6202,(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,⟨Z2661,Z7297,Z2661,Z2661⟩,Z3684⟩,⟨⟨(R u65 Z849 65),(R Z5291 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1799,Z6502,Z1799,Z1799⟩,⟨(R u117 Z2845 117),(R Z7488 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R Z4011 u78 78)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4737 u15 15) u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1164,Z5720,Z1164,Z1164⟩,⟨(R u121 Z2119 121),(R Z6845 u111 111),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3205,(R Z7764 u46 46),Z3205,Z3205⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4911 u15 15) u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u27 Z1367 27),Z5958,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2321,Z7109,Z2321,Z2321⟩,Z3469⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R (R Z5145 u60 60) u86 86) u124 124),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z6290 u64 64),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u53 Z2724 53),(R Z7359 u111 111),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3761⟩,⟨⟨(R u27 Z922 27),(R Z5359 u120 120),(R u27 Z922 27),(R u27 Z922 27)⟩,⟨(R u68 Z1848 68),Z6622,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 Z2926 57),(R Z7575 u111 111),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R (R Z4092 u15 15) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4220,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z987 4),(R Z5396 u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1913 117),Z6719,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2946,(R Z7648 u46 46),Z2946,Z2946⟩⟩,⟨⟨Z225,(R (R (R Z4781 u60 60) u78 78) u124 124),Z225,Z225⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R Z5785 u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨Z2182,Z6934,Z2182,Z2182⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R Z7848 u64 64),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z476,(R (R Z5022 u15 15) u112 112),Z476,Z476⟩,⟨Z1481,Z6058,Z1481,Z1481⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z7166 u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3543⟩,⟨⟨Z737,(R Z5186 u86 86),Z737,Z737⟩,⟨(R u65 Z1689 65),(R Z6386 u46 46),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2751 117),Z7435,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3831⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4410 u60 60) u124 124),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z5548 u60 60) u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1970,Z6774,Z1970,Z1970⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7683 u46 46),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z304,(R (R (R Z4856 u60 60) u78 78) u124 124),Z304,Z304⟩,⟨Z1299,Z5816,Z1299,Z1299⟩,⟨Z2225,(R Z7008 u64 64),Z2225,Z2225⟩,Z3352⟩,⟨⟨Z546,(R (R (R (R Z5051 u15 15) u60 60) u120 120) u124 124),Z546,Z546⟩,⟨(R u32 Z1511 32),Z6142,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2611,(R Z7244 u46 46),Z2611,Z2611⟩,Z3620⟩,⟨⟨(R Z780 u15 15),(R Z5261 u112 112),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1760,Z6462,Z1760,Z1760⟩,⟨(R u53 Z2807 53),(R Z7464 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3881⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4674,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1132,(R (R Z5585 u60 60) u124 124),Z1132,Z1132⟩,⟨(R (R (R u104 Z2077 104) u112 112) u120 120),(R Z6825 u46 46),(R (R (R u104 Z2077 104) u112 112) u120 120),(R (R (R u104 Z2077 104) u112 112) u120 120)⟩,⟨(R Z3180 u64 64),(R (R Z7727 u46 46) u111 111),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u4 Z351 4),(R (R (R (R Z4886 u60 60) u78 78) u112 112) u124 124),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1335,(R (R (R Z5857 u60 60) u120 120) u124 124),Z1335,Z1335⟩,⟨Z2270,Z7072,Z2270,Z2270⟩,Z3415⟩,⟨⟨(R u68 Z586 68),(R (R (R Z5085 u60 60) u86 86) u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1557 32),(R Z6222 u111 111),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2667,(R Z7306 u64 64),Z2667,Z2667⟩,Z3727⟩,⟨⟨Z864,(R (R Z5300 u60 60) u124 124),Z864,Z864⟩,⟨Z1813,(R Z6530 u64 64),Z1813,Z1813⟩,⟨(R Z2857 u120 120),(R Z7508 u46 46),(R Z2857 u120 120),(R Z2857 u120 120)⟩,(R Z4028 u78 78)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R Z4743 u15 15) u78 78) u109 109),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1169,(R Z5727 u109 109),Z1169,Z1169⟩,⟨Z2136,(R Z6855 u64 64),Z2136,Z2136⟩,⟨Z3209,(R Z7787 u46 46),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z418 65),(R Z4942 u15 15),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 Z1405 32),Z5974,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),Z7119,(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,Z3488⟩,⟨⟨Z653,(R (R Z5157 u86 86) u109 109),Z653,Z653⟩,⟨(R u32 Z1607 32),Z6306,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u53 Z2729 53),(R (R Z7392 u46 46) u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3776⟩,⟨⟨Z944,(R Z5369 u120 120),Z944,Z944⟩,⟨(R u104 (R u68 Z1857 68) 104),(R Z6642 u111 111),(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u121 Z2930 121),(R Z7596 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z4114 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4126 u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z966,Z5381,Z966,Z966⟩,⟨(R u68 Z1864 68),Z6682,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u121 Z2935 121),(R Z7626 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4750 u15 15) u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1179,(R (R (R Z5747 u60 60) u120 120) u124 124),Z1179,Z1179⟩,⟨Z2164,(R (R Z6878 u46 46) u111 111),Z2164,Z2164⟩,⟨(R Z3235 u64 64),(R Z7802 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4997 u15 15),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z5998,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2406,Z7128,Z2406,Z2406⟩,Z3500⟩,⟨⟨Z660,(R (R (R Z5165 u86 86) u109 109) u112 112),Z660,Z660⟩,⟨(R u32 Z1614 32),Z6330,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u117 Z2738 117),(R Z7410 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3792⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4246,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1004 68),(R (R Z5409 u60 60) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u104 Z1951 104),Z6736,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u57 Z2955 57),(R Z7656 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z250,(R (R (R Z4796 u60 60) u78 78) u124 124),Z250,Z250⟩,⟨(R u57 Z1242 57),(R Z5795 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2187,(R Z6967 u46 46),Z2187,Z2187⟩,Z3317⟩,⟨⟨(R Z491 u78 78),(R (R (R Z5032 u15 15) u109 109) u120 120),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1497,Z6094,Z1497,Z1497⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7172 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3591⟩,⟨⟨Z748,Z5194,Z748,Z748⟩,⟨Z1712,Z6410,Z1712,Z1712⟩,⟨(R u53 Z2756 53),Z7444,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3861⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4566,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1069 117),Z5558,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1998 u40 40),Z6783,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u121 Z3037 121),Z7692,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z322,(R Z4867 u78 78),Z322,Z322⟩,⟨Z1315,(R (R (R (R Z5832 u60 60) u109 109) u120 120) u124 124),Z1315,Z1315⟩,⟨(R Z2238 u111 111),(R (R Z7035 u64 64) u111 111),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3372⟩,⟨⟨(R u4 Z557 4),(R Z5063 u86 86),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1516 32),(R Z6168 u64 64),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2639,(R Z7277 u64 64),Z2639,Z2639⟩,Z3642⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R Z5274 u60 60) u124 124),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1765,Z6486,Z1765,Z1765⟩,⟨(R u53 Z2818 53),(R Z7479 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3886⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4706,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1151,(R (R (R Z5702 u60 60) u120 120) u124 124),Z1151,Z1151⟩,⟨(R (R (R u104 Z2082 104) u112 112) u120 120),Z6832,(R (R (R u104 Z2082 104) u112 112) u120 120),(R (R (R u104 Z2082 104) u112 112) u120 120)⟩,⟨Z3196,(R Z7740 u64 64),Z3196,Z3196⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R (R Z4898 u60 60) u78 78) u120 120) u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1340,(R (R Z5866 u60 60) u124 124),Z1340,Z1340⟩,⟨(R Z2292 u124 124),Z7085,(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3425⟩,⟨⟨Z599,(R (R Z5108 u86 86) u112 112),Z599,Z599⟩,⟨(R u27 Z1566 27),Z6238,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2714 u120 120) u124 124),(R Z7342 u64 64),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,Z3738⟩,⟨⟨Z905,(R (R Z5311 u60 60) u124 124),Z905,Z905⟩,⟨Z1818,Z6562,Z1818,Z1818⟩,⟨(R (R Z2885 u40 40) u64 64),(R Z7530 u64 64),(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩,(R (R (R Z4040 u60 60) u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4166 u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z970,(R (R Z5387 u60 60) u124 124),Z970,Z970⟩,⟨(R u53 Z1883 53),(R (R Z6698 u46 46) u64 64),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u121 Z2939 121),Z7634,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4758 u78 78) u86 86),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u32 Z1184 32),Z5760,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2173,(R Z6883 u64 64),Z2173,Z2173⟩,⟨Z3246,(R Z7826 u64 64),Z3246,Z3246⟩⟩,⟨⟨Z440,(R (R (R Z5009 u15 15) u60 60) u124 124),Z440,Z440⟩,⟨Z1470,(R Z6018 u111 111),Z1470,Z1470⟩,⟨Z2413,Z7135,Z2413,Z2413⟩,Z3528⟩,⟨⟨Z669,(R (R Z5171 u86 86) u109 109),Z669,Z669⟩,⟨(R u32 Z1623 32),(R Z6346 u64 64),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u117 Z2742 117),Z7424,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3806⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4275,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1012 68),(R Z5414 u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u104 Z1961 104),(R Z6747 u64 64),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u121 Z2979 121),(R Z7663 u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z277 u86 86),(R (R (R Z4823 u60 60) u78 78) u124 124),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u121 Z1268 121),Z5802,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2196,(R Z6978 u46 46),Z2196,Z2196⟩,Z3331⟩,⟨⟨Z523,(R (R (R (R Z5039 u15 15) u60 60) u112 112) u124 124),Z523,Z523⟩,⟨(R u32 Z1501 32),Z6106,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2582,(R Z7198 u46 46),Z2582,Z2582⟩,Z3596⟩,⟨⟨(R Z755 u111 111),Z5206,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1736,Z6430,Z1736,Z1736⟩,⟨(R u53 Z2761 53),Z7451,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3874⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4604,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1090,(R (R Z5568 u112 112) u120 120),Z1090,Z1090⟩,⟨(R u104 Z2007 104),Z6796,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7696 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z330,(R (R (R Z4873 u60 60) u78 78) u124 124),Z330,Z330⟩,⟨Z1322,(R (R (R Z5840 u60 60) u112 112) u124 124),Z1322,Z1322⟩,⟨Z2242,Z7053,Z2242,Z2242⟩,Z3382⟩,⟨⟨(R u4 Z564 4),(R (R (R Z5070 u60 60) u86 86) u124 124),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),Z6186,(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,⟨Z2658,(R Z7292 u64 64),Z2658,Z2658⟩,Z3651⟩,⟨⟨(R u65 Z840 65),Z5284,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1788,(R Z6492 u64 64),Z1788,Z1788⟩,⟨(R u53 Z2822 53),(R Z7484 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R Z3994 u78 78)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4726 u60 60) u124 124),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1160,Z5716,Z1160,Z1160⟩,⟨(R u57 Z2095 57),Z6839,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3200,(R Z7760 u111 111),Z3200,Z3200⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),(R (R (R Z4902 u60 60) u78 78) u124 124),(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨(R u27 Z1352 27),(R (R (R Z5870 u60 60) u120 120) u124 124),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨(R Z2318 u46 46),(R Z7106 u64 64),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3445⟩,⟨⟨Z637,(R Z5137 u86 86),Z637,Z637⟩,⟨Z1594,Z6274,Z1594,Z1594⟩,⟨(R (R Z2718 u120 120) u124 124),Z7353,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,Z3758⟩,⟨⟨(R Z915 u86 86),Z5338,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u4 Z1833 4),Z6610,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u57 Z2918 57),Z7568,(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z4060 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4190,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z980 4),(R (R Z5393 u109 109) u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1903 117),(R Z6710 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2943 121),Z7643,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z214 65),(R (R (R (R Z4765 u60 60) u78 78) u86 86) u124 124),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u32 Z1200 32),(R (R Z5776 u60 60) u124 124),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2177,(R Z6916 u64 64),Z2177,Z2177⟩,⟨(R Z3261 u111 111),(R (R Z7843 u46 46) u111 111),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z462,(R (R (R Z5018 u15 15) u60 60) u124 124),Z462,Z462⟩,⟨Z1476,Z6042,Z1476,Z1476⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z7151 u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3538⟩,⟨⟨Z733,(R (R (R Z5180 u60 60) u86 86) u124 124),Z733,Z733⟩,⟨(R (R u32 Z1632 32) u64 64),Z6362,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R u117 Z2747 117),(R Z7431 u111 111),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3828⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4304 u60 60) u124 124),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1023,Z5531,Z1023,Z1023⟩,⟨(R u104 Z1965 104),Z6767,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2999,(R Z7679 u111 111),Z2999,Z2999⟩⟩,⟨⟨Z291,(R Z4849 u78 78),Z291,Z291⟩,⟨(R u121 Z1280 121),(R (R (R Z5811 u60 60) u120 120) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2219,(R Z7000 u64 64),Z2219,Z2219⟩,Z3339⟩,⟨⟨Z541,(R (R (R Z5044 u15 15) u60 60) u124 124),Z541,Z541⟩,⟨Z1505,Z6126,Z1505,Z1505⟩,⟨Z2608,(R Z7234 u46 46),Z2608,Z2608⟩,Z3616⟩,⟨⟨(R u32 Z774 32),Z5234,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1749,Z6450,Z1749,Z1749⟩,⟨(R u117 Z2785 117),Z7459,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3878⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R (R Z4662 u60 60) u112 112) u124 124),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1100,(R (R Z5578 u60 60) u124 124),Z1100,Z1100⟩,⟨(R Z2029 u111 111),Z6818,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7715 u111 111),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R (R Z4880 u60 60) u78 78) u109 109) u124 124),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1330,(R (R (R Z5851 u60 60) u112 112) u124 124),Z1330,Z1330⟩,⟨(R Z2266 u60 60),(R Z7067 u64 64),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3390⟩,⟨⟨(R u68 Z580 68),(R Z5079 u86 86),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1553,Z6206,Z1553,Z1553⟩,⟨Z2663,Z7298,Z2663,Z2663⟩,Z3710⟩,⟨⟨(R u65 Z851 65),(R (R Z5294 u112 112) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1802,Z6514,Z1802,Z1802⟩,⟨(R u117 Z2846 117),Z7501,(R u117 Z2846 117),(R u117 Z2846 117)⟩,(R Z4016 u78 78)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4739 u15 15) u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1165,(R (R Z5722 u60 60) u124 124),Z1165,Z1165⟩,⟨(R u121 Z2123 121),(R Z6847 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3206,(R (R Z7765 u46 46) u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4913 u15 15) u86 86) u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1394,Z5962,Z1394,Z1394⟩,⟨Z2391,(R Z7114 u46 46),Z2391,Z2391⟩,Z3470⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z5153 u86 86) u120 120),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R (R Z1601 u91 91) u96 96),Z6294,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u53 Z2725 53),(R Z7361 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3762⟩,⟨⟨(R u27 Z928 27),(R (R Z5360 u60 60) u124 124),(R u27 Z928 27),(R u27 Z928 27)⟩,⟨(R u104 (R u68 Z1851 68) 104),(R Z6626 u64 64),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u57 Z2927 57),(R Z7577 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R (R Z4108 u15 15) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4238 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z989 4),(R (R Z5399 u112 112) u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1919 u109 109),Z6722,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z2951 57),(R Z7649 u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z228,(R Z4785 u78 78),Z228,Z228⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5786 u60 60) u124 124),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2183,(R Z6942 u46 46),Z2183,Z2183⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z7850 u46 46) u64 64) u111 111),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z482,(R Z5024 u15 15),Z482,Z482⟩,⟨Z1485,Z6066,Z1485,Z1485⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7167 u46 46) u111 111),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3566⟩,⟨⟨Z739,(R (R (R (R Z5187 u60 60) u86 86) u120 120) u124 124),Z739,Z739⟩,⟨(R u65 Z1692 65),Z6394,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2752 117),Z7436,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3832⟩⟩,⟨⟨⟨Z88,(R (R Z4411 u60 60) u124 124),Z88,Z88⟩,⟨(R u117 Z1062 117),Z5550,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1975,(R Z6775 u46 46),Z1975,Z1975⟩,⟨(R u57 Z3013 57),(R (R Z7684 u46 46) u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z310,(R Z4858 u78 78),Z310,Z310⟩,⟨Z1300,(R (R (R Z5819 u109 109) u112 112) u120 120),Z1300,Z1300⟩,⟨Z2230,(R Z7015 u64 64),Z2230,Z2230⟩,Z3353⟩,⟨⟨(R u4 Z548 4),(R (R (R Z5054 u15 15) u60 60) u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1512 32),Z6150,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2613,(R Z7247 u64 64),Z2613,Z2613⟩,Z3633⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z5263,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1761,Z6466,Z1761,Z1761⟩,⟨(R u53 Z2808 53),Z7466,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3882⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4682 u60 60) u124 124),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1134,(R (R Z5669 u60 60) u124 124),Z1134,Z1134⟩,⟨(R (R u104 Z2078 104) u112 112),(R Z6828 u64 64),(R (R u104 Z2078 104) u112 112),(R (R u104 Z2078 104) u112 112)⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z7729 u46 46) u64 64),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4888 u78 78) u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1336,(R Z5859 u120 120),Z1336,Z1336⟩,⟨Z2272,Z7077,Z2272,Z2272⟩,Z3417⟩,⟨⟨(R u68 Z587 68),(R Z5086 u86 86),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 (R u27 Z1558 27) 32),Z6226,(R u32 (R u27 Z1558 27) 32),(R u32 (R u27 Z1558 27) 32)⟩,⟨Z2670,Z7310,Z2670,Z2670⟩,Z3729⟩,⟨⟨Z879,(R (R Z5304 u60 60) u124 124),Z879,Z879⟩,⟨Z1814,Z6534,Z1814,Z1814⟩,⟨(R (R Z2880 u40 40) u64 64),(R Z7511 u64 64),(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩,(R Z4031 u78 78)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z4744 u15 15) u78 78) u112 112),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1173,(R (R (R Z5729 u60 60) u109 109) u124 124),Z1173,Z1173⟩,⟨Z2145,(R Z6862 u64 64),Z2145,Z2145⟩,⟨Z3211,(R Z7790 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4949 u15 15) u60 60) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5978,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R (R Z2400 u78 78) u112 112),Z7123,(R (R Z2400 u78 78) u112 112),(R (R Z2400 u78 78) u112 112)⟩,Z3489⟩,⟨⟨Z654,(R (R Z5158 u86 86) u112 112),Z654,Z654⟩,⟨(R u32 Z1608 32),Z6310,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u53 Z2732 53),(R (R Z7394 u46 46) u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3778⟩,⟨⟨Z947,(R (R Z5370 u60 60) u124 124),Z947,Z947⟩,⟨(R u68 Z1859 68),Z6646,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u121 Z2931 121),(R Z7601 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R Z4116 u15 15)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26194 ok26194)
