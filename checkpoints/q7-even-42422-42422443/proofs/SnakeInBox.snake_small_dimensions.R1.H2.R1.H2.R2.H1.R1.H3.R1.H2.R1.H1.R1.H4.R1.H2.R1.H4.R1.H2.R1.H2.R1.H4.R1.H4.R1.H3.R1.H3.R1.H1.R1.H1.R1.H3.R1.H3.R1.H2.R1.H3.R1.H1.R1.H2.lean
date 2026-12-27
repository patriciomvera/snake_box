import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s33919 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441003) (lf 90117) (lf 90117)) (node (lf 88859811084653856798556166) (lf 963869282075574300) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466154191170060422) (lf 1022421578413490188) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 974899) (lf 7674638246268285353998) (lf 974899) (lf 974899))) (node (node (lf 7379454317793767374980) (lf 138546786828293) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 103915460059277) (lf 9371729702649489375262) (lf 103915460059277) (lf 103915460059277)) (node (lf 114362766901390) (lf 1022413882771505178) (lf 114362766901390) (lf 114362766901390)) (node (lf 17248886969) (lf 1153018271696814102) (lf 17248886969) (lf 17248886969))) (node (node (lf 12013756563) (lf 1144013270325116980) (lf 12013756563) (lf 12013756563)) (node (lf 11363716797751741530148) (lf 7822257252446690033710) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 9076798002144061571270) (lf 124807321976894) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3260685) (lf 1153029268558086192) (lf 3260685) (lf 3260685))) (node (node (lf 4228112399) (lf 125351037239303) (lf 4228112399) (lf 4228112399)) (node (lf 8523341883) (lf 954865382027067450) (lf 8523341883) (lf 8523341883)) (node (lf 108203214782563847118798886) (lf 17181925598) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3506491))) (node (node (node (lf 1597573) (lf 3441021) (lf 1597573) (lf 1597573)) (node (lf 7046766629) (lf 139646432886812) (lf 7046766629) (lf 7046766629)) (node (lf 14027399365) (lf 1022413881966198798) (lf 14027399365) (lf 14027399365)) (node (lf 2056371) (lf 122060555796494) (lf 2056371) (lf 2056371))) (node (node (lf 1155085) (lf 86867861291015) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122169870) (lf 7896161313535881281566) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5839167571) (lf 1022421580024102948) (lf 5839167571) (lf 5839167571)) (node (lf 2056379) (lf 1153018271965249562) (lf 2056379) (lf 2056379))) (node (node (lf 118208171532435) (lf 954865384510095418) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339772698647) (lf 1144009971320225838) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564384981) (lf 1130522266477199422) (lf 14564384981) (lf 14564384981)) (node (lf 3293463) (lf 140752253812792) (lf 3293463) (lf 3293463))) (node (node (lf 999903581552459926) (lf 1135033558995271782) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 105015911243935) (lf 954875277631717452) (lf 105015911243935) (lf 105015911243935)) (node (lf 1908965) (lf 846766899294666764) (lf 1908965) (lf 1908965)) (lf 3375437))) (node (node (node (lf 1351813) (lf 94566925828124) (lf 1351813) (lf 1351813)) (node (lf 1400875) (lf 1135019264605519900) (lf 1400875) (lf 1400875)) (node (lf 1663115) (lf 124806918242324) (lf 1663115) (lf 1663115)) (node (lf 16980549861) (lf 828753594659684372) (lf 16980549861) (lf 16980549861))) (node (node (lf 96217938927759) (lf 94566926204972) (lf 96217938927759) (lf 96217938927759)) (node (lf 855780147877691534) (lf 9298194927933650157598) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12544308436063486623764) (lf 1022431475763118118) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1720444884832141374) (lf 1153018272636338212) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 5973155865) (lf 1135019265209892940) (lf 5973155865) (lf 5973155865)) (node (lf 11585104751532957909034) (lf 1135006070466150452) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 138553297895628) (lf 1022431477910601798) (lf 138553297895628) (lf 138553297895628)) (node (lf 3227943) (lf 17181671612) (lf 3227943) (lf 3227943))) (node (node (lf 11476967587) (lf 1035914782559158300) (lf 11476967587) (lf 11476967587)) (node (lf 13356277955) (lf 9371972926716181774420) (lf 13356277955) (lf 13356277955)) (node (lf 109412288176133264657432618) (lf 990896381021896716) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3211609))) (node (node (node (lf 79791760605869320014184452) (lf 117653515763717) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11745452171) (lf 126450683035676) (lf 11745452171) (lf 11745452171)) (node (lf 121509793800333) (lf 17181925396) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114783975) (lf 120959567183892) (lf 17114783975) (lf 17114783975))) (node (node (lf 401425) (lf 1026916381478387758) (lf 401425) (lf 401425)) (node (lf 3959857203) (lf 963864884700430380) (lf 3959857203) (lf 3959857203)) (node (lf 12618104419557713788950) (lf 1044959919931719728) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3195139) (lf 120958896881702) (lf 3195139) (lf 3195139))) (node (node (lf 86871821664394) (lf 1026938371710943318) (lf 86871821664394) (lf 86871821664394)) (node (lf 9224227824150619963546) (lf 117654187327542) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1859747) (lf 124809469689944) (lf 1859747) (lf 1859747)) (node (lf 3375413) (lf 122060556337232) (lf 3375413) (lf 3375413))) (node (node (lf 125905692565667) (lf 810743593928343580) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377182403) (lf 1035953265466703968) (lf 125908377182403) (lf 125908377182403)) (node (lf 17248886993) (lf 6789077437138304417806) (lf 17248886993) (lf 17248886993)) (lf 3375461)))) (node (node (node (node (lf 155655) (lf 3482023) (lf 155655) (lf 155655)) (node (lf 783718705347707014) (lf 1035926877187244060) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5973286983) (lf 1022435872064864268) (lf 5973286983) (lf 5973286983)) (node (lf 111830139851395718072385586) (lf 999900281875922958) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2885787659) (lf 139646432673797) (lf 2885787659) (lf 2885787659)) (node (lf 103915460010125) (lf 837756396002263070) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712209) (lf 1022425977399590938) (lf 1712209) (lf 1712209)) (node (lf 1153056760913526968) (lf 120958896750614) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 29139004497941) (lf 116557158711350) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973740197) (lf 918829987938271278) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061472918) (lf 124808529936464) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3260687) (lf 122060556075056) (lf 3260687) (lf 3260687))) (node (node (lf 87421577519247) (lf 138547525812320) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228243487) (lf 963872581281824826) (lf 4228243487) (lf 4228243487)) (node (lf 135805189808295) (lf 990869992742436876) (lf 135805189808295) (lf 135805189808295)) (lf 3408193))) (node (node (node (lf 1335435) (lf 3359103) (lf 1335435) (lf 1335435)) (node (lf 89464347826477860678582308) (lf 102260621656092) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 15638077641) (lf 1022424877082640398) (lf 15638077641) (lf 15638077641)) (node (lf 9224480056518695862450) (lf 972859988789870612) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 81000834017453136398098436) (lf 1035914784774340638) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 97318524510351) (lf 9298113863140357341214) (lf 97318524510351) (lf 97318524510351)) (node (lf 6107586579) (lf 1022435873675477028) (lf 6107586579) (lf 6107586579)) (node (lf 208915598884980) (lf 936852086921494554) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 963857191877664902) (lf 1026922978548154426) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 93696104730989123407855638) (lf 1144013269854765108) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564368537) (lf 1130531062570352702) (lf 14564368537) (lf 14564368537)) (node (lf 3244315) (lf 120959433932868) (lf 3244315) (lf 3244315))) (node (node (lf 253981) (lf 1144052852877934716) (lf 253981) (lf 253981)) (node (lf 105015844126878) (lf 1135019264605683788) (lf 105015844126878) (lf 105015844126878)) (node (lf 1908905) (lf 6789149493632830849036) (lf 1908905) (lf 1908905)) (lf 3244369))) (node (node (node (lf 188423) (lf 95666571690012) (lf 188423) (lf 188423)) (node (lf 3020251147) (lf 116554675683356) (lf 3020251147) (lf 3020251147)) (node (lf 12249124497688531386436) (lf 138001460477972) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16443547829) (lf 140749299908628) (lf 16443547829) (lf 16443547829))) (node (node (lf 10671480971) (lf 1135001673023848492) (lf 10671480971) (lf 10671480971)) (node (lf 3288702993) (lf 810742497369554988) (lf 3288702993) (lf 3288702993)) (node (lf 121510330785989) (lf 1044959919260631078) (lf 121510330785989) (lf 121510330785989)) (node (lf 141304358953151) (lf 140750106165284) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 118759605084310) (lf 116557292978260) (lf 118759605084310) (lf 118759605084310)) (node (lf 94905178124557991190806554) (lf 9371981916323250487348) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 140202699579551) (lf 138003609075782) (lf 140202699579551) (lf 140202699579551)) (node (lf 3375405) (lf 990906279982137406) (lf 3375405) (lf 3375405))) (node (node (lf 8338730055520019054755) (lf 810742494416699420) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161633475) (lf 1026938369496318038) (lf 14161633475) (lf 14161633475)) (node (lf 2056363) (lf 1153029266142167052) (lf 2056363) (lf 2056363)) (lf 3342681))) (node (node (node (lf 1384583) (lf 8926216220) (lf 1384583) (lf 1384583)) (node (lf 1417261) (lf 126450683084828) (lf 1417261) (lf 1417261)) (node (lf 990904631520952460) (lf 1130507970141470742) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17249001689) (lf 140751984590868) (lf 17249001689) (lf 17249001689))) (node (node (lf 14026940559) (lf 1144009971924451374) (lf 14026940559) (lf 14026940559)) (node (lf 3691405347) (lf 1026915279752134700) (lf 3691405347) (lf 3691405347)) (node (lf 119311441748167) (lf 140754334122032) (lf 119311441748167) (lf 119311441748167)) (node (lf 3514795) (lf 1153025969352065062) (lf 3514795) (lf 3514795))) (node (node (lf 837756402512576650) (lf 8926265434) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 139100906021045) (lf 125351037239350) (lf 139100906021045) (lf 139100906021045)) (node (lf 57731139018789) (lf 140752723837016) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359031) (lf 1044956074325377112) (lf 3359031) (lf 3359031))) (node (node (lf 125906229502117) (lf 954858784151683100) (lf 125906229502117) (lf 125906229502117)) (node (lf 7822338331541218279556) (lf 1144040757645852768) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 17181769936) (lf 999881590177972238) (lf 17181769936) (lf 17181769936)) (lf 3539301)))) (node (node (node (node (lf 548875) (lf 3539315) (lf 548875) (lf 548875)) (node (lf 1035923583015338118) (lf 112155286749212) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7047028805) (lf 1044959917515800588) (lf 7047028805) (lf 7047028805)) (node (lf 2007251) (lf 990896381156114446) (lf 2007251) (lf 2007251))) (node (node (lf 11476770955) (lf 774706006252159006) (lf 11476770955) (lf 11476770955)) (node (lf 846771849111306380) (lf 837756398552432670) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12396644407632368042000) (lf 138003474497562) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1153055660596461752) (lf 999907978994302998) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 83418980840614172431630340) (lf 125353251864630) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857885867424759972) (lf 9371900848231422787630) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287348809) (lf 16846143676) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195157) (lf 120958897029176) (lf 3195157) (lf 3195157))) (node (node (lf 122606218076303) (lf 139647037456480) (lf 122606218076303) (lf 122606218076303)) (node (lf 34638576148511) (lf 1144016568389943354) (lf 34638576148511) (lf 34638576148511)) (node (lf 1908841) (lf 122055186087948) (lf 1908841) (lf 1908841)) (lf 3195205))) (node (node (node (lf 1597603) (lf 3473791) (lf 1597603) (lf 1597603)) (node (lf 15637749927) (lf 1135009369000722460) (lf 15637749927) (lf 15637749927)) (node (lf 6107537483) (lf 124809334865934) (lf 6107537483) (lf 6107537483)) (node (lf 8389566517) (lf 120956614033428) (lf 8389566517) (lf 8389566517))) (node (node (lf 918813498284261508) (lf 1144001175831429150) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105015105904807) (lf 86867861782558) (lf 105015105904807) (lf 105015105904807)) (node (lf 14430134467) (lf 140754334023716) (lf 14430134467) (lf 14430134467)) (node (lf 139104664395965) (lf 990896381961420826) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 204823) (lf 1144016568860000314) (lf 204823) (lf 204823)) (node (lf 31339772813353) (lf 918833286473154612) (lf 31339772813353) (lf 31339772813353)) (node (lf 1558312547386998810) (lf 1022431477776384068) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3211553) (lf 120960239239248) (lf 3211553) (lf 3211553))) (node (node (lf 237585) (lf 86865042718748) (lf 237585) (lf 237585)) (node (lf 139650795946142) (lf 963886874932985940) (lf 139650795946142) (lf 139650795946142)) (node (lf 892971) (lf 1153018271025725452) (lf 892971) (lf 892971)) (lf 3424597))) (node (node (node (lf 1237127) (lf 98965106622492) (lf 1237127) (lf 1237127)) (node (lf 3959775267) (lf 117653784674332) (lf 3959775267) (lf 3959775267)) (node (lf 121510062301387) (lf 124809065988116) (lf 121510062301387) (lf 121510062301387)) (node (lf 8523800663) (lf 104466221613076) (lf 8523800663) (lf 8523800663))) (node (node (lf 1187857) (lf 837765197128482862) (lf 1187857) (lf 1187857)) (node (lf 11879702701) (lf 1144008871808253996) (lf 11879702701) (lf 11879702701)) (node (lf 990910679573217476) (lf 124807187660848) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1153061709118619838) (lf 140752387866660) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 50031738724379) (lf 1035944471454072916) (lf 50031738724379) (lf 50031738724379)) (node (lf 103916399648939) (lf 102261024309302) (lf 103916399648939) (lf 103916399648939)) (node (lf 193520556769360) (lf 1022435876628267088) (lf 193520556769360) (lf 193520556769360)) (node (lf 3522861) (lf 999917877283455038) (lf 3522861) (lf 3522861))) (node (node (lf 55528894308389) (lf 954857684640038940) (lf 55528894308389) (lf 55528894308389)) (node (lf 46734412161093) (lf 9298185951520720978006) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693645) (lf 122060555780108) (lf 7315693645) (lf 7315693645)) (lf 3473755))) (node (node (node (lf 1384581) (lf 6442680327) (lf 1384581) (lf 1384581)) (node (lf 11068532859376786292772) (lf 1135032458745249820) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14966988999) (lf 1022435872735952918) (lf 14966988999) (lf 14966988999)) (node (lf 16577667257) (lf 17181687828) (lf 16577667257) (lf 16577667257))) (node (node (lf 936845489248256140) (lf 918833288956182580) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 12550840499) (lf 9371981911925203976236) (lf 12550840499) (lf 12550840499)) (node (lf 122610110881943) (lf 1022424879901212728) (lf 122610110881943) (lf 122610110881943)) (node (lf 3211529) (lf 999900284157624368) (lf 3211529) (lf 3211529))) (node (node (lf 1946329101) (lf 125353386082394) (lf 1946329101) (lf 1946329101)) (node (lf 1135011022429913260) (lf 1135032458745249846) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 107598678076771388835266596) (lf 127558584336488) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3522871)) (node (node (lf 8412526040113556504708) (lf 1026916379263352860) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172896167501956) (lf 9372081023002843512934) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 140753059315888) (lf 990876589946519566) (lf 140753059315888) (lf 140753059315888)) (lf 3457383)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825541159) (lf 6442893340) (lf 3825541159) (lf 3825541159)) (node (lf 13490512069) (lf 1022399588314824718) (lf 13490512069) (lf 13490512069)) (node (lf 2023635) (lf 1153030365788028942) (lf 2023635) (lf 2023635))) (node (node (lf 13624270987) (lf 837756401035460638) (lf 13624270987) (lf 13624270987)) (node (lf 26941189316623) (lf 918821191845249054) (lf 26941189316623) (lf 26941189316623)) (node (lf 1712273) (lf 1022408385884373028) (lf 1712273) (lf 1712273)) (node (lf 1007707) (lf 140752253534230) (lf 1007707) (lf 1007707))) (node (node (lf 84022336846697872777953286) (lf 138547525812278) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1098981675520925860) (lf 1135002771931217966) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 12691760790363645214744) (lf 1022424880303865918) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3162391) (lf 999903583229427768) (lf 3162391) (lf 3162391))) (node (node (lf 122608365592727) (lf 1144039658604183652) (lf 122608365592727) (lf 122608365592727)) (node (lf 34638307647519) (lf 1144016568389992506) (lf 34638307647519) (lf 34638307647519)) (node (lf 15638257893) (lf 7010456379322219577356) (lf 15638257893) (lf 15638257893)) (lf 3162439))) (node (node (node (lf 172037) (lf 98964972404743) (lf 172037) (lf 172037)) (node (lf 12416589993) (lf 112156226453532) (lf 12416589993) (lf 12416589993)) (node (lf 1679563) (lf 140754333843470) (lf 1679563) (lf 1679563)) (node (lf 2072821) (lf 103365099159572) (lf 2072821) (lf 2072821))) (node (node (lf 1171471) (lf 837764097616855084) (lf 1171471) (lf 1171471)) (node (lf 855780697969082534) (lf 1035914782559698974) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 46734814781461) (lf 1022421580158320678) (lf 46734814781461) (lf 46734814781461)) (node (lf 1139548161054572732) (lf 140752387784730) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 3825410069) (lf 112159246516300) (lf 3825410069) (lf 3825410069)) (node (lf 12416622761) (lf 963869282746941492) (lf 12416622761) (lf 12416622761)) (node (lf 138553297895628) (lf 138003609059396) (lf 138553297895628) (lf 138553297895628)) (node (lf 3178789) (lf 122060287737944) (lf 3178789) (lf 3178789))) (node (node (lf 10625756948515482959888) (lf 963857187447488540) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 466993) (lf 1035944469373648980) (lf 466993) (lf 466993)) (node (lf 909355) (lf 855787292689154060) (lf 909355) (lf 909355)) (lf 3424599))) (node (node (node (lf 204817) (lf 102263641554972) (lf 204817) (lf 204817)) (node (lf 12550774955) (lf 1135024762163740700) (lf 12550774955) (lf 12550774955)) (node (lf 121509793849485) (lf 15235530772) (lf 121509793849485) (lf 121509793849485)) (node (lf 7986667575) (lf 14899707924) (lf 7986667575) (lf 7986667575))) (node (node (lf 5435957263) (lf 963865986829303854) (lf 5435957263) (lf 5435957263)) (node (lf 11879686289) (lf 954857685043019820) (lf 11879686289) (lf 11879686289)) (node (lf 1098999269854716100) (lf 1022431476434206768) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 17249067261) (lf 7231952430489609371686) (lf 17249067261) (lf 17249067261))) (node (node (lf 85232590831888008332066826) (lf 1144030862041055239) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911276699) (lf 112156629106742) (lf 105015911276699) (lf 105015911276699)) (node (lf 811043) (lf 1044959922079203408) (lf 811043) (lf 811043)) (node (lf 3522863) (lf 1153049060707205182) (lf 3522863) (lf 3522863))) (node (node (lf 88255274414891845003001860) (lf 1026915279751708700) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926090784102505085681668) (lf 126450683084890) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315497005) (lf 120955808677902) (lf 7315497005) (lf 7315497005)) (lf 3375457))) (node (node (node (lf 1646737) (lf 125351036682247) (lf 1646737) (lf 1646737)) (node (lf 103915728511147) (lf 1144052852273938460) (lf 103915728511147) (lf 103915728511147)) (node (lf 13624729743) (lf 1044959918186889238) (lf 13624729743) (lf 13624729743)) (node (lf 16443580633) (lf 999883789738131478) (lf 16443580633) (lf 16443580633))) (node (node (lf 1812127763) (lf 1026919677798285319) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 837765192095285294) (lf 12550824083) (lf 12550824083)) (node (lf 135804653068487) (lf 138003608961080) (lf 135804653068487) (lf 135804653068487)) (node (lf 3326217) (lf 140750106263600) (lf 3326217) (lf 3326217))) (node (node (lf 2080595983) (lf 138547525812314) (lf 2080595983) (lf 2080595983)) (node (lf 1564735) (lf 1144052852273938486) (lf 1564735) (lf 1564735)) (node (lf 1099004218327990436) (lf 17181925596) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3359035)) (node (node (lf 56628003282983) (lf 98959670804508) (lf 56628003282983) (lf 56628003282983)) (node (lf 12027736550504451858438) (lf 1022401787203895308) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 958515) (lf 1153011674090078222) (lf 958515) (lf 958515)) (lf 3228009))))) (node (node (node (node (node (lf 155653) (lf 3457387) (lf 155653) (lf 155653)) (node (lf 88859811120682653817520134) (lf 98962086723612) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1646665) (lf 1022424876948422668) (lf 1646665) (lf 1646665)) (node (lf 811091) (lf 990888684574605326) (lf 811091) (lf 811091))) (node (node (lf 1138699) (lf 138547391594524) (lf 1138699) (lf 1138699)) (node (lf 103915728511141) (lf 6862999530218191224862) (lf 103915728511141) (lf 103915728511141)) (node (lf 122059750981774) (lf 1022418280818081818) (lf 122059750981774) (lf 122059750981774)) (node (lf 17248755897) (lf 7010591492808599076886) (lf 17248755897) (lf 17248755897))) (node (node (lf 14161240211) (lf 1144013270459334708) (lf 14161240211) (lf 14161240211)) (node (lf 11363716797751741530132) (lf 837765194645454894) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 8191327264458147414166) (lf 138001461510206) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3162383) (lf 1153030368069730352) (lf 3162383) (lf 3162383))) (node (node (lf 17044242358287) (lf 125353386082400) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228309039) (lf 8412670162993851039802) (lf 4228309039) (lf 4228309039)) (node (lf 108203214782563297027211302) (lf 140753059471464) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3522875))) (node (node (node (lf 1138823) (lf 3473789) (lf 1138823) (lf 1138823)) (node (lf 3825606697) (lf 918836583665713180) (lf 3825606697) (lf 3825606697)) (node (lf 14564270277) (lf 1022418280012775438) (lf 14564270277) (lf 14564270277)) (node (lf 1859795) (lf 140752253468686) (lf 1859795) (lf 1859795))) (node (node (lf 42334217805837) (lf 86870479077406) (lf 42334217805837) (lf 42334217805837)) (node (lf 91277957943850287122137102) (lf 954849988461625374) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6107603027) (lf 1022424878559035428) (lf 6107603027) (lf 6107603027)) (node (lf 2072701) (lf 846777895350632474) (lf 2072701) (lf 2072701))) (node (node (lf 711652314142883974) (lf 102263507599418) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 34638307581975) (lf 9371972905825460846638) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384969) (lf 124809335259198) (lf 14564384969) (lf 14564384969)) (node (lf 3326231) (lf 140752388030520) (lf 3326231) (lf 3326231))) (node (node (lf 999903581552459918) (lf 1144040758115811430) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 140200551866543) (lf 9371900864724097204300) (lf 140200551866543) (lf 140200551866543)) (node (lf 15638241481) (lf 999889286625263628) (lf 15638241481) (lf 15638241481)) (lf 3440973))) (node (node (node (lf 1613957) (lf 94560953008135) (lf 1613957) (lf 1613957)) (node (lf 3154485291) (lf 1144026463994478620) (lf 3154485291) (lf 3154485291)) (node (lf 1679437) (lf 12617277460) (lf 1679437) (lf 1679437)) (node (lf 16980549845) (lf 120957419438100) (lf 16980549845) (lf 16980549845))) (node (node (lf 10671497359) (lf 94566926254124) (lf 10671497359) (lf 10671497359)) (node (lf 1450033) (lf 9371981904228622581790) (lf 1450033) (lf 1450033)) (node (lf 12544308434414017740820) (lf 1022435873809694758) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1720444884832075838) (lf 7231952429390097743908) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 12416393367) (lf 1135019265344110668) (lf 12416393367) (lf 12416393367)) (node (lf 11585104751532957909018) (lf 1144013269855109172) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 138553297895628) (lf 1022435875957178438) (lf 138553297895628) (lf 138553297895628)) (node (lf 3260711) (lf 17181687996) (lf 3260711) (lf 3260711))) (node (node (lf 12013838499) (lf 1134993975837704220) (lf 12013838499) (lf 12013838499)) (node (lf 13624713411) (lf 9371981933915436531796) (lf 13624713411) (lf 13624713411)) (node (lf 1859787) (lf 999903580276637708) (lf 1859787) (lf 1859787)) (lf 3227993))) (node (node (node (lf 1106053) (lf 117656670355484) (lf 1106053) (lf 1106053)) (node (lf 12550758563) (lf 138546787336220) (lf 12550758563) (lf 12550758563)) (node (lf 990906280989769924) (lf 1022401787874983958) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 17114783959) (lf 120960238354452) (lf 17114783959) (lf 17114783959))) (node (node (lf 663569) (lf 1035923580733145134) (lf 663569) (lf 663569)) (node (lf 3557187619) (lf 8412679162496524402732) (lf 3557187619) (lf 3557187619)) (node (lf 103367511405016791359471638) (lf 140749300326448) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3260675) (lf 140750106181670) (lf 3260675) (lf 3260675))) (node (node (lf 102265185853586) (lf 1035945570965700694) (lf 102265185853586) (lf 102265185853586)) (node (lf 9224218816401005428890) (lf 1035945568885194806) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1876069) (lf 138003609223256) (lf 1876069) (lf 1876069)) (node (lf 3424565) (lf 1044956073788506192) (lf 3424565) (lf 3424565))) (node (node (lf 125906229436579) (lf 95661135872028) (lf 125906229436579) (lf 125906229436579)) (node (lf 117111747322053) (lf 1135032458745249888) (lf 117111747322053) (lf 117111747322053)) (node (lf 17248886961) (lf 7010438366023221690382) (lf 17248886961) (lf 17248886961)) (lf 3424613)))) (node (node (node (node (lf 548871) (lf 3359091) (lf 548871) (lf 548871)) (node (lf 8486285992611741450374) (lf 1135006070465789980) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047028807) (lf 124809334849548) (lf 7047028807) (lf 7047028807)) (node (lf 2023669) (lf 1153022669206519822) (lf 2023669) (lf 2023669))) (node (node (lf 1812062219) (lf 139646903238684) (lf 1812062219) (lf 1812062219)) (node (lf 846773498580123812) (lf 86867458834462) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 12396644407632368042000) (lf 1022431474957811738) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1153056760913395896) (lf 140750106050582) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 46732801187861) (lf 117656670355510) (lf 46732801187861) (lf 46732801187861)) (node (lf 103915996995749) (lf 954858784554647598) (lf 103915996995749) (lf 103915996995749)) (node (lf 9076798001593970114710) (lf 124809066807384) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293455) (lf 140752253747248) (lf 3293455) (lf 3293455))) (node (node (lf 105014032031895) (lf 139646433230853) (lf 105014032031895) (lf 105014032031895)) (node (lf 8523341871) (lf 9298122885732774887482) (lf 8523341871) (lf 8523341871)) (node (lf 1108013067185963206) (lf 103363488415756) (lf 1108013067185963206) (lf 1108013067185963206)) (lf 3522881))) (node (node (node (lf 1597579) (lf 3383707) (lf 1597579) (lf 1597579)) (node (lf 11342766245) (lf 102261024309276) (lf 11342766245) (lf 11342766245)) (node (lf 15638143177) (lf 1022425976594284558) (lf 15638143177) (lf 15638143177)) (node (lf 2007157) (lf 120956345565204) (lf 2007157) (lf 2007157))) (node (node (lf 112711552835723) (lf 1134993976442454046) (lf 112711552835723) (lf 112711552835723)) (node (lf 105015240155303) (lf 9371900839435329765406) (lf 105015240155303) (lf 105015240155303)) (node (lf 14430150867) (lf 124809335046180) (lf 14430150867) (lf 14430150867)) (node (lf 208915598884972) (lf 972880883940524058) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 963857191810515078) (lf 1035930177802911802) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 93696104730988573316399126) (lf 837768493180338228) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 977398781112287384) (lf 140752723623998) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3277083) (lf 140750643232836) (lf 3277083) (lf 3277083))) (node (node (lf 6509813789) (lf 774706000279355420) (lf 6509813789) (lf 6509813789)) (node (lf 139650796044462) (lf 1144026463994642508) (lf 139650796044462) (lf 139650796044462)) (node (lf 909421) (lf 990883186882166796) (lf 909421) (lf 909421)) (lf 3260753))) (node (node (node (lf 319495) (lf 98959536390149) (lf 319495) (lf 319495)) (node (lf 3154468899) (lf 1035944469373550620) (lf 3154468899) (lf 3154468899)) (node (lf 12249124497688531386380) (lf 124807723646996) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16443416757) (lf 103366441500692) (lf 16443416757) (lf 16443416757))) (node (node (lf 11745222795) (lf 1144008872278605868) (lf 11745222795) (lf 11745222795)) (node (lf 11215841098488869093392) (lf 9371756731943835041836) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 121510599237829) (lf 140752723427366) (lf 121510599237829) (lf 121510599237829)) (node (lf 141304358756543) (lf 999903581887250468) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1269787) (lf 116557293027412) (lf 1269787) (lf 1269787)) (node (lf 105016045559987) (lf 9372080995515052818484) (lf 105016045559987) (lf 105016045559987)) (node (lf 17114587295) (lf 1044959921408114758) (lf 17114587295) (lf 17114587295)) (node (lf 3391789) (lf 999913479236878398) (lf 3391789) (lf 3391789))) (node (node (lf 1351717) (lf 94561624227868) (lf 1351717) (lf 1351717)) (node (lf 8338874188302428700867) (lf 1035945568885276758) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1663147) (lf 990900779068473356) (lf 1663147) (lf 1663147)) (lf 3359067))) (node (node (node (lf 1646727) (lf 9060433948) (lf 1646727) (lf 1646727)) (node (lf 24741897609229) (lf 138546787385372) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027415751) (lf 1022424877619511318) (lf 14027415751) (lf 14027415751)) (node (lf 17249001657) (lf 14899970068) (lf 17249001657) (lf 17249001657))) (node (node (lf 11879456909) (lf 98964972421172) (lf 11879456909) (lf 11879456909)) (node (lf 3691405331) (lf 1135001672419639340) (lf 3691405331) (lf 3691405331)) (node (lf 119311441748119) (lf 124807187726392) (lf 119311441748119) (lf 119311441748119)) (node (lf 3547567) (lf 1153029267886997542) (lf 3547567) (lf 3547567))) (node (node (lf 1946378261) (lf 9060483162) (lf 1946378261) (lf 1946378261)) (node (lf 139100906021037) (lf 126450683084854) (lf 139100906021037) (lf 139100906021037)) (node (lf 64328208785445) (lf 140754334449752) (lf 64328208785445) (lf 64328208785445)) (node (lf 3408183) (lf 140752388292696) (lf 3408183) (lf 3408183))) (node (node (lf 6641602578041397330052) (lf 963865983540641820) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8412634141899923931268) (lf 1144052852273938528) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17181769904) (lf 1153003977508569102) (lf 17181769904) (lf 17181769904)) (lf 3359079)))) (node (node (node (node (lf 286739) (lf 3252619) (lf 286739) (lf 286739)) (node (lf 1384489) (lf 116553870131228) (lf 1384489) (lf 1384489)) (node (lf 5973352521) (lf 140752723214348) (lf 5973352521) (lf 5973352521)) (node (lf 2007219) (lf 999903580410855438) (lf 2007219) (lf 2007219))) (node (node (lf 13624254603) (lf 783713205506916382) (lf 13624254603) (lf 13624254603)) (node (lf 846773498580074636) (lf 9297996769550045495326) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1712333) (lf 138003608715290) (lf 1712333) (lf 1712333)) (node (lf 2056315) (lf 1153035863883120662) (lf 2056315) (lf 2056315))) (node (node (lf 83418980840616371656237060) (lf 126452763508790) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1098981675520925874) (lf 963865984212058158) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 53332287332425) (lf 127558584074344) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227925) (lf 122058408656952) (lf 3227925) (lf 3227925))) (node (node (lf 122608365592731) (lf 1035953267547095140) (lf 122608365592731) (lf 122608365592731)) (node (lf 69823216705591) (lf 1026922976333529146) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731273498665) (lf 140746883760140) (lf 57731273498665) (lf 57731273498665)) (lf 3227973))) (node (node (node (lf 7158066364012550996100) (lf 3506559) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879653541) (lf 1144016568389681180) (lf 11879653541) (lf 11879653541)) (node (lf 5167996939) (lf 138003474399246) (lf 5167996939) (lf 5167996939)) (node (lf 7852564565) (lf 122056125661204) (lf 7852564565) (lf 7852564565))) (node (node (lf 7527046280383705464964) (lf 783720902088310828) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 96218744414351) (lf 1134993975838195742) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430134419) (lf 1022413883576811558) (lf 14430134419) (lf 14430134419)) (node (lf 1153060609606975708) (lf 999903581216161818) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 3825410071) (lf 954875280114745420) (lf 3825410071) (lf 3825410071)) (node (lf 3825655849) (lf 9371864822732938641460) (lf 3825655849) (lf 3825655849)) (node (lf 12765696388194831515674) (lf 1022435875822960708) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3244321) (lf 122059750867024) (lf 3244321) (lf 3244321))) (node (node (lf 794653) (lf 837756396002066460) (lf 794653) (lf 794653)) (node (lf 4228325425) (lf 116554675732564) (lf 4228325425) (lf 4228325425)) (node (lf 909411) (lf 990893082486964236) (lf 909411) (lf 909411)) (lf 3473749))) (node (node (node (lf 1368199) (lf 8925921308) (lf 1368199) (lf 1368199)) (node (lf 3959775243) (lf 117654187327516) (lf 3959775243) (lf 3959775243)) (node (lf 114912724082829) (lf 14764761108) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523800631) (lf 114361826410516) (lf 8523800631) (lf 8523800631))) (node (node (lf 1140973581) (lf 918829990421299246) (lf 1140973581) (lf 1140973581)) (node (lf 11879702697) (lf 7822257251347178405932) (lf 11879702697) (lf 11879702697)) (node (lf 1098999269854716114) (lf 1022421580829409328) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1153061709118423230) (lf 990888686185218086) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 50031738740763) (lf 1135023663256404052) (lf 50031738740763) (lf 50031738740763)) (node (lf 103916399648923) (lf 1026922976333217846) (lf 103916399648923) (lf 103916399648923)) (node (lf 1859683) (lf 124809335406672) (lf 1859683) (lf 1859683)) (node (lf 3359023) (lf 1153040264614051902) (lf 3359023) (lf 3359023))) (node (node (lf 55528894341157) (lf 963864884028997660) (lf 55528894341157) (lf 55528894341157)) (node (lf 55530505183301) (lf 9371981935014948159574) (lf 55530505183301) (lf 55530505183301)) (node (lf 7315693613) (lf 1044956069225103372) (lf 7315693613) (lf 7315693613)) (lf 3490139))) (node (node (node (lf 1646725) (lf 9060483100) (lf 1646725) (lf 1646725)) (node (lf 11068532859376786292748) (lf 1144039658134208540) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14027382927) (lf 124809334931478) (lf 14027382927) (lf 14027382927)) (node (lf 17248985321) (lf 6789095455934860443670) (lf 17248985321) (lf 17248985321))) (node (node (lf 1204243) (lf 954862085975212084) (lf 1204243) (lf 1204243)) (node (lf 12148170915) (lf 9372080991117006307372) (lf 12148170915) (lf 12148170915)) (node (lf 119311441649815) (lf 1022431476971077688) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227913) (lf 1153022671488221232) (lf 3227913) (lf 3227913))) (node (node (lf 1279038238836817932) (lf 126452763508826) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 138551150198964) (lf 1144039658134208566) (lf 138551150198964) (lf 138551150198964)) (node (lf 134705812644005) (lf 138004280344680) (lf 134705812644005) (lf 134705812644005)) (lf 3178809)) (node (node (lf 8412526040113757855876) (lf 1035923578652311580) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1630279) (lf 124809066274904) (lf 1630279) (lf 1630279)) (node (lf 974965) (lf 999883789201260558) (lf 974965) (lf 974965)) (lf 3539303)))) (node (node (node (node (lf 1138821) (lf 3375485) (lf 1138821) (lf 1138821)) (node (lf 7046766631) (lf 125351036895260) (lf 7046766631) (lf 7046766631)) (node (lf 14027399367) (lf 1022401787338113038) (lf 14027399367) (lf 14027399367)) (node (lf 2023603) (lf 990906276760911886) (lf 2023603) (lf 2023603))) (node (node (lf 11476885643) (lf 918821194462494750) (lf 11476885643) (lf 11476885643)) (node (lf 34637904994319) (lf 8486421095098641645598) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027432137) (lf 1022418281489170468) (lf 14027432137) (lf 14027432137)) (node (lf 1007675) (lf 140752387751958) (lf 1007675) (lf 1007675))) (node (node (lf 84023517438318590189256710) (lf 139646903238710) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 31339772796967) (lf 1026916379263762478) (lf 31339772796967) (lf 31339772796967)) (node (lf 12691792317210438467608) (lf 1130512370872401982) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3211543) (lf 1153025970560024632) (lf 3211543) (lf 3211543))) (node (node (lf 122608365592719) (lf 1144039658134208519) (lf 122608365592719) (lf 122608365592719)) (node (lf 69823216672815) (lf 9298185936127558189114) (lf 69823216672815) (lf 69823216672815)) (node (lf 15638257893) (lf 990876589812301836) (lf 15638257893) (lf 15638257893)) (lf 3211591))) (node (node (node (lf 303109) (lf 86870344319004) (lf 303109) (lf 303109)) (node (lf 15637815465) (lf 112156629106716) (lf 15637815465) (lf 15637815465)) (node (lf 13758980291) (lf 124804904730644) (lf 13758980291) (lf 13758980291)) (node (lf 2007269) (lf 120957285203988) (lf 2007269) (lf 2007269))) (node (node (lf 81604190059559036492267526) (lf 918828890909671468) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 792729753094504590) (lf 1134993975838244894) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 48933972254741) (lf 1130507971215212582) (lf 48933972254741) (lf 48933972254741)) (node (lf 2089087) (lf 6789149506826970382372) (lf 2089087) (lf 2089087))) (node (node (lf 5972893717) (lf 1026932874152804428) (lf 5972893717) (lf 5972893717)) (node (lf 12416622745) (lf 9371909858729212428340) (lf 12416622745) (lf 12416622745)) (node (lf 14832795852) (lf 1044959921273897028) (lf 14832795852) (lf 14832795852)) (node (lf 3195173) (lf 140751985410136) (lf 3195173) (lf 3195173))) (node (node (lf 1335331) (lf 86867458637852) (lf 1335331) (lf 1335331)) (node (lf 175926021652528) (lf 1135023662652194900) (lf 175926021652528) (lf 175926021652528)) (node (lf 811083) (lf 120958896668684) (lf 811083) (lf 811083)) (lf 3473751))) (node (node (node (lf 335889) (lf 112159112134684) (lf 335889) (lf 335889)) (node (lf 11611234443) (lf 1144031961552699420) (lf 11611234443) (lf 11611234443)) (node (lf 121510062301381) (lf 16846143508) (lf 121510062301381) (lf 121510062301381)) (node (lf 2089207) (lf 17181409300) (lf 2089207) (lf 2089207))) (node (node (lf 139277) (lf 95666572050478) (lf 139277) (lf 139277)) (node (lf 797232803100295312) (lf 954857685445673004) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1761367) (lf 1022435874480783408) (lf 1761367) (lf 1761367)) (node (lf 2105599) (lf 990893084231794726) (lf 2105599) (lf 2105599))) (node (node (lf 102815008776339) (lf 1144030862645379156) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015911211163) (lf 116554675683382) (lf 105015911211163) (lf 105015911211163)) (node (lf 1876195) (lf 140752723771472) (lf 1876195) (lf 1876195)) (node (lf 3178801) (lf 140752388128836) (lf 3178801) (lf 3178801))) (node (node (lf 88255274414894044227608580) (lf 1035922479140667420) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 97926681079912863791333380) (lf 138546787385434) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8523735143) (lf 122055320305678) (lf 8523735143) (lf 8523735143)) (lf 3408225))) (node (node (node (lf 1384601) (lf 126452763508764) (lf 1384601) (lf 1384601)) (node (lf 97318390292621) (lf 774706003769131038) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966939791) (lf 140754333909014) (lf 14966939791) (lf 14966939791)) (node (lf 16443580601) (lf 1153006177068728342) (lf 16443580601) (lf 16443580601))) (node (node (lf 10403111059) (lf 1026919680147488820) (lf 10403111059) (lf 10403111059)) (node (lf 837768498751226002) (lf 95663954509870) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 122609976533143) (lf 140749837197368) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178765) (lf 990896383437815856) (lf 3178765) (lf 3178765))) (node (node (lf 4228112411) (lf 139646903238746) (lf 4228112411) (lf 4228112411)) (node (lf 4228341815) (lf 918836585008037946) (lf 4228341815) (lf 4228341815)) (node (lf 1892455) (lf 138004280361064) (lf 1892455) (lf 1892455)) (lf 3391803)) (node (node (lf 56628540153895) (lf 837768490630152220) (lf 56628540153895) (lf 56628540153895)) (node (lf 14430052551) (lf 1022408384273760268) (lf 14430052551) (lf 14430052551)) (node (lf 1007735) (lf 6789149494732342476814) (lf 1007735) (lf 1007735)) (lf 3309929))))) (node (node (node (node (node (lf 548869) (lf 3539307) (lf 548869) (lf 548869)) (node (lf 127005338443943) (lf 98962489376796) (lf 127005338443943) (lf 127005338443943)) (node (lf 4899528773) (lf 1022425976460066828) (lf 4899528773) (lf 4899528773)) (node (lf 811059) (lf 1153018271159943182) (lf 811059) (lf 811059))) (node (node (lf 1006739467) (lf 138546786828295) (lf 1006739467) (lf 1006739467)) (node (lf 97318390243469) (lf 810734800788160542) (lf 97318390243469) (lf 97318390243469)) (node (lf 122059750949006) (lf 124807187480602) (lf 122059750949006) (lf 122059750949006)) (node (lf 15638143161) (lf 7969822184643240591382) (lf 15638143161) (lf 15638143161))) (node (node (lf 945853788618670227) (lf 102263507337270) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 11363716796102272647188) (lf 9297996778346138517550) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9076798002144061571222) (lf 124807724630084) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3211535) (lf 1153035865627951152) (lf 3211535) (lf 3211535))) (node (node (lf 34636696870935) (lf 126452897726560) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228309023) (lf 9298113878533520130106) (lf 4228309023) (lf 4228309023)) (node (lf 135805324288167) (lf 140754334580840) (lf 135805324288167) (lf 135805324288167)) (lf 3350935))) (node (node (node (lf 1204359) (lf 3506557) (lf 1204359) (lf 1204359)) (node (lf 7046832169) (lf 954865381221548060) (lf 7046832169) (lf 7046832169)) (node (lf 15638012101) (lf 124807187382286) (lf 15638012101) (lf 15638012101)) (node (lf 1859763) (lf 140752387686414) (lf 1859763) (lf 1859763))) (node (node (lf 80999653353768227677749252) (lf 1026907585385365534) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318524510375) (lf 954849988864278558) (lf 97318524510375) (lf 97318524510375)) (node (lf 6107619411) (lf 1022425978070679588) (lf 6107619411) (lf 6107619411)) (node (lf 1711436586065756268) (lf 1153022670011826202) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 7895918115861830975622) (lf 102263507648570) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 65424633159703) (lf 9372080992216517935150) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564384921) (lf 138003474792510) (lf 14564384921) (lf 14564384921)) (node (lf 3162395) (lf 120959031279678) (lf 3162395) (lf 3162395))) (node (node (lf 999903581552427150) (lf 1144040758250029158) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 140200551866527) (lf 963882476886474828) (lf 140200551866527) (lf 140200551866527)) (node (lf 15638241449) (lf 1153011673955860492) (lf 15638241449) (lf 15638241449)) (lf 3457357))) (node (node (node (lf 1105927) (lf 94567060045852) (lf 1105927) (lf 1105927)) (node (lf 3020251171) (lf 963886874261880860) (lf 3020251171) (lf 3020251171)) (node (lf 42336231399437) (lf 15235252244) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980549813) (lf 140748628738068) (lf 16980549813) (lf 16980549813))) (node (node (lf 11745239183) (lf 1026915281966759980) (lf 11745239183) (lf 11745239183)) (node (lf 3288719405) (lf 9372080983420424912926) (lf 3288719405) (lf 3288719405)) (node (lf 121510599237843) (lf 124809335062566) (lf 121510599237843) (lf 121510599237843)) (node (lf 14093884496544902529086) (lf 990893084097576996) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14563877015) (lf 1144026464464650316) (lf 14563877015) (lf 14563877015)) (node (lf 11585104751532957843482) (lf 9371972909123995729972) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 17114587351) (lf 124809335324742) (lf 17114587351) (lf 17114587351)) (node (lf 3309863) (lf 140753059151976) (lf 3309863) (lf 3309863))) (node (node (lf 11476983971) (lf 1144001175226662940) (lf 11476983971) (lf 11476983971)) (node (lf 14161584323) (lf 9372081013107238862932) (lf 14161584323) (lf 14161584323)) (node (lf 1859755) (lf 1153025967607234572) (lf 1859755) (lf 1859755)) (lf 3277145))) (node (node (node (lf 1187975) (lf 117653515763719) (lf 1187975) (lf 1187975)) (node (lf 12550758539) (lf 139646433181724) (lf 12550758539) (lf 12550758539)) (node (lf 936861435992506508) (lf 1022407285433204758) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16577781975) (lf 140751447654420) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731956877) (lf 1135002772669693998) (lf 9731956877) (lf 9731956877)) (node (lf 3557187603) (lf 9298122878036193493036) (lf 3557187603) (lf 3557187603)) (node (lf 12618104419007622332438) (lf 140752723509296) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3416479) (lf 7231979452087373643814) (lf 3416479) (lf 3416479))) (node (node (lf 102265185853578) (lf 1135024762768031830) (lf 102265185853578) (lf 102265185853578)) (node (lf 9224227823600260169882) (lf 1135024762163740726) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 59930430971941) (lf 1044959922616074328) (lf 59930430971941) (lf 59930430971941)) (node (lf 3473717) (lf 140752388227152) (lf 3473717) (lf 3473717))) (node (node (lf 99517413531813) (lf 837765192095219740) (lf 99517413531813) (lf 99517413531813)) (node (lf 125907840344261) (lf 1144039658134208608) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638077617) (lf 7305586271203111387150) (lf 15638077617) (lf 15638077617)) (lf 3457381)))) (node (node (node (node (lf 155659) (lf 3391859) (lf 155659) (lf 155659)) (node (lf 1035920284480454790) (lf 1144013269854748700) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5436416069) (lf 138003474382860) (lf 5436416069) (lf 5436416069)) (node (lf 2056437) (lf 120958896685070) (lf 2056437) (lf 2056437))) (node (node (lf 9597722763) (lf 139646432673799) (lf 9597722763) (lf 9597722763)) (node (lf 792728653582860428) (lf 86867861487646) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1513254010118275088) (lf 1022435873004388378) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 1108019664322756792) (lf 990896381692985366) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 83417800140907063963435012) (lf 8926216246) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103916265447589) (lf 954858784957300782) (lf 103916265447589) (lf 103916265447589)) (node (lf 1777753) (lf 15235514556) (lf 1777753) (lf 1777753)) (node (lf 3326223) (lf 140752387964976) (lf 3326223) (lf 3326223))) (node (node (lf 122606218076311) (lf 139646903238752) (lf 122606218076311) (lf 122606218076311)) (node (lf 8523341855) (lf 102261024571450) (lf 8523341855) (lf 8523341855)) (node (lf 1108013067185963174) (lf 855760899175251980) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3547567))) (node (node (node (lf 1335443) (lf 3408255) (lf 1335443) (lf 1335443)) (node (lf 11879653543) (lf 1026922976333217820) (lf 11879653543) (lf 11879653543)) (node (lf 1663051) (lf 1022431474152505358) (lf 1663051) (lf 1663051)) (node (lf 8389566565) (lf 103364427989012) (lf 8389566565) (lf 8389566565))) (node (node (lf 112711552868493) (lf 1134993976576671774) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318524477583) (lf 963857188119035934) (lf 97318524477583) (lf 97318524477583)) (node (lf 14295916739) (lf 1044959919126413348) (lf 14295916739) (lf 14295916739)) (node (lf 1711436586065756268) (lf 120958896783386) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1253401) (lf 1035930177937129530) (lf 1253401) (lf 1253401)) (node (lf 1515577) (lf 9297996781644673400884) (lf 1515577) (lf 1515577)) (node (lf 1558312547387064394) (lf 140754334236734) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3522845) (lf 120959568150598) (lf 3522845) (lf 3522845))) (node (node (lf 794655) (lf 783713199668314140) (lf 794655) (lf 794655)) (node (lf 139650796044446) (lf 8486529206778466173004) (lf 139650796044446) (lf 139650796044446)) (node (lf 893027) (lf 1153012773467504652) (lf 893027) (lf 893027)) (lf 3342673))) (node (node (node (lf 581639) (lf 98964972404764) (lf 581639) (lf 581639)) (node (lf 3959808043) (lf 1135023662652096540) (lf 3959808043) (lf 3959808043)) (node (lf 12249124496039062568972) (lf 124807857881108) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2023543) (lf 120958627545108) (lf 2023543) (lf 2023543))) (node (node (lf 11745353871) (lf 810743599364210734) (lf 11745353871) (lf 11745353871)) (node (lf 97318524526761) (lf 837764092583657516) (lf 97318524526761) (lf 97318524526761)) (node (lf 134705007239381) (lf 140754334040102) (lf 134705007239381) (lf 134705007239381)) (node (lf 140204310257855) (lf 1153025969217847332) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 32437673631771) (lf 1026937272199315540) (lf 32437673631771) (lf 32437673631771)) (node (lf 105016045559979) (lf 954865381221548086) (lf 105016045559979) (lf 105016045559979)) (node (lf 139652943757470) (lf 140752723689542) (lf 139652943757470) (lf 139652943757470)) (node (lf 3440941) (lf 1153035866567475262) (lf 3440941) (lf 3440941))) (node (node (lf 29140078370853) (lf 837764092583575580) (lf 29140078370853) (lf 29140078370853)) (node (lf 1613893) (lf 1135024762163822678) (lf 1613893) (lf 1613893)) (node (lf 137454121730218) (lf 990906276626694156) (lf 137454121730218) (lf 137454121730218)) (lf 3391835))) (node (node (node (lf 1187973) (lf 6442680325) (lf 1187973) (lf 1187973)) (node (lf 26941055082509) (lf 139646433230876) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966989003) (lf 1022425977131155478) (lf 14966989003) (lf 14966989003)) (node (lf 16577798361) (lf 127558113624084) (lf 16577798361) (lf 16577798361))) (node (node (lf 14026940557) (lf 98965106638900) (lf 14026940557) (lf 14026940557)) (node (lf 3959840803) (lf 1144008871808598060) (lf 3959840803) (lf 3959840803)) (node (lf 122610110881991) (lf 1022421581366280248) (lf 122610110881991) (lf 122610110881991)) (node (lf 3383707) (lf 140752387883046) (lf 3383707) (lf 3383707))) (node (node (lf 1946378253) (lf 125353251864666) (lf 1946378253) (lf 1946378253)) (node (lf 139100905971885) (lf 138546787385398) (lf 139100905971885) (lf 139100905971885)) (node (lf 107598678076773038304280644) (lf 15235530972) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3424567) (lf 17181688028) (lf 3424567) (lf 3424567))) (node (node (lf 8412490009117514285188) (lf 95663551791132) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412670170696942895236) (lf 9371981942711529554020) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15570960560) (lf 6789095451536813932558) (lf 15570960560) (lf 15570960560)) (lf 3408231)))) (node (node (node (node (lf 548883) (lf 3449251) (lf 548883) (lf 548883)) (node (lf 2751782949) (lf 117653515976732) (lf 2751782949) (lf 2751782949)) (node (lf 7047094345) (lf 140754333827084) (lf 7047094345) (lf 7047094345)) (node (lf 2056439) (lf 1153025967741452302) (lf 2056439) (lf 2056439))) (node (node (lf 10403045515) (lf 810734803271188510) (lf 10403045515) (lf 10403045515)) (node (lf 1433647) (lf 9371783745845017919518) (lf 1433647) (lf 1433647)) (node (lf 14027432081) (lf 140752723329050) (lf 14027432081) (lf 14027432081)) (node (lf 1024123) (lf 1153040261929697302) (lf 1024123) (lf 1024123))) (node (node (lf 1237015) (lf 126452897726518) (lf 1237015) (lf 1237015)) (node (lf 1098979476296319140) (lf 9371909855430677545006) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 53332287332377) (lf 17181728956) (lf 53332287332377) (lf 53332287332377)) (node (lf 3277077) (lf 140750106329144) (lf 3277077) (lf 3277077))) (node (node (lf 105014031999119) (lf 1035953267681312868) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823216705583) (lf 1035930175722487866) (lf 69823216705583) (lf 69823216705583)) (node (lf 1621353597059530792) (lf 990874390789013516) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 3260741))) (node (node (node (lf 1089541) (lf 3539327) (lf 1089541) (lf 1089541)) (node (lf 12416524453) (lf 954875276826345500) (lf 12416524453) (lf 12416524453)) (node (lf 6107521091) (lf 1044959917650018318) (lf 6107521091) (lf 6107521091)) (node (lf 7852564533) (lf 140747823333396) (lf 7852564533) (lf 7852564533))) (node (node (lf 918828891447050372) (lf 810742499852582956) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015105904783) (lf 1144001175227154462) (lf 105015105904783) (lf 105015105904783)) (node (lf 963886882651390098) (lf 1022418281623388198) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1153060609606975676) (lf 122060555894810) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 5972893719) (lf 963882479369502796) (lf 5972893719) (lf 5972893719)) (node (lf 3825639465) (lf 954862083492184116) (lf 3825639465) (lf 3825639465)) (node (lf 12765696388194831515674) (lf 124809335308356) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3277089) (lf 140751448539216) (lf 3277089) (lf 3277089))) (node (node (lf 794649) (lf 918821190502694940) (lf 794649) (lf 794649)) (node (lf 516153) (lf 1144030862041104468) (lf 516153) (lf 516153)) (node (lf 1007727) (lf 999900281741705228) (lf 1007727) (lf 1007727)) (lf 3490133))) (node (node (node (lf 1630343) (lf 9060139036) (lf 1630343) (lf 1630343)) (node (lf 11745468587) (lf 1026938369496236060) (lf 11745468587) (lf 11745468587)) (node (lf 121509793849541) (lf 15235514388) (lf 121509793849541) (lf 121509793849541)) (node (lf 7986798679) (lf 118759872987156) (lf 7986798679) (lf 7986798679))) (node (node (lf 139279) (lf 954858787440328750) (lf 139279) (lf 139279)) (node (lf 11879702673) (lf 837764095133827116) (lf 11879702673) (lf 11879702673)) (node (lf 1098997070630109380) (lf 1130507971886301232) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1148555360443547838) (lf 1153018272770555942) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 50031738707987) (lf 1135023663390621780) (lf 50031738707987) (lf 50031738707987)) (node (lf 103916399583387) (lf 1135009369000722486) (lf 103916399583387) (lf 103916399583387)) (node (lf 827491) (lf 124809469624400) (lf 827491) (lf 827491)) (node (lf 3408175) (lf 140752253861950) (lf 3408175) (lf 3408175))) (node (node (lf 88253503491431971867082756) (lf 94564040146972) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55531042054213) (lf 9372081014206750490710) (lf 55531042054213) (lf 55531042054213)) (node (lf 8389501005) (lf 140752253452300) (lf 8389501005) (lf 8389501005)) (lf 3539291))) (node (node (node (lf 1253521) (lf 125351036682245) (lf 1253521) (lf 1253521)) (node (lf 11068532857727317475340) (lf 1135033558256893980) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14966988943) (lf 124809469149206) (lf 14966988943) (lf 14966988943)) (node (lf 17248985305) (lf 7010456384819777716246) (lf 17248985305) (lf 17248985305))) (node (node (lf 1543675923) (lf 98965106982964) (lf 1543675923) (lf 1543675923)) (node (lf 12148170899) (lf 810743596881182766) (lf 12148170899) (lf 12148170899)) (node (lf 122609976631495) (lf 1022435875017654328) (lf 122609976631495) (lf 122609976631495)) (node (lf 3260681) (lf 120958896963632) (lf 3260681) (lf 3260681))) (node (node (lf 1302559) (lf 126452897726554) (lf 1302559) (lf 1302559)) (node (lf 138551150198956) (lf 1135033558256894006) (lf 138551150198956) (lf 138551150198956)) (node (lf 1099005867797004484) (lf 17181671523) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3277113)) (node (node (lf 1368103) (lf 1135002771930857500) (lf 1368103) (lf 1368103)) (node (lf 12027664485213765386246) (lf 1022395190134030348) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 958563) (lf 1153006176531857422) (lf 958563) (lf 958563)) (lf 3178857)))) (node (node (node (node (lf 1204357) (lf 3391869) (lf 1204357) (lf 1204357)) (node (lf 3288670245) (lf 126450682740764) (lf 3288670245) (lf 3288670245)) (node (lf 14564270279) (lf 1022407284896333838) (lf 14564270279) (lf 14564270279)) (node (lf 2056419) (lf 990910674807488526) (lf 2056419) (lf 2056419))) (node (node (lf 13624369291) (lf 86870479028254) (lf 13624369291) (lf 13624369291)) (node (lf 34637770711055) (lf 9298077834343338311710) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027432081) (lf 124807187562532) (lf 14027432081) (lf 14027432081)) (node (lf 2072827) (lf 6789149501329412243482) (lf 2072827) (lf 2072827))) (node (node (lf 84023517546404981246148614) (lf 139647037456438) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638441930791) (lf 1035923578652721198) (lf 34638441930791) (lf 34638441930791)) (node (lf 12691792317210304249880) (lf 1130517868430622782) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3227927) (lf 122060556140600) (lf 3227927) (lf 3227927))) (node (node (lf 855771350710796430) (lf 1144039658738401380) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 69823216672799) (lf 9298194943326812946490) (lf 69823216672799) (lf 69823216672799)) (node (lf 1908967) (lf 999883789067042828) (lf 1908967) (lf 1908967)) (lf 3260743))) (node (node (node (lf 565253) (lf 86870478536732) (lf 565253) (lf 565253)) (node (lf 15637881001) (lf 1026932871938015260) (lf 15637881001) (lf 15637881001)) (node (lf 13758980235) (lf 124805575901204) (lf 13758980235) (lf 13758980235)) (node (lf 2007253) (lf 140748494503956) (lf 2007253) (lf 2007253))) (node (node (lf 9961376916589078724614) (lf 954857687928700972) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 855780697969082510) (lf 1144001175227203614) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 64327135043605) (lf 1022424878693253158) (lf 64327135043605) (lf 64327135043605)) (node (lf 1720444884832141422) (lf 7010510435711887654948) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 466969) (lf 1026932871938015239) (lf 466969) (lf 466969)) (node (lf 101716906541208) (lf 98962489688116) (lf 101716906541208) (lf 101716906541208)) (node (lf 16913244372) (lf 140752723673156) (lf 16913244372) (lf 16913244372)) (node (lf 3227941) (lf 14899970236) (lf 3227941) (lf 3227941))) (node (node (lf 2617548835) (lf 86867861291036) (lf 2617548835) (lf 2617548835)) (node (lf 1597507) (lf 1144030862041153620) (lf 1597507) (lf 1597507)) (node (lf 811051) (lf 122058408296460) (lf 811051) (lf 811051)) (lf 3490135))) (node (node (node (lf 598041) (lf 112159246352412) (lf 598041) (lf 598041)) (node (lf 11745452195) (lf 6443188252) (lf 11745452195) (lf 11745452195)) (node (lf 114912724033677) (lf 127558583386132) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023655) (lf 120959030247444) (lf 2023655) (lf 2023655))) (node (node (lf 3288473613) (lf 95666437881902) (lf 3288473613) (lf 3288473613)) (node (lf 1466419) (lf 9298113870836938735660) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 124809335144496) (lf 48934106488855) (lf 48934106488855)) (node (lf 2105597) (lf 8560118003799113007142) (lf 2105597) (lf 2105597))) (node (node (lf 102815008776331) (lf 117656670437462) (lf 102815008776331) (lf 102815008776331)) (node (lf 9224227824150620029098) (lf 1135023662652096566) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892579) (lf 140754334384208) (lf 1892579) (lf 1892579)) (node (lf 3244337) (lf 7969930297422576746566) (lf 3244337) (lf 3244337))) (node (node (lf 99517145063587) (lf 1135001672419213340) (lf 99517145063587) (lf 99517145063587)) (node (lf 117111747289283) (lf 139646433230938) (lf 117111747289283) (lf 117111747289283)) (node (lf 7449927727) (lf 140747017977870) (lf 7449927727) (lf 7449927727)) (lf 3490145))) (node (node (node (lf 1646745) (lf 126450682527751) (lf 1646745) (lf 1646745)) (node (lf 103915460059301) (lf 9371720695450234617886) (lf 103915460059301) (lf 103915460059301)) (node (lf 14966907023) (lf 1022407285701640218) (lf 14966907023) (lf 14966907023)) (node (lf 16443449529) (lf 990883187553255446) (lf 16443449529) (lf 16443449529))) (node (node (lf 12013723795) (lf 1035926879268028468) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 1135002771930923054) (lf 1482805) (lf 1482805)) (node (lf 135804653068439) (lf 140752723574840) (lf 135804653068439) (lf 135804653068439)) (node (lf 3195149) (lf 999903582692556848) (lf 3195149) (lf 3195149))) (node (node (lf 2080563215) (lf 139647037456474) (lf 2080563215) (lf 2080563215)) (node (lf 4228341807) (lf 8412634134196832010298) (lf 4228341807) (lf 4228341807)) (node (lf 57731273252903) (lf 17181687907) (lf 57731273252903) (lf 57731273252903)) (lf 3440955)) (node (node (lf 56628540203047) (lf 918833285130780700) (lf 56628540203047) (lf 56628540203047)) (node (lf 14430036163) (lf 1022413881831981068) (lf 14430036163) (lf 14430036163)) (node (lf 974947) (lf 990883187016384526) (lf 974947) (lf 974947)) (lf 3359083))))) (node (node (node (node (node (lf 90119) (lf 3285391) (lf 90119) (lf 90119)) (node (lf 127005338427555) (lf 1026919677798285340) (lf 127005338427555) (lf 127005338427555)) (node (lf 5436416071) (lf 1022431474018287628) (lf 5436416071) (lf 5436416071)) (node (lf 679987) (lf 7010591488410552565774) (lf 679987) (lf 679987))) (node (node (lf 1812045835) (lf 138547525812252) (lf 1812045835) (lf 1812045835)) (node (lf 103915728511117) (lf 9371756724247253647390) (lf 103915728511117) (lf 103915728511117)) (node (lf 122059348295822) (lf 1022424877887946778) (lf 122059348295822) (lf 122059348295822)) (node (lf 1153056760913527000) (lf 990893083158052886) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 29139004465171) (lf 112159112134710) (lf 29139004465171) (lf 29139004465171)) (node (lf 103916265447603) (lf 9371783754641110941742) (lf 103916265447603) (lf 103916265447603)) (node (lf 9076770979996205891734) (lf 124807858847814) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3244303) (lf 1153040263674527792) (lf 3244303) (lf 3244303))) (node (node (lf 34636696870927) (lf 138547391594592) (lf 34636696870927) (lf 34636696870927)) (node (lf 8523341879) (lf 9371900854828492554298) (lf 8523341879) (lf 8523341879)) (node (lf 128108608413863) (lf 7674485122781442850828) (lf 128108608413863) (lf 128108608413863)) (lf 3375425))) (node (node (node (lf 1204363) (lf 3539325) (lf 1204363) (lf 1204363)) (node (lf 7046897705) (lf 963872580610506780) (lf 7046897705) (lf 7046897705)) (node (lf 14564335817) (lf 1130507969604599822) (lf 14564335817) (lf 14564335817)) (node (lf 1728691) (lf 1153049057485979662) (lf 1728691) (lf 1728691))) (node (node (lf 81000833945388945089052676) (lf 1035914784640122910) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105015240155307) (lf 8486457123895660675102) (lf 105015240155307) (lf 105015240155307)) (node (lf 6107586627) (lf 1022431475628900388) (lf 6107586627) (lf 6107586627)) (node (lf 1711436586065756268) (lf 855787293628678170) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 963853893275631750) (lf 102263641866298) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 93696104730989123407855654) (lf 98962489393204) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564368585) (lf 138003609010238) (lf 14564368585) (lf 14564368585)) (node (lf 3195163) (lf 140750240579646) (lf 3195163) (lf 3195163))) (node (node (lf 2080612369) (lf 1144052852743716988) (lf 2080612369) (lf 2080612369)) (node (lf 140200551768223) (lf 112156629221452) (lf 140200551768223) (lf 140200551768223)) (node (lf 1908937) (lf 6494001588452941152268) (lf 1908937) (lf 1908937)) (lf 3211601))) (node (node (node (lf 122887) (lf 95666437472284) (lf 122887) (lf 122887)) (node (lf 3959791659) (lf 116554273030172) (lf 3959791659) (lf 3959791659)) (node (lf 44535388872717) (lf 124807320944660) (lf 44535388872717) (lf 44535388872717)) (node (lf 16443547861) (lf 120958090608660) (lf 16443547861) (lf 16443547861))) (node (node (lf 96217938911371) (lf 1035922481221517356) (lf 96217938911371) (lf 96217938911371)) (node (lf 3288703017) (lf 783720899605282860) (lf 3288703017) (lf 3288703017)) (node (lf 119311307530437) (lf 124809469280294) (lf 119311307530437) (lf 119311307530437)) (node (lf 141304358953183) (lf 120958896865316) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 14564139161) (lf 116557158760532) (lf 14564139161) (lf 14564139161)) (node (lf 11585104749883086422042) (lf 9298194940028278063156) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14967038111) (lf 124809469542470) (lf 14967038111) (lf 14967038111)) (node (lf 3506473) (lf 1153029269497610302) (lf 3506473) (lf 3506473))) (node (node (lf 12013854883) (lf 783720896249823260) (lf 12013854883) (lf 12013854883)) (node (lf 14161600707) (lf 117654187360342) (lf 14161600707) (lf 14161600707)) (node (lf 2056395) (lf 990899679556829196) (lf 2056395) (lf 2056395)) (lf 3293529))) (node (node (node (lf 1253511) (lf 117656804573212) (lf 1253511) (lf 1253511)) (node (lf 6862972516324592599178) (lf 125351037239324) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 990906280989769868) (lf 124807187447830) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 17249001705) (lf 120960775290900) (lf 17249001705) (lf 17249001705))) (node (node (lf 11879456911) (lf 1144009971790233646) (lf 11879456911) (lf 11879456911)) (node (lf 3959873587) (lf 94564443177004) (lf 3959873587) (lf 3959873587)) (node (lf 122610110882003) (lf 140749300523056) (lf 122610110882003) (lf 122610110882003)) (node (lf 3449251) (lf 990896382766727206) (lf 3449251) (lf 3449251))) (node (node (lf 102264984453258) (lf 1144031962022789206) (lf 102264984453258) (lf 102264984453258)) (node (lf 103916399665325) (lf 6443188278) (lf 103916399665325) (lf 103916399665325)) (node (lf 64328477483045) (lf 140751984681048) (lf 64328477483045) (lf 64328477483045)) (node (lf 3522869) (lf 122060556402776) (lf 3522869) (lf 3522869))) (node (node (lf 125905692598437) (lf 918829986595848220) (lf 125905692598437) (lf 125905692598437)) (node (lf 125908377247941) (lf 1135033558256894048) (lf 125908377247941) (lf 125908377247941)) (node (lf 17248690353) (lf 990874390923231246) (lf 17248690353) (lf 17248690353)) (lf 3506533)))) (node (node (node (node (lf 286731) (lf 3424627) (lf 286731) (lf 286731)) (node (lf 1035923583082487942) (lf 102258474139676) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5973286981) (lf 124809469067276) (lf 5973286981) (lf 5973286981)) (node (lf 2007267) (lf 140750105985038) (lf 2007267) (lf 2007267))) (node (node (lf 10403029131) (lf 139647037456412) (lf 10403029131) (lf 10403029131)) (node (lf 846773498580123788) (lf 1144001175226859550) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1513262256791027728) (lf 124809334964250) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 1153056760108089528) (lf 999903580947726358) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 83418980732527781374738436) (lf 9060483126) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 846777897163571364) (lf 9298113871936450363438) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 53332287348821) (lf 16846127292) (lf 53332287348821) (lf 53332287348821)) (node (lf 3178773) (lf 1153049059767681072) (lf 3178773) (lf 3178773))) (node (node (lf 105014032031887) (lf 139646433230855) (lf 105014032031887) (lf 105014032031887)) (node (lf 34638576148527) (lf 1135009369000984634) (lf 34638576148527) (lf 34638576148527)) (node (lf 1108012517094375590) (lf 120955674460172) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3178821))) (node (node (node (lf 1597587) (lf 3441023) (lf 1597587) (lf 1597587)) (node (lf 12416524455) (lf 1035930175722176540) (lf 12416524455) (lf 12416524455)) (node (lf 5167996995) (lf 1022435872199081998) (lf 5167996995) (lf 5167996995)) (node (lf 8389566549) (lf 855768595756695572) (lf 8389566549) (lf 8389566549))) (node (node (lf 774698310208405636) (lf 1144001175697211422) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105015240155279) (lf 9298122870339612098590) (lf 105015240155279) (lf 105015240155279)) (node (lf 14295916691) (lf 140752723410980) (lf 14295916691) (lf 14295916691)) (node (lf 141304224522429) (lf 140750106083354) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1677910037) (lf 1135009369605242938) (lf 1677910037) (lf 1677910037)) (node (lf 3825655861) (lf 9371783757939645825076) (lf 3825655861) (lf 3825655861)) (node (lf 1558312547387064346) (lf 1022425980218163268) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3178785) (lf 140750777450566) (lf 3178785) (lf 3178785))) (node (node (lf 237593) (lf 810734797835190300) (lf 237593) (lf 237593)) (node (lf 1144019321196232862) (lf 9371972922318135263308) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 893003) (lf 990888684440387596) (lf 893003) (lf 893003)) (lf 3375445))) (node (node (node (lf 1171591) (lf 98959536390151) (lf 1171591) (lf 1171591)) (node (lf 3154468875) (lf 1144030862041055260) (lf 3154468875) (lf 3154468875)) (node (lf 114912724082885) (lf 124808529051668) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523800679) (lf 140749836845076) (lf 8523800679) (lf 8523800679))) (node (node (lf 6420178585566483398790) (lf 95666437537838) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 97318524526737) (lf 94564442882092) (lf 97318524526737) (lf 97318524526737)) (node (lf 134704738771141) (lf 1022418282294476848) (lf 134704738771141) (lf 134704738771141)) (node (lf 1153061709118619870) (lf 1044956070835716132) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 50029859676187) (lf 1026937269984591879) (lf 50029859676187) (lf 50029859676187)) (node (lf 105016045559963) (lf 102260621656118) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510288977) (lf 140754334302278) (lf 6510288977) (lf 6510288977)) (node (lf 3457325) (lf 990910678028714046) (lf 3457325) (lf 3457325))) (node (node (lf 55528357437477) (lf 918828887084204060) (lf 55528357437477) (lf 55528357437477)) (node (lf 55530505150531) (lf 1144031961552781398) (lf 55530505150531) (lf 55530505150531)) (node (lf 8389501029) (lf 990910674673270796) (lf 8389501029) (lf 8389501029)) (lf 3440987))) (node (node (node (lf 1253509) (lf 8926265372) (lf 1253509) (lf 1253509)) (node (lf 59926403915789) (lf 1035953265466703900) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027415695) (lf 1022431474689376278) (lf 14027415695) (lf 14027415695)) (node (lf 16577798329) (lf 17181671444) (lf 16577798329) (lf 16577798329))) (node (node (lf 14027202705) (lf 837768495663366196) (lf 14027202705) (lf 14027202705)) (node (lf 3959840787) (lf 9298194935630231552044) (lf 3959840787) (lf 3959840787)) (node (lf 135804653084887) (lf 1130507972423172152) (lf 135804653084887) (lf 135804653084887)) (node (lf 3178761) (lf 990893084902883376) (lf 3178761) (lf 3178761))) (node (node (lf 15944730714125) (lf 125351037190151) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916332548268) (lf 139646433230902) (lf 103916332548268) (lf 103916332548268)) (node (lf 107598678076773038304280612) (lf 16846143708) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3473719) (lf 140753059430504) (lf 3473719) (lf 3473719))) (node (node (lf 8412526037914533249156) (lf 95663954444316) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412670172895966150788) (lf 9372081021903331885156) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 17181573296) (lf 7010456380421731205134) (lf 17181573296) (lf 17181573296)) (lf 3424615)))) (node (node (node (node (lf 548899) (lf 3187075) (lf 548899) (lf 548899)) (node (lf 3288670247) (lf 6040240156) (lf 3288670247) (lf 3288670247)) (node (lf 7047159881) (lf 124804099375118) (lf 7047159881) (lf 7047159881)) (node (lf 2023651) (lf 1153029266276384782) (lf 2023651) (lf 2023651))) (node (node (lf 11476787339) (lf 86870344515614) (lf 11476787339) (lf 11476787339)) (node (lf 34637904994343) (lf 7822338308443889827870) (lf 34637904994343) (lf 34637904994343)) (node (lf 1712329) (lf 140754333941786) (lf 1712329) (lf 1712329)) (node (lf 1040507) (lf 122060555862038) (lf 1040507) (lf 1040507))) (node (node (lf 47832447049751) (lf 138547391594550) (lf 47832447049751) (lf 47832447049751)) (node (lf 1098981675319574692) (lf 95663954804782) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 103971162662587912732344344) (lf 17181925564) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3326229) (lf 990896383974686776) (lf 3326229) (lf 3326229))) (node (node (lf 122606218043535) (lf 1135032459349426276) (lf 122606218043535) (lf 122606218043535)) (node (lf 69823216705567) (lf 1135009369001033786) (lf 69823216705567) (lf 69823216705567)) (node (lf 1621353596925313064) (lf 846761401736445964) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 3342661))) (node (node (node (lf 106501) (lf 95666437472263) (lf 106501) (lf 106501)) (node (lf 15637749925) (lf 963882476215304220) (lf 15637749925) (lf 15637749925)) (node (lf 6107521035) (lf 140752723230734) (lf 6107521035) (lf 6107521035)) (node (lf 7852433461) (lf 828752495148040212) (lf 7852433461) (lf 7852433461))) (node (node (lf 918828891648401540) (lf 94566925910060) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 105015105872015) (lf 1026907583170740254) (lf 105015105872015) (lf 105015105872015)) (node (lf 1744981) (lf 124807187578918) (lf 1744981) (lf 1744981)) (node (lf 9445872513900345000124) (lf 140752253567002) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 204821) (lf 112159112298572) (lf 204821) (lf 204821)) (node (lf 11511025036863824265240) (lf 9371900851529957670964) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 139103053717709) (lf 124809469526084) (lf 139103053717709) (lf 139103053717709)) (node (lf 3326241) (lf 120960776110168) (lf 3326241) (lf 3326241))) (node (node (lf 794641) (lf 954849988058529820) (lf 794641) (lf 794641)) (node (lf 516145) (lf 1026937269984690260) (lf 516145) (lf 516145)) (node (lf 909387) (lf 1153022669072302092) (lf 909387) (lf 909387)) (lf 3408215))) (node (node (node (lf 139269) (lf 102263507337244) (lf 139269) (lf 139269)) (node (lf 11611234467) (lf 1035945568885194780) (lf 11611234467) (lf 11611234467)) (node (lf 112713566560397) (lf 16846127124) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986798647) (lf 14765490196) (lf 7986798647) (lf 7986798647))) (node (node (lf 3288473615) (lf 963865986695086126) (lf 3288473615) (lf 3288473615)) (node (lf 11879686313) (lf 918828888426643500) (lf 11879686313) (lf 11879686313)) (node (lf 1098999269653364932) (lf 1022424879364341808) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17249067261) (lf 7010591501604692099110) (lf 17249067261) (lf 17249067261))) (node (node (lf 85231410240267290920763402) (lf 1144030862511161428) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911276715) (lf 1144016568389681206) (lf 105015911276715) (lf 105015911276715)) (node (lf 843875) (lf 138003609157712) (lf 843875) (lf 843875)) (node (lf 3457327) (lf 140752388079678) (lf 3457327) (lf 3457327))) (node (node (lf 88255274378863047984037892) (lf 94564442800156) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55531042086981) (lf 125351037239386) (lf 55531042086981) (lf 55531042086981)) (node (lf 8389500973) (lf 140752387670028) (lf 8389500973) (lf 8389500973)) (lf 3318163))) (node (node (node (lf 1384593) (lf 125353251864604) (lf 1384593) (lf 1384593)) (node (lf 97318390292645) (lf 1144040757645852700) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966939847) (lf 138003608682518) (lf 14966939847) (lf 14966939847)) (node (lf 17248985273) (lf 990876590483390486) (lf 17248985273) (lf 17248985273))) (node (node (lf 1812111379) (lf 1026919680013271092) (lf 1812111379) (lf 1812111379)) (node (lf 12550824099) (lf 9371756733043346669614) (lf 12550824099) (lf 12550824099)) (node (lf 118211661586583) (lf 124809335210040) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293449) (lf 122058408591408) (lf 3293449) (lf 3293449))) (node (node (lf 2080595991) (lf 138547391594586) (lf 2080595991) (lf 2080595991)) (node (lf 138551150149804) (lf 1144040757645852726) (lf 138551150149804) (lf 138551150149804)) (node (lf 1099005867797004452) (lf 17181728988) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3309881)) (node (node (lf 30239724216359) (lf 1144009971319816220) (lf 30239724216359) (lf 30239724216359)) (node (lf 12027736542807803314182) (lf 124803965157388) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 958547) (lf 999889286759481358) (lf 958547) (lf 958547)) (lf 3211625)))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 1335429) (lf 1335429)) (node (lf 3825541157) (lf 138546787041308) (lf 3825541157) (lf 3825541157)) (node (lf 15638012103) (lf 1022408384407977998) (lf 15638012103) (lf 15638012103)) (node (lf 2056403) (lf 1153040261392826382) (lf 2056403) (lf 2056403))) (node (node (lf 7453250302387237781643) (lf 86870344859678) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957943850287122169894) (lf 9371864810638310735902) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1728595) (lf 138001327095844) (lf 1728595) (lf 1728595)) (node (lf 2089211) (lf 990888685379911706) (lf 2089211) (lf 2089211))) (node (node (lf 118208171548823) (lf 918836587491065914) (lf 118208171548823) (lf 118208171548823)) (node (lf 34638441930775) (lf 1135002771931267118) (lf 34638441930775) (lf 34638441930775)) (node (lf 119311441764553) (lf 1022435875420307518) (lf 119311441764553) (lf 119311441764553)) (node (lf 3277079) (lf 1044956072177893432) (lf 3277079) (lf 3277079))) (node (node (lf 999886538786652302) (lf 1135033558861054054) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 69823216607263) (lf 9372080998813587701818) (lf 69823216607263) (lf 69823216607263)) (node (lf 15638257833) (lf 1153006176397639692) (lf 15638257833) (lf 15638257833)) (lf 3342663))) (node (node (node (lf 1155205) (lf 94560953008133) (lf 1155205) (lf 1155205)) (node (lf 8560118009301034123428) (lf 1035940071326973980) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1663171) (lf 124805710135316) (lf 1663171) (lf 1663171)) (node (lf 2007221) (lf 792724797103849492) (lf 2007221) (lf 2007221))) (node (node (lf 9961448981879765196806) (lf 963864887183458348) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 855780697969049742) (lf 9371972897029367824414) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 12544308436063486623812) (lf 1022425978204897318) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 14093884496544902529086) (lf 1153012775078117412) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 729113) (lf 1035940073407561804) (lf 729113) (lf 729113)) (node (lf 1531963) (lf 1035926877187604532) (lf 1531963) (lf 1531963)) (node (lf 16913244364) (lf 140754334285892) (lf 16913244364) (lf 16913244364)) (node (lf 3162407) (lf 127558114312296) (lf 3162407) (lf 3162407))) (node (node (lf 11208532131) (lf 1026907583170199580) (lf 11208532131) (lf 11208532131)) (node (lf 4765294659) (lf 8486529211176512684116) (lf 4765294659) (lf 4765294659)) (node (lf 614443) (lf 140750105968652) (lf 614443) (lf 614443)) (lf 3178841))) (node (node (node (lf 598057) (lf 116553869918215) (lf 598057) (lf 598057)) (node (lf 12550791339) (lf 125351037190172) (lf 12550791339) (lf 12550791339)) (node (lf 121510062301325) (lf 17181728788) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023639) (lf 122058541875220) (lf 2023639) (lf 2023639))) (node (node (lf 5435957261) (lf 95666572099630) (lf 5435957261) (lf 5435957261)) (node (lf 3691421747) (lf 9371900847131911159852) (lf 3691421747) (lf 3691421747)) (node (lf 12618104419557713788998) (lf 138003474677808) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3162371) (lf 1153022670817132582) (lf 3162371) (lf 3162371))) (node (node (lf 837756402512576650) (lf 117656804655190) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 9224227824150620029082) (lf 1144030862041055286) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1859779) (lf 124809335472216) (lf 1859779) (lf 1859779)) (node (lf 3309873) (lf 140752388145222) (lf 3309873) (lf 3309873))) (node (node (lf 99517413499043) (lf 1144008871808172060) (lf 99517413499043) (lf 99517413499043)) (node (lf 125907840311491) (lf 1135032458745249882) (lf 125907840311491) (lf 125907840311491)) (node (lf 8523735087) (lf 5682272792713718054926) (lf 8523735087) (lf 8523735087)) (lf 3514795))) (node (node (node (lf 1646761) (lf 126452897726492) (lf 1646761) (lf 1646761)) (node (lf 95119232770189) (lf 783713203023888414) (lf 95119232770189) (lf 95119232770189)) (node (lf 122059750981830) (lf 1022408385213284378) (lf 122059750981830) (lf 122059750981830)) (node (lf 17248887001) (lf 999890386807996438) (lf 17248887001) (lf 17248887001))) (node (node (lf 14161207443) (lf 1135006071070359604) (lf 14161207443) (lf 14161207443)) (node (lf 31339638464533) (lf 1144009971319881774) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116066455) (lf 140754334187576) (lf 135804116066455) (lf 135804116066455)) (node (lf 3244301) (lf 1153025970023153712) (lf 3244301) (lf 3244301))) (node (node (lf 4228112407) (lf 125353251864672) (lf 4228112407) (lf 4228112407)) (node (lf 4228341791) (lf 954865381624414266) (lf 4228341791) (lf 4228341791)) (node (lf 108203214782563847118798918) (lf 17181728990) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3473723)) (node (node (lf 88858040197222780681601030) (lf 954862082686615580) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15503909063) (lf 124807187365900) (lf 15503909063) (lf 15503909063)) (node (lf 974931) (lf 1153012773601722382) (lf 974931) (lf 974931)) (lf 3391851))))))
set_option maxRecDepth 524288 in
private def p33919 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x119469f8c15088e24ea0edc6150c1a17ac2f48687047203bc21381471b0a42b41348287050630546588037044242bc2cb87f710321cec0ed82fd067942be20584111a9e34fc02a8043010142b63508374a15717247f68081214f013c160473d90261cf264bc999133a02025efc61d0d4218342d090a70bd615dc141837097a303a404047878f0e0eea5cdc14701012dc65ef86a1173629c40a88c971af22f7c3508b9b14e2054434f8bef0d26187c30a8b7102c642ac0c9818b02ca2f4428287d38a4214f20b2c651094a14bc3e987df0f0220cc1a285b90d89058e0b2802702c542ae5b88d2ca033177c328901896e31a845cd869f17de0e4c5b850a9850e0dd2853c61d0c2a18fc2d08689061a15da852c2d105793f2e7be862f1f9514d61a2909f0a69136610e81d489a3134430884d8a147175c35550a185f20bdc21d50478d3e411a7cec69905ce054c7ce852f213f1e0c3c687d4a13b1a7c33086d0a1371a6c1c98fcca0e741cc36847b9902a1ee284cc427212f051c11c909581de02027e4c69b02a23f22849c78d0f0542463b7908f90121fc280ac69b07264052846c2c50541422e1ff858aa11320a43bc90878d2e1afc3008340a10b3ed440d507f8d360dec80a4fc78d360dfc0a9907f068616fc7e35083894a14b2840c69b02a614c283fc37f1eed41f632785db0d7940b63ee902ca0f7124c2404725902e1c9283cd00b00c11dde3eb8776a0ef129427050758dda1af2839c61b06b941c640185c0a0df198c36750178d2a194436046e58dca2072376c699105220b437686e510361f3480b85af0d55409634c84310baa4092836c62d1fa541ae12f85cca0d31f74412903d2059419e0668482a0cb0f9c2314fd18d321f7481687cb0d7a1bb42f98fd0a0c720ac3e5502d8d3214c429785b720591b0e34b86c2a0c3207440f87889f9b194c36047dd8d2a20a441686ed0dca206c3e68fcc8dd31ba43ee505f81f6058282ec0fb0255416e3578f56a0b3143c27050498bae412435e5057895a12bc01946d58d420e9436a505584760b6a284c5d520a1140e28486190a05414e2ef86970ca60e6c35f443f888210fc01950518d2e1a943ac904f8d2e193c2ed86be8b07155c2c1504d8aba0ffc332858ea09710e47f950498eb21aaa823c3a30da14116118822b0aed410e2ae856104151ff637687fd0b811ffe2e0829f0ffe207c3aa50418d5a40fe2e0881b10561ff281ec6e90fa540ee40f87cc887710f421d8032a0731af47d9cfb30f9940de0178160a06b18a4819c09d0792040c019503186d60a2a817d01b105d40b62ff86bca057157c2b08032a053194435e47a590121e92813c15b02ba00ca812c82d0dca1f3441486ed10361a942fb852ca0471a5c35f50218ab619042bb501f819a097c1d082bca03b097c15e4759a01e20a2375c6eb0eb1403634b82432019406e40a87ee9eff3dfc2e0500d87160b14362900d053d406634c824d072a05447d7cfaf0d89405e34c852d0bee1aa280ac2e706811af634b86bca02714b422587cb10561e82808c7cb201f20ac40d475790121d5a806c757101220c2805c8070de90c66020822b037e07ba187c30f0c260c62057c03f050e02ba804c71110321cc2803c2f106b94016057809304c21732277c4e709de18a2801c587083e3faa800c55d0b993ffe0df81ec9ffb18fc1894ffb8ab6157c1f54ff9845a08ac1454ff788ee3fd420084710782118a7fac4190836118a7f9c6a104b217327f8c14708563fb27f7c4390b993fae0298fea9fdb014c11780809fd70834018840089eb13e427a86289fd3015420f80809fcf0a247ee4fe5867a3f8e31f83169fc30a2c7ee4fdf869e057a7eec03f015d3f6e40c873a9faf014c7eb4fd98456014c0df820c9faf083400f80809fab014c116820e80030044003800100c20fd43778799902e1e627e9c6ed1fa3206c3564fcf8d2a1de43c086ed0dd2206c3e98fcd8a5e14c42fb8fcb8b5e1ab27e4c3471f8f181c29946e783a61b9a7e2c69d0c821ad27e1c6970ca60e743624fc1885202027decfbd0d5a206c7dfc6ed0ef2202c1a085bd0c113ef62d685b10c120d047d0c80f102a1df23d1c697072e3e847c886c48dcf0f5c31980a30aaa15c43f186e70e9a1e8c7ddcf8b0b7e11327dcc0750a553ede250850f09bd3ed641587789f373e6c2a84fb38dca20b27d8c3fd00651dee414882d0dda1b9440d877b0d5217e47cc4f8b8bb23e2a7d7cf9106893e1e2aa86350ba63e1a7d6c2f1062d3eae0d082af033d3ea62ad85749f4f1c7440987069f4b072c16182709f470b0c1394fa18d2e0e5c0a6824706891e2e375878a9f3f108c3434f9d82a60d227cdcf730fb13e6635585b106813e5e0f4855b07ce15e27cac6310bae1a9a7c9c6971f253e3634b8f8c9f271b0436185f30b561a9a7c2c3430bf23e127c6cf8d0dda206c35485f30bf21b041a18f91905a3e3e40f877a9f1b1a5c3bc8829068618043604f8b814609d27c4c2e106813e1e0e985709f0b0d142d886a69f071a5c3e587cd0dda1b9440d882d0d4a16ac35e46038d2e1b0441686e50f9a10c42ec8f810c0614b27c0c6970bbe090c35f85c1105a3dfe40f87fe9efb1a647bdc4a30a593de61e084190c7618f41f64f778d32054c1a24f75858a177c1c583bb0d7e1e1e3c38f73905620a27b8c6430d71) (ReplayFast.packedGroup 6 0x76c39d86a5008200fc3888693007e010c2e3846511b22502388c6a5007e010c39d859d03b6171c2e7862d1706119401f80430d3e1c4446c89448e2300fc02186a111b224fc48f838120a11a4e2f2828d092617942ce85910aaa1a7c349861f0c2a1a845be85d10e2225dc4d3892f133e232421882470c9e176c2e088011006205440487ef0fa215fc1f98431210642047bd89651156254c2a389478a421402388c5d1008616442aa869f0d26187c350860d0c5a1c444a384d50a422ebc46588c1118e22fc218864f1f06420a5d7c03f00822eba60ac8090fc92ebe6748cb104da30525bec945127e250445d864f0bb641224a3c921117a24cc4ab8951128e091c2ed843120811c4631685cf0aaa1a4c1eb871091b3357469f844718291c0e02388170e0602f23e1c69f0d420abc1d7477b8bb615fa379c8130de6018239bc7ad03721e1439b448f891e1bd65d780608d4b18345be873b0b521bd42f781db0ef623642ce85910d2618843e186850d4a17bc63d82d118c12dc60308b7103a91a9631685cf0aaa0c540e586a50add33363f18815104131ee35083711a2d318667f869f0d420eac1da8d2c8f873574306861501c61a2c6b58413027e153c24787a910261f0c28e851b09b631ec20083c11a7e12ec6304c7b8b8e353c26e8c7b028602040738480973f050c0404aef8556082a4d0cb470a3525c63df8719902e1c6246cc5c7009e0154240480d903e203430446f583b61dec39d859116fa25c44d086f50c1a18b42e785550d26187c26a83cd0e2315b4352c7e3102a208435246f58c2a18344b8868b0bca16742d4856319d235ac46c8081025a0cec0a18c6118f600e407a80e100923334577820d063200c465883ed043a34fc20784bb00c21bc437a8819100e1c443e2810f03662e7a579c1b915e61c72666c69f0d420eac1db8d2c91b335ac674861f0c2a1724028804f00a6015463d8c39199a0aec6a785070532137446c4fd5973e043c6c2c7c11af3206438849a1893a26825cfc40f0a39268629f8d7893071bf4378470b8ebe1f5c38549718d0a179467f83b919d1239607a811a8ef71cec2ce85a90b22076c5be869f0d2618542e4860d0ef617bc4b8868b173e239424c80810a52124c4c149198802121a472c555009e014c4d489a10576176c32788e5123207f47ea858092e325c45cfc69f0d422efc5cf837b16f11db640a876c92e31cec342877b0bde16742d481db16fa42f46c2806712e22bbc10680310ac6187c306849307d613544c150bd8ef63fb624c85ee9b0b1a7c2e480811fda013c4d482bb1b0942ee31a880f902a203c30450b98a3a1c1c85bc8130f8542ce39790ab902e1c0a5a3c7c315e7204c3994aef8d3e172435082bb05720eb40cd8d8092e31a7c3508b468ef71cec2ce85a90b22076c5be869f0c2a1a8430685e512e21a2c579877b00ea0cec5df8aef05a22d1e1d58d2c95df1a845df856305b607cc5a38aee977f0e041c38b54968f34b415790aa95df1a841b88aef177e2d1a855c5550d26171c5ce4b058c9e176c58285069fab40bc3624b9d8c9e176c2408b0587e61b14817857e925b091c80a477b8b521854306868b0bca171c3bd82d521563fa415784808ef716a42ce86150c1a1a2c57986a11faa36144968b9d160a2d541c5877a925b1a7c35083ab1259361634f86a1075626844728919071642ca64fd08f0efd2bce579869f0d422e7c592837d17e226a43bd8b7895e71a7c4d486a10ac60b54168808115e60cec1b881f316962efe0e98c9e8f4f1e9c37ec8190df925c639d86850bca076c2b18971177e345a496c3811a591cee0ed8b7d0c3a185430685eb0bd21a2439d823901de24b46c280811fda01542c690b7134124b64968d858082010c6c28cb10ad234fa496c0ef0c1a1854344823905861cec0408fed0c3a18542c680550c5a173c3068689065a1a7c34986a1216e24b44d283810776418435350b79b0a33342be8d4ea16707f465d4bdf8b5217aa5bec6150c1a169c2f484270d0d076e0ed8d168e7718543068687028e1a220edc1db17be2df45c185ef0e762efe30686150d1216742d385a90d16171c6bc853d0a422efc0408fe9009e12025dfc6210b8e1a84306806501ce0b64240837108020c5401881ec970735e4249853e96fb183430a81db12e21a2a4c1c5391af125c6294853d1af125b64b8896d010125fe4bf898301011dee0fe869f0d420eac3bd4b719fb61bc23bdc20f1975076e0ed859d0b4e2f7c350877b16e233a42f2873b16fa0dc41688283196208547ea8ccc96fb0cec1868cb1042a33347f682d51fa92dc610b821d199a32c418683188ef7076c342859d0b4e2f7c5b88b7d0bde35ac3bd8d79096e318425d8d3f0086116c1f8477b99d217bc34f86930d4235e48598b8317822efc1db877b209d42ce30f860d09aa116c29f500b8a3a2eb6030900b0f892df635090a917be076c2f2873b0d0a35ac6ae8413058616742d3832d182a00dc06f8b7d175a110c85984b707da0f046a7804d216b04fc2a7849180c212445d7cbaf0de542ce22190b1882604fc2a790af8a3a1244856c7c3175f204c3d44bad81be00dc20983f107d612dc1e08d4f009a318409d80610dea201c3e2854f0a392df660a8d5d0d3e171c35084651a7e111c5d68b7d175e0e043c3904e8e7735742e38043007e)) (q (ReplayFast.packedGroup 6 0x207645c889105ce0d0c0a688408f9706b444b47718d261afc65886ad03b61cec32d86d1074e227c76c837512d200fc492886f02a6365c716473b8d2a010c35289311332232c48d85cf0c5a3b5c67f46ad8ee21afc65886930d2a010c352804103b6097c6ae86ad105218fc1788315065a229c1b2814b115e173c316873b103a1a9c1c386190c2e197c338881b0b9a242c26a882b085a24243e5890d094214ca457c695007e010448888c5070e3b346e2826d07764184851481d99621a542e7862d0d4e206c41587cb0e760e1c40e838d112d207612f836502961a54037806d00e201cc6d3890c8e771a5431685cf0d4e207440f8789007e01040218ecd1b8a41441dd8eeb04da1cea453c04105e218fc18a832d00861a941bc83a11c7e1a542e7862d0d4e414440e881f0f120eec161900f114d20a60ed86930d7e1dc46ae86ad00861a9447b85cf0c5a20a432e88fd1b6e23aa414c69303b61afc3b88d5d0d5a097c34a80430d4a23dc31685cf0d4e206c4158829196222bc696806f00e2184c475833d070e1a24827859d11f922be1bc904f11fa157444946ad84be010c352806f00da010403880731202266431f82f1062a22bc35686170cba19bc2e68fd70bd211bc16046ad84be0bc41b2801d0036058412f82f106ca052c31685cf0c7e1a54037806d00e201cc4bd86ad103620ac3e58da79b4e15747eb8da9819a0b026d3c5cd0c5210b424f8532915f222c1d081a9115d357632d9046912b0e3482847658eca1d3e404874e8ee31afc03782fd00e20cf465883770ee1224e2ce858d0556403a3b8c0411d92396c17f8f148e77167446346bf80861a940ed86bf0e761dc243dc76d10411dc630b855d0ee21b4444a8edd1a551dc630b83ab0752152c367473b8d7e185c2ae869300861a940ed87710e76369c36883a51126157439d8da7074a018c03890430aba3a7466581fd114d1dc635f855d0d26010c35281db10f6185c307806f05fa01c419e86890b22157402186a51b523f5430b806f05fa01c419e80430d4a15743b886d1074a35741a780632086006c0368063019e01bc17e8071067a37ea6aec0410fd7311464e82ff19d51afe34980430d4a076c6ae87eb1fa61aec031801f00e23b7410483ab1c823ba475e85df0d2a3aec32981fd0d7e264c41485cf20d93f4e3f580430d4a018c00f80710412390439dc73b1dcb0e1c1c588ce8e77018c038801f04121cec75ec8e111c639162e7862d20a11cee34a80410e7623f4489863f05e236b4329831506ce0cb47ba88c69b5b01043f8c63f1f591cee827883110121fc432785df007e3aec0fe8e451b5a1cec0b888769d77244431688008fd71fac0318071003e082472080430d4a42f444a4c9f8cb23ef244ac06300e2007c10480410086246c473899913460eac49883830aaa177432b81fd1dca3af4126856920fe327c2c047eb80c601c400f82091c82369c32d86d1074a224c03183a500e2007c1048e4100861a9403680411d3a225431f82f1062e0d9c16d85eb0b22229c3f58e3f90ee06a445247eb8c5a173c2aa86950bba195c0fe85811fa61faa44ac3a5112a06a44264da780c601c400f820900da00fc020891b11ce24044d1863f05e207f418b836705b6232c44582c51b4e05c471f4d5d8d26010c3528063003e01c41048e411aba21ee03782fd00e20cf40318071003e0824318887b11c2233c47185cf1b6f0e1c828487b8c6200fc1c58801065e393c6db8edf02e221ea400c9111226173c828477180de0bf4038833d00c6007c104891b11ce26644d1838305be0cbc2aa85dd0cae07f440083270b221dc42c0878d0fe535760318071003e0824720806f05fa0cf40ed8ebb217a246c1d588e713460e0c6ae50bd8cb61b3c368854b075121ee0fe887aa123093483f46a98d2a1aa27c4c24d1f113aee0318071003e0824720806f05fa0cf402186a500da007400d81db1b520b6c75d865b0da217ac1d28591019e05846fd8fd591c2233c3f288b29d773f544cc4da980c601c400f820900da00fc00d804104b20a446d4865b0da20e941a780cf1bf6224e42381a9112537ee74e8dfb114f21ec0d488a69d3b214c0d488969bf70cbc0fe90911d3a3aec6fd4da980c601c400f82091236239c44589a3065e07f46d44e418b3a19742c64da9807e39040b88da8a1233a740b58e40a11309e42e6504183ea0b0c14f500f8b3a17aa7eac06d00e20b6c02088e711960b140e98ec09f4312942974f7b8d4e3d6680790889dd73d642b48f469dbb0e2c1c088d09db3007400d81689b2f05ac0b88d969daf3f4c3bc4ebf904e1e2c1dd4ebb82f220ea71cc4bb1fa935ae27486288fcb074c3f2474d83a61d32600cc4702e230026aec1fd065e3b5a6a7c835209d34fe8488bae8fcb174c2aa863505be0cbc2b783010fca20243b24d2d86ee0d7267fc24720fd32c601f804118f70b4412a828c8e9b18d42aa85d3058a090c2b782710fc620543a64c618b02327c1a04711858a1c425d7c2df065e0c9a5c1c1b3130d2df63ab877e934f3e84304475390561d4a4c1c1d31939250610a8cc891b301844c180a89007010408583771c71200602080431d763b742b48ed88fdf1524367473b8aaa01040218ebf0b0215a4775471184860a7a352c55b0d491a4e34989868d4b18ec2d085748d2706cc44141db8b92) (ReplayFast.packedGroup 6 0x8cc0f950138c721a22802c4bf0f621f3a7fbc0fb02453f3621885309f970f5c2b64fc98cb61b3a7dec7b909bd3e861e08400913310c47be47cb8c6a1f2a44bc899112d1a46348853e960b1a5c5824b9d8d2e2e727cec04d2191236601b88d890070bf440145358d3614d27ccc69920253e2634a90489f0b1a547de4f778d2a3e627bac2471eed02660278098859f0b3c8304eeb8ab63baa48cc023123136de2188fc895df0e447ce41658d360592472c6951f9520ae01f9004903f1a547c248198d2e3dd22bac55b0ae9205e07190b0902b1a7c839481380aa3fda408c55720d91b1634b86c490171a6c7c44809809223923bdc5570ef51fbe34f87ee900f014c57748058d2e3e823fdc65f1b6d1fe634c908289b300ec26c47e38d2a428a3efc14306791f5e34b8fcc868b1a6c1a2456d8aaa15b2086c039021915fe2ab857e83af00ec0eb41d9807607620eac03b03a90f6e01e83da87b300f41ec40a5806e0292053c037014d02a601b80a8823b012408e411b8092046a08cc0490231044601c81108177011c05d40bd808e02f205fc047017d080602582008407012c10141ff809607fa089c0390225043e01c810e87ef01341fb43f5809a0fd21fcc04d07f11b0634b86c08b03155c2c0474b903e1d2a37bc82b0ded1da641587688033201c00c4795900e1e523a1c8070e851c0640387008e13201c38447ab900e1eaa3cec8070f391e4e40987f88f1b204c3c9474190261d0238ec8130e391c4e40987128ecf1e343b347518f1a1d42396c78d0e591ef63ef87bc8f6b1f7c3da47c9901241c23b1c8150ec51ec640a87b08f2f20543f147858f0a1e5a3d6c7850f911e7e3c287ac8f231e143cf475f8fae1fea3a3c7d70ebd1d163eb87448dc32064370473f90321e42393c8190e4d1b7e40b86de8df3205c39f46099022182237bc80b0c11170640285c084531d1c11440618df20182378c6f700c11bbe37880608dc71bbc03040198dc60062370c6e10031432e1eb85d10c6611340508291039615c27d7c3950bbe1a5c0a8824d1f5d1e0e3c1878d106a408a3e6c39702a60d0c3038697068a16fc30085b9204620b440f87cd0a650d0634d834086931a6c1a443438d360d0a1a3c69b068d1aae34a86aa8a631a64298452d8d3214b2297c6990a5d14ce34c85328adf15542b745718aaa15c2373c5d90dcd1ab634f86ac9a9f124c6a741db8d3a076a852c25521491b4e34f86d2a0df1a7c83740af81d602ba7b8c69d1ee141162ad9044a0630964818505d80a24172803c6a1200d3ffe1158ffea00708c48014fe7811e3f9a104c0530411082e029820a841b014c106421180a60842200c05508011b4634f86d08d9f1a7c367420f80a6083a0f6c04103d90d9635083648d6f1a7435b40b5807e02d2058c03f016107262b081c88797157c1e5458f8aba163a092c0510249049e028812682570144095412980a204a2067c04f019d02ce01f80b2816f00fc05b412380a2048a2bbc55b0aed16362ae858c8b1715742c541eb808207aa0f9c04103e507be02081ee83e301040f843eb80860faa1f4c04307d10fbe02183ee87db010c1f643f180860fc21aec6a106b90d7e350835e86c31a841b043638d420d8a7cac6951f2915e62ad85788d731a7435c46b58d3a1ad2359c69d0d65410e02990429ff7010c7fd4f7980863de27bbc1531f9e3dda36fc6df00314326203848e8133033c04b80990b99431e200855f078e18a2862c629020a42f2861c5c504ca098c31490c1896212cc01950bf9e6a153c79d50bd8b8a42f271cc13b007a38e285ec5c3013e40aa845cf1507723be2836c5db0b01418612a80e901da400615d8fd905193f5e30786170d0d3f56027805305753f4e31d85a10d0d3e7e2e981d304e13dee32f855d0b3a422a362c5dd0c9e1b12775c5610b8a07bc1464ee98c7a14a43454ed985b23fb276bc3b91e453af670a82991dd115d631d8f9f0ae93a7674e83b91d773a840b68db09d3b393c0b58ea49c83197c31e85210d152466015844112311a46230853d09561352347c68f0c161a4271fcdc102e239726cdc16b02e2366a6fdc14502861a2a6dbc5250a0d369e3438689028e0cf2264c63d099218a26a7c439090534b673581711ba13186011802502c125fe4bf81a9035a29aa4bfcabb0366270a457c4930bdd229e2d384970bd122961238393202a1e0c3c68d4e913322dc459838f117122462ab85dd0cae224244bc8c7116e22cc45c85570bba195c0fe824d18c1224e1268829872a20a2448c1fd0b0120a62ef881d8d2a3dea3e5c5550fc21d842b783010b220cb4344473b8c5a173c353c6950d4d1afe2ae8e408d5b196c36846938d7e32c402186a503b61ab439d8693125223141238381122240543c1878d106a413c4c9855d0b3a19742c6900f0bd2162c152877188d64002349c6930e761afc65886ad00861a942e7862d0f961dc43bcc387070224123b8c6950b9e18b4353881b10561de4020804320a23b343b8859d1dd51f2e65886950d4e206c415877900861a941bc90510ee2157432e88928ee33aec4638cff12551cee34986bf19621ab402186a500de01b4038807303b61cec32d86d1074e1dc445281ad12fd1dc635f869319621ab40ed873b0cb61b441d383790d2a173c31687710d4e206c41587790f96207467f81ad1131))) (q (q (ReplayFast.packedGroup 6 0x12409a8057082e016e2098d5880af14643e387c50ebe1eac02b805b091a330410d8d5880af165402b8d5880b315748ed8b8b012e47b411c855b0ac2110c5718c1f0096016461a8d59195a036409f8413007647c202cc04b082e086c2ca87930ebe1ea402b8ca7185a04fc01d80d50de1015e246805900ae47ba60fcc991982332460f8221082647928f8c2150de947be07186f4a3db110c6a88cc31aca086c20a8c2f23cb036424687a90f26165204bc6170c3a157421c847d01ce0abc04b80cf155e02342324b8b8872120423f82af0d960ec21f2c49308720f94240847f0d96066c34085ed055e0ec23e1cd43198615f46b2457b81ce0abc3e1809887cb15ec249843907ca136c557846317161b7436d86810cee19ac35285ed23ca17348f4c61f09aa14f28f2c4390af6136c557846523b608e423184430abe15842008ae30806479423e854d23cf06648f391e9198234c46538d59185a04fc025821b007a15a406a91eb8de21d7c2cb51e9902e12dc29e51e7985e35446998cc31aca31c402380d9007a086c09886f4a3cb15ec21c8483055e0d5a8f1c81718dd2e2e24984390af60f9426d8aaf08ca478c5c58681054e17b28f1c0eb23c12e2e24984390af60f9426d8aaf08ca1a042f682391715478634085ec976b12942508bb4a3bb43042824fa18c9e413c817877a97ab04140194aaf88323e8204bc23900aa10e48ee83fd07f602040a185050c22189c31184ab012e2abc1f68464971709ec16d4ae5837a0752571c28503d92abe27a85cd090609ec348409780aa156c2bb84f50b9a18a40e08483012e43021f2c6dd0db61a0433b866b07c91a4615780e705b50f9624985ed058615ec1bc832d06ae0b4416a869107ca0fec5578ebf0d561cec2eb8ae2955f0de45ea8bcd16ca2b94827882d1f1e33fc5c581ad07422aba348c43906ae0abc24182a7047201548ee808106761a441d685471f421004232802b1fb91a4621c84430d4217342af855b08021a441f684b706ee342c40b8d088d2310e4231869108c94776021803f08c90d5e11c805508720eac1d886a123ba477c2e68ff306ae0d341ad82db218e01b48b451df8abe188c20085470906065428251dd847201e403e841905b60cf4232836705e20a1418b51db855644e28ecc25906c1475e3098362a3ab1d6435551d38eb21aa28e8c10d239f35e438d51cd811e05828e5c0e5016d47262ef9022a38f1d8c18151c58c8a0da435a51c38c6e0cbc16f810b060546be1c291aea383088483c51bf8746097c823861b06c946f631790d4a2eb17448ba51bb8e021c528dcc2e1068546de23b8506a36b097c1b243c7878e12d28d9c431089946c608584c2a35b41e48d651af822e19648cd4815874620528d6c7c50a3146ae31c8686a353430c1ae51a786d61ad28d2c6390d69468e32886c0a3431754355519f81f604928cec5ff0b6e14b28cdc32f05be0ca27c9c833104a3e4a8ccc5f30d4d465e1d486d08c97192c314518b8faa40f484988332315465633283ff0b15464e0e986350add464632f8686a31f0e743eb518d8b7e0d228c5c3970d861b042dc8601069146261cf91878bbe1b0a8c2c62f0d51460e32286b4a30316442b7517f84aa0a3a8bec255057945ee12a85cca2f3074c1805177894614ba8bac3d70ae145ce0f48316a2e30bc48619006a2df0d4c3145081886242028b6c43f0b9945ae35387590d8145a68618362a2cf19247d451658b7614b28b1c15102c9458631886a6a2bf175c138515d8c623e0e7c1902ca2b707a42bb515983fa0a7a8abd02f112145562ab8657101d454e3ee86c0a2a309941b0514f82a60d242df90809f2f191c7cb514d8c621aa28a5c6f7103545263798706a28f052c2985059894241628a2d09f0a61450e08b865920ed45061738342a27f3f3c1a1513d828a04a289dc7670c1144e6117820e902b097c40a503580f20faa364c6c9206a3fca89bc14d068544d61788312a2670d3c0b1513183d215e2897c62f219e404444c512d85c20d1a895c247068944a625084bea24f09641ae512585e218a237ac6f50919448e81e88330d81448637286a6a23f18b4353511d84b2401a88dc26304ca415a88cc0911fb9445e0ef828aa20f128c88350c98b36432288ac14b06c9444e7c1852d0b5e16dc888c6a70eb21af2887c637101d441e31788e51f0614b44169106a21b3e44360510b90420fcc7de47db8fb61f643728f730d4e16ac35e51099ee614b4883c5b70d79441601482faa1ff40f42975045a08a43fc10451038eb21a9a880c7b5104943fe0df8576a1fb1a9c84283428f670f5c25f84490f4a1eca87dc231041143e641286a6a1ef41cc1f584d4a1eb40ec29650f38c5e433a878c3d90f0a01822d1c6410d6515d62d1857487cb0f947d450ef901a20b2876c25f058143ae1eb9004a1d3025406750e78c72404c215868aa1cb0da41d450e381f643860a18122a1bf08e419e47458de21d140ff50dd857a0afc12e820ca1b7086c37950d984be0d723e5c1d30f953b5e76b8f0c9f9717447e55005a00a226286bc82d2076226286ac5d70d4d239681d86e511c9434e286868e8fcf15b425f87b50fcd434629d86b2a19f175435350cd8c8e43261f38fa8a163175483890a3a0221a9a841d085068941ce29b86b2a0e31294836c4310a59418629b83eca093) (ReplayFast.packedGroup 6 0x3ac7ee525583de0c6411b858c9acf0bdc131835c99f7163c87d858a93e715e411b8fa887bf0f7c2bc49f181d603bc23249e18cd619dc31449c7a4aa27dc67d9285138e493c7ab49c7a4aa27dc94289f313d619440f483790d82278c4178763251e359c67d81e906d20dac31c89e113e2271c9388ff4a50b27cc94289eaa51b1294299525599f6499c32d86d493e749544fb928d13e64a444fa52998b9e448292accfb0db641ba4f9ccfb13e627dc36c906e93e733ec32f86dd0c724a5435a836924ea27cc83e882f0f621d8c4f8868724aa148494c89e893e327844e385a124d627c40e98ed0a53327844e381e91e464a6435285a11fa60f34938850d097e181c180529993c2271c4f881d31da208d40f952758d7e403c949822d24e94a5e372873aa52b18e48d352938b3a17a28c0c1cb23014a460f486a8a51b206c7b9907d1ef627ca944c36303260ec2325c55d0cca192a93ec4d508c2134a67dccfb13d627bc0d685471359499e94489ac8c9712ac3254cfba51226b467d89f724a30e94926c6db0d5933ee0f48cfb1acf4a344fa4cfb99f612944f64cfba50a19444f792510d7a20b431c86b32076359c4f4850f19f5359e92689ec99f74a14947836913c249f432892510d7a20bc0f49285251e0da44f0863906d6271c3b1869724ce203c1808cfb1ace1a149385267a50a4a3c1b4926713c14a3e94791a513e94a3e0f4928d93da4a2e32884a522254a1632881e913da12948899258a4a34a244d692510a9627da928c9ed250a12942db9250a51306b44f7528785be196437b52858cb2278a941c14302513dc629b8f70a503023c1b0527f8aba3fba93ec32f13c5495631c86dd0d6a278c197907d13c220b41b4836d1f1e495293dc6d90d6949e611982daa4ef0bd418b527581de0b6a939d0230b720d02938c1cb03a615dc4f8526f9fea0b7c89d526d982a1f42935c23703e549a621283f0a4cf0b7c4f141e983d227ba932c381048e479a931c59b0d19495e08a832883d307a44fb86db24ad498681e88250d55497e808852ea4af07a44fb865b0d9e07a44fb854b035a26b292ac9e519fe271a0f4d25513e218d44f081e913ea18ac36e86b524c20db492f89c6a4ab07a44fa92550bee18ac93189e10c6e27a493286b313da41b481e88330d4a132c7e9865d24ad49960f49258a4c707a44fa926124be271c1b686dd1f8949860f489f50be618ac36e9260a4bf20b47c781e913ea1b742fc862b0d6a0da44f2838124bb091c1a041e98c5618b431889f113c2497441686e50b4215dc0f487e3138d497631689f10c5641f44f9859b208a1afa92ac62b13ce4954416925f13ea18bc316925ca4bf1b7492f89e124aa20b42f9862b24c31b0435a838106d2279292fd255105a279c31586370c6a49764f489f12192495e83e89f2a4ab279c92b925513d1495e92b89eca4b7091c4e352578c5e27d431b89e11f1e40ec2fc85f70a5a16fc92d91c524ad496e31792598dba27d292bc9e507020d0292ad25513ea18ac36e9072a4ab18b44f8925387ce1a92928c52d207a20cc360924f870e278a926c52d0a6e10c44f3524b8c360c428b8c6a122e1492631786a6a3fb16a434980808cf319e48fe5247828619f43389245824e03fe07f80fd0c51490e04680e51fba02c40679241887245ea91fc015001a02f491ec3f50f221c3291dc4bb247303d4088523788b2173239bc0e30e6e122a91ac2f704c60d8a919c0e30f52122a918c0db006e04dc08987150e0241e400380a6a45f3fbc1f4522d806e037c371522b81b600dc02480f50dde35e49135229805a00a40b3522782e2043a912c0f702d6043a911c6490af13a4602680491d211d1e3788747059548861c5837d07062d5a90fc54f1ed54876214842700fe01f419e863f0d0d486e08c801303fd48660458702a42f102c37952158b960a2a909c6450d71114e22985cca42304ec07a84dd0239133e26384cf0c51483e080808f06a6059a906c7130e0d482e0808628a41303d408752078e261d72902c1c303dd480e1158208a403043400680a4a3ff18ec2bb51fd8cda18a28fdc4db0a5547e607b816f021d47de04780b0a3eb0f04557859b07d947ce04280bd014e47c637e8704a3df04348e7811aa10f3dcc7da9086a3db1a6c8f487c90efe20c484351e98bfa18148f3d02323cb3e441a051e3812203b40584fb1a182477428081211f61477e11981eea3b708d40f64ff585be30d61978300983f05f4098805901f21c1c38e811a9717104c2a780e3091d1f1e1d587ab819a0eb202bc49300ae47823c9c7e3210a33fa2bdc5df162d12364d3880a86af18041a042ab85ce2da202bc49308720aac241805704721a447f982af0db60eaa155c05709261a042f682ab033615ea155c4930d0217b436580570872120436e86770cd60aac1ab86a1075a10e42408547155e47a44094357887217341538356855708e435f82ab04120eac0e286a10b990f9607c811880b3022c05e40578d02185c2ae860f07ca124c21c85ed00ae0164157819b08fe1b6c1ab40978bbe093440e405989260f942f680570aba476c11c86170ab6158421c848123be10642328ae3092610e4240855d0c2e477c7fa84190806120c22186dd23cd015e2ae91db0ab6157c21c84431716025c24191ed00b21194557841907da136c27d84b723c6)) (q (ReplayFast.packedGroup 6 0x194c1c3832f0f0e408a909c36d242511e623c85cc85530aa42e65309831a467a983c4dd02354c1607b82ff02192d1e0dc8b470a2d15ce2b98318a60704c407c817715e604626c2c10f1b0a145a7dcc0791f71076610a81bd03b14c0625585210c7a135297fd1cf021d00163ce9079000a0fd2804c1b92012043a7e0c0ef1f814bf604580baa5f7365c6c552f985160a4407580b0a5ef17142ad856125d602c403b80eb03de0a2a97ac569176d4bce04a902a983f137406a8c1ea5e332342a78c8a9c3f4afc70f52eb8b8a4baa541c1ad15054bbe06a8c2c8aa7183c2a992ed8dba1ad2975c29123be0a3a974c12f25cf03d408c52d18ad23272966d2cd1a7610346ac4941a5a2250465652e5827e04dc62852e3a0f21c5408752e181ca4b7e04680cea5bb010401f8290a5b7036c96cc08701494b5e67583b919a1477e2ad856123bd418683083eaa5ab34242a78d0aa5a7117c05852d18442086c64c52cf807a00ec65152cd882a10446984b71837a2dc2683c57d1a0d4b2e622816b19094b2622388d8a58f036c0718c06a40335e490052c59af2044a961c039007a312a960cbff02e2311295fc02300ca02c2659ccb319c2085c6644cb3844a086c65950c5883a43126b0cd550a9e358295ecc510a9e313a95dc16b190d4ae60b58c8aa56f05ac07b8e3892e3046c4b88516a1cf156c2b090e698fb320c63e82ff18754ad6026804918d94ace30b86230a0e11c428252b18186120a957cd530a9e357a955c55b0ac208dc0f747e78ba20f5c3f352a99a7a12ec6b44ffb894a14ba48cc2d90bdd21262ad855f07da41cc7fd455392321abc2a9836b06da1a74424529d8ab6157c26583eca18b15742af84ed080121260d9884890a30a643a3484990a216442d385a925520a1c16c82d12556185c31186250c1e4abc42389e310924a9c1bd8dfb1a560ea41d586cf253a066c86252af86fa185c69583a907564ab62a586cea55715744f289fb145e283c69fc657070622440fe8d3ea553156c2b085a903de169c31185c50abe183c2f7828d08be0fac775868509aa14ea428c6170c1e1a249508da6909b21344288080a54f211c4248080a54b35a42a78d5aa547116c21083eaa5430b5c94fc23d0bd54a7630b86d10d9e064c0b149198c1e389a2a9c5530dba2462923cc0b02e231526a3c381248d326e64d856919e12f7e67b83b919b9246648c8bdf1a8d4a6e0fe8cb89a8f0e046954bdf86da17142ad856117be4a6c6a381ef05a20a325efc6bb06d60eac14385c50aba158494e80cd05762f7c106529d8d760dac1d64d478b8a351c166823505194a6e35d836b07554a3e2d385e8a4ab170c0278055090d439e11a81eea1a704dc10d922aa00718d42b483009a8f185c94790129233183c35986bb06d60db430b869d124a249c8018a9121a649546a3901321ce2464947c23b1dd733f41dc8ce49233183c30b868b0aba426477585ef08be03b404080b10a4a032448c509985a20eaa6a3c927124a185c3078d470d0e17a484c85ea9a8f249c30b86230c4a157430785a70d0a08f43ef85051712431c6a38d6109ba31d292ac36b24a9434e1b590d324ab34ac923c38716a1456e16885eaa1a70dac1b69003152215745ca85db0c9e2cac35d869d06f206640cd8193204620bc3b68379124e249430b86230b8a18943078b5107560b7c197832703ea0aec14390c4a00706a4515455386d6185c2a98a2b17321b5c367854b1c3306a45484df9829e2e322a9c36d0c2e154c2ad855d1bf229a45338a0514da18d436b86d10d9e0de452e8e1923721e0481e85310a5e10c42518a3b20e6292270cc37905c21a6c0a989bd074e152450c89ef14a6195c40584a5134d37e66fc8151029a386436b8bdc9c332f7430b86cf0a962ac26fcc6171bf2386436b86d10d9e064c64a4f79847a0cf270cc60f1c32389e36e86b29c3f023c8154e198d5e0db45a18e1923720edc6728287182605c462f4e199686317c3c0903d0efe1e942ad8be50c46183c0b8810b177a41cc5ee8bab0ba210c42268533079a129426a8521179d37e66fc8e1783522af26fcc36b0dae058c64a4ddd8faa424c1a14c3982a246e22c4c64922b50f1e02483c71bd513de5d68516878f30e461b804d009638646ff84f70b0e16241e386870d1213cc92344f7809637fc0268e19187230dc6ee820d005a071c1e384f7253e049a1e3c63d078d37760268e1900fe01ec6ee8e1f09e6100401781269bbb012c6ff822f0462434a1e3c04d1c320f1c27d8e2491f30f041f643c7878e012c6ff804d1c32400c71388f91c3e37e403e807f024e00b46ee820c9bf323e470f804d1c32012c6ff90031c4e37e494e81269bf30f1c0268e19005e00b42008ddd9bba013470c860b0c7e3de431d92551c2e37e425d8569129d23e60268e19009637fc8018e27078e18fc7bc867d0c76377470b8e0b063237e417f856911f10f1e0258dff009a386461c8c37078e0514279841d024e00bc07f858908010f1e0258dff009a386461c8c37251e13dc94d858901fe0f1c31444f789ee13fc314528f809637fc950804d1c32071c947820ca54308b41178e050772382a94dc04b1bfe013494d8e18a53f01f403d8feaa537400c94d929d82861a3a94dc127200600b43479291845e0832947c5870b121a1a942c1bf03d541ce3219072a4e3) (q (ReplayFast.packedGroup 6 0xd12a0cc5d30ad9505e12393fd076e44aaa0ad06327dd504e81d8f8f282314cca07c5bf068950360478166a817482c0b354098e9e09ca9cad39527dd2ad60a88ab4a80f05bc26153b785e6095c9db5405808200fc14954038f120eeaa00d2230aee10941f453ff8872119a8b9c64922e54ff605185d904e54fee03d807505b54fe607580b2a7ef395c0b88dbaa7eb08e416d53f383ea2eba9f8c25905e20d9c1b1511d86ce447222bc4570b9946d61d191b4a7df128c9f553ed8cbe1412865cc150f4a432a9f5c4310a654fa604980b0a7cf3fd451052f9a5f2023c1484541896e15029f2c0eb016d4f8e32e858c83c7078c0195037805640da1e1c3c307d14f861d093bca7bf024c9384e9f9c8e05ac74f53dd81da4d9a9edd20b02c14f662518532a7af0a3c994917ca7ab014402781a487930f2425a53d38d32128c40649f38af227cc0f553d185a2407a9e7c38d202d4f3621c8d4f08fe4c4447c8464a797097c1d08364a79310e46a7931108cd36de1c686c28b8310c42e087c921261f446db50f5a052129487a882ca78f023c05a53c5813a05829e1c24d05ce07f43b7c327053e1d5c3b750418bda41042c6524b8c16492a88bc257222d4f065af839115554efe0a18124a77b097c80353bba5060c4a87ec6531ee63ed481185b920fd180639d881b1f6a3dcc31685cf21fa0d1430093b98b72408a9dbc1df03914ed60a7902ca767096414553b1a75248d27cfc2c504863e7a7c5c5d10aaa074c12187fd0e923e2a9d7c24d0e76421483f53ad8d4e206c7da83810ca641fc2dc9102a757095416882b906320a2a9cbc81b0b724e5a29ac1530d861b042dc85b70bfe14d29d4c029005a05826d0c0a31b414a0605a809125014e9e3a88826a207440c81153a5a2c24214405513785c244da92ec2e124b947f62d391fc9f63151c7d851698d4245a28d4c6a123512c162ab8b04973b155c5ce5009826e40229a2c13b26894c76202931c8e4304cc3904005809a0012918c17124612e2e09f8b8aa1871a8486150c780aa431a7ccc4311f311e0e32987828283105c0a051298c5e44a298bc183262d4c9635093248eef03e43bb535781f24d5a9a7c131269d48fe06c923ea45704c491551e98b6647a2802c4a3200943ae31990eaa60b04e498253a181b201629b2c0d901794c1e09a93069c3f00fc70f5227826e489a8f9c0d323e548ee09a923aa3eb10948fa443d887a4d92184c23506112b9610a8ae4a5b705b496d4ae384662b8a864c63b219120463278810901304bc404477b8c9e1dea3f7c6630fdd201e116880693cb271c4f25311811a4c421e3c047078d23e620c88f8a53b108c94e51318c9244c27ffc0411ffd1e0e1c9878320294dfe17a937e9b0b04ec6c2517f85a245fa9ccd093104e1aa29bec65b26f94e5e7da8340a28b054429845a3a7422e042d18b3505c229242d785b1176605448a283468b474e5c5de85a327322eec9d1c6d923070db48c153998b46173c5db85898b4216229cbd3a117024e5c1c09398a743168c9d08ba10baa4e7c5dd53a18b46096435093a11776173c5db855b1fdd4e862d1939f8dba4a522d1cadb0bae2eec36e85a2a73b0e040a887830689168e56d85d3176e175c5dd85d91742168c9ce845b0d494e7656d85d3176e4e6e2d085e8a7334e443298b5aa72f0b9c5ad5395a13e0d1a9c9cfb320454e462d585b123cd2e6e11c8b9aa71f20343b58326a71b03b405b538b80fe01f4104802d024d459e0f5916703d9050611381410de54e2601e878d0de6002c1ec538781d64d9a9c2c0e721d14e0e076845f23ed4e060bc92fca43348643874fc184763f0204dc09d013617329bfc2f30065480e0df9202a6fb1b6c36751258d4244929bdc3a70da14de617982f5087d4dde21c8d4f26eb0aa49b9c0e701314dc68b082df22954d1e30886190d154c5e98b80f9268d4dbe00681188bf717f42fd85c08d6f18e435b536d906a1b0a9b5c823182a15c29b4c55f0ab60fb29b3c08f1fb94d96055825b013d4b9e07a92e6a41304bc9044721866e1c8408c520b8206482a9b1c08501a6029a9b0c27f0b99075e00b81d6a6bf0efc579535d88a602c29adc03d081a41e29acc41d01014d5e0b68087006e038c098817700921b8c37787190e4a1bf408c811b02b2055c96d80a7094a33fc84f906ca6ab41e43e2851aa68b4d14087458b8cba162a9a9c4430a754b4e07692d2a6a319d433480fea69f05ac0bb81b8a69b485c9a5c70700b14d263378628a68f3e9c08c53458e2e1eb428c53438cba08329a0c16f25fd4cfe21283eca67b107c200533b9f5207ba99cc461016115ce31f8572a66f0f0420c83e8a5ff021c0534af3880e0fd23bbc13102ee2bcc08d47218eee1c82973c12f25fe4b9a99ac22f06794cce04280d301794cc62d085eaa65f03fc092532d8322490a995c0fb024d4ca604680e501614c9e0478fe0a42f013490b53258c7e0bc42775323803a009404053218036008c040531b831a4c6a900c6fd24014c7e32f865d08014c7602683bf21e10c2618481eea44b04dc91240938122024c2e6531b89e2467a98cc29d01754a161159284a62f060c02c52e380724b8a98ac0390276104c9715313831e43a28cfc145233d4c460728fdca61f11bc2e6530d880a0efc1fa83d90e7e1e6a985c37d101541be2a2906e8f0f) (ReplayFast.packedGroup 6 0x1b0c36085b906ad405625090148987128c1eb84c2a02b143c25f49a78d2e0b9c4d390148c030e0430054458ca65112a93c651220d54963279106aa47143c78354778ca651daa90c40d091d3d662ef824d072a3d648c2551f809a012c2c1551da0461d648c25393a7262012a8dc63b2a3509ae135844caa37196c2ba5519913249b48ba55178dae41ba8a9c47f21f3107420050978cbe1a32816c5ff20d915d62d093311fa615d42f490970d111f763ee902d22a61b0c81e85f30b5643e2a8ac62d21a93896712817d1d35544e186868e9f3317640518f989f93152c7e455118a964df2a87c6dd20e5389e2c88308972b18e47134a2f945e2e52a86c2df0c6e2032a85c6e50d55542625585210a09541e2a4937c9f6714c47d987d6945f06cc517550588fe1204066854c854b08b40e282a504112dc610a8b70a4371c743a0921aaa07021405d5501850e4e1aa7fc1290246197c07f54fd8c721acaa7dc4230086013c0738b9aa9f33c1c72484bb1e0153de21885d90146112c20691b29e370edc78d54f58872124c231472b85e21a8412f93e106c6026c0b040b5816a4f1c1328362803300643958156a9e74f2c31290a1a14241aa93fc25f24fd53c624985e89f4702847d154ab84aa0b44a5546f784aa0b4437b828ea95752ac15d54ef81ea4b8a842d08519fd48fe21887c8993f129464f5021a0424a142c64535872e14d2835c6a120d50f6e20883daa327101c91f51758c6645d22c1c64f0b053f2e3198fca8613174c8c941c383860c22364c6a10d914dc63189370a9db04dc97154b185ce52c4848525b849a496aa75c49308fd53a60e28210a9cf40ec3fc44e3809a012427154e583ca0a2aa71c0cd090d47be07a91eea9c309341a054df85a20aeaa6ec76d0c11536e66686a687830f041f5518d9f1e40ec8c654d985a217b2a6bc0c301e151f6066819c92e304d44b8518da31a14caa22c2e70d36128ca3e53f98d3a511286bd0d72045472e8e593f90882120a9ebc25527ad53561e684d68f9b105c37945358f9a3e4429a54d384aa0b4415c54d1a12620d43c0903d094a408ca67c5b70a6553360a89140a997033415d54c985860eeaa63c15127d551de173839328ed531612a82ba8def4ca415d45598ab20ba437b464984b20b6a0f1c64903c5530e9c89102a94310e4a5054c182a22ac2a5fc6a106c618947f754bd81fa04aa6bac5391ae952ee56a8f951655452e2aa914b0e7552e61fe83caa96f07f446f54b580a2013c0ce51c7a38e2082a59c2470f0552c60fe877d0eda0c9aa57c4a309422f1aa53c10b0dee529aa56c0770183030486e51659042206c407906322c952ae994828ca9530cb492b547da13651f441785b3101d529e3b08302841f08c410754a58bbe45c64028fb320511916322836922e1528e04d8166a0cf10e4833547d8d321af4417947d10594f3624993cca943124ca1d949f91f2118a8f3c3950bbe09348f3549d901e1f3c2964f7f8aaa17447bf549b9f6a1f827decfbd105d52667b98fb524e5160e2ed85829053091c2eb8828a107420c3544e179c2e29b2a4bc3811f1952569c693e50bdd524e3318628a92328ec1eb8a66a91f1b6435941e3a802078a8acc243058a4562a46cf730e9139560b58e54862f010418b548b8bae4eb2a44c5431e8133ee1ff866519f5521e1c3838b15f540e61c591c8a06340c42f185768fff155c2ee81fd0ffd1ce681c889885df0bbc17686df0e720752a42c4b70a75462e0a9918b0a5d434632290d0a90740f444c548184aa0b449eb547f83fa160aa3ec80f28f740ec8b25479892617b22dec6970b7951de9c893ac8c0b1a6c7c78604a247448c4025475819a353aa1dc4932876514aa39ca6b23d31cec5334e3b9c7a1abc71d46098efa47a22dec5bd0c12203c84991e9905e49ca2dec5bd23d151c61c58b02a7334e64405546f8bbe0e2c8e99022a8db3cec79584bb1cb551ae2eb9102883f107c2814f219e420ee478554698702519e1be8b20a8cb08b416d546381aa4c0a833c4930a8e419aa30d377115d097628285030c3e188c25984b100aa0972a2fc8af055e353aa2ec2e1164d516e73781711ba950dea1b8364a8b30d542e653c989264f22302c605101916662cc85ec8dab198c2a486d4a8af128464f545586fe0d1212ec25d0b99514e24993fea8a3152c2a28aaca89f427c8bb544d8926512e21c846487e310841f851d181ea04bc8e854498136502aa23c3a321b151162a9917aa887108c1f85401808601042bc41e383c65002875c4a321d551061be8a80a813175c86a82c5048650244114fa58bda3e942bb543f8ece209aa1ec61f0c463fbaa1dd311090150e612182c527f9501e04980b4a7df206c83193ef094620843d888230f4a501c8d94c9f8d2a0dec1738c9e9f0b0b9c3178f84a86f09641bb543582a214ca302c5bd0c0a0d027c2c4a11f0950ce0a9814d14c90d861b2836105e20dda777d4251ddd0f6e2b483daa863097c1d083608547012c02382a2a85f184c30d868ca85b0cbc1dd5085a10a43527c2c6591f0950ae7da90631f8d50a602980550b1d509e2e5828c8e8707fc3a1871e8e8f03843a35425876a3bea3d3c7a70915508e05e90b3a16606e2a10c0f7021947468e88118a83f00e401e84c284bb098412e8032a83b1a6c1738cff0cb2269aa0dc37d049a))))) (q (q (q (ReplayFast.packedGroup 6 0x2e1c63cd02727952dc61868cad05fa012c13482d116e2038467047478dd608bc664823919c208d46568d3b1aca17142ae87472b4a317425d8adf0fda09b46728b1098231abc1bb47478dd6359469d86230c1e13543758c5d04d21bac1178cc9009608e46708213081e00f42ae813b09761fb43a3412d8dd634ec6b2840f007a15742b0820d1992012cad18c1104d25694a6f95a7025a0cf417e830d18ba32b409d84bb16e2255c0688080825b012c207803d0dd60cb42ad855d025a050c62e8c7909762f045e18b5f178a1fb40fd83230e8e3afaad3c6eb1a25537e2e2855d009e537cacf41e58b8a4b7404082d90bda079414555a58c46183c26a4c118dd615842ad81ed195a15741068cc91aca34ec311860f18ba135425d8bc112b6255c56f87ed03a62c4459b833b01020b5460855a38dd6568636e8d82ab3f24744d281fd11d14a6e30b860f1b4d341e6838cb6a53312ec62e52899b0634f42b48caea04f056c0ae902a9ad3342c68284bb18892fee65e844717f5347e2e2862525120eaa58ac19306c51fb65e181fd16bd1bae340855d0ac208f410685910b8a156c37587ed131a26445f28b6f162a55e419d92ab16861f9457682d1051a0aec4579328962b171416a82bb01d217ba3f6c6eb0b8a15742b0823d041a1fb42f282bb0d0211d46bf47ed8d021a1495246eb8dd615742b0823d041a1fb494d4a8195fe0e1454047ed962a1fb25e9c5c50c4a15842af88e715fe23a41bd8b07204e0d92375c7ed0aba158411e820d0b220de41d586eb162b1a14311860f09aa1a042ad8685254a10a4311855f0c1e0fac3f9c45b09a51bae2ae8be916422dbcacf85dd112207f43f986eb0e2232dc1b38aec8fdb56843f688e916222c8447386810d0a4a646b48b148fdb347c34086850aba158411e820d0b220eac3f68ccb03fa26944d18bc325322f4c6b4c50f1ad14a663408685254a4acc0a185e51fda55e23f6c55b0aba2fa45f28bbd2b3e224431991c50fda4a645f54d1f8aba158411e820d1a3e4a6e5f48b2116de0e0c94d4d1f9a3e0cec3408685047a569495284290bca569c48e891b2b45569e1c18d2aab4b347c19d86810d0a4a9447488e70d0208f47e084292b473fb40404d1f8abe156c99f86810d0a15742b0823d041a164430b860f067a37ecacf92a52566332cad08d1f19062c42ad0c6850d02157c2ad933f19062d7a68fc55d03fa2f0c5e983830a1e347aacfcb4317d22c8469f8b6ea9370c24a4d925cab3b03ac9908fdcab3705c40b68c3aab33156c2b09584982317b4670855b0ac201dc07681ed1821565e2f686810bdd4aa65ff8d05088e3422641d2a918bd320664083b919055656631959382fa306aac8c07100da0b6aac7c5e31a2932861e684d4988f328467682ff188d563630b860f0d1a17843455535aa6a2fa20f2c0410b8a0a3c0f280ed0101562e22e83eaa9b715742af84f30801326664c856919793afe75f873a958b2b1453c81ab17d53046656826d182115b6a6d856c99cb304498882ba982732bc672826d182556262119368ab0f156c2b082832b0b08cc0f65583995615a469a5581801a489a979c0fb25e5334e67683b919a555fe0d681b3138940be16a85ea97a3109c5e84583a0fa40bc2c1474b8e961d527aacf551e1538f608581d31c793d561db8f54a86f50dc1af4da5807e010471e81711b4955f629e8f40a38f471c353557b8a421a1aabcc5a70b520202abbd03b0dca41b42fb90ceaaeb01540279573887241eaab8c92703662162ab7c661285155b623685e88f9316742c545fd8486175c1c585df0d2e10c43f1882310361f247b985fd23914236121908caad7194c1c38baea3ab175c1c591d5239155a61c3904ea08b18ec2cd9044aacf0aa404c556589ba3a6aa11c171010a508aab1c3b71e4d4d6602a9358a97310e41ee94b8aac3050c984555f9e52395c25d8f36aabb0e0492e538f85be18dc197938e871f17741c754d1848e529e1ca93bd8bbe20729dcc65129a1475e1b493bca31b1a642518637294d1ae61b5825923ae1ae26dcc1711b710d2625294d1231a0d2441693b8aab7413c8178810aab3106c20055578ca2408aaaac5f90d4d554e25086510b7952c632b94b0a21f128c887448788820324243540f8702194425281510a665344a07512d82a244b2aa8c37d1dfd40fe2aa85cf207e1cea879c81b0d5533368798ccd22e94eb631693ac903b2074aa885f923c9554681185f3103944de1bf9136a4e720cc3c082e70ca649caaa7c5d7048e1e0441281510d4e17e41a3511f8ba2447a5bed03d10661f54849835787020d5a1c7c38f212207f45be829eaa9b08dc0f6554b85ee098c1b25549812602baaa3d2711b895516745817d1c1d550e12182c50ffd0f861f084d6a99f3dcc83184a5299e40a2aa0c63702160c12a9fc5d522c145ce1b382f122e554f604780328bff181c2ff85f729870e049cbd39129864e5c353553b8c7e010418a52b1892a4ac2822c661208a1632a75c43929d554e60258b70aa6f09ec9385535836629da894c0e7055a5192880c3d721e64404894549f88720334249949f090144268319108aa670e341c389b0aa630e2c361552f870e1f5a8c3c38b230d54b63ac86c2a493173c924552b9dea383414c8ee084d716fc13553ef87ae173c9f786a6aa533df481e8f9286af) (ReplayFast.packedGroup 6 0x4b4063891b076a333a48dc3b7018d22c648d891d018e0de42e2862524420e241b29027151d031e0638b6f018e06cc51047c393062ca23aac991035a22c22b5c31506ed0c6e2ae8561045a0832138c7c300a615aa063c271018e0c6c3aa812d0c4a15742b082d3041a2a1c55a832f1206268a55ac27106361d540968ab519d92a1e09686252a761bd42b5c5c50742429c3e1431b8636031cac3856b04e204b4312855b0c1e0c54161837105a22c8c5928af7065e3afa4d1ca870dea1f0e3128c78818f031c3e189a3156b0e8437ad57f1c2d031e18d856b0f861bd4312812d150e031c1b94a87aa762402063c12d0c4a183c0638314934704b466940c78b8a3f5431186250aba15842af8fd905760ae41d680c7032a063c5ea46f585fa15ac18d87c3156a2a1c2ad86f514e606a455f46f585fa15ac18d87c313462ad454382df0c6a0cbc562957f0b9e1bd45364ab59346052c17e856b06361714312836506e52a1e1d0837293470bf43e1856b063617142ae89a31fb20ae40968373069e32024d1c2fd0ad60c6c0968c4718fa266e1a7837291b350cc55a89c4900f054c89f47c384e21d564fb81b316411bd60b591c68ad71b742b58553025a185c312855b0ac2183c344954d062915ae18d856b025a33f409686af19ed15ae2b586dd1a5515ae13886f5065e15aa37ac31b0aa60dba375c55d0ac2159e118820c8637183c1388d0125da04b46758567065e04b418d856b95ee0e8454381a91419159e2b5856718ce04b42ad855d0ac20eb40ba818b032a321496b8c250116201c06a8cb701761c1c39e831b168a2d2c59791df0c5a32748428ae48acf15ac0968ceb0b8a18942ad855d0ac2183c1908cb7041a3f641188ff9062232746898acb168a2d2c5978567210915ae096832f19d50c6e312860f062509c62ae8561052a08442b583ab197207f40968ced065e2d24375824d0ab62fb418d86250c1e53843bf874f0dea2fc42a98af1058a174c13881cb06291bd62ae8561052a08442b583ab1972156c0fe8bed275e1baa2b5c6f503fa15aa37ac55d0ac20a54108812d196a0cbc31285c50dea0d8c2ad87c314ee29cc50685dd06ce0da44ef8a790e224a5c3aa47c38dea0a542ae8561042231fc0b58c3e8deb15742b0829504221bd465c834f196d1bd614a855d2b3e07f44d19027158606a453b46eb945e07f458341e580fa01fc19e412d83ca04b437586170c1e1bd40f2812d0dba212237ac4230a2b1b7434341e58dd6079428a851d8d0617a228ac55b0abe04b40f2842307d6145402186eb093a2e6c34185ea83cb2f0c37581e5128204b42ad855f0a3a106447c83eb096e110c249805b0dea1f0c2308817194e33046038c4f0096036c0b8813f246229cc0e988d88f87188c30784d28deb156c2af83eb088632a46618d510076012c07192e50de9016e02d8417082a354202dc05b1ac9147628e856b8aba54d228ec12d17861bac311860f0f8615ac4cd851d0e8e2dc62108adf89a64da228ec409009a2f0c37581e5128204b42ad855f0a3a0fbc221813f0a9e038c4c584908a3b1024026851c933710240268bc30dd607944a0812d0fda1d1c4cd85390a3b12dc09f854f01c614744c58bac93371bac09687ed17861d1c4cd83e30a79266e2ad855f26d20fac3f9c4b70886205a3f6c55b0abe4a8a3a3cd590afa33022b5cbc30dd607944a0812d0ab6157c6a58cbf194a105c025803b0ad64da41f78421088635046a28461180a037c85a456b896e04b4311855b0abe183c2b583eb08861fcc40b8d408ad704b41f1853f1a891456096855b0abe01acaba83ea897b15ac6c141e5846a15842ad81ed0aa6439c18681cb025a0f345e186eb0aba0cec25e851513522fc45bc81e5084217b41688b2503fa0e0c65c8d1f198d14562e7862d26d61cea25ec5610ab608d40f690e7061a04b45e186eb0aba26745f681e50832341c689412d8e8e04b418690e6825b1fb434187ed0ab62dc45b9855d17da266c5e186eb12824b3c3a3812d0c46183c26a8bc117ca2fec64b851517e6314425e84b91abe1abc5f791850b2e20843fb91551fb60b7c56f45158a2a317264bcbfb189634cc09d8c5d836e47aa5fdc411082e34ca56fcbfb15be076466184bb187d2fee65181d919792f0e2ae856125212dc63f686dd0c46183c3f6868309aa04b4ac1854309261bac5b88747065a170c2e286250bda119416182872a020dd49fa93cb06ca25fc1bc8ebe96e3170c24e89f10bd92696697856919491fb63a386eb0bd6561c2f480ef0472185c90e855b1fae051c9448c968e8f1bac30b860f0e8e1a1c3a3812d0c46183c26a87ed1ad22692588c56915bf32a425d8c3c934b156c5e092d11a091fb631187470c1e13542e1855b0aba15847ec823503da1fb42f38ae305a211946b48bc316be2c445d181fd17f633023f6c7470ac2156c11a81ed21ce0cec02086230c1e135437585c50bda0a3c0768d6912b6125c04047478dd61a0c3a384270bd11d1e0a3812d0dd615742b0855f0c1e1a0c2f485eb0d6a08e4077820d26464c84349803326b226942b5cccb0afa3532096c6eb1b061a0c3758d3b007a188c312855b0aba15843078d65081e1d1c10695a3025a3324035807300fa0cf4ad3830d18ba1354656813b09762f045af87ed177a2f142b58b11035a2aac5b88adf210a)) (q (ReplayFast.packedGroup 6 0x14fa18dd1f10149080608d87230f5a146a0f8c4130a3507561468376837b117c2a1411d88be4e32009c013189503762ae855f2ab1004e0de8cf113460374009811d02e2300a08ec0dd00264aeca808d0481bb06f46788223043e335c1898ca280270c6c0de8cf10272004c63580f5023a300c0ea810d0fee03720eac1bd19e2156c2b082fd05fe328c682828903e104760098c6b01ea0c6c69881bd19e204e406f80dd021a0bf417f8ca306264aac2f640dd81ea012469881bd19e204e401c855d0abe1c3c38a871920f2100c96684071a5e100426d811d06421bac65e4013863634c40de8cf1027200e402884d90d221dd438a80e301ba30a402386ef1fb61e6c65182ff260a043464380f3002607544288c0304da335c100833690a315842af803f2a791e6e18d8d3101c600e426c81bd19e204e406e8c29008e1bbc37e86910e2a01442ad85610abe0104189879b05fa0434079800d01ee00cc643808f18060294134954d0bd91e6e0de831319ae011c67881390072156c2b0831903e232f4134885081bb0c6c69880e30d221c5426c8051037a33c409c80390ab615843cd8cd71502328c02092f3190e03dc08682fd06324aac0f88d05197a34ec13482890e8a300c37e80dc95031a4438a879b19ae0c6c69880e309b201440de8cf1027200e417f9305021a321c004801325e61bbc01f8fdb180609b40ea479b80a206f467881390626328c17f9305021a321c0798a8725e51a4618d87f70d211dce11682ad20851a4601c831b1a6213640de8cf1027241e40258cbd037a33c42ad86910632328c17f884e8d2318942ae860f1fb20c5226cc4030826101c5658d3281bb021c06e80a4863706f467883b9150106f618d86fd037a1e6c66b8ab501c22b1409b87731fb635e41db8d191a0a0d3c34893671fce09a42a98ca306e60bf426c801302191a463b9879b19ae34141db8d19069e038455a8137063635e437e85c518061a440529201001a0bf455f828d06dd2b1607680e9180630a4348808501492ad63b981bd02e2300c9c18d34950f01bc0c48122855f0abc989479b8f3606f23b9cc870ee6300c0de831b0dfa4b6c3488a8199ae1e6e2f38d3c8ee7321c07b879b037a0c6c6bc92bb026e043417e90e719462a043b9821d0442335c2f28d3a950306f454086851a762b445784a8181da00fc6998bfb1502102469d81431a5e08f47f4479b80961e6a3b9c1bd190e03dc18d8d79257604dc08682fd0ee6335c11c85e50bce4a6a3b9c137190e00e407086f30e0e1dcc614938105321e6e5e18cbc8ee706f423a8d36837b06f466b8bc3197a00e402582171a622e2c69986831a791a462ad856104d209b48ed8ca2837b06f46148691180602145e18cbd0fee012c5728039026e2a1c65182150de61c1c05e81811a3205d43b9817918d6438c6434691837a30a411c8bc3197a1fdc0258ae50072156c2b08ae301d6328c10a8d05050e540416d8c87052a022c09b81790de61c1c05d454181ee2ad20dec79b178632f418d87f7158a2b9409b8d790dfa170c601846502e206f41348553014a003469a8541021d06f6651821501ce08e416d8691052a34640de924d070e031a562d0e7061a34123cdcac31a090c6e5e18039197a012c5628c6b025e0c6c57886ef0f361fde0718d308f3732f45628c6b15e21fdc3cd8427083610a46998d2f1a7613742be83f88fef32f45628c6b025e0c6c01c804b0e362bc437780f50c2e189430e855d0c1e1fdc69992b3218e34bc9088af7260d1fde65e8ac518d604bc18d803900961c6c57886ef0fee185c312861d0aba183c3428d3b15f2136c8638d2f0afa165257cc0f5025e202408e8af7864634643b980e119ad2bc65728a810d0a34ec2058d2f08e234da540c4030c2e189430e855d0c1e34cc20492b315012b966988413259a1a146994ac59a7a32f45628cd7042e012c01c86811a762b4409b80e10ddd2b1669e8cbd009600e43408ae51a761a0c10d8d3302761bbc07185e71a610c6e10d831b1a751dce0be8c2901ce0abc9898177190d1d16025821b0ddd0c6e3408d3c8403312c18d8cbd0c4a1574307832d04020c4c0fe8ca3062a0bfc50441bd8096328c96781bd0e89080619683130ee60c846358c4b194606f43078139258608640258617158a34f457286e30df208042f18d3b0afa34bc578841d0d192bc62ae855f080213ec69b4ae595a2178c69d4ad188062fec2058acba9b634ba189c6250c1e561c18991de8ee7312c09c8219194606f417f81ff0df21dcc19b4ac581c2335c06a80db1a0a30a46018ac3811a02ba55fd0e718960bf40b88ab5826e0432543d5871a092a068638d2e93470ee466b498385820c6c15e491d870e233a48dc38715f122c62ae8561074208422b5c0d501c23082096c17702f23062063c56b018e04b41c2957f157904b6063856b123622c448e812d06f62cbc197837319d5246e48d80c706f22f4c458891d0b8a18941ae827119620dda48dc56b0706031a458c56b018e0e0c45880c706f22f4c54048b1818e0de42e2855d11623f6415c82d12b3122c609686250c1e0c523e1c38506f62a522b5c91d123622c457f812d05a22b44acc856b0ab62dcc09686250c1e0c443e1456bab321894307856a923b246c096891d0bc633f41da80c6923b568409686170c1e164436e86889237) (q (ReplayFast.packedGroup 6 0x2b8c3f581130e261c8c684958f1a26004c000929d0f36110c20a92328153004c000929d18a900560098001253a491c00a95010026000494e8d0c802b004c000929d165d0006009855b0abe164c3f68001084a4cfc1f584b70886118400a83ef102e31440b88c08802b004c2c987ed000210942ad80150bc64a942af90610b22144200ac0130b261fb4acb80150026164c3f6855b0abe000421283eb08c24b1c99f844320c216442e2855d055e35446288c0919ea330c66d803902e2088c02585111ac202a42038d43155e11f42a38c2f05761dd40b18299138d1446533856d14d50abe00985930fda0004212855b0abe0fac230933f088612dc157881707df301c0b88c4e855f004c2c987ed000216442ad82af0ada299c1f78510855f157c2ad80130b26000421290610fda29ac15785118a9e33621f7c0130b261fb42ad855f000210941f58461258e110c99f887914ce21d46b0854f19e6301c11180a9081214446a08a5508fa13ec2a38c2d18de05f44df42af8026164c3f6855b0abe000421283eb08c24b1c2219061267e22144408a6b1ac2153c6798c07044602a420485111a82296423e84fb0a8e30b4637817d1385005637580018002005410d8a81178632cc5e189412b0e32da00ac00115020054873830d1a25020e07382ae80b72f0c659401597862502000c0010106350c00a80130b261fb46a880e31aca016c2ad855f25ca314401c92170f520fbc25b8b2287df000462892e51502020c1fc80130b261fb46a880e300b61d1c64683ef0d2230221f7c0010026164c3f6805b25ca31446a880e31502020c1fc80390dde35e46b28d43242e1ccc00a81712456489c0dc8c7101e603460ba90e08107005400985930fda00046a880e300b6156c2af841907d6110c23092e518a2122c6048adf02e21ea443886f2802b000400985930fda016c2ad855d1ac2020c6048015155e23e427d84b718e248ac95e40a98026164c3f684b725ca4af437781710dfa029c00692e2802b004c2c987ed00b600040418c0915022b7c1fc8d43002a110c9528d5101c64b9495e86ef02e21bf46bc80a701520034134810d05fa304496a40158026164c3f68d611aa2038c2ad855f07de0fac25b807d25ca4af4030817124561d1c3c892e318e24bc400a930909b62bca041c0130b261fb40008d5101c62a0402d855b0abe118497292bd07de0fac25b807908320fe43a391f725e1000600985930fda0344000854f1502004c2c987ed00b62b441fc813f0ab6157c04180390dde018437e8d790f221eb45a483ef096e1f1428c4b498026164c3f68ad10a9e35042218461180e05c4053800d0022489c28783f48107000400985930fda4af2002c6ef0dfa2ca2000ca810026164c3f6805b15a2156c2af800108860fbc002808316912dc60ba928296930fe409f84b715be402a041c59300261fb402d8a8115a2157c2ad800108860fbc25b800516920fac03e807907f204fc34893290162009c0418b7100721d1c37984f71912306c38384db09ba4d94631817502492dc609f8c3b182e42e457c4b4987f204fc00987ed0f8a313c01c84f6800b004c3f68acb26524b1a000c59300261fb402d8a8115a20fe409f80130fda010c2ad855f000a12dc9b483ef00d611849638adf0dde018437e879f091635046038b29189e322c0b880a726c6000461684dd25e631ba594c16d25fd2b7e01c803717ed0fe65e18af0800b04fc00987ed000a0fe485787c589b604fc00987ed1a82013426e8d5518de050c9848c8b189e1d1e0b58ade87f3004c3f680d181a22b2c963808d2671001609f85170f7e1e6400280e301c22b2c6a08cd907f21dcc3a340058a2e1f1459480051a812b4600985930fda156c2ae855f08322abc47c83eb09b612dc221846115a24b1c5a44ad18b26004c2ad855f08320fac23087ed1ac2153c95e8ad1180d2d2609f851716521eb46038c4f006e05c4438806096470fbc221848a95bf03dc9714ad18026156c2ae8aaf11f213ec25b922b18dd164e311860f00262dc400985930b86119c3cd459380261c8c2c987f781c6354a2c9cb231ae22b442ad80130c46183c26988f925ca1c8c591805b255e185c6af8c551a8a00e40268adf191e136428387f70b252b7e2ad80130c46183c26988f91a8a1c8c6a98ad10f36110c9728adf1646016c9578b4916e6136c6b687371862065c094473782f21cda5b9c0130e464abc591805b25ca1e6c2218d5316e6146c6af4b73a16e48ca2c9c55b0aba295c2c98a54969331cc3fb877695a3004c311860f09a64da403c855b11f22c8c3918d7115a22cbe647816b18a92b4626c9367256a2b4459745938b264d52597d2af1abe4b9402d8c55007234341448cab04424d5256fc0130c46183c03e8ade9653104c24590ad0a2d2c8e6af855b0abe004c21283eb08864cfc25b8723102e354a57cc17927412bde07080db17f92bc6026804b197d2b962a6847e95a31fdc6a24acb81c64bba562c039007630f255fc44307dd2ad65cd8688950f04bc8f74a818c2e183c34649a3825e53ba3fbcd5f09ba31ca3cdc6230ab6157c30783ef07d6108c26947758fda010c2e186230c4a157402a8aaf217a120c27d81048e47156c2af84212b1515b631685cf0ad91a462ad855f011e118481a933889b3014407d885088031abc29e43378d5e) (ReplayFast.packedGroup 6 0x25a65be906c92bb00fc08580a31b25218e2c389349077010c352896912210f6e037806d008601c403983db10c64c044bb895d0b0e25844b6950f127612943f6883b20d925de02186a51221257643183db115624d43ba87ed070e010c980895d12c125a63f683870bae3e54318882120a21db44c9956b03ea1afa4aec7ed0fc6254e40d8f73202d24de161901e926b010c35289969157010c3528934910b01244d1486387b6010c352894c89af19742ce868687b72b1426b83da90b740ec83644d789ae1fb4021930112161cec48b950f120e24344298431094a43d42ed891319621b7445b929309123e6226bc04326021fb426b895d0e76261ca87893712d210c4252852d107740f4419952e89af01bc00e80432602049c31e8acb105a40ec39d88852a1e218c26b88ab093e00fc836885b107605b40b58d8e90c7543c02193011156254c42d907110c5254e02193011076052c01f816d02d64bec3578d92915706cc434488592ee010c9808965207612942978883029605440a7892f11560e84a3e43db92122b2c4848ac5105e20b43b18f8f110a22f41ed89a512412216442951512a5221667f888503a60b7c31a8c3487b70f6c39d8952934b33fc4d24adf85861e1a562c7ed10363dcc562952f12112b2ea9787ec958b2b2c5624ad18dba14fa565c7ed0ca6206c7b983870d812b1602193011036418c01f890b289a241c838890c95871afc46349a5996222f2442c8f3124222146d649359962231244fc787122d22164798369124122063578dc690f310c487a45798082010c323857890eb155485d486f8baa542a41dc52f0a62129421889348fdb1fb43e248178c5e515a3fbcddd0a5d1fb63f687f7036606a444f47ed8fda1fde1d3924c8fdb21bc0d6883a8fcf0c1c35a47c5931a06cc44547ad86d236b23d4cd8b02da38b23d3c9290b0e24ba3cfc9110b0e245a1edc36b07b51e6e1b38dac8f230214069831b2a051dd602186a48e8718cc3f3473787ae3e1a2c3c64128010f6e12a92dc8583014c02785cb05810f063d3936280c30efc030931d0f2212dc8fd83f483af15a40eb83da856710641e041c5808e37a40258e7f1d2231dc63a82b308f207141048e91009639fc39b8587008e37a4239822d0bd91cde748804b1cfe0acc63b80471bd231d4a7484788567011c6f4804b1cfe3a4463b8c75056611e2391c15b05f24f2a0c3c18725f91c361c6837f160d1bae06c935a8ad71a7435083728a3318f45128639146215ac513851914663dec517864f0b27441c514456b9456164c287856a8b27146451986510c7218f431d8593146228945168a2f0942492488587c88d2309ec88c45938a3228cc31c863d0c7628c45128a2d20fa1d64924456d8ca6283a28cc5190ad718f451245198c7e12dc31c83730db655f200ac001079a15a464c8c9b06423192009c01301b603545fa92c708ea303a009c01301c600545658ac31a11144601f808d2056188c3128104802b004c06a80150bce30da1f7c001079a26942be8c9887d7194c1738348802b02349698014855f0efc1fa40a98e86046200ac4751ad9004e07080e30ad62bdc66c808d25a63372000c0150026000494e8bdf0d0635da02ec67f1dd5011637e8d792b02029a00ac0450026000494e879b0886562425b80a91816036c1578d45002a017464742af8026000494e90c51ad900560098001253a011460580db0f36170c23385e51ae202a409b8039002a110c20582af18624d8c37f86fd242e1d141138cc5178633da157c01300024a743cd85c3008a119c2f28d71181602a4ac484b70086013c3b992f3198a434c639421581b6017691291bb165101160098001253a3154022950100260004ac484b7253a01741f78c31191e489438790ab15f1017609b80452a0203ac0098723002a0004ac484b7253a108c02186230c4a013c0468773205603cc082814529b602045788d45042608ec02e92e3080e102c6ac405d836e004c3918001253a1fdc022950100261c8c00a8001253a1e6c22182af189e30ec10a8c1702f20fac38690ab0f3e1cbc0dc805d09150fae0bc8058842b15842ad8ae3002600041578c3d0e46313c0229501158a4a743cd84430846010c3118625009e02343b994fb205630fc62081050096085409e94db189a101c24842af808a54040098723002a0004ac484b70846010c2e186230c4a0abc027808d205603cc0829009028a536c0ba847f09e204a2157c0452a0203ac2b0855b15c6004c39180150002562425b842300860abc5cd83eb0a22146463180130002108c39185c329b6120228cc0f702f24022288c13700260004ac484b70846308c60d8c2d183a306410f94db18560134203874687d7004c0009589096e045428842af826e004c0009589096e014402a83eb055e144607a9009025a564a157c01300024a743cd844318da306463184070e6d011607585610ab62b8c0098723002a0004211804301520abca7d804517350fae00983eb0001011602a8053008a0144565801300024a746a28d0900260004ac484b7253a101c6558c73198a08544d142af815204dc00980010ac2156c5718ac5002a562425b929d0fd6044c38a82af036e0fbc6558cf71ada087c8628d45009a1096203907887df004c000872307d74a746a942af80260004ac484b70152005409b85610ab6)))) (q (q (ReplayFast.packedGroup 6 0x78e03685df0042078c46482c7049a1e0c48b42c780da177c010803f008224bc12c879b051a23fc161889e84170ee46d282ff1c91078e163836b03c61a7403686dd0592082c51788ef05de164469f890485df01b436e85df0bd60b0c3c3890484171a7416386dd0592078c2c3803f008612d42f58591289a01b41ca85df049a421c3f0801f00e209ac1058043062e0bbc328864f097224fc4b18fcb26022542177c06d072a177c12691ed210e1f8401a91c923ce20c42fc82e1211e23c441c88f711fa10cc217856f0b0207e417744b580da09341ca869d0dba0b242a985870bbe00fc0218279289a173418b842d23d90c5e00f807104d6082c036831705c2479c32784b90ba224fa18bc8f10ba223da164d00f0f924a4c13c8770858f21040d988c283c701b42ef836d06d222e41268783116d025e36e918280db09ac037806d00e201cc95381b311b9018e1ca879e8043010c3528021062e025c1358063119a22cc47081d304d622cc351803f0082211c1bb8da080c70c5c03188c50e76206c7b99053116d018e01084b500c61dd47ca881b1ee6414c48840638486177c04b869700de01b403880730e7640fc4118c1500c6028c2228f871099018e39d881b1ee6414c411874f012e090c2ea827503a623aa010c317012e110c1358021058e018c3d388b280c70c5c04b844300420b1c2ea85df00c6231449482430fd9018e18b80970886008416385d50c5a018c44988b880c718b4414873b10363dcc82989048043018c00e801b004215e40f142c785e254ec1968097096a09ac01a864b106e22cc46a88e1108e1de448e873b10461e94051862d0baa51ac75f81b30b6e0b2416381af08965484226464b85e254ec19680970c96231443b8819014617cca04464b8716177c178953b065a1a8404b85d5096a18b47228ebf22060b1432888bd118e192c45f431780820c5c31f87ad06ce3eb23d6c317008644c404b85d504d61eb446889290bbe0e2c31691030ca624123d6c0432262025c2ea826b1dba1e7c47093ad119d0c5e25a88010f5a177c18b80970baa440c32886531216010c9808908900318b431887748f5b0c5c04b85d5096a09ac46688d50c6245ac3bcc26b0086194498088d6862f09ac7724097896a09ac3bc809712da234c47888bb071624cc2bc893b0b9e09ac46985df007e01049d2891f04b20a341618787120d025e3bc826b0082010c911896d11a624ec45d838b0c5a173c18b8367012e247a3cfc24d27791de625a87790f3e15e413587ad05e254ec196896d11a624ec162838b1d7d1eb601f80430f5a513448f47ad8bae091ca5387ac8fdb0e5440e47ad84d600fc021944d11a51e9e47088d1119e18b4a45479f8c7e50044a6862d04d62354162838b10523afc490832d05e254ea3bcc4b504d61de446a88f30bbe0b143c389088ef309ac2bc8779119a23dc2ef838b2a5a1cea3bcc57904d618c43bc88e121aa074c41087631fea233a3bcc5df1f2a206c7b995308eeb23cc2bc88f6896b12d4317826b119e0e2c038801f0412010c35286bf100116f60fe956a8973010c35286bf132512d61c3807104d6007c10486530c5e1aa440d8f732072413c35f88e287b70b7c43a426b996209aa18bc041280a0c3c161832d1d7d09ae40184b907b609ac319862f062e1e9c3d68934862f12e43f6879f0c7e0f6c25b806f00e652cc2ed893510c6264c36e859d0cba3dec295868684d712e43f6831705e21de4401831705ba12e417884b50b0e09ac1ed87ed0b7a1dd432994b3204624a4416855527a6248a2dec2dd09720bc425a83db0fda176c42995530b7a242c7bd891290a70bc43f3892a8b7b1fb432982dd09720bc425a83db0b7a128c3f387ed0bb625ca3f3c61b0c7e1b742ce87e7202512d613583db0fda245c4978bbf2966554c2ed89651ef6267a18bc7ed100609ac25c87750ca60f6c18b88830b0e1eb443b88570aaa091c4d384a310d10c5e401826b17061fb41ed84b90c7e0c5c13587750ffa161c3d6896d125212d448f47fd870e33fc84988350fad1dd625c83db0fda245c3d6890510a62434251815116fa14ba25ac03f00860f5c05188811b9109ae13585d7097218fc1ed84b70fda0074010890d070e4214828892312e61a84178855d0cba18a47bd84b484d71dd42eb83db0fda549c135891112c20e1c8288f7b132509ae86a881b10461e9445583db0fda549c48585550bae1a5c01f8043289a3dec483891307ae333421885db04d61ff2455c3db0fda20ee329910690070f6c3f688b7070e200c46488ab1c8a230446395270f920ffc45f480389721eb445c88b711820b9c1ed8587118a18cc3f683870ca6128c2de44b987b61fb434b883b0aaa18cc25c8cb1116a22dc329838705be230425193d3271e20b40fa904f158512e641d895d1006074c1ed86330aaa01bc038833d0972214a401c1d304d20f6c0208e3d0dba200a25cc3db0fda1a5c02080430ca60cbc9378e3709723b0a4aec95d11fe18e436e883b07b61fb4037803f008601c419e88eb070e25dc47e904f106230544c385911f965134478498787b612dc03780730d121a3c32f852a92ef19742ce8da692bb20ec1ed86330fda435440d8f732a5e23aa41dc04310761a9447b483b915620ec431895d127625b601f80432899257641d8863132e0f6c36e895d10ed) (ReplayFast.packedGroup 6 0x24762c88b9c922f00ec01e86350ae10d1e303834692270da416349118946507a486c6311fe9000e006800301b2452405e418581f206140ab401b80362f42138c01b04e1242e00d90269213006cabc490780364d62482c01b2a3515d600d85749203006ca7948ff803645b2322c01b0c89097600d825c91fb006c9bc48f780364dfa479c01b173523c600d8fc091df006c88d48eb80363ec2473c01b22d1238e00d91dc91c3006c8d448dd80364302364c01b0d91235e00d90c291ab006c819443f803610fa21dc01b0875234e00d905691a3006c7f84033803600ca040c01b0101233e3508162919b177c45a48cb9b7e09b476448c98c46535400048c78d3e524a462c01b0c420be417b825922d9230e2aa863505be2032460c01b084e425245fc63327dd22f61c38fb2884b013421248bb8d32443a3d6c7ad2405011606d804483af08840eb48b9962200021a4c651069122de01d9538916b19449c948938c5a224a1ffc54707fd1bae02386ea9167173c9d647c3870e1f0a431c39324e5190621c92b0898718cc26145418c82218a008c12f00210abe20282ae888305ac2a0409f8882027a456c6d90bd522ae06a9380896312c4a5c48a981a6540a44fc63f2269227631f9124862318fc18841c58092071244dc64321ed225e34a937091271a548a5488b8d324592441c4392875220631f93ba90ef4da491748698c624e62431d031234d215e1dc942490a70e1c87e4447807a4c72010c37b2999004607a810c800f111c9c486ff014e001c0088020908f0a149c3442581c61092420c4470d2520de1da8f148eab1b947c782e122c216c41a046c58ca2530a332c04f00aa12142a687552aea1b1444d889d106e199445648378d4620da332d02520fa199445446c5835a1b1241cc1791bcd1b16aba8755009e01544b58939090219944c284311146210446f839f0d8a20b481d88390a61210633289850c9e176c160837921ae20a44a546658cca50a241cc14f10e520a625588288e7b12ac290873c906f2e54456482980aa0144290865f0a0d200e0c0817f1bd1200644c926d1f951fb6a7888af092610e42af855d00024cf41e68481289a27c496f82d126211f16a7888af0476124c21c945308c603ac1e68001209641ac16d47ad80363f6432e859d22b64a147ff863f0ae91e9e23d85cc862b18fc18a479f82d64c123cdc4f12279048e0a18123025213f407f42a58d7e15740ed900f054a3fba3bcc0e721d210e41544005806e00123bac17702350fd6384879d017a00441fa422f845e1f7a3b8c40d007a038c09e86ee8b1f00dc06986e28a1712ac32f8946890f03341d090ec87ff006c33283ff0b1e538c2438207087e4304090850a8ea719ac33b920a8e7b18f4269469381b62ca2330c29b05323b9a325ce031bfa0a5c70845c1895e05822c3c65f0c7a55ea2c0c01b214115e672d81711b7d00ae015802f02cd12e61dc8f1a896b2af45468393152111160c590e2886700ec8e0442f8c7e49da065c1350235027e13080cb013d0f563c09093207a209c299838f8b5e1aaa18bc293051e07040f742fb803602045cd823b0d110bbe00d80ef1f822ad2151c5a123fd09aea66909f27d5099e00d8051173d01c606c80be80870c7c97440418c5e428c9ec4021807a111c20690f08037006c01087c4807f50e43a788232341007e41186aa803b172c232401b80361b6c349401b858e010c00e86d70035007600e8369124a06cc42b401b803a0da4021826b00361984038909c80370a8c2c8869b003a09ac00f801b06d20db4133959100861a7401f804126fa17bc23685cd182622dc173889685470074135836d2b2217aa14fc37b2961078e0a984a50fed01c695683a880df09341c7401d803a01bc135863900861b5c8d395910d3a01c40f1834d067a4df4775826f8bde082e23685cc83c7493402141d98c6a45e200ec04304d60074039c3a92499007602186d70cb618e4038806f067a1a2c00f801d05f61a740398b950fde14ac262836f0aa618a2021c6dd004209ac473804303b2255c839930112f625144b390710fa21d3c0f189012306232ca1c888a83c700840ec895712f641cc4a280432602259c83887d521261f443a786390b0e266413588e726163e7c49891a711950766010897b004200fc02181d9289a25120ecc4a3004226342c389990c7241b41eb84a30c6600843e887cf182a1ec47e59015097e16444b3850d2321044e34c85c080db26840dc403585c2479a010c02100da082c1c581e30486177c16282ef207220c43ab829f062e0a8c846826904d6564401f80350082010c36e8ec11c923c046d88ce31032087c13780d3010a04e40b88f81088a029c37f87130e7a1bcc08983d503b10c5e0fa86bf133e07f448b42ef8042194c48b864f0ca6078c134826b0dba49d4489420b83c601b4162838b0bbe0084105864f05de161c134826b2b22010436e92751d82074c4c942ef933e24d435f8f9f03ea1d243a98710841701b40f1826904d656440108819207220c43a78f9f126a161c36e820b10ed078e0f18021058e2324a0282c30d264b742f185e705de096449742ef858e01b42ef802104d6007c0208071072a0bbc47f830f0412245c19686bf0ca64f0c4cf42ef80da09341ca85df00420b8498591e70efe193432787572082267a163c63925d9)) (q (ReplayFast.packedGroup 6 0x153260bc5c308c9232e76f82171de522de1168208914b45440194843894625823d4cd970f51204673a817d1bdd0a660bd817902ee378a006c29900191f9e0b6816b1b251e5e0bc81771bd115fe2bf8a85036626ba2bfc1ad035228122b7c21f04463b02003c40d000d0c2e4658ef883f7025c18582610d36186c30986dd03f628644eb8873058e1f9c1518cff060e29a4533877f0efa1a248478591112227bc2b78a491dd2264c484456f85ba18cc8aa84a314b907ee0d686dd0c26186c16383070d121644345850d0fce0c2c1308c1705e60bd416e8c19114a07ec51089cb048e479400741fb83f629dc3fe89da83f70b1c15182fd0cae15fc42187f513be24d484d8fa1272218243748551105a1e5c80d80e3080e06d47c78811116e0d0c0fd8e3b0ade1d1a2bfc657048e33fc3bf87812126423c81e88351122426c4fb8a73111e27142e9843f019a15fc2db87f914b639042a393cd21a115fe84785570afe24941f9907b1485229650b89d514c222945324c1998323f244dd4c1998323f244d84c1984c2305c30d82dd1832424c1a08cff24b64dec4d54c19a49a0bcc17a82f10c4a18843ea8fc9107a0ea4a8b88ff13720a9c83888af13690c2e18582c68faf03b49f4426185e2306451886dd04c20bc430d86cf0a96306a130c2f1145230645189183139a28ac5078c171466306c3eb893502ea20c481e8c2118462894251852d0b7e16bc2db85bb04c227941628c0298470bc460c8a3120e6288c8388547144d30861788c17141e28cc3eb882f0eda24d481e8653183228c47ab8d7d0756098451290731842288c8388a2684c3305c1788a0f0fae20b43298c191462216416e861301764f4c51186330d6a28b418582609843186c16e8e412952542260ec3dd006530661788c17141e306451987d7105a1b943f1873b139a16245164c1b983628aa60cc2f11456186c60c92ad183706b44d94c1990a6493260bc2f107bf0f7c5078379070e493451943df86f2493460b426185e60bd431286210c2610ec1ef85cd04c223da60bc37b07022882608c2470bae55541a045758c7615d2604c27120d5301e31b91b0920b1b6c48249518cba2542284c6310a1116063128580980b45dc80891bc903b091c40e4c038e9e1d5c49282a184e647cc1504bfd8bae53425fdd15720a5147e255851f09a9006e027801a8387108c338867d038618a426783c483d709fc0e081ea97eb089c01c8139242d2fce2e3848097e3170c2404b47827e2d1a5f7c0fb277d1b1617086310d8902a6884881b01512fb65be940e8f4719443d14bd59c5e05c46cc4bd39cba05ac75841c7838e08325e8ca85152229eca4d8ab6978305dc0be8df0977f05443fb4bad91b22a525cfd34709a92d8e329864f0ca22d8a5b9c2e116e52e6e07380809647482c591414d829a26f4a608a90829b05346fc8a2a829b05340a98a5c970739942a78e6896f336446da82ff1b452dd68278bb896e70b7c5a84b6580a608c40404b49a50e1eba5a2c14329fd2ca62ef8f8a964744140b34b11a6020acc2854af98c6618dc5a24af7a43e3d922b7c6330add2bce1cd89e495d336f40b88e58959715a43fa42ad855a3b8a562c65f2a11107e32f841f0d0d2b0e561946717312b0ea38839507262bea55ac653064d1f2e2e987ca8b3719742cd902093b3132ca2149a7a6424c8c0b349a59cf205f46f949a380fe01ec2954113848e176408949a18bb224924cfc569082247aa1a3cf8f207605448a2852f0b7e0d1a2fbc5af0bee14b24cccdb91ca11f761cb81530fb922f617981ec90a71b2c9be43a387464932406c4a3271d1fd657481b313b11be603a833c870b0e1416f8699094a045c406876b23350d7e17c815b06bd16562ee947e87ef0e1c32982e710a64e448794203886222f200bc57d0b2a1fd43cc86f907ee005c1014997846e08f418a49938932263616a85ee930f1754930907092f70de482749778702408c7c891b887db0c340f543c5878a0fb24b9c6d90bd125b6076827f01264d7209ac1350812137428d4201826a08024b3c0df268125961b192350c4a0be447f45b38b6e16cca4e418381f2060c0ac49638ab618ec3144961a1fe24d205dd483126902a635586a90b5617cc83a400f926a1b04361903d2339003610b921b0e0e02ec006800f015125761ca91c892af08cc188494d8ca624d481e8697094614b42db85bb20465434416493b8cba166c31d8688926b3e4c4a6893b10661b043eb86511269253649d8833209e1f5c5ba493b972a24ec4a686af1066413c36087d70c9a06cc50e89518c72167480792932852404c3438427028e0bba4a6c2c71275251e0a8912a928b181c1a1493b9066209449d8945128e1b0436185f30b561a9c49a49479066468a4a2c8330fad24fe32e87c90b3a0fcc343850d09bd24ee41987d710661b0c41988250b5624ec8cc86c0927720cc8278b74926b3dec5b2458d8cba1674807858d1b4d21261b586a10872124ca7888af04760b6c03c80e713e224ac6a7848110923fbc1a884f492670b1c29e493182a2420a164c69d0dba0b24163492f9f4e4cca059c09301650b2616492748b1b08ec116858c8b0b16147ec492b887227c40738aaf090124a62ec874f0f4a028c7dd49258d3248fa491c65b0d1524861c09023105a3e3c37286a90bf23dda48fc65b26f5) (q (ReplayFast.packedGroup 6 0x36e66dc8b949bab19d46934dd3834a0d3c0cf4dcb8d2e193c877907c9b2f1b746cb4dc98c6e40126a4c5db1a91371e5768cff16dd36b66d68b950a4236e66d3853a871f17fc1c0800f16fa20b429686e5071d36d6812907c9b5b369c29085390a8e3db46cfcf090d06367a6d3c8af0cfe51e26d2c37d29c1368e19c80809b4301440cf4d9f87723c726cdc38712993666416800e9b2f17ac2f7849d121136262e787f4932b4a242f2855b0aba183c6c48d8f00aa12f44ca4d9587160df45194d9386960672651c04f1945119e21c8466854f0a9c2e64d8f8cbe14941774d8b9d2e05f47104d898c2e183c5e186889b0f3af414b829b1bfd360e358853c9b03171c2324ce182a2210a454d0ab115126966708e488f2f1e5c4d24c6582a631926bec8cf27b535ee9998e049ad720241fa871e8eeb03e43ba4d6981f64732462c6251189001e06f80068783101c1e04d57826e355a188d1390621358e04e81668f5b014c3d6477582621dd22c7c0470b1d01160b88044990f04bc91c4721990e34ba2d2c1370e410fb611a83ec83cf16940f346c986b21b22177c42705dd001606d80048783037c1e04d598c62471a6abc0db284535561c195429a03340462b4d51937627044e289c32a4a26da6a6cd2b02c5352632787389a83020447b89968e1b0e243864bf999ee31545fc8caa9a23024c6884d3d8d3a34ee29294fe9a7306949ea80fb006534de32989f89a6b067427881a29a3339c468c8f22925f37547378e231d3224bc4044d339dfe3a0418f8ef299a712e46698efe99b71a741b58cda9a6312146b58d2f8b86120a66dccdb02cd34ae350916e9a4f1a841a9890b0c51060e0458182863b0c7c18e8e7c9a3f18f43444d1985fe3b42688ccd71fb910fe2e581c9087d0ece7ab8f2307663c32640cc811cc12a3e5478ef1076e3c62684d2e126524c44683c43927f134162af855d0b86454a680c16b192133e672b816b1d5933d675a816b1cd50c46901821105e60c42679c1371c9930360b88c0c83cf079c8ff41f3917a07ca678ceb902ee3a6a676cdd502da3ada675c685211533961ba837305120c52667c289062a266a3f3c7e7199e38d2359c6b306e5319625187f6808310c402043e198ca07841f04c5d9d0205fc77f46cd8d9a3172670c1711b61337617b803299b7154c9054cd982d63aba66bc2810b99334e1da8ef2825b04b4aca430b861626aa288c04f0a22490a233c467099611920b7c16f1b7d333e0b88d9e999b03ac17d41058c360412665c47b2acd332614393e4996332c46fa817d1cf5331e3148689060e369a658c17902ee37aa651c0e705f5313e1dc8e4e987b30f47504bc1a572313a41ccca3178220e2330ce6f02d63ada325c6610c9632c477d436186c20dd2661ce4902d63a82660ce6302e237322bbc4650a7d07ae78883b91de904ce2bb8fa903d6115a006c133001932feac48c1c816b0bc405a4cbd9b7605b475641c79fb2071c18a4cb99cda05c46e94c6b98d6376265bcdaf02e2391a60ec5c308c522f645e8ffc879710ec60e83ca9647189459148a59ace0d7c45248bd917a0c3a65ac34f06e9260e2e2898299630a747694cad80d6019c2954ca79ffa0c3c3129360801b0c84006478f80921e3a652c2f30629328e5e08e76841b00c41064c9b876e3c5a64ccd9b1c6205b46c74c97836638625fcc2ff0afd2fdeacd8bf702d62fe2649cea302d6392a646c23b1735322e6ca81711c5532261198b9a8cc319843254c87a18a2fc2640c1711b95170604785c098ff06a40d988a2852317141484c7da4160d3ca514c7984f6173263bc5c5051d31d623180b098e3394c0b58ea887c3234c1f04c6f8d3e5122636c27d0b9931ae0b88d8898cf4cac0d24a8f87720ed477e4a898f862a241c08a8e87c3191c1f0803298cb191c2bb43cb8066234c1e54c63828a4caa09cc13925c51d1e09b8746989b4cec9028c4c8f1f01343c74c5d86b218a2625c4390901311e6238c4a9193183c4644c5b863e0c8c76d4c2581c23092628c0f7201131362b0862898973b141108f1e988f087c1138ece845b014c1168080987f381c0bf8de0987b05dc7404c3ba41a22aa5cdc04f173520467508db110823c0214cc299102206040bf8dde986f1b442a648fd91fa120261ac23304720c3a617c0db01c603546c341dd83ba0c52616d0c7090130a602780e50101309606a80e31c01308e119823906292b2e7e491968f2b3d8c2a78f688ee3014c3b8478f808e37923c2c26d15950c6e18d93328ee323dc01981bf1fc51c86098813f1c511c5e15b920287230e447ba4125a6a204920e2c18b20b9049e6bc877082231a342948521024d002e62d81371b02171c350869d1aae038c2a78d631ade14f429f84b70996110c69c8465081a002c6a48447077e0f643c787850e321c5c9128c9302c6023c0ba816701e603ec0888c7725d20cc43418cf88017355c2068443096e038c35081c50cfe1a0c6bd8cf9044e002c64980fb2819002e09b92250e8e1c54005879507b107162948c7701ea355c20684b701c61a840e28c9302c605d463b85c7090619040c789070e42349a0e2cc77038a04dc0b5874702ee4b9c341833319f1308640491cf241124562be832112291c863418cf90cfe35ec11386a10d3a0c7c39082fd1836344416b8370983719fc2f64c198d3e) (ReplayFast.packedGroup 6 0x13ac1a382fb0046019410885531fba148429193690b861abc29d84650ac2156c03481ed0cbe199434285eb0a4614849b489948ccb183c34485e509cd0bee17d84eb972a084217dc2110a4614841a393690b86183c292865f0d5e14ec17d8d9684231f4c1088347000200f4291852126d2156c275867f0d0635c467b8227027a004c33295871956560c4c0899e8ccb2f7c1a344eb8fa635dc1a344e78bd61a1477542fb93e20bea108c2110a4214f41a3897f0026000401e852326d2170c2ad8d770cfe1a0c36d8d7119ee089c09e84e72b0e179c655958308c6267c49e896f225e253a108c5210a7a0d1c2ae8d770cfe1a0c6b88cf704220144029805518e6331448a8d44842314841a3853d1aee1a0c67b867f1ae215742b085250a4613ac1388211198a199427884ed18e63514190857d1bb919961a385210a7a35b2275c37d17bd139e1a380c7152e2a6c54543478a42197c27383470c7219945ca434789ce0d1c29084eb0eb22a9444a8aa7177922565dd85a31766197c1c68f7b17722254827862b204a25545d04759868e139c32f875900a626244b586bf0d2a128c4c2855712621b6c368937d1aba0de4992890f11be23a447a4931aa4a26423acca9d0a4614945548aa7068e13ac290850d0eb224c45588bdb15ce18bc2eb8895156524c62868521068e13ac3ac8931230a206c8318f731ef6250c83e8ab892872f9c7be493189d625fa47ed37509011d665ee8beb15da128c31791bd10421ec425f83cd0d4a2f941eb8bab0a7a53d2275c4eb09cd1b0ea9488e50b6e20b436144e7868e2a74290865f0eb2139c278894912861a7431c86dd0c52058c16e88fd0da20de44ba9571114624c44b549758cbe1b743688379153a1494291863919460d1c554890505f6363c16a897321ca16446588bd091fb197c273862905ba13b4278852111fa2644ab888a312d60e04498cc65129523f6292865f0a46328c554857511fa0bec6c782d50bd20eb42c88299126123f631f85250cbe148c0ed8d8f194623f431449498a8e1d624a1c347153a149429085230a7a0df4011802510e6059c0578c988f2f424c9b64759868e2a7429285210cbe148c3ac879715520dd41b786390dba43446518d4e8eb3197c9be8a9d0a4a148c4a183750d3a18e436e8ca30eb20b4c16a94491b4202024a1c2d705b22aa45cd9323264201440b3819e92632b0c5e8479780a2013c0118025114605a43cb44e9809e015424243478cbe13a431c8347172a1484332c9550a7513a655385210a7a0d1c350865f12622a742928523128619d42f389490cca55245548377264a22741788c2309d22e6c3e48d8b1a5a35424a1c5210a7a0d1c4988a9d0a4a148c4a1932506ee2aa47f9846d0cc9250e54e83471262148429e865f0a4a148c4a1897512f20dda4bac2d715522e6c4ba49439286332432f85250a46136c4be83770c7e328c4a4892e92fb0b5c5548b9b00a224ba4bcc63f194625246c5497580a2362a4adc2f906a223fa4aac6a11fde55d41a888d692931a8469d49438d42518427386a11fde53c41a8867892630d1c275ca9d0a4a148c275837705ae2aa45cd80510a8e374a275c5250cbe148c44e82f1184613ac5cd93251ba523a632b81fd271d236e36b8d5c86e322741bb4347954e2a74292865f0a460dc431c86dd1946236c1a382d705a20b6455483af264201446be8299036620f21a3c8db153a0dc4292865f0a4618e436e8ca30a42058c474836f1a7a24c41c08cb11292003c4a1882d068e26da4a4cca319622b024a1c3810a4a197c291863919461a7467081fb107a13bc6c78d309263149432f8523194655c417d82d5075e0a640d989b291d30dc45ca88db02c62a74292865f0a4618e436e8ca30a4214ec69e88e911b2124c75c84ed189523a66519571152a0bec14c82d5075d236e54e8371172a1494290852311b60b4c16a80812aea14ea46dc3710eb32a74292865f0a4618e436e8ca30d3a0eaca248d3486e32a7429285210a460dc446d88e915521d64481c2d305aa0202474d57112920e3c4aa475991d21d641c78ad917fa2c2a3accb7f15a62c043f1838b0eb2003a474cadd170a2c3c2ef94b316b9236e2918525153a0dc41ba82d705a20b6455489072ae21f241c088e9230a0e3c40d88db12ea3dcc6ec48e992f202ecaba894290d33dec5174371953a1494290852306e2256c1becaa906e90dc654e85250a460dc41ba82d10b122aa44ce957111d225f44d4888f0c660df4126893086e30dc41688aa92ae223a44d4890306fa21a2554c2d705b202022fbd03b0dca17da54eca9d154f1b6c8374a9d9b5a148454e8aa395462a940d48a48954706cc0d689b6952f148454b8aa3035a2eca54bc521152e2eec7bd8da7177236d45d04a97835a14845548f7b1b4e2a9c6da8a96953b14846dc8a9c958306cc4dd4a9d9b5a1bd454e8a8b17b62ac41c6918510363dcc8278ab39ef62f62545c1ad1566461440d8f732a5e2a2a54ecdad0dea2a6c54e838d15822394a94882d17cf16dc6db4ac19ef6369c5f38ba90bb6193c86b4a9d8946143455d862f230a369c4108a990f6212fc1e683d70d4a2ada54dc1ad1ef6369c54e9107225e193c54d4a9d9582352454e4de58d0a17c26f1d09f0a5d17de35585f70d51377e3188b34948f06cc5234ddd836628726ecc38b209d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21cc161817514d613a448189d713de175c81c82430bbe17d61c58831222217d460148c1846629b45298a5d068e230449ecfb913462924a938a6b172a303c29d947505b523060a5823314a629745368873068e14a42938903076752944f74233868e0ecc1198cad1f72268c49e86dd058e316416d8fab028a14ac460928e98b30a1c42b493d868e0ecc36e82c72a0224f2607cb950a760b1c34e8553173709e47f7423387660d1c36e82c720e63324119885689d30b5c5548b9b1b4108ce1d98b95098a1b7429385290c720d1c119861724aa0bbc6824233858e355c36e869d09d2186c33685e901de08b411989a7173633aa119c0690466308c1b7815b06aa10fc2e6494398b205c460744e9858e18e434e8d2b28910ece69e83b31a7a0d1c294852709d2250c6768d8181d635f44848aa929e24f926bed575257d250e29f8d49128513a629385290bce13a455489432792472c64c4d3d868e34f41a385290a4e35f41e58d2c9aaf0b5c16c8d57155135f69c380eb23ee3526aba8aa89a7b14f4693cd2d2a023cf266dc465182e3604695920b1ac52f565ea816d02d63632179c7df033d077e1b9837505e6077c18a4c51a652068a574c8371e4d0ece29e8cf4868f0ecc57486dd068d2ba65748347868e14ac0a38ed695d314f46cf4a9b811e336c9b346019a5a1abc57443b39a4e0ecc25b81751536180475c8f0d01c23144738460195360ecc3008d3d0be233d422f885695371a0c33f8a9b14da294c5358a5d151e19441bc86c1204a51e451d4a9b8cfe0ecca3c86018a7e33d21d9cd27076629b40a58a6b0c022a6c7864ce18bb629a254dcf43076e3d5c7c6834f145518063418601151e32d467046018d060ecc5358a5314da052c3008a2b151e0d3c6a446018d8a180454d43b38766349e36e8d3d1a4d355e4d3834f27a9349e36e85ea99d7318c6e94ccf8dba1a748d385530bd619b4a2443b39a4e3d0c6678d270765333e6938ccf19d5354634285ea99d733ac2f54ccf9a4e35440ed88c9199e34b41408914999f355c3428d2d241e333c3ac4d578be22b746964d51915e14fa69ec6851dad349e34186691a7a338431e8cb506ea4f5469384c518c6374c9888d2c9a7b34f46a4cf3d0cfe51e429f4d3d8cd21a0c31e8d3d069e4f5469384c50eb134f63418d3d1a5a483c6724d3d8d06149c2948d490a7e2a3c0c783ab12620954a6289a704560a321d9c63d0a520dd41d984c51a7a516a1d9c34f27aa349c33883b2998f1a2419c8cc69a930dcc293808f0a7e483c0b380ad19ca009454a4d3da6224cac6e94cd999b2396a69dcee324063b22633cc670345306e13182f7039122a631388a8899f306c2f744698c52133c2628468801b035c0064d358c861ad2698cbdd02a22e6267bc96b1322237c7d7892699c33c4c1dc8ef6844705e48f942198432088c76a40178436005a665c12f23f23724a104ca18c1e188c6508000982f00041e68c16915323bc1b24237a5ce48241c188a90e1d07ce11b81f2998b0704ac243c388420f0a64dc46f26e930b62ce8c2c98cb117c0059236989719ec9a44c1faac63be2073c0e719950c6e042831a9823384c0be8e8e97cf29ac5368a5314ba549c5244bd190f22ea25c2c68f0d1618ec93443eb97b62f345cb8b6d02a20faa5b2c0ed16ca4e325bfc13d02623a125aecb5d1c392d9688c845296bb153c70d460d8c1a18543464b0b8ca2194c50a4b018ce6199c3144add81da47da56cc40b1eb92b4e2eb8d8895833d3c2a78f48816734340594ab3a5ee023c9754aa78ca2194c5b04a9d95aa2b9c5f68ae08c0b0b8430240b3858e02ca54dca050b12299a54bc381202e20b47c786e518212a5619d8da295170cec19c849a9353184430c8686933f2424343449b893a126c040499d8466459a4cac54f1b99260612b803292f33d842a78f668b1f124c7f7945304f617ba0b2c1df1fc502ce0b289790166163c79e854d02ea26049e381911b7638346ab8e56930350c467c89d714d629745368a3b0bfa27ba2c7cf3d12fa1532059c97902ca1a8479b813f0a9e3cc47a08f3d0bce17842a6847512fa3bd479f80b302ea383411284171b764ccc855858e816703b4059497d8d42096446289650326449a4bcc1651e7a1a847f7945320960994441927110261674a3c4975a7e2064c88e4955a0e240f449a416582ca3d0479b854f1e623cf42f3854d08e211d477a8f2d1c1a0edc792819303323ab460f8e8882cb3cdc09f8955179a2e5c5ed8beb07023cf4792816522c615340cd81531c1a0354859805892ab25545c48b99171a194425291132212441c316881b17022e4c8d0925316f525564aa8bcf17ba1294536815107aa00860108b6e92ab0fdc4aa8b6692df494c533495587020fdc7c681511e4a3cf47c6854d0332066c74494631c19253e72f8f1905fe3b2a4a4c5eb1fda2d9247ec49311fa22ba4a1c53f07964c446a7493d9ce205c46eb4931893a03c20eec2f303b90f2e29e853f09965132055c0ab0795245622985ee91d336ac0b88e42912b2eac0518aec90af215c719816d1b21215e0b8816b1b3915f67af8f6f0afa3bb23acc85719363bba3aace7302fa37b2332c6c1105a3e3c37286650eb21d546088ac88eb32d0492e8aea8ccb52ec5cb44eb81c2036c6d743478856109c2f842fb800210442028d4a8423) (ReplayFast.packedGroup 6 0xb1474f43b38a1a14f45de84a117d618bc34a83b3173225d45a1810b16de314c5a484c08767205c5b741e78592079c64c823f07662bb40f380c7179e0b2423386a109ce133a1d9c23f17d608cc1d98975168618c433c8bce8767079c16483b3193119e65ee8ccf21622eaa1d9c5270a5208fc4c88aa903ce031c1648d31199e0ecc64893e90cfe12642f6446797d62f74252846683cf132c0f3944d0a7d079e11f8beb03ce132c98886a50cf22e6435087c48cf32f9439d881b1f6a371a233cbdd173234c487f954e83cf08fc0f38b6f046625d45a18bcf0cb2132c5f586a517ca15542e7889706e312945ee41e7847e2fac1b8853f0a4e14a45e789911a622f7423384a5092a14bc040903d03ce0df6412873b17c90dc611f8beb0a4e14a45e7853f132202b46988bdd010212940f3852f17ca40f4412873a847f0b241be823f0c721b741638b95238a16341b88cad0ccb14ec480884886e308fc5ca837d0dba4e7c16386390d420b2411985290a4e14dc26288f5292a2fdc1b886792ada17341a686648cf31a843368c8d0cf249146c943718d423fb42f785eb08da24242e6834d296908fe16483710a7a3264164837d047e0dc429e89a31f7232b411980b71fba240401482090d7e204c4414371847e0df4350823306e222c46d39453110649c4862809291630dc411f82c9099f32649c693e5099d0dc6293852906e214fc1e58d811b4d0dc6262823f06fa1a84164866906e24c443e2c53f08be1c84273d3df1b4d0dc63d48bf706e108fe1be86a1059208cc11f8cad1f7222c429e897d0f8a32649f4828709cd22c6119837d047e3ee465682c90d421a0c29e897d19320a1c6d38bdf27d11996a438bd4847f0b242948527047e333c29f8c9907673b646be8d8123fa17aa11fc5270a520df416482330d0619fc667853f047e25f46be8cbc847f14fc64c825912ea1a846be8289050e23142f6943708da12642e68081116208fa1bec2c904660df434e86dd172a25444538bc90766199429d852b1b4e10e4249814527f65414a3e90c5054d19961be82c704661b744a88bc907660dbc4538b950c721a7416485290a6e131426594950d4a2fdc33289490cda3234922819d06f20eac481895f12d6458c4934949aada331c2e6861b0ce2331418a46658bd61a1474e43b3972a0b1c34e8553076614ec5cd8da687671b74453852907660b4467b8aa887673b6445385ef0bd6252423a8909298a33da1bec2c906fa0ecc1ba8cf887670df416483b31f7219940ed8c9919f20a1c6d38b2f27d119963418cf918b232b464c8ce503be0a0431086250cc90ece1648ccf186a0ecc667c5270a5235246d34c3585920df42948c590cfe149c61a8cbd1afa2aa42f6849923c653940404c3585920df462c86831192326467281df1afa0a04310866585ea23fa1bec53d0a7e0f2c29485270996369caba8439155256741be89f11206519461a8ccf0d7e2f243324ccfa8d251c262cc37319f1303e16885ee979319443278bca96c7326435787a896532e94a1c8b1293434f2c138947d128f186c92248c1978e1944460493d86d647622fecb8916f641c45c643e196062c5c8b18b12876714fc3304347a0ea2cf2164c14b059229b44398a53068e28ac350890b14ba0ecc5249527127a29aa1d9ca5d0a52149c47a83b2868f0b241a34349829645c21a3ca6d14a6052c1c08a5d06920b9c50c42c98466052c1f08cad0592031c5de8bdd22ee1f54849802117321a841a38aed180a24f45f542c98466064c1f08cad1f720b24350890b068e4d9c2fe893d858e2e5429d88b586aa3fba2fec14b0a7a38fc1c38b6d16ce300c5b043479216056c350897d118a3fcc1e486792ada19a46ea42c984660f840c8802b05921b745ca89510a7643e4ab942c982960b2449e8946859308cc0c9819102964294164834689d33e145b743e1829614a4293863d09d22f3c5ee84a507c21b748398bab0a5e1f443ea85fd0e9e424c5769439282e2c8447a8b9887c313a45e78bdd094a052c5f5852f207a20941f087e315d90f8611984e9179e2f74252814b0a5e40f441287d521262fac4c885270a5206440c990a515522c8439d8da728362f9429f8b990b42056c0ae83e0900b22549e38dba89d318f4293852902961a5c27486dd172a41cc26586a512a217f445a91c511ea20145e38ba515c22c4c5e48b3908622ca247ad01f090e014c48148058ca22304402903d106640e483e8b1c91832e9c5738b1720725234a1c48b5953a23045c68b89145e2d442ed8387116923065b18381221a44aa2fec6dd273e3b6466782d7134d13a611985270a52064c0a588c111ea13a49c39453181e26845e3895f174a2b8448185fd1625303e4c48aeb1752240c0518b1f071637024d0c651180625ac48189a09807194483a94cf0b5643ca4d0cb1723aa2b9a4a3cad5171a2e5c5c4880520221f8a49ed49707022f345ed8aeb2772251a47ac53f07964e1c6d348c18466149c29481910326052c85282c9068e25d446088f5155219444af48f591822aa44c4896b22ba23d2460cda70a7e13a63ac86831ea90d1e5c68b89294a2c0a164d497179a2f6c80c8b1e84674df41a3823314da294c52e88c1127a29b432888730a52149c60184e912061b744eb89ef059241cc81c82430bbe29a451d88310aae2682601ca6d0ca2)) (q (ReplayFast.packedGroup 6 0x19442ef82aa8c6718cc40d8f7320c619945e38ba5162640b481c4633a342453459843e787ce18ca332c6511ee61af42ef8b17094a44222bdc57b10361f8c58f94a517b515ee3288f73299e15ec35e434395d62b9c57083431591191e32886bd055620b45ed86e50fc516067ea85808c67191c4f945fd905e20b4a3d88ba89cf10e460443e1926e4ff21a1c63125150b3e1c38b66855741d45e8426b80420aac13582cf17322e2432886390dba135c517834307c2351c24994f1087222bc2c885a9173a24ac27343e1971a18e436e84d7145e155c5c0918316562d445b98371865e46321a1cb99170218e436e84d7145e176c25086510d2e2dec1a18b2b23062b545a88d4707c22c0c2fe85910b422e4c7e587e11ee60dc22fec927205e1a3c4538a9487c350e43a591588687135c51785570c6e2d445b9913b23850b3e13582cf179e2ed46988bdd16de0b9c1bd87f6859f09ac15580210c721b7426b8bc907020b3c5d88bc7179652bc0a885db282620b481142cf870218e436e84d717920b1c8b18bb317b252bc2ab82cf23062b9c5b3941d0c662f5c15185a12a250b3ea5783810d362cf41a182ce84d70aaca87826b0bfa40f44198371973254bc5a842cf96ce2d846a38b2702a24ee461c426b8556190c36e90730556008436e84d7059e2f3c5b78bab1a622f741bd826a859f0aac36e8aa71a8e0b3c8c18a9d048e0dc42ed8bcb22c62f621b8d39d0cc90b3e1558d47058e1b7434e836f06e2154c168825522f617bc16793e929961eb4a13437197920f8401a837089d31acc35b43eb833653121b8cb3917da2cf21a1c2e70c6e470c7df876085570aac5cc8b89172e0d0c5c0952717190d0e1558b99172e0d0c6a383711726162415186a524a62b540e583cd16f6175c355892910450dc65c48b9912a61cea1a1c2ab16a22e645c48651172e2cac6a3863106862e4c151925303962dec7fa943f2a7d0d0e39d8e45104228bc3b693f30d7d0aae15583eb17d50aae1558bcf06e20de41a184e917790d0e1b8837905562dbc173867910363ed4698834286e30aac5e78b6f06e2205c5de437185562dbc33c882310363ed48488b2106e20a8c352925303960f345d5892915da0b442c4837327ad0dc65b7867910422f3c32c82e70d362f942aa862d06e2203a33cc73b17ca494c8d08baa8beb494c5f242ab8bea0aac5e483790cf221e42fc9391293243ca33cc3790d7117d61558379004217d455386bf0b3a19740fa86790c7e1f1434646798c921b122fac2ab00422a9c1bc863d10250aae0108aa7055620ac4418d4710f218bc2fa8b5b177216242ed8678910718fc55386bf0b3a19740fa868d1a8e1f1619687c516c22d6ca938b669057351c41582ab154e21e431688830b12494c1ba853f1e49220e5f08bd70dda413a43cd47716d6176c722946b16d21624567482b855600846a3863f154e204e35f859d0cba07d4346832d0f8a2d845b3815118051f1617394dd15690aae1558aa71a8e1ae635c86c5a8ee51749cb42ab85561924a3b86c485570aac01087c48d8b2d843628b268f8b157435f859d0cba18f4102868d067a351c1b980751a06266441593e924a64eaa35cc631167e176c49042ab954e2b0c35c82ab0f8a2bec58e94770bb618b4a598b1b0b122b1a3e2c06323ce3d642ea85cf0b460b9c5ac925316d10aae35f920305461f1403191e70b9e0aaa3e2cafb11662c6a35cc6b905c20b9c59346b9a3ce4e5c3188af487d72db41c983ea8cf352cc56d466596ce52cc57346498c5e377a2fac62f0c5a2eda2c6c65d0c76498a135c4a504d5133e2ef89ee88cf2d8c3f342c9833a11d40d0423384be19220f3c4510b990086119854b0592008443981e70c72119c36e82c7172a133c8e2858d0cc9133e119802114da294c32881e708ce3ee42678b95058e1b744d186390d3a0dbc0fd853b114e53c421c8da7092619b461684e7819a0b6a267c6dd0d3a154c9cf91831456281401a89ef05a245ec23685ee88cf00840f38a6d14a61944164850d0dba41cc52e8a3b094a10c44a8852d14d21f3c81e85db0f7220cc83b9039204604544f7837928f90ece29b8a5d10f228ea0f3c02117ce00845358a6d14a619440ba85290a4e079c4eb85d70766297447a89ef0bbe090c81c82c50be90ece010852903ce29ac4eb852714a621cc5368a2b14ba2df45fe907113de28ec4818da6847f4a2c52e41e7804229ac536823303ce28ac4ba8a050c6228648e9952e83cf149c294802110e62aa45368a530ca2143452e8ccf094a28ec83887cf207a1ee441984df12ba0fcc4f787c9019a45f44bd8a688043079c5ca823f076600844d18fb903ce1a7406386dd058e14ec6d3843909263fbc688895105b65414557801c876708fc0108bbd03ce0b249cf83b324262d0c0858d311c610ece01081e7047e1a745cc8bbd018e14ec5ee8d31248245dc59087d52126506a010c23f03ce18e4164852900422bb45ca869d179e14dc5ee8bab094a41b43e887d50e9e424ca1c8b2107660e844d043b3973234c4a0b4021847e079c5e782c904660ecc35c8bdd1a6200842528de287672f3c29b8bdd1756129483687d5212600844ba929506d62d0c5b78683065e324a010cbdd00422e620f3c23f179e2644164823303ce3ee44d1853d07662bb464c8cf9016e0dd448082db1642) (q (ReplayFast.packedGroup 6 0x1a4491b44d389a6115426a462780ee1be22ffc69f19f21ea422c846101264b4c2f485ef0b5227c463c82da8beb051c29545dd85c2133a2dcc68312f10df612a82d106f9167e0d980208af70b1412182738cae177413944e985460a0c99844cf894a2efa250c36f058d123636e89508897399c0b88dce887b153c79943e1872a1e5ca7043d5892655d412c904b1216305c14394be876710e434e86dd058e154c84488ae86e3124caba84390d424e7c12c904b0002242c60b83cd06e22594056828718ea14f46d38ca086fb31941474371819210f21a4ce4d02e236ca1a3d0550bd10b9664c834f1c7d0b3e2ab85dd12490b0632a865916ed09ce0fe838305be0cbc3b742718cb20f6a135c63d0d1908fe1c185dd22b108a631c84e8839b18fc0e64205840a167c9f141cd952a1a2a0dfc38b123502a632884a5015105ce2508172835f17fc1c083d5103e404401f41738d360b8431b848c81470b4485294d322f64ca47ec942680435444010403f928a5042010c03f014605cc0108913140900860b9833f014600fc4388a5310da29b4010817514ba12940d78a490c721b7431b84d714d2155c2ed8dcb21ea45c417182e5036310dc21a8018835f190c5ca86dd0766135c6704173807e29b451580a302e60e0452986510d8220b47c7809713ae33fc50c4173807e28ac50282e1014629b452986510d2e0e04304803513de297436084a5105a21d47c78a672aba275c36e82d12661028e01f8a5d014605cc1788a6d14a619440d789d70362206c7b994cf2072052c9e589ee83631f8c53541af807e29740b980a314a629b40df8367035e0d1c26741af86924fc20b9c03f14d6294c5368a2b02e62a5c4eb4173807e28ac0518a6b14a629b452e838116fa405ca939071105a292451d86e51f2e47a2051c03f14d6028c502410b8c361a2a051c631007e29b411f8a52807f09ac0b98913014609ac0b9803f179e26440d7810b120217ea085cb4306d609647b8836317ba2ef45b782dd0216310c32c8370835f028c1358173007e031c35088b5058d05ce01f80a304d605cc57681af05e206c49e58b2104860b145f581cd237a1cec2fa8bbc839b0bc45f585d7018e26443508823182a1d3c139915f0142072ca2682a31fde514c1e68be504ca098c29e862d2832234c2c8831513c253c20d8c0a3179e00fc0b98bdd094a2fac576814b180a14bc5de903d24a60df20d7c0a317d605cc57685d7168645845b78bcf17ba12945f58b430c62196416f888a82e7028c5f580c7179e09ac0b98b4327e245cc0a58be517ba173c31686a71036418c946842d1fe505ce0518beb179e18c45ee84a516de196416f888b229900fe135803f122600fc36e80a317562f742188699004209ac5e7803f04e22bb444a8b4302e6176406389910d4218e426b8be916de3554590825f0e460e84aa588fe82e72eac2ec898f1316052c5ee84a508624fac3e887d5207a1e943a7872d29ee112c226943902e612241e68b21036206bc08583a1177a190c26884d50c4e43643578487203e17a424781f50586164419a81cd045109c6135939f007f028c5d58bcf04d62fac1388aed17ba129416082f1059e4f2c01f8b20859f2fac5d5814b27d640f441291a0858314fc5d58377100a2bb45f58b4306ee54fca18882316420aae3a7943884e3028c4c8826b004214fc1388367016509c60518bcf17562f745f58b430c6242c2103c271074241ac1608900837f008429f8206814709ac0df8913014606fc553826b0d420b3c33c82ab0d6e0f845ed8b1f094a090c1629039106220b43a7903b0a5a16bc139816d0af50f862eb86ab0cca206a167d11d12ea4fc40c78d4e85572bac5738ac70bbe41d2051c1bf04d6244c13581bf00422a9c178853f040e0aac9e5814b278e028c5e68ae1178e41a43f140a387421b1432385b90146533c601874907c22ea2051cba701460b3c6e046c595d6300c57342ab91821adc33282ab103616ac2ef86ab163d1ade5e68ae123aa2c4a103d11d27e20d9c1bc83a1029602cc4af896b119a237a0dfc26b0d42081c0df867984e2097c7f741bf84d606fc1038633a73e17ee31c86dd058e49d4424420784d618cc2fd83a104e241ac160872304be1a8435b86c51672407c24388ff0586081c33c46c584e241ac2168651094a43d4884852d0b721d2481e88332a5e2b3c80f82c327fa2d6235bc3a104e241ac160872304be1a8459e901f090e23fc16182070d6d1ae66eb8dd10d5e36f233ccb610cf22f2a35bcb6717b219e62ed87868bf7230433c8ae1174a2c4c59482430bb210c42ef838b0ea217ec30146798ca2129433c882d207641b45988ad7161220641978b588cf354bc81c8afa8c6709ac9cf81be86870cbc40c41bf84d606fc1bb863306860d1e1388723074241ac6b382c108750d0e0df8343068e2f345a08b1f0ca219e440c4633837e09ac1a18377004214fc31983a1250236ec0518939016518ce0df83430c662f3458f85df0c8d19e61978b6c837f19e413582590d2e1a840df8347179a2d0458f8bdb0ca240e42ef84a5105a43d421685cd0ab62db44618be2837f096435082710e460e84168917b29a63f5421d81bf051a245422992370bda1ace3408758868f0d1c5e38b130dda461a1a3c6510cca206c355914d0b560d1a33cc26b27a218cc5e68b1f17b6) (ReplayFast.packedGroup 6 0x6ec09690c50cfe1a1431181cf09e2147c72087fb040214f465f41cfa55604b433f842b0c2e171430781cf0a520804839854d0e42328c97080e5011a3f846ae8372840304b433f842b0c2e183c95f8ccd0bdd073e955812d0cfe00041e685c50bde073c60e8b2f0eb64be49e341cf8fda0c742a141bb932e0c540dd8ffc825b04b46b6812d1286073c0968ca10c2e188c2ae855f037a13646b085050042080499e8d2f25c2536498842018b8611fa0e7c12d19422fdc59781bd0a7a154c9888d2e825b3284000812d248e357c59784d9039e11d4959847118aa31cc6a28c31097613740be859f1541073e0969247165e13640008d5f081e0f342e184632652387c07981cf09b631cc61892af02fa08020e7c12d248e2cbc00083cd011e170c63a846300f24ca430b86250c3a157430790c717e104b665086170c1e04b40de92c10a7a14ec35786870bca22ba0dec1bd0aa60472096cca1025a1b7429e41bb851207b2096cca100020f3430b86230c1e04b429e85530d6a19e49c385ee825b185c30786870d8e1cfc2a38ca10c2e183c34392a50d161b1c39f84db17ee154c9888001178210342b092cb0c8e00f430e855b037614ec00985a5025a110c0f888a1156e29ec24781cf19511cfe5fb8553262215742af933d17e11b1e650853c83af3f6c39f81d68c8f0a241f6442f8d3e18fca068647085e1b1c42385ef12da4f72142c28524f11d76076845f27d11d6e9239501165d1d569018ca5041109b66e28ecd04da3bfa065c71f01951d2623d847526ea17ba3a0cf4d0a9e3d4a396c19322651b1631f89468d63188408094a28cc300041e693c727ba307210cc2191195189e350835b0b99182e3aa817902ee378214dc29b18d5140e0148023004e096c47f44eba7d203b448c4479880a103c6a14457827e2dfa055c53f015614f218bd44d08722abc47e426b856a1e9a0ddc4fb17e2048a006ccd5184e33bc65d800d18d1069646b8364826722940ae80328193167c099845701920694108867d0d69069606481330b3e08447a0859f0fa603262cf813308ae1cb40dd865f01920694027826b0c721a1c11e86ed0a0614143118317012a041436282630d3a11e218bc0c90c1509ae13581890ea2516a0ddcac50d22161a0d2c59f0e5a197c22b813309d606ec34e86390d0e08f43768505034a188c63e86b4837704cc2cf8457062e047c7bc8587019206ea18bc4eb0b3e1cb40648751034a266c9fb42f382e2397a064c59f0266032422b872d1eda189c17991f706e214f2179c65f0c722a6c35a40c98e5a115c099859f0c4e197c0649311016e0bcc1b8823d0d0e18e41bb83168193115c2cf872d026613ac330932906e2197c29e86390d0e0324348c11f1ef113ae2cf84570e5a197c09982f3047a1a1c2c3863909d519e63588cdb0a75191e905940c86e312ac1b8460b82661f9a22bc4570266147c2cf456b84221a2a28fc65f0c721a2c10886b488af167c22b81330a3e0ddc143856a8a3f167c099851e8b73038c9ad410b8c26042a2b5c56b28b50d7658a835c8ad7390429e451f9c8255f2275c53d0cc1115e099859f1c8214f479043d5a70615e218bc53d19f109ae29e8c98846712ac20d84210a02182c28f41bb8a7a516a0d0cd871dfe3b5414e8e048267167c39681bb04d608e437686830c22140c2f185e70342189c3b7865f0e7a16e4282861f0c465124119813327ee11e46e94133a70e47dc14282870266115caaf8ec71e7e4bd479441a18b3e1a440dd872d04d60c5c11c86ed0342326218bc2390dda1dba064c04f0a06141430f8623019109ae275872d0376349c1358c9904d606ec67c82870dba0dda135c1bb0bc6167c18b8b6304d50c5e39681bb0d22167c0d08051023e0c5c0d1931126522aa41fd94ea862f06ec2f1859f07aa1a8414b831725950a5e075829687ab06ec2f186910b3e0eac168836f24e24b2c135869d012506867d581a1033e4c4499483d5075513ae2cf81bb0bc61b7413543718c7a49f218ec69d01d64f942a993e8862f1abc135c7d30cbe09aa14bc64727d109ae135853c83ff1a7437c41bb8dba06ea0f5cc5b063a3a1a0ddc7490e5a07ac18b859f27ee266c9ea83731216056c1aa8377051a09a4172856b196e05d42758f7b11fe3f640dd88e9052e085c165875d0eb61d0485581ff017e0c8c6358189191507ae3a4867903d6189c9b3837123ed07ae18b874903d6266c3ac41eb862e07aa33cc749011e1cb418b859f281a04841b98d0f0cbe19e23e2c13d19e51e5e87d85ec8e931cb418b8cf48e5b151c2cf46f988a61f5a18bcad10b3e1cb42f086f90e920c5c028811f031203c448443178e5a17843a48c170df2167c18b86af0ad60dcc1a9853d09562c0218bc72d0e92167c2d485a1062e151c56293cc8df31cb42f08749182e167c5b187a90df20ddc1b984551fe51dbe36e8751958a14f2396c5ed08b61cb42cf474b8956141a3a4c59f08c21cb636e86f9a60214f221ec43d1e71095e3509458820b140c02a88e281930ff4064847904ae0412308c60b0c221412376c11f0679041646e88eb020a00ca245d01d240507c6209848b215a07c2362d22911c604840b3416b9d4e05ac72846b79caa3aaa34dcb5b070e2ef20dfc381037d1a46a83859e8cf348a40b38d0d004a482c33a88e28ccb359c914464781d6)))) (q (q (ReplayFast.packedGroup 6 0x113e0008ff2883f00042e6440f800218a2205c0010d4218f47208b45158910061c98a1e87f3277c7ca8a0c834b18fc17881a487df17f47e143ed8716493a1f0c39315e50f0e00085cb0e9212020c0c1811d050e16000869f0d990c6e51f8a110b7a27f2099cd67026500fe0a8803e862750ac87942fb829e2eb20d7c151035d0bce3b893b685df411c4e342c18702283a118c231038d0a461798dc284ef0f6c5394233800219ec0914223916e1e5a10fc5df07c108062ef900c83af097c2c041d5870645620e7d4bd110106f6213823282db05b411140d381a60c6a00bc523002d06ee32882c08347113c1e1412d84ee3312030c03d00c101b609f806c824f34e40d141118cb62b2a06ec63d0221002632c83848007002400140c7892a24aa055c5b50b6501762eb881c80b718f45cf40178c22107a00ac40b002d004e077842711e5000602e80dd025a016c063867f0002014c02886250ab60c4c18a87eb11da23ec00a8d128003031c06e85e7025a0374189805d0fd6189418a80ab00020f340098c1d119200042ad8a0713fe0f5c4fe401380ba06ec4998001079a170c06e89f1088604b4189805d0fd6189418a805b018e19fc055855b0aba157c25b93010a4e14a487c822d140e28244a083ef0026049c2238d4a83770174163805b0a86149c294812d01ba0c4c02e8625062a02ac55493e5091d04b606e85610aba4a4411c805b0d0a051c34180ab0c2e183c0dd80ef05de241c09641bb80b61a1428e412d8aba12f443f40dd80ba016c063868325ad031e68a805d825a017402d82110c2e183c46480c7197e17940dd84270be9031e02e855d0abe016c10890f9025a037405580c70d0619fc2f382fb172a561c6648625062a00041bb82691aa61f146058c4700264b22096c05d00b6031c3418bde818f35dc02ec6170c1e031c02e812d0bca06ee2f38688825b04b402d805d09120844357850d0156118c2ad81bb0aba41f45378a6914ae29d42a886510c5a1f6a0ddc82d10661b94374855128e504b60638eea80bb031c30b86250c1e017434486af025a0c4c18a8001079a170c1bb82870aed049e09b8126825b01742f64127827a310202ec05b018e10ac33f8201024e017400083cd0b86540423286170c1e14ec2948ca30e41049e05580c700b619fc02e855d0abe084487c80dd0002356c6578c5f192a33f410f812726090176063805d00b5031e2ae855f00b6084487c86850d06075c0558001079a156c5e184bd251229ba02dc05b025a031cac692ae825b016c54080ab0c4a04b47fe92ab0fd62812096c05b0c1e185c34586792b1a100206ec1bb0ee62bc2063c0c700b64b5c307861700b61a2c2f18a80818f183c30b805b0cf21a2a02dc40f0d0204b40de81cf25ca016c06380dd0b4a179c63b40dd81ba179c66840dd85221a041f640c7825a4b940e781bd081e136495980dd08f20fe402d80130d02000401e83cd0c2e188c30e855b0aba158430793dd018e08d46268ae305fa4a4465986ef1af20752063c5c50bce0a2a02dcb950d02016c06341d780020f3430b86230c3a156c3078235061a31320eac0011abe315491d8c72818f179c0ea830d015617142ae8561051a4a441ba8cb50572271c36d80c70716348a02dc0130ac203b426c95010c8e4f748fb92b304d2110c06e83f908f235c4000803d00b61bbc0eb8caa881f04b46bb43ed8002156c5ff8c9d0f0a344a0dec12d1aee073c2f3812d1aee1a040098ca1015600046af8c55191e103c25d805b10be1d1a096c6c7058e154c65081cf037a02ac30b85610c1e1abc1f686870bca04b20eac5c521ce07520e7c1cf255e073c200c001079a307465080ab0cc1073e0e7847f254a1a0465092a50802189429e853b0aa6305c9b385a500ee01d47f2447f839e144465080ab10e6198460b885101e611fa288cca1015600041e6855b0ac229245338661182e191c45c8c830d024a646b241cf839e4b5465081cf08024a920e7c1cf0a2219e665084008cc300042ad94911491169600083cd0ac208d48b3452583324a0a288cca1015600041e68c83149111e623c8000891f0a4400083cd0b8611942ad92a9193a28f44fe81d3139d11fe05580011a1638e462241cf8002342c62292b7190906ee0268047185504b600083cd1906304c4e840ab837602ac96092cb27063432055c12d0376109c10880ab119217d492380ed0c4a2cbc7f3831501922fe2055c0ab128602ac5fb812d042206ec30b84750e5a30040e786af0da2031c2a680c906d2260c0df41cf81560f2c09640ab8aba157c096821121f206ec2b092d3023a008c0138553015506ee0e7812d019206ec312847f0d060c5418985ec88ff06ec2f441cf825a17140e782110a46149496092cb0e424b84072931118520b34993823525ad073e09681cf1a09118e36d80c6839f04b400083cd0c4a073c341847f08c6148410892cb1ffa123c60e8ab30cc1123e29e8d090e4111fe00083cd0b864b049238465066d118e0e786db0a99073e0dd812d039e161c108831da34a55f20e7c617063a4b040e78bf6863b185c30781bb0d1204b418e812d02c615346ae92e10e410c76390861d250614420ddc12d0cfe35fc096867f0d0a18940dd80c9062a080618985ee837704b433f861703764b045fb8211039f1cb461b41bb825a1a14312855b0ac2) (ReplayFast.packedGroup 6 0x168e21c88af01261b1c9384285aa9a0c52075c0eb0509166e10890968b17159c948868c82e7022c07a872f0e6242ac38c87251af24bf440481570022482432c81728a93162c7ec453381f20c8c08c448f813605821cdc53910710c0e6fd8622851f4384a1741e38c52196c32f854c83b312ac32185a483ab26f41cd937c829f078c5c081c5058e053c1b48b34829f2d6c0a782fd038a0c0c5868adb058a090c16f832f04e607545dc859b176d07567cf876503b1053e0a78bbd03c62e041fa81c5829e2ef4926814f177a14cc16181c510a617aa0e2c1e31702053c5de894b0606075456d83a5154a14cc1618b0d038a2cd45ad85911a7e16745dc41c58d42096420f83a50c7e0bc41b393f1222e0a3c46a848f0eb64b842d283850a7207146c54533829e2ef432d8b5b06f2075456d85491036209c831878b0a6650b459a453383c62e043508259083e10b49f884f50296127c2998bb28a93075456d8bbb03c62e042d191730e762eda1cdc54900410756524894b029e2ef44828bb717760754411873a83ab053c5de8b5b0db60c0c58682c504861d3c3ab93fd047e2e841528bb8829f053c55287fb03c62e040a78aa5060600843248bbb06d207543f89203209907560a78aa5004219245dd8303161a078c5c08b5b0736177c329902310621d5c1b4894b17720c440ea8adb27e24edc0ae87708c93053c55281e317022d6c3298a4901920c0c586864915b645cc5db862d28dd19261818b0d16b6194c8ea45a38b4619220a7c14f1491192632486a6829f1a6c5d9814f172a2ecc1818b0d0bbe168c7e88bba8d3714ec29e830303c618cc5c043038d36292406483028d37078c5c0891314922ecc3d18bbd1776168c4a580a90d562ec440d90631ee64ed455283ff0d362dd23d1c1e317022eec178863f0b46511c8da865b0296189424f8bb324be1aaa0f1c1e30f462ef44a58b5b0db624145db93af10262c323d1c1e307ee2d6a0f1c1e3166a18fc4a58bbb0dba12348d2918317722b6c40b85db0f46197c108851f0d0e0cb419d833921a22d6c14f849b1212263458647a394922ec401087a31549205e5dd86dd149212345dc8bbd0cb62d6c5de81e3166a2eec8c18adb048e41fc3bf8757047e2c349bd830383522a920f1c2fd067e0c0c25088170606078c58694fd1a0e14ea0f1c8170606078c5de838105c2177c6d29093106a555c5d8848d0a3e2ee4196829f16b50c0e1818bba9027196c9bd881286070bf432482e10b464584410881b104e1d8c7da878b1b4a2d6c1bd832f210a45047fa830310320eea40bc2fd102e1fec5524819843a038416592072449205e5d981530b460dfc29a91b9177a424c41391610dae2eea0f1c817154a0dfc17095171762078c5d9481785fa1fea409caa50b460c4c5d943ef915e10e415340ab81560fba402c49f081d1fee0648a488fdb052c42147898c621aa440d8f73231d16ae19786310f0e0eec2d591210f1118165d281b3146d0fd636b929484d7197c31e84ab081d07a64f689e504d627dc1c089ef138e0e3c4fa87ed03d227ac30283f50756151c7ab460593de09ac4fb8935207a210c4f490731f9a279a0f4c7ed13ca09ac4fb838113de24d43de87b5207a0e3c4fa81e9094a194483886c113ce20b4839860513d2210ca22815309811fb613589f713de27941c7925884d709ac7e4926684d71fb436b826a8fdb541c93344c1894a416428791d109811f6e8c1853e885f0afc0df4223a85e178c08541bfa44206fa05ac7eb016a4f1c3ed8cf8816b0b1c29f8cf901921fac05a932903262b748fb842f29020b6488b82231e4a54ac0df40b5819225d405a47eba7ee1f6e163853e8faf194481484a51f791dce1c38a1687eb05440a989ac837f06fc3b9425b84b6260206cc0d907e91f4e46c8a3305f62e423e2c367113d1e9e89e8cf08f2f28cc1bd8a208f0b13240b047798aaa18d4004477395fe0dec58347718cbe237427a44eb89d652523b7c3071f890f561ea8cd884d727d44f589e503d2278c64f89ec808b01143e04001800209aa3a4c0010e91189e00086268a070004281475d80021d72105c001041510be000842e8df3000437c46b180021ac23adc00112290c5e000831689d7000427546c580021b120f3c00103cd09be000826e86fb00041be45ff800217fa12bc00104ad0a5e00082968ea7000466b41ff800207fa234c00108d11d1e0008cc681470004051473f8002312a395c0011935039e00080e68b1f00042c7472180024f7a366c00116011b2600088fc8d8f000463c467b80022d9233cc00113c11986000895a854f0004153464780023442314c0011a9918960008d2a8c470004997461d8002422230bc001280d18460008c7c8c1f000463645fd800251222e6c00118dd04960008124838700040e145c58002528a091c0010245170e00087788b7b00049b945b580021d4a2d9c0010f4d169600088c68b0300049f44577800255222b0c00129fd157e000872a8abb0004a05455b800223fa2a9c00120d5026e000809a8a470004920451d80023fba288c00126ed13d6000889c8127000404944ef80024c3a154c00105511366000932c8993000490540ff800203fa25ec001248512ee000917a892b000491b44538002114a247c0010d910266000809888ff00042644479800213d2231c00109dd)) (q (ReplayFast.packedGroup 6 0x2dc782400380063c1c047813d1d01000e0478e81026201c4702817500863c340c8819b1d423bfc07c808d0e3604640018db11d76021c1bd8185056a1ca2001c0711c0a01847828f0d0336023c74081911d4203e40ba8131011a1c6c08c8d33028e3bfc2998ed5005e038c024800301ca30a448388d108463c3c780803d02521bba046c7271af21bf40478e8100e238140308f051e1a064475080f90a1a05d47248cc3244a110431b82fd011a36c40438967108240140ac408d80e23814786819b1dfe0ed4779814700060794614406180e23814001801b028e334c03880611c09010e0478e8100e23814001817501723c1400d81471c923bcc046804300c23bfa046ce491de601c470287190e5e034c06d808c81a7023c74080711c0a0ed49a78eff031e3a8205ccf0d011e3a0472480f501c604c402480711c0a000c0ba8191033600bc7508cc31dfe4d3c80483b526061ddc39a84b71de60c8c26d86851f72051c76a8f0f120e10cc07f408d9b6202349698f0a811f07c4038cf0d00e202e40b98ea080e3023c108808f01723a840388c631d0101c605c8ea1011e3c2c724807102ea33a478681931dfe034c6d8920f033a3ee429d84590c8d06760478f0b1c920454038817519d212dc26284cd25ce103c3388d3281a747cc2219485046d004699980d30e0e09a4389836f05fa0042047c0b91d423c2c0478f05270636c478681931dfe0634740807102ea392411b8183896e53e422d853a82e7064c60f408f9e0e01c406a81750a9e104c03684db004101c605c8ea100e23a040c68f0c80e33c2c05c8ea119d201c477989a5011e05cc7838ef9019218fc34286710e8e157426291c50a7905ce05c8ea11e1626949c18f05027b04c40ba854f0826008426d851b0f7e1c644048e4880e302e47508173065a04c406482fd1e1605d472489a500724ba49c1871b0e3e3c146bc8709190e12dc02380710431011e0238425027a1bac78193371e0101c605c8ea11e1626949c18f050192000c0ba8755052a01c20b9c32d022a0324785800319d20c846998ed5134a1d5415884950fb64f1a05cc1830116052c0ba8e49198603dc05c8e8102e61c3c3928f0d02ae0664aa841739c9204dc0a58cc328420bf405c8e81064a000c3ef8cd2817339240a58cc301aa02e40ba8ce3022a06741bc81b90e5e1c640b9816c8373392409b814b1986022c06a817503720ad438380bc856b392409b814b198605d4389871d244a50843ba816d096e143c17e832f09b63c1c7798147032b07942954183829602e40ba8ce719c622ac38387050e261c74393819503ea0ad4740819d02621dd40b683790cb239246619225284220340c142b58296330c4558e49026e1c1c389942105fa065400187df1de61e7c760831912763f620cac8ab011602e476a8195057e0ad4740832583323c3215ac14b198605d472481370e0e1c4ca1087050e4e03dc912863702b2128c38e8ce719c64ba419282b524dd0f96190816c856b1c1439387070e26052c0ba8ce719c63924661813701ee4894a10879f02ae0564251950d06f6500a0cac1e90296330a0b6c13107c9001606481e8800715cc0ca80031d42064c78640038ae60014001832d00ee33a40b68647211505b622c8f0a827b117c2308f050b723c02002c573065a0014669806183363c32002ce051b62000c221816c8007000c2b98175000a0f1c702806108e23c32030c0d5027a084c782806100b21c1c37980391c91018620684131e023c1c99b84cb1e15001600184731e0a4ca46d882131e1a065c740802f26ad000e15a8ea11e0615cc196821300f601dc0348175000636c40028e05088e3c14203935700c23a02223c17500d201dc03d82130ae63c0c15a8ea1000636c400281399c0a02de23a8f0c800b036c01b813d12124d3478740039e1615cc09e80051e06084c0ba8ce90eba4ca429f8f051c0a02dc2038002816f0014781804d0ae6084c03b8ce9016e1d74994853b23063c1461284b70192101c09c8e48856b3c340c98573032b0cb46694061832a334a002cf0b00c236c42218f030ae60cb4109813d01b60014782845b1e02111c25b94f9134601fe108908a800b3c0c0268175080e00149168ea121564ccc15a8e0480c3110c781857308be11847828f01027a038c026840d007a084c3718799088e01ec03f935f09220184a914573a53e3bca2b7c4711e050ad60c88f0c83e338140cb8f0c82f704fc3e6413589925032095c13f004e36c406d81b90e6642dc09a8f030e5e42ac23e8d7a8253088407fc5491d81009e0138c3d1e1a31743968ef881a3088410d8ec10e2e3b52017c40708fa3c0a013cf0d035a1cc4783802f09b613ec7818e490072033c204804d0d36009c9aa40cf81c6035478284751c09009e398802f09fa009c7798219044e15bc78785730d15009e01380d0805f009c0ba812a804f1cc478381750d3600bc01380f301f6330c750817902f6381477f86c708ea11f47828f030a9e013407f9283025239247838ce900fa01d406782b7056a086498a84b710ee53e207fcf0708263924079802f19d2136c27e8d8501fe12dca7c81f10c762afa398c1750f363c32363c0e308ea3c1234dc1371c91192625e8e0488bb33a4076845d0b010e1626684c50709191631f864511ce0de43f646298ca645aa311c3192989) (q (ReplayFast.packedGroup 6 0x12dc833853a80ff197c31c86dd058e12341088a690d0e16445fd8a1880e31e0c50c404ba37244ac502836d13ad011e34e855a80831b5c369401f951a012c1638abb00822ab400f8abd1146241455b862d0aaa011c53d8071152250742528ab080e326f4025801f157a493436d865b208e29fc03884390c4e17fa038c9bd00960b1c55d801f157a228c4828ab7008e29ec54c9439274e1cea025c01f157a26f492686db0cb6011c53d804b15220d348238a8d14fe01c455d83770d2a010431f84f5155a127c32c807f15720a9449f8a9905561eea03fc04714f60b14121801f157a228c4828ab70ba649341bc869f0ffe10b420f4071808e29ec00f8abd0cb61b6c8238a7f058a090c546848d238a2ae41398a8480972a344de8047067e0dd431c836f003e2af492683790db6196c34f82e70096103c183851f155a133c558404b867e127c558814d0fed011e0208ab1155a007c55e88a3120a2adc36d869f008e2aec31690b11532168c1528316808f007c55e924d06f226f49cf93a3152217745424041803e2af49be84db28a1007e4de88a3003e011c55d8ab1035e02a45488aad0d420964462851d1ef609ac54c8ab9029e193c2ed951d00820de488a4047858e12349cf836d15722a44542864f0bb605344bb401f808e2a4453d86970096007c1638b95091a1b741b48ab9150a193c03f853708162a645588aad0862129429687d10f9e021455b83db1519007e0388ab7137a2aec00f814f00964f3454c88bf156101c653d89bd1576007c0a791bd104601c40238a9104be012c35085a10d4a0a8c20f83cd0396068c49485ed0a222a6200fca7b1576175c0458ab7010a007a045c04b14f62aec0238a910e76208c60a808d01162ab2046c6a10cbe12ac2908ac504d613d407e828f1c4e2a12045cabb0c5a4a2c558407194f62aec2eb8a7f00e21aaa042c9bd0d4a0a8c92983cd039624a454c407190363dcc8298a8c809729ec025814f010a2aec03891bc810b012c03fc04715222e5429d80618872154c2fd404b808e2a4453d86bb00c22adc02582c700b20da42c88a850fca2a32025ca7b00c22adc025807190363dcca978a8c80c326f435d85a10d4a0a8c92983cd03962a64494882300b21f8c55d40598dba161c2a6404b8e762aea023ca7b008e2aec546892d2126209c3f1404794f626f45ca848d1572155c2ed80470a6e2a640898ab0808f0cfc35d84b514f6091c0a7814d1562513c1a240418baa0102021c021137900be51c8a2302a626d2013c2111f71004602590da8007000c00880611bca3c1a008c0471d423be4669872d1e19000e09c80471d420184783800300223a048cf805900fd00460178db100c23c1c0238ea11c92010c0138071016e109c2fa908b19a60d3c0084071805e36c40428e4901b6010c01384b724121c0c387402f9e16011c75080611e0e000c67491cd02060404017908b0ce219f4207402f808e3a840018f0d239a040c01740478296330c02380611aa23c1a02cc0611e0e000c67480bc808f01847838003008e3a0484582112279011e0458ef300b23c2c001869b19d2392425e875d1c0a3c1498b803900b23c2c03884b70d360cbc1999421008e1c5202cc08d1b62021c0a580611e0e1a6c0138e4901ee034474080590172100c2138f0510224d5c37f86fb0e3a42ac392811926ca055c0478e04817301847838071096e02e42fa40599de6009c7248db10d36022c01b80d11d0201c40468f01019e4d041e880d30e0e052c4088f0500b23c32069c04901ee1c4c38e86f308820cc408c40cf8dfe033c38e816c81a339240468071096e0184783800319d2051405e8ef301a201fc29540d18116052c0308f07084e10ac20e8f051e1e3c0c4088bf50dfd02f60a2867d0ac102366d88f0b00e212dc0308f07004e000c6748423017a3a040a2852b0422422c046853d1f8a070a05ec0f900c23c1c21183cd1e16022c03884b70d36009c05c89a30bea3bcc72480bd02320f9476a80cf2682110c4ec83e912760832067c6ff0e260cbc22040bd81f2021c38d86fd1af21c9c9a08ccb02b102e60308f07016f084477c408b800633a40454071800633a4038808b81b6035405b40719e1a052c6618e4901ee489438790ab0e321c9438a8039000633a402c8f0500e2021c04580b78c9236c2038c0611e0e000c34d802702ae01c4702847d1e061094047816d0f363a02047c33306f63bcc77f80d10d0a3c3a038c02701790166013805880c33c2c0218027000626f40308ea11e1a033c013854f00e23c12030c043004e000c0308f0b270602e2030c061011e3c2a030c0612115023e05b808f1e0902de03080431e1a153c60f844502563a02047cf0d1c92010c2868027011e02dc7408183184102de00190e2811f000c26d8bef011d0236149830a80c33c3406780b700c2023205bc0b700861434013800329f2117405ccf050a9e26f205bc0431e1a009c0018db101b6018475089bd0a9e3c14785807180e202360218003004e26f42a78f051d420234724408f9d0213742b7408d9e1a009c912870f2156016623a80591c0901c628684b729f2143c289845b266e11d42108f031c0a0fa41de923d00b10186786800319d23c2c017816302060d549e2841e808726947868cc31e16000c8e681031df200be0f1863d1b05000e0388e050006) (ReplayFast.packedGroup 6 0x78434e80d104aa14741d6848d0145078615089ab06220dac12f82d122fe15040ff8d0903c217b42cc856729890c4615089ab06d60b742a982d122fe4854684862285430b744d780d1138a0a844df863503a626c47fa87611ee654ba150c6dd091a154c15082a30b4227047ec846d08d615f216ec2dd012e26aa16ec0d1138a1b7424691c5138226cc2ed94b313610a8636e939a825304a48d089b482531f8c39d89ab137e04a47cb9185136d04a68a689ae81a31b6c068869f003e04a421c82a10b1e22bc24985a30c3a0f2c85f42a181a2270c4d587e310363ed415089b319fe26c2150d37d01a2270c4dd854513721f8c40d90631ff6052c3fc85b70b7e208c3ab874f0bae04a422191bf136207a41c182c5054104a609480d1136a0b744dc853f0e790b764dd80d1138642c431681c3137d04a6094906f137104a600f89b70a1e03444e1869f26fa070c4df9101003a26d2068c65b03861b645ca80d1137641cc4da86cf0da234d402c89b920e21f543c587cf094a1a6434f864306f226fc24689c10caa04a420784ad098a12bc9a3832d2992229c1378fed069a096c0e6836e82530b740fd8875135d040636c81291a3e25cc00988ac81a314ec0e186d90d9e1a7c00ec51d0926168c068801c8047008c08040fd804603f2185c0230c89011e011804684b7008c12d42ef80461dc2099c0230265004e0118012834b008c0d241cd8046073215ac02311510ace0118a8a8563008c4cf42ab80462a52059c02301650a96011849a851f008c330423d8046240a119c023155108660118d96841b008c6a041f1804610fa0f2c0231999078e01188c483ab008c1ff41cf804624220e1c023120906e6011855a835f008c47b41a3804623c20cfc02311dd067601188e082e7008c46e40b18046235a040c02311a901ae011843a80d3008c4694033804600ca033c0230101014636d805080ab3d442a78f4a80a30144926869f069a1472028c02305e218fc34f805500a1019674a854f1d2501563f786630b4a239c259848e80a30bc4a23863f249a0e94152843906220142029c5a3062d014634f865b0db61afc45390c70d91013e7fd853108621812012c3d51e81008e0ce806500ce01a402a806b134e008c012816102e61a8c029804f00a20084aba84870a8e413429f8dd3033e3b8202ac05502e61a8c03280232aea02c429f8c98833f2614a5b890e830b008400f417380aa05cc0d9898882e7015463f806500ce01a40b9806b134e0154032802301920b1c1b68184833b06cc02a417380aa05cc48980c882e731840b9805500ca008c49e81859fba119a0b9c05500ca008c16386dd252a0d3c7ee87e682bf3dacab28f5e82b301642a6414d9f361af209ec651224502f62e880bc82730c8c9b7931880ab015409e82c7110d01560ac813910b205341bc813d110e019c032804f00a201a4035885502be21141b6884d065e05cc1d58055105a3e3c8dc814b033e060e34e86dd01a505ce0a6956f074e21fc14f81e882bf21540ac813910b2053467f877f21261d5c41a80552ade0e9c43f823f03d101560a6837900aa223c3e4904f10fd04e60a6813d110e019c032805500d201ac1d0836b06d207a442a8845109a0b141218273027105660a6802500463f7c41e815900ca01ac0338069109a013c0288855067a0cbc3054159907a053409e888706d20eb409e888700a2013c36b8cb0829b0534012802302ce013c0288299296a20f20a6c14d107a4f54a5a814b10d60564926888e82b3014c243854703d25294433414d809e01440a68298827b04f4447815910fe41f4416957510ba55dc435415980aa1f220a6c17518c104f6a88883d18c2013c02886db196104e63e4887e8263175c03181e88257195c2ca41298cb61b5c8d54101820233740af4113870607a207fc9cb159a475c06440fd8c7e23dc20740e58db6493434f83ef0221034e607846d0975034647c83c2817b128c21887b28173211c9fb40b7871a2d5a02cc05900aa13e41fd83fd09da12ac36e889b0dba15d202cc69d04d6151430d8058813f1d24658405989561a7429086dd00b2141c119851e8127024c04f40ab858a000a047c69d01160be417b82c706a220a42ad408d9392280c30189fc81171a7413540858352012e025804314a600840428a2b06fe022c5028a19235e1dac7c7814d2371022e04286dd2306275c025804314560dfc5298a19022e0b9c32c8cff0efa424c3b687b9106a0ca4196808d14da413c045408d8c7e1a7432d89230a1a13840fd8804811712345344085810a29b40258a5300861b748e28a050c72196c94a88db05de275c12182c5143209cc8d782df14d21da43e5904514cd02160258a5d00861b740458a3b20e64714042814e8117012c52e80210d76153436e804b0042294c0218a19022e022c5028369039e3a6a045c04b14a6129402191af00ff216c3b5404b80961b7472086430d3a12ac32f858726021644290907300fe007ca8b8a6d071a12347e98a6905662c140918500809701fc0a786dd14ba4694045814d289e012a045c07f003e1b748d2814f14ba545c5368369010b281450c86370946194c16f80aa8097007c0a68a2b06fe012a03fc17503aa1b7403f814f2602151c7208587047a1a7413585210cbe41cc25585050a161bb43b782b280ff29b403f89ef172a))))) (q (q (q (ReplayFast.packedGroup 6 0x2862038c07114da177c02183890096029452e86c31b6e0714416902500e71b940b8407180e228ac05286db0386299c316807300a228ec8378a5d2162294a039ca5d143228140e18a6700864df43bc854514a501c6038833f052a010c0ba807280e3093453685df00e105c651d873b12dd010e021801f0a8e010c0b88a1926fa29b41c380a50ca6197c0d384ab158a13d408a8a050c62466c0d5c87b0d51069e50c937d14da0e1c0528a5d00961b0c0e24171a6fa29b451580a507ee28620a8c65f1fa62c4209dc3c3003d04ce560819312f1042629f84d0820f0bc418540d1a32a29d2052c04b14d5007600e8a72806b289c50a82e706f6029452c803514b62944403951101a10296513803514b6029408381e8814b00d452d937d058e18e432d869f144e0a840c18a150252274c1b7824703f6103c24f8aef14a100d6513803513a6091c052848d14ae176c3c18a14806b289c052869d0702123416383b30dba025c52b84e90c0a3b64500864f209e29542c080351062174431a81e9182a456c8c08c7a814b29640528a26820f041c5008a15065e0a7c2468a56820f1b6414a93a313a60b1450a806f24ea295a06fc35f026502f61c38a14814b0fdc50a401d803a2992044c69d087222bc044861d06dd00fe2498347115d00762b1803f014a02f406482fb0192058c06f869d058e1b741b7801d1a0e0cf464b40df8a7a0dcc75640bd807e029405e881b01be1cec53c40df858e0ecc1b740bd814a28cc506803f0ac63ed4a15930b025207a4a4f80bd094214f205ec3b30a790296350803f014a096428e40a5814a14f401f85632941029601f86f5091a18e436e82c70113139c424403f81120b7401f8b87063602f45af82df077a2f142e88431065e356488f882310421e943b19003089a05c45274089856a0f5c251803f017a022451980c9180e1f4ca0a87ae81130ad41eb8431035602f412c80df0fa21f3c81e87b1104a029488f808914f1037e44c82b481130dac865403f863602f40838569007e1ebc0448ba3148602962518c06811300fc3d787a10636041c2b480bd03a2159401d82e1035609a431a84310212128c8d98c07027612fc22480df082e223437786fd25b2029404493948213293c0648aab226e1e0481e9080807f00fc05e810920c62262084cfb520c62e8c521912d0b7e069a083c1510b7e041c83181091746290c0d3c4a3286904260839519007f3ed48318a4f01924f0401f410782a2094412985b1017a0b8418d86350fc21d841d78571122e45d41e983cf149e25640648aab060a0c040848107044e1b7c0d386e282a302f41cb84a305ba293c0a8912d0f0240f47e64397872e02f43f083af22ea293ca63909f22590ebe3b082e1174655045214397817a3ed48968a43017a3ed48969519149d06ae05e86350356293c52189df03a61cdc3f4876727cd06ae06480bd03560e5c06486e7035229f20d5ca9f03562eaa18dc3af10020ad65d58a43019206ac54f413b89460f5c261813b097d02f659b8b33168602f4286850f1676197c4008591225e0ad45a540bd9666128c2b18af9017a1d0c2448591225e2d2c36e85e8856b18e428a424b877a0b1c0238b94811b151c9e44047856a19341b480c9008e271c1e8836b02ea0cfc29b86af091a177c35e882f0eda0c6c1c5824b011a0f3456f9330856b190c34e82b5081e0bdc14742b587a20da40648047138e177c25582b516160de4811882f105a1db481d8b95093e14dc35784c5091a26a418d859120da280c50b8d3f14c10be625782f9081d0f461b480c907a207a4023c25f07421c8caa5804687a30da4064836b07a20e944ef8a0d14420b14121827307ab123453b43d186d203241b5848d249a29dc51089df0af62832125d039071620c4125908f2a3e21f21e6ca170c06272a125c08d049628441a189ce84974724418874f105a092c7cf83431435092e81d85df0d2e275441f89cb079a41b41258202879b27543fa84311efd0d0e3298342877b244c5ca939f091a0ef40f0853b15460324525907d105a40ec2fd8553040e10b48a343c3836604a21dec2b1075f293c064839783522aaa158c3f511b62e542fd853a822f10e42a9407f8b4217b2004c6db0cb64dec0048c97025100268378009035a2e22004c3af0cb64dec03f84430c7218f46ba800880ff196c368837926f60ef403f850d056214a4293823d072e17aa03fc4a509ae248c517832d0caa0f0c08b83cd05be01fc19443cd95062caa1e1c1ad16a10ef632d83c30d0e248c2d3833b07790f0e32d850d056214a429383bd847a0e5c2f88689076b126415543979326073a158c4a503860e5c8a1885b0f6d07360e6807d05610026315863f0c7242c400443af835a2e32004cb5515262cb40048b8e872f2d3c5a690eb16a50d460d981e8868b0a04229433d867e0ebc759870d28810cc6501880b1451093ea6b8ae48497092c12784a7095200620d8c1b10a590c962a684fb09010b7616e8a3486471b6486843178a762e52188d18b0c0e0e5c8a742dd8366053a150c6d7123d07fe2fc85f324c90786523814e824b08440a28124825307844e180d1138a04a440d8f732a5e26c20f0c1e103d20b744d780d1138a07fc4d9821f85c2087a0ffc0d1138a07840f485df05ba26bc9cf89ab058a1e1c4d841e183fe078416e84a083ff) (ReplayFast.packedGroup 6 0x43641686e51406239439d902513fe281c92989fc820354442bf40fd80c227fc07e8a0d1406282c69b910681fb1b6c3f7857e80c30b1c5ca853b076601841b740e381c60a6c65b40f78c7e0732027c443009d03d634f84ea81c70b949fb40e18c420a3a04dc65b0201024e04d809281b70e1c2d540d98d420be206ac17702d9033e31086c4818b184c59140878ea6329a036c5270a52019a012c1eb0049017e0d780fd02ca05ca01ec6150c3e1412012cee703d63a341908f168027197c2b5401180da004c01290bf007a00440098f3b1d16094479784dd1c1e396c02f95451ad5017e00982531e7500f67a18025002611d485f40259a2e012c7a180250af2136466c4025804a136c00895450309009602580131e7600447458e5b01ea009404389712a8a05d4062402580263cec20980251e69004e7a180d500be021c0098f3500223a2c72d80f5025e00e401e81752a8a4e14062800308fa043c7978715084a085c10e8d3a807b004c79a80e301aa017c0438d1701b215e47a0803d09b2132c7078f2b019e036c0b1854d070a1ab206dc0111d16396c097804903260324793866505fa321c387871521561c649ad81390426036a06cc0d500be021c0088e8b1cb64b9c094819301b1035602f808700263cd40088e8b1cb63abc66c8177244a4b9c38790ab01aa383c094819b01b3044c79340d582ee4e82062cd17097a15e202fc295010e396c0088e8b01b2017c08680c51d5e33640bb92e706663c543428f4502e2086c1568ef8818b0a5406c810d00263cd407080c501a9038614a80d9021a02540c880e1010e396c0088e8b1a2e03dc0d98c2125ce136c199854d1e2a196c40a867d099205a2086c0870022396c7079545021a3abc08d81930275046e0438e5b00223a2c7938c1f106e1a147a282211d92211c6df8579046d043661d922481ef00447458e5b01ea402400f819119b103ce0d6804a81c3004c0718f3481b33d040098f3501c6021c0088e8b1cb603d402480d929da06a40d981850a4200f206cc407082a10347978f451e5613b426591f481ab0044745817f1e4e55140bb8eaf0106000c98982b71dc6085c7a1847d1e5e038c72d812f007206b47ce40cf80223a2c72d80f5025e136c276811b1e5e1c7c053c40701b1021e25b831c807b0114039401380263abc68b8f410eba36fc72d803d096e08542218d350a7d00f62138013007a01b475780111d1605dc68b8f410eba36fc0438e5b01aa136c2fa8f15019e029c22182c70a8500f67578e5b1a2e00f47a04013804a004c26d80e101ee04340798dbe821b110c0088e8b1cb603d4097811b0e3e1e7438d86fd26c6383c7a0845b1e5611cc1578f2e81ef004c26d80111d16396c0708c21096e0b1ca4440f3a7063d02070c0112a8a11d47a14013804a3d0c23a84270022551409481931e4e004c25b85f5106d004e79380111d16396c973831f1e2a004c60f40db84123b8a06ac7750e361bf49a9869280e71ad429e401180223d0a036c0db01c236fa022c6390a7900f63ae816e80230a7c06a804505ba03cc79d90bf04a603dcab085251d5e3c9c5b8806d028604fc1e38e0f076e3be411c807301de068c1338f2b1e8a106c01e810d030e1c1c008817b1dc608842a48ec8821b0a5414e938b1dc503de15080f7053e04a207bc1ad05b903ce07981970f3503ce98d8eaf028a011414f8e0f02f2396c09b80f701e6149479383b71df2004c79a93a10e0e1c4c08682fd21bd03ce98d8eaf1c1e05e414f88371e4e0664094406d832e04a2022c0d5053e136c27884fb09fa3cec797813f009a102472d803900da3c5415a80f31b7e05041dc8ef91e8201140e284f70a2e1f0419a92c4838b12dc5c2946c808b396c79d84091a2e110c022946d08b6115479a83c11c1e0aa42de4045827e011428b41419e761024026813f1a2e42fc7a0908b0e560504707844308b64d8c795946d0dfe1e340e241419e2a396c01c8f3b0bca3d1411386f1235a1d7c25b946d07e2158c2cb40f380da3c5472d803909e23cec27d8f2f009a13f406a829f01e642fc23a8f411c1e4e0c757817907723be42f28f4502824d2a079ce5b1e76102426d8f4101e612dca36846117090ad603682a081e736145a380f301ee05d48e68eae80db396c2788f3b09f63cbc20484db01aa0a7c15a8175031a06647578f2700da03dc1db90bf1df201cca369344856b13c414f82dd217e438c757812902f20ad216ec29f0095035607180d51e6a0ad623a8e0e85430664574429f99b215e40c68d6884a71024797825188e23d0a070cd1701c6038406a8f351df2383c988827b09dd07462c284c8838b0efc20283d880bb287451089cb0bb601720e0c3f914f1069e0e0827d2a9905c611280e111090296076806680e708e421080ef04cd01c6038839d07322c82038cafb073e2dba025c07103d2069c1688255009629b434f937d0db609ba025ca5d0086012c29a8a2a8097012c0528a5d00860e3436181c500e605c452940738096029452e8043071a1b0c03981c4834f2974021804b014a0744536838d0d8607140d38a5300e74f3c4c380731059069e052804303a229b40258a5d071a1b0c0e281a7145605c6255865f09ea05c20e8c07103d2069c1d18a2a834f012c19f8375008605d419f816314ba054c29a8eaf0db629b20b8ca050f12)) (q (ReplayFast.packedGroup 6 0x1234067809b01b20d2c1a6820f03e202820bbc5d9059d05c617087f682df010c079c0f3027505b6183826a82d30c3489c81c8828330fc0be8180808318fc183840e804725e40a0809502c2040c07d903700164fb4020853f0a7a18f426a84c909a60f8c32d931f0b86008c0b1835500161472011d037012a008c0b184bd21b2093c8744041812a40dc0118163001612f40208af700aa180435790d902410506899843c825b14fc007853c81d71a0c7fe405980b22742067d26b209217aa041ce091bb60bfc6fb4073819e3ff2021c1a90275007e5b481b31435005e08685ef05e23ff40868017251e0aaa00bc01705e2007c0a08043200e04349cd8fe3074a0b649d881ec80870d6c926401f85e23f8c086801e802f0bc47f1810d002e007e00f8362802f0bc47f1810d002e401c00fd39b0259005e178835b02d2005c00f835d0cbe0ec416a80f6803f043400b82f11ffa11140418af7003e005c0868af705e23f8c0ba93e1008603ac2bc401782d2136c1788ffd088a020c31f86a1028e05b423186190956005c11e81e5076205d4039892e82db19c4207416985e20d6c0b48f42803f389400f416986ba15320b2c6a108de03a42a9809882af1a840dc826500650436086833b113d04360b285a905e20504a3c81650672055c31f85a9212e1a3c36d82c70219059624c849700cd055e17884271ffa3f8c0a382350932019a0a0c23912ad04fe1558ffc82730e044e6413186ea0042097c74d14e504ae3cb8387058104860f483ed0706288208dc2bf034207a2029c69f091a014a08ac0c90089044e31f868d0cba071a086c53f0165039604a8d8a81431a7c20f4059814201644ef40a18142494c3fa40a1801e02845ca89dd0c5a4a2c39d89d310363dec7b9907d13b503562d194528143275400784390926514c83280a114be01645328b9514c618b486a9409103607a47b98fb5022e0d5c51440d183b6168a02cc00f01aa016406840d58c86523a02cc37500a20dda007c53700b2298c4ea800f14ca285c3f1881b1f6a33fc51486db00a20ddc008405981aa003c51080d5001e016419f810d04c21a8407289df04d6296c32c84a51112223434c804b0fc6206c8318ffb0ff2494c21b843514e618b4449855905d6043e0d6801881ab0354086c53706ee034429b80e5008a18c400789df038220843b1925314e604060e993e681cb016429b800f14f249444bf40d580a2016629b8059001e29e4a88897e81a31b6c0084059801e494c569805913be2734a8883130251016602c8a0f001e494c068862d00b2435440d90631f6a3f1c0949511144103465398a2d2a22091c09481531f9e515202cd253001e01645398a2d2a220e440944059801e18b407290851465003e02c800f01a203544e685d724a628b431683870c51035606a80d1001e04349298ad302021fd2086d253001e034406a85d7020204340548a54821b1a8431e865f096209ac06c82f70066099428e41018ca618b43148f8307c20e740a58207025103560688653001e016451489d51f121a842ef85db03d249fc53040d1942e003c06880d50d42494c50d862d0e764a2c40d8a151ee609ac83e82f719f6287206ac059141d034602c8117141d003e29b80591462045c29b805914622774531804b01aa003c41788310d2e07a40688a59094a494c5388a1f020209c402241018eae08fc53a865d09ea03f60cf943c81a314dc02c89dd01aa28c4531804b001e20c48478c150d42110c25b84db0956197c1358a1f09ea0bdc02283e714e23e1c1848591261a04ac06840d58a6e01645188537022e0f8450f4059809614dc02c8a6313ba0354007882d1f1e24b450f40d58a6e0164200408f801e20b47c78935207a0c4202cc3f7067e285c3ee8129139604c43f180a9103600d47b981d520fa2872022ca0302022834425884f021e012c0228a010ca2129488487d900b227ec07e89ff0a76143c0478551080e045c0d681b7036a07a42ef838b2072529487a8935105e10dc21a87bd0eda416407c815700321ca438e86f301aa07dc19982e9156903f65018045140212940808a0d021e03f40f4810d141614dc4fe906d207620b4089410d80b227ec08786a3022e14fa07ec101141a280c0228a01094a043c32891091036177c87a9029086220c44fe908f0a6e282c39d8a07219243345048591112227e202cc101141a280c0258059071e282a02cc05913fa043c29b8060811f143c3288fb70fae1edc2db94e680b3280c0808a0d008a2804252906d207a20cc84d89f8808b280c0808a0d008a151c09480fd011e27ec3ee80591415023e022854702520404506810f011e282c29f84390aa607a40869188811f023c07e40458096011406ec1ad025101160228ac501f901160228f7b141101160808a0d13f2194c0908115021e41f4418882f211e1db409783f309e613fc3bd811b0b2227ec173839306520cb484b80dd008904be0808a0d20fa20bc3b689f90ca60454087812f05ce0e4c195850b03fa14ec0f4843929c504be0808a0d1406012c83e882d207620bc3b689f9023e04540ba810f1096213c4fd812f29c6033480f848708721214077853b037a08b2097c65303d20f840fe832b0c0e0bac17481b112c1046e83e8831211e160c09581f5090e07a2087c101141a043c089d52f13f1043e0868b951415) (q (ReplayFast.packedGroup 6 0x17c8e2804501fe0c2400f400386f249343b98a648003012c02f869d000200644ea804714ca194436088350f161b747ab80030a1a143c0f082c720e6525400382c307760cb43a085e50d1d001e2f5826f2662069c136400380021b747a98007000617ac34284b8800f1b74000804b0032011c5328f5300be136c32886c110661ba4418875713aa1a740da803b03d24fec2ef8711172a1234453829714c214ac2a88dc503f212dc26580071e8d00ee02384db00021b747ab854d02ea0b4c16a80cd1c2a00ec5ca806d0a75011e000924c8077017c34e844323e6024caa3401980320cfc000804b09b6017c36e8b95058e123492681ad06de04a401d89df14ee288467f877f0f021d5c81e823f20e207a452180cd001e034424994f12ae647d4a25403b85fa129432889350d822df44b487b50f7a20b43fc8f8f0b7e16dc83f89cb1422014c0078a128033000402f8019139a00ec0f4848d249a28bc519864f040207f4507403b8032000426d86dd091a49345178a330bb643d47ab842d0862153451180cd09262474a78402f80be0bf42504019972a000416386af00323d5c252804b029614bc3e8896106aa000426d802f249a154c357804b0d3a1534453851d08da23d429d85290e8100be02f81e9249a277c121848d0c6629dc0bb8a4280330b1c000954b01c20d9412f905b249a136c2a680470c6614ea004c059139d0006004865100961b04418874f005e129449a87bd007640f402f852d0b7e16bc00c80008077013402484e4803300ec01b8275107d000602580090dba006419f802f027a055449a903d094a14b421b84350b7e06d40b781750ca21b044168f8f20e21ef435d869d20fe0d0417686e10e36046427283f307562844a2f80012ae5006636e802f0096002449a903d094a14b421b84350b7610b409e816f0ca21b0441790710f7a1ed426d805f0d3a006451194f1115e123411d82a7018e0b6a00cc14b02ea129402591c50496011428790590c6e22ec27180f912220b8c00c40538ca233fc0ff84c0805f002432886c1105a3e3c418875700be2754017816f074228a467f8a16805f017c2468a6113aa07a411f8a1680130024532937d0012299402982c3005e07a42468a6101e60e94514806f142d014e365805f13aa00bc05581e8805f012c1d380dc80130184004802f0dba017c4ef81e9058a090c2468a77075647140228273144100be02f80610012277c025802f1466288432c8cff0efa1e043dc903d20e2290c36e9073149e3edc1f987c72ae500be1d0816e80131b5c04184db012e0e9c09481530012014c0174097aa22020c1d44061894a017c29787d52126018404b89df225628ca04bd51102dd018603080838db2471404d406180961294297806103d21f443ab805f13be288411f83d480c30e8406e405f8dba020c04b814b00c2017c8c1929502c60454064803503d2046ca528d95094a05c45194083828e031404b80830d3a1b7409381030e7e456a093c127026e025c1d0869d0b89051e09381370742020c04b86390d3a469433585fc826f020c04b86390d3a058c8d385b5091d049e093816e82670edc00141278d3a0b1c1b580972452060c015812681070b1c14a809704d20db41b5816302ea04540648133059a0a1c1418137028e063c041414786d604cc166813705060db404b81630192051c08a408396f21e44041414780c204ac4a74127819a140c0934137812e48a40b182550c721a740c98da9268617f2099c09706d6058c12a869d026616cc0c9917c8267017c1b5809702c6008412a869d151e3b5c1bc818f0d5e04dc32e866902661be48004137812e0dac31c869d0bf903161b5836d012e1a7430d80c48237299410f8a28812f018402f809702fe046c1bc81370302061c9cf80350ca21b04416903b1f1e051c0c181e8828f0bf40a390710661061e030811b0d3a148c9cf83aa830305fc09b8097058e1b74030836b146606041d98a428303018402f8a5b14ca1a7483887d521264c2c06981e8826f025c17e86dd252a08a402f817f006a04dc0258af704d21a747b58e711d7206dc28792250e2a1c0496c875d0d71046e0bf8061127a046c36e812b1ead046e49e817f0096025c17e813700c2017c34e854d0302065c36e91a5030e07a46ca874108da1874669822f0235061e030804b27f211b409587408303018402f854d127a05fc025813728fa0b240f48d950dba1d0204bc17f012e01120a3c147148504de36e8136828f087c5114137a3064a541148137076614ea09bc13702fe060402584b70a52149c0a381b7046605d40018cd30772313c0cd8ea51c16486491241478a521a148c190df0bd504de0bf9183008a4a5411491a500963ae47388137036e00e40c38685028e3dbc0ca84b7099648947ad8d7908221d1499a8eec832b460c0a3805f0329061e76b82831a3106060bf805f00c204a42a687a682ff1b748c180cf819205ba030c3f50dae4df40c1811080bf05bc04b854700be033c562405f812e0182018d3f102ba0bba014c0310052017a033c067041a308c2f5417d8c3619c47fe417ba3c61be205bc7c315120dfc05b417986f21a842e481bf047a0af206cc2fd01b209a425040d985fa026a067c6dd058e18e432f82110a3e1a4434340a18aae176c492409b8db218e432d924d03860fd46ae82b1058e) (ReplayFast.packedGroup 6 0x18c2cd803509be12940504059812e004436d8079003e07a402580910116176c3c194b30482026c04f805900221b6c025801f03d2025c04880790116176ca59809b0ca60b9c09586090eda18fc08181f52ab62ad42c8832d29b21a34244850d0299040e00886db003e07a404b80790122176ca59809b05a2534c3d594c4813f0b441458fd929a61bdca6283ad03360df479e406384aa45fc2ce87c929b2106c37c80ed0c4204fa00fc091049a041c048801f2122424c41388350e7646148298a4f14e6494c8d08a42803f02445108063003e040c2ea881b142246149298a128023001c008809f0221004604f81e90122042400880590b12007c53993af1441007e12680630bbe173c3c1801e82130934083c079012e177c3c1409f83b6001c1688c0f0976095407f86f922fe016418687ad298a11ec76b4091812228cc34f85190cb64df436d85450a960c0c0b1809f0251024604881071446043c514881b204a10c4831907d0ff20422087c091020e4684511410990d200d2083ca290122041c516862d0e764a2c40d80351ee641f44344107a4a60244512856d0b25040e12683950bbe421a004d0cf1f2a461400440ff84aa303c37c8c7a80531a841b3802881fb2884350852300f2290c2ea80ff0dee03f41b38763008a20848b040ff85a21a8425d80ff008a18fc1b393f1021a48542af81d129b103fe03c8a430baa0b4412c86a10c6203fc35388210ec63fd40e5828d0df21674a6c40ff80f218c40fa86a114ee028c32b837903562eba07ec6f729560d9c0e5890d008903be37c94d881cf293c1358a5a80e73ff40398145285d029614985ef254217ac21480a480bf13d42558084805b19ac01684f5009e03f4042402d8cd619dc01685fc809b10e4027402d805a151c07786db0322064c0ba833b0d061a045f985ed009a06fc0bc90a508324e1ca26804e809b3474690854f030900b633586770db61534016804d02c5015e2a78d20809b13d417880b1007350f4027402d8db615347bd80ef0cd619dc341868100ae069405b80ff08fa00b4283874b0c3e017c0739478805b048c8708d1d1a3634a46248d21005a013401c858b1716086c65d40ff81de03fc09185c7064903fe14c813a80af015c02740f9810a49f402740f5815610f2077c49707690006000812c81c3000408440dd80020e6a06cc001215103460008750819700040ef40c780020f2a062c00119c902be000897e815700041ba40a780022c62050c00114c5026e00089dc812f000450f409380022962048c0011461023e0008a4c8117000453a408980022902042c0010a79020e0008b0e80f3000453c406f80022bf2032c001163d01860008b2480bf000429c405980020dca01fc4dd007d014e20a841715b1013e000853e80930004057828701220d82023c5ef012254da01fc0a72326032a01dc00106ed00be1b38016800f00040984003800214f435082f104d64fc40018021000206cc096400380024fc4021812c8003001c16386dd0002003c00140198b3e05ba007c65f042203da000c007058e05bc36e800f000200642cf402780ea01e41bc803a80331a740b6851e801f00640b78007058e0da4007807700ea2e5429d82a5058e009c03c86dd091a2bdc01781930e8200ee0df823d2959003e36e8b950a7605bc0108547001d00be5ca853b0dba000406887e6803301d436e82c7000e18fc000869d0cb649343088019064608642bb87e680334934003863f0dba1a7432d82c70c222e5429b80f50fce0002007c05f28ea190401f4007819e0002001c003010a0612001c1b30003001c000804b0db21fbc06e40018006000402f89d2800f000c000805f13a6000c02f89d50096003c001805f0d3a001c4e8826b03f6017c00189d10956197c31c82c700be0dbc312824a800f001c001805f0cbe006409c89cd094624d481e852d0b7e16dc3c189ca8033000c02f89cb1b3601141b48106801f001c001805f00962754094838d001e02ec04789cf139a045c319400f8096017c00189d5000e04a41c68935207a00244e880592102011c4e640078006017c4ef4003800e000c000800f148a545c527400f801e006406c8044801f001c000805f14b6003c003800114b600bc5198003008d00be00c805f067e128200cc019000e1a740008a5b03f609aa00cc6430002006401a836924f500660fd81d8800f0064022802f0076001c35d800300be011c007c00f0e79011e290865f0956190c16386dd0c4a054412581588077001c025800100be00d4430886514a20cfc2468b9514ae003c83e8605106220b42ec80a120760924122906d009e129c254810e8033001c02580030002006401a8a5106d23dc43028a150406052c12580dc803307ec045800780060ef451287fd1425000e36e8003009618e435a80f30002017c003836f006a0bf4108851f0fde0acc095817515ee1d040cc8065150e2e0a003c003238a18e435a80f3091a0222001c4b7062d000636e800302660002001c6dd00020de492680030bd203bc000812102560b4c2a991c5172a1144235853b00da1a3c86f814308da057a001c59100020de402f924d0b420f7c8e28045000e000c0f44007871604bc4ef400380020de48e28045067e000c2528699249a12342a9842d0a5a1f443e781bb182a006451080072a6500661c38276800f)))) (q (q (ReplayFast.packedGroup 6 0x21402787f30d6d011e3d48cf9023a033c7fe830f0c42011c39085ec808f16840f9403b8b92016c01d8cf90f520a5c33d9119008e17b403f80770d0205bc45e80c88077016c01d805b00c202ac13182f100ba0194001c003193101962e4867b0aee17b2030c05b0b921f9c33d804680b7172c2e4844f097600c4030828104f2326403186db0bde013c04285eb093a116c159805b0b5201b2031c3ab037e2f52030c5cb089e00c42e48cf90f5209ec13f80870eba0cec8f080a480bb1a042d0828480af0acc8f04051869a0eac12a80aa809714740274045837e0eac7ab402f895a021200ec0850c7a03e2008c0750ac10026018863f19f204d49fb400182de004400480a1001200bc03c801d013600040f485df0716461c41887570e2207d404b823f00a1000600e80010012012c02282f12796052c04b825f001200bc03c86a1070e24d402e903d011e154c216928d0e7a024a028c6bf0115011600e8009013601140178079012e0d0c19782df2a5e07a412f83a100c500be00480af24a2004200ec0110012007403c9251015d007601780090142096435081e3083e147423b80890f92022c32785db0096007439c809304d6023a017c009014200249be807900960074049816f00124df403c8029012e0114329952f070e0cbc16f894d105e023c3b692571589007612c86a10012107c28e842d011243d44aa85df071a07a49e8813a801305bc01780090096007452880bd00ad00be0178009015227543f1881b1ee654bc50b402f8022096400486a1083e14749e8842d03d2177c81490f5105a21bc51c401d803a285c0048653070e00bc0b780110d4200744ea80290cbe011431880db00ca0b7c16181f50d7e2984ab485091c8a07f40348a3914be07a424f81d712c500be0b7801d001200bc32987e310363dcc81c956903d20754530402f942e0076004804b00ae17dc1c3882d20fa3dec50e400982de0044004801d00a2012c01789df0fc6206c83188230e9e175c17886a114ca00040468a5b0ff216fc03080d50a3a53d42d386cd0b42067c1e2401d802249445218a652342206c831801100120bc43509071225e039a004c0f3008a18c4008800904b2027c92880fd1442048419780bf1042209c05687630f1608447fa83bb03960b0c151828d019a00741b8804e819b494439e801c817f453402240ad865e208441387630f163fd41dd81cb05864eca004c01124a201144ef8631001220843b180ad14e60a8c0e593e6815b20843b18100813f004412c925114b60044350851d1486261c5324099813e00c2038c65b0b99008e0558ffc803f1a8436d802306a60d3c03890372752007c04c80fb02ad026609d80ad0132153200fc13b024a19d400f80ad90063042011c0a320be028c35080230cd219d43c240a384b21a8404e841e80471b6c056854d01661b6c09d82590d424ec4027808503ce008c1ac80bf01460ec205fc63d0992103c23f806b0b821192056c2590d42147432f813b2762013c04c80e50209026632f82590d42140c20f8173236d01c61a7836704b21a840b284bd015a02649c2807700fe01c414640ad85a231eca69807f0631029e1a7810c80870214027845908c202b49808c190c8d00c601880430021020e67c8c99068a05ea032d56b0ed61b948a6401f88c61532002c01f24a21a8400282f106a22c84010826b15f62c5c41d814e805f0bc4017897506ce0434075843c80c3124ca3c8fa327fd007e00f859f03d1007e00286d500c2007c178863f0d42197c13580650162029c04181b300b902ee31f81690b350256660844b007f320401f8c8a812326546e74071a75207ba024d501009101be1bc842e80d31a54417882d101e1b942d686a680c70e1c41788350eda1e2c55a83bb03ea0b0c15c405d8176147404440598b960aea02bc5f71b31008e926804f1a9e18f40ba8163119e02540b2816100461324025804f0c7a186407c84d30522154c038403181920042014c0310cbe00a201ac4ad095e0bcc034401f870e01ba008c0570122004402c8079006a19743338097003e426c4168f8f19fe018c04d405780b2015c01a865d003e07a412a82d102de01747ec94ca81470b4460786670bd9017612a861501fe31ec33380ee80b3196c01a405780ae02ac02e812b00b101761bc809100ae00d432e805c80b3000479240578db6001a004c631001100d602c803500221b6c095809100ae017602e83f70f26277a02bc05900221b6c00f81e90256012c168825500c6169c2d485e10cfe028c00580bf075a015c68e40bfa99603342a38feb17e5028e00886db003e0164031868103d2095416884bb0a46028c1d694cb1fb2159c065921480c707a412a82d104d204aca6c9479009e018c37c84ef2001018e6928d7319be0eb43e3822502ea30cc06b82cb0e1602fa02cc0110db6007c0f4859d0f920164168806329b1027e15580c480c711aca3c84710976013c6b7405980221b6c00f81e90d7e07d4102859d006a04ac048805913be288412385d719fe4214173877f0efa18ac2f9862d0c5e1d3c3b6832714e6293c1968fa50b1a12640364059809602441fb838f142d00d600886db003e07a4095809100f2025c32982e710c618243de876d00b21afc0fa8ab52ad60cb402280350ffa026a01ac59d0c7e1a3428687c907e6004436d80790ca6) (ReplayFast.packedGroup 6 0x46003816f000a179c2f18003270e0034005815d05e218fc02f82ef033a166c108830d0896330460d912918d634b40ba800705e218fc3508003031a11e401f4005801a002c003800500be1acc002800705e2002c006863f033a05bc80f863f0006001c0ae82ef05e202c47bd80ba800b0034005800702de000c0088191203a001400d9479009e4f1c071401b800e4074178863f0d4217842d3859d041e431c325804d0901004600580110d022a3a008c00b02de00342f6800709ea000c0ad810d04ae02041e48011003a14a434181dd0036319a00ec63f0d1a0acc0704011800e13d431f84c708420ed4346400d801619ac0068759000e05bc92880030016197c33586690042003400893c701660d5433381750d42179c20f89790f2a024423b8191031a014c01b878f185e2d7422b93330e0e1bcc623822700750046003800301660d54350851c801b199c335800b000e05bc00186a1010a013c00683550a39003600380df1ace043492583dd133a17b2005c00700060bc41a780eb0006001c053816f0326062c1a7800b01a210f4010400b82de001c0018193069e3cf2004c00700660bbc01780b2800f011c0b78003000e002400685c703b61a0c008800b004200f40c4848280230074023800700620acc0088026803b011c003800d03b61a0c30f8009003a35ba006c047000e008c0068047000e00c400182b315ba00463f5803101560c3463d400d808e001c0188003037e0eac00682b315ba0042013c047075606fc008c04f1c7d00360238023000d00260188047000e0ce40b78011001202d4152800d004700c431f80030b8a17f42da866f0bd100360188047000e0ce4008816f001202d415280030c42076c7f1802d0d0202e42f64009808e05bc00181910326001c01880ab214a06fc00481db005a3492004c04702de000c0c98191015642940df800700620c1c004802b00220034335865f00421d0476c8503092e019a006c047000602ac0188007245200ac31f84c90082096c040841e8013011c00380310c7e000c341867103b613240b380090a0602aa004c003008e001c34181db006218fc33884c902ce027409a816f016a0024021804508d1001e0258007044600c40248022800f012c02886bf02de015c01080110062001c0068027039e1834a1783151ffa17b4055827d09dd009e001819101d2009c02a400d82de012c02b8021000e01440018011265605d4018863f00de003402c81cf00b603b43a086670bf9016e71f8931009d01660b7804b00ae01440378021000e00c4347942f062a3ff405582891c7e51e419b400780a2000c0c78193000d014601880510b5208aca17831480a300c40e3859d0225001e1d5803105765314003805101ea3ff42f0942e80af0044018863f0006197c84b868b0b3a073c11885e3004e015c1d5818b031e064c02c825c80af00c431f90970cbe1a2c2f085e30b3a08c400881cf0006015c07d8189281a03c202bc0310c7e425c32f868b0bc2178c00881cf0186197c0ba80310c7e000c078800d0269012e0b7804b0422167a025c04b27ee00c47fe82f5281a000a025c0311ffa0116310803102fa18fc0018135018d0046018800300f601d419d801101564d9c45e8ffd0b4250bc294804280230044018863f000601142f181db009619b42fe404b802201142f180310676042c0244045802200c419d8045285e012618a82831ff901160188011067614a402382d1037e426400180850d623c940628e3e8023011c018833b0c7e000c022859d0cba1a3429480850d6200442fe4047806218fc0388002808b01142948085008e00c419d80030d623ff40628d2c808f05bc022807b00620cec0e3852900ea01f40018193032202140378e3f1e4a483c04c404582de00c419d8003008a06340a4404582de00c419d807b0006011c010804901f606240c590dd037e011402a85e11ac61834a1780730c1e0c52024c03106760522023c0310c7e000c32f811f007a17f2021c08527ed00ee001835506925404988936709160af403a803b0c96001201dc00302763fdc0a040119ffa315c0628c0c800700ec00880470c42010c0b780c90006076c02b83151ffa0a2442b40478076013c680403b809200ec0278c98807705bc02480470076010c06486f9265217bc2f682bb0d02167411840478092011c008800302de03249f8806307563142024c03b0a39011e008937c80870044001816f01924fc4168937d0091004600180470db600449f8804305a20122021c03b0096013c28e80470022010c025804f00064fc436d862100ae0c547fe828928f21674031823107d6534a025c0470022010c00193f10db6016c0258d010975012e0df804a80b7000c64c8cf905124fc436d85c7010617b4340859d0462031406582f500d61604a55802700970eac5e94043800600449f880470db60eb405b816b17aa010c5e94011808e1b6c001803b019200c400883b103c60d92008c0310d42000c02386db007603242a6813b0096082c08b85b319321cf4a6c858101ba19cc0084047808e016c067800305ae0b649f880490cb603dc036808519f2036464c40498006426403181bf009205aa02dc1db007609ba023c1db01a6000e023805b02de032400180aa80b7011c01d80ab0d42107c21c8616808f1ea467c811d18e2011c66c8cf90d06)) (q (ReplayFast.packedGroup 2 0x56c0ae817505e21a84005800d09ea00149c385e30bce0044010800906aa095c00d8191031a11dc28e87c9009e00743418c231972071c64088e9004a005200ec09516b9002600382f11ace03ac004401b800e13d4001815b05e2095c1e4801b0a52149c34183151912319a00dc003000e13d41aa803912f1) (q (ReplayFast.packedGroup 1 0xa40598085014600d433c4005800e000c0b7815d05e218fc002801706aa0d3c00c82ef001e004c108807709ae05a416a80c0800b001c0b792510006) (ReplayFast.packedGroup 0 0x80cf000e00143e280070d4200141b3801705e203ac001801f0db6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33919 : (runProg 6 (evenMask 217) (s33919,get4 s33919 0) p33919).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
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
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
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
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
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
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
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
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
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
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h30 h32 h46 h47 h64 h74 h78 h91 h96 h103 h109 h112 h118 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u120 (R u117 (R u103 Z2835 103) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s33919 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3805,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z940,(R Z4790 u78 78),Z940,Z940⟩,⟨Z1815,Z5994,Z1815,Z1815⟩,⟨(R u57 Z2922 57),Z6976,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4041 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1110,Z4936,Z1110,Z1110⟩,⟨(R (R u103 Z2026 103) u119 119),Z6246,(R (R u103 Z2026 103) u119 119),(R (R u103 Z2026 103) u119 119)⟩,⟨(R u124 Z3096 124),(R Z7237 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u65 Z430 65),Z4310,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1310 u30 30),Z5225,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2236,(R Z6534 u30 30),Z2236,Z2236⟩,⟨Z3376,(R Z7666 u64 64),Z3376,Z3376⟩⟩,⟨⟨(R u16 Z713 16),(R Z4651 u112 112),(R u16 Z713 16),(R u16 Z713 16)⟩,⟨(R u32 Z1557 32),(R Z5544 u112 112),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2635,(R (R Z6708 u47 47) u64 64),Z2635,Z2635⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3876,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z986 4),(R (R Z4812 u78 78) u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1857 68),Z6054,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u121 Z2941 121),(R (R Z7031 u46 46) u47 47),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z228,(R Z4095 u112 112),Z228,Z228⟩,⟨Z1153,Z5012,Z1153,Z1153⟩,⟨(R u57 Z2086 57),Z6366,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7342 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z532,Z4382,Z532,Z532⟩,⟨Z1349,(R Z5297 u112 112),Z1349,Z1349⟩,⟨(R u124 Z2271 124),Z6584,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3428,(R (R Z7729 u46 46) u64 64),Z3428,Z3428⟩⟩,⟨⟨(R Z754 u80 80),Z4704,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1593,(R Z5665 u112 112),Z1593,Z1593⟩,⟨(R u124 (R u120 Z2703 120) 124),(R Z6796 u30 30),(R u124 (R u120 Z2703 120) 124),(R u124 (R u120 Z2703 120) 124)⟩,Z3671⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z3978 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1023,(R Z4847 u78 78),Z1023,Z1023⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z6126 u74 74),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u121 Z2977 121),(R Z7096 u74 74),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z315,(R Z4158 u109 109),Z315,Z315⟩,⟨(R Z1181 u119 119),Z5049,(R Z1181 u119 119),(R Z1181 u119 119)⟩,⟨(R Z2159 u46 46),Z6426,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7511 u64 64),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z566 4),Z4506,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1469 u30 30),(R Z5401 u112 112),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2399 u78 78) u109 109),Z6630,(R (R Z2399 u78 78) u109 109),(R (R Z2399 u78 78) u109 109)⟩,⟨Z3501,(R (R (R Z7765 u30 30) u46 46) u64 64),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z843 65),(R Z4746 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1689 65),Z5778,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2736 53),(R Z6852 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3726⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4013 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1065 117),(R (R Z4878 u78 78) u109 109),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1968,(R (R Z6168 u64 64) u74 74),Z1968,Z1968⟩,⟨(R u121 Z3036 121),(R (R Z7154 u46 46) u74 74),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),Z4230,(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨(R u57 Z1242 57),(R Z5158 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2212 u47 47),Z6486,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3319,(R (R Z7593 u30 30) u46 46),Z3319,Z3319⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4598,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1497,(R (R Z5474 u91 91) u112 112),Z1497,Z1497⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6678 u47 47),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3563,(R (R Z7837 u46 46) u47 47),Z3563,Z3563⟩⟩,⟨⟨Z897,(R Z4768 u78 78),Z897,Z897⟩,⟨Z1746,(R Z5838 u112 112),Z1746,Z1746⟩,⟨(R u120 Z2902 120),Z6906,(R u120 Z2902 120),(R u120 Z2902 120)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3830,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z964 u91 91),(R Z4794 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1827 4),Z6010,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u57 Z2929 57),(R Z6989 u47 47),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4045 u78 78),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1119,(R Z4952 u91 91),Z1119,Z1119⟩,⟨Z2030,Z6266,Z2030,Z2030⟩,⟨(R u124 Z3100 124),(R (R Z7253 u30 30) u46 46),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z452,(R Z4330 u91 91),Z452,Z452⟩,⟨Z1316,(R Z5251 u112 112),Z1316,Z1316⟩,⟨Z2240,(R Z6546 u30 30),Z2240,Z2240⟩,⟨Z3386,(R (R Z7682 u46 46) u47 47),Z3386,Z3386⟩⟩,⟨⟨Z742,(R Z4668 u112 112),Z742,Z742⟩,⟨(R u32 Z1561 32),(R Z5552 u112 112),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2659,(R Z6727 u46 46),Z2659,Z2659⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3880,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z992,(R (R Z4818 u78 78) u109 109),Z992,Z992⟩,⟨(R u68 Z1863 68),Z6070,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u121 Z2945 121),(R Z7048 u74 74),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z254,Z4104,Z254,Z254⟩,⟨Z1158,Z5019,Z1158,Z1158⟩,⟨(R u57 Z2102 57),Z6382,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z7356 u30 30),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R Z544 u91 91),Z4398,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1364,(R Z5326 u91 91),Z1364,Z1364⟩,⟨(R u124 Z2284 124),Z6596,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3445,(R (R Z7744 u30 30) u46 46),Z3445,Z3445⟩⟩,⟨⟨(R u32 (R u16 Z761 16) 32),Z4732,(R u32 (R u16 Z761 16) 32),(R u32 (R u16 Z761 16) 32)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5691 u112 112),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u124 (R u120 Z2710 120) 124),Z6807,(R u124 (R u120 Z2710 120) 124),(R u124 (R u120 Z2710 120) 124)⟩,Z3691⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z3984 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1033 53),(R (R Z4861 u78 78) u112 112),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R Z1945 u46 46),(R Z6136 u74 74),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2981 121),(R (R Z7117 u64 64) u74 74),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u103 Z322 103),Z4182,(R u103 Z322 103),(R u103 Z322 103)⟩,⟨(R u32 Z1196 32),(R Z5081 u112 112),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2167,Z6442,Z2167,Z2167⟩,⟨Z3244,(R (R Z7530 u30 30) u64 64),Z3244,Z3244⟩⟩,⟨⟨(R (R Z595 u74 74) u80 80),(R Z4560 u109 109),(R (R Z595 u74 74) u80 80),(R (R Z595 u74 74) u80 80)⟩,⟨Z1473,Z5411,Z1473,Z1473⟩,⟨Z2446,(R Z6644 u47 47),Z2446,Z2446⟩,⟨Z3527,(R Z7783 u46 46),Z3527,Z3527⟩⟩,⟨⟨Z859,(R Z4752 u78 78),Z859,Z859⟩,⟨(R u65 Z1703 65),(R Z5796 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2750 117),(R Z6862 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4018 u78 78) u109 109),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1076,(R (R Z4884 u78 78) u112 112),Z1076,Z1076⟩,⟨(R Z1975 u118 118),Z6200,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u124 Z3084 124),(R (R Z7166 u64 64) u74 74),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u68 Z367 68),Z4252,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u57 Z1250 57),(R Z5172 u112 112),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2217,(R Z6492 u64 64),Z2217,Z2217⟩,⟨Z3337,(R Z7604 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4622 u109 109) u112 112),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1533,(R (R Z5488 u91 91) u112 112),Z1533,Z1533⟩,⟨Z2576,(R Z6686 u64 64),Z2576,Z2576⟩,⟨Z3572,(R Z7844 u46 46),Z3572,Z3572⟩⟩,⟨⟨Z908,(R Z4774 u78 78),Z908,Z908⟩,⟨Z1760,(R Z5846 u112 112),Z1760,Z1760⟩,⟨(R u120 (R (R Z2906 u118 118) u119 119) 120),(R Z6914 u47 47),(R u120 (R (R Z2906 u118 118) u119 119) 120),(R u120 (R (R Z2906 u118 118) u119 119) 120)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3841,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z969 u91 91),(R (R Z4801 u78 78) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1834 4),Z6022,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u121 Z2933 121),(R Z7005 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z207 65),Z4050,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1127 u118 118),(R Z4972 u112 112),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2056 u56 56),(R Z6280 u46 46),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u124 Z3104 124),(R Z7275 u47 47),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z464,(R Z4346 u91 91),Z464,Z464⟩,⟨Z1336,Z5276,Z1336,Z1336⟩,⟨Z2247,(R (R Z6560 u30 30) u47 47),Z2247,Z2247⟩,⟨Z3413,(R (R Z7693 u30 30) u46 46),Z3413,Z3413⟩⟩,⟨⟨Z746,(R Z4672 u112 112),Z746,Z746⟩,⟨Z1565,(R Z5565 u109 109),Z1565,Z1565⟩,⟨Z2666,(R (R Z6745 u47 47) u74 74),Z2666,Z2666⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3884,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1006 68),(R Z4824 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1879 53),(R Z6086 u46 46),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2953 57),(R (R Z7064 u46 46) u74 74),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z276 u78 78),Z4120,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1166,(R (R Z5029 u109 109) u112 112),Z1166,Z1166⟩,⟨(R u121 Z2123 121),(R Z6400 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3203,(R Z7366 u46 46),Z3203,Z3203⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),Z4418,(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨Z1396,(R Z5356 u112 112),Z1396,Z1396⟩,⟨(R (R Z2319 u46 46) u47 47),Z6606,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3470,(R (R Z7755 u30 30) u46 46),Z3470,Z3470⟩⟩,⟨⟨(R u32 (R u16 Z772 16) 32),(R (R Z4736 u78 78) u91 91),(R u32 (R u16 Z772 16) 32),(R u32 (R u16 Z772 16) 32)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5754 u112 112),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u53 Z2725 53),(R Z6828 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3710⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z3988 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1041 53),(R (R Z4868 u78 78) u109 109),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1952,(R Z6150 u74 74),Z1952,Z1952⟩,⟨(R u57 Z3011 57),(R (R Z7128 u30 30) u74 74),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z334,Z4198,Z334,Z334⟩,⟨(R u120 Z1212 120),(R Z5101 u91 91),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2184 u74 74),(R Z6454 u30 30),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R Z3259 u119 119),(R (R Z7565 u47 47) u64 64),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z609,Z4570,Z609,Z609⟩,⟨Z1478,(R (R Z5424 u91 91) u112 112),Z1478,Z1478⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6654,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3534,(R Z7788 u47 47),Z3534,Z3534⟩⟩,⟨⟨Z879,(R Z4758 u78 78),Z879,Z879⟩,⟨Z1723,Z5805,Z1723,Z1723⟩,⟨(R u53 Z2759 53),(R (R Z6878 u46 46) u47 47),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4023 u78 78) u112 112),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1098 u30 30),(R Z4892 u78 78),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u103 Z2008 103),Z6214,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u124 Z3088 124),(R (R (R Z7171 u47 47) u64 64) u74 74),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R Z384 u80 80),Z4266,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R u121 Z1268 121),Z5186,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2222,Z6502,Z2222,Z2222⟩,⟨Z3352,(R Z7640 u47 47),Z3352,Z3352⟩⟩,⟨⟨(R u16 Z663 16),(R Z4628 u109 109),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R Z1548 u96 96),(R Z5497 u91 91),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2585,(R Z6694 u46 46),Z2585,Z2585⟩,Z3579⟩,⟨⟨Z915,(R Z4778 u78 78),Z915,Z915⟩,⟨Z1764,Z5868,Z1764,Z1764⟩,⟨(R u120 (R Z2911 u118 118) 120),(R Z6928 u46 46),(R u120 (R Z2911 u118 118) 120),(R u120 (R Z2911 u118 118) 120)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3868,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z978 4),(R (R (R Z4806 u78 78) u91 91) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1848 68),Z6034,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u121 Z2937 121),(R Z7021 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z214 65),Z4066,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1135,(R Z4995 u112 112),Z1135,Z1135⟩,⟨(R u120 (R u103 Z2066 103) 120),Z6350,(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7289 u46 46) u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z514,(R Z4364 u91 91),Z514,Z514⟩,⟨(R Z1340 u74 74),(R Z5290 u109 109),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨(R Z2266 u60 60),Z6570,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3422,(R Z7702 u47 47),Z3422,Z3422⟩⟩,⟨⟨Z750,Z4690,Z750,Z750⟩,⟨Z1570,(R Z5571 u112 112),Z1570,Z1570⟩,⟨(R u120 Z2693 120),Z6770,(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3642⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3911,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1013 68),(R (R Z4841 u78 78) u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z6100 u64 64),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u124 (R u121 Z2973 121) 124),(R (R Z7085 u30 30) u74 74),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨Z281,Z4134,Z281,Z281⟩,⟨(R Z1177 u119 119),(R Z5037 u112 112),(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨Z2145,Z6414,Z2145,Z2145⟩,⟨(R Z3209 u118 118),(R (R Z7396 u47 47) u64 64),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4488 u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u124 Z1435 124),(R Z5383 u112 112),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R (R Z2395 u109 109) u112 112),(R Z6620 u47 47),(R (R Z2395 u109 109) u112 112),(R (R Z2395 u109 109) u112 112)⟩,⟨Z3488,(R (R Z7760 u30 30) u47 47),Z3488,Z3488⟩⟩,⟨⟨(R u16 Z780 16),(R Z4742 u78 78),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u32 (R u16 Z1623 16) 32),(R Z5769 u112 112),(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨(R u53 Z2729 53),(R Z6839 u30 30),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3719⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z3996 u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1058 117),(R Z4874 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1959,(R (R Z6158 u47 47) u74 74),Z1959,Z1959⟩,⟨(R u57 Z3015 57),(R (R (R Z7134 u30 30) u47 47) u74 74),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4220,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u120 Z1224 120),(R Z5149 u109 109),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2188 u74 74),Z6470,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R u120 Z3292 120),Z7580,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z621,Z4587,Z621,Z621⟩,⟨Z1485,(R (R Z5447 u91 91) u112 112),Z1485,Z1485⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6666,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3543,(R Z7796 u64 64),Z3543,Z3543⟩⟩,⟨⟨Z888,(R Z4762 u78 78),Z888,Z888⟩,⟨Z1734,(R (R Z5818 u109 109) u112 112),Z1734,Z1734⟩,⟨(R u53 Z2763 53),(R (R Z6897 u46 46) u74 74),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3758⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4027 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1104,(R Z4903 u78 78),Z1104,Z1104⟩,⟨(R u103 Z2016 103),Z6226,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u124 Z3092 124),(R Z7185 u47 47),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u1 Z398 1),Z4291,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),(R Z5208 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2232,(R Z6524 u47 47),Z2232,Z2232⟩,⟨Z3359,(R (R Z7651 u30 30) u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u16 Z707 16),(R Z4644 u109 109),(R u16 Z707 16),(R u16 Z707 16)⟩,⟨Z1553,(R Z5508 u91 91),Z1553,Z1553⟩,⟨(R Z2611 u118 118),(R (R Z6700 u46 46) u64 64),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3589⟩,⟨⟨Z924,(R (R Z4784 u78 78) u91 91),Z924,Z924⟩,⟨(R Z1790 u39 39),Z5966,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u57 Z2918 57),(R Z6958 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3806,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z941,(R (R Z4791 u78 78) u109 109),Z941,Z941⟩,⟨Z1818,Z5998,Z1818,Z1818⟩,⟨(R u57 Z2926 57),(R Z6978 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z175,(R Z4042 u78 78),Z175,Z175⟩,⟨Z1113,Z4938,Z1113,Z1113⟩,⟨(R (R u103 Z2027 103) u119 119),Z6250,(R (R u103 Z2027 103) u119 119),(R (R u103 Z2027 103) u119 119)⟩,⟨(R u124 Z3097 124),Z7239,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u65 Z431 65),Z4312,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1311 u30 30),(R Z5228 u112 112),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2237,(R Z6536 u30 30),Z2237,Z2237⟩,⟨Z3382,(R Z7672 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z716,(R Z4652 u112 112),Z716,Z716⟩,⟨(R u32 Z1558 32),Z5545,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2639,(R Z6710 u64 64),Z2639,Z2639⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3877,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z987 4),(R Z4814 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1859 68),Z6058,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u121 Z2942 121),(R (R Z7033 u46 46) u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z248,(R Z4096 u112 112),Z248,Z248⟩,⟨Z1154,(R Z5013 u109 109),Z1154,Z1154⟩,⟨(R u57 Z2089 57),Z6370,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3158,(R Z7343 u30 30),Z3158,Z3158⟩⟩,⟨⟨(R Z540 u91 91),(R Z4390 u109 109),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1358,Z5302,Z1358,Z1358⟩,⟨(R u124 Z2276 124),(R Z6586 u46 46),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3430,(R (R Z7731 u47 47) u64 64),Z3430,Z3430⟩⟩,⟨⟨(R Z755 u80 80),Z4706,(R Z755 u80 80),(R Z755 u80 80)⟩,⟨Z1594,Z5671,Z1594,Z1594⟩,⟨(R u124 Z2706 124),(R Z6803 u47 47),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3674⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z3979 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1027 53),(R Z4848 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1924,(R (R Z6129 u30 30) u74 74),Z1924,Z1924⟩,⟨(R u121 Z2978 121),(R (R Z7103 u46 46) u74 74),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u103 Z316 103),(R Z4162 u112 112),(R u103 Z316 103),(R u103 Z316 103)⟩,⟨Z1182,Z5050,Z1182,Z1182⟩,⟨(R Z2161 u46 46),Z6430,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7514,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z580 68),Z4508,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1470 u30 30),(R Z5402 u112 112),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2400 u78 78) u112 112),Z6634,(R (R Z2400 u78 78) u112 112),(R (R Z2400 u78 78) u112 112)⟩,⟨Z3503,(R (R (R Z7767 u30 30) u47 47) u64 64),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z845 65),(R Z4749 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1692 65),Z5782,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2747 117),(R Z6853 u47 47),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4014 u78 78),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u117 Z1067 117),(R (R Z4881 u78 78) u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1971 u118 118),Z6170,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z3037 121),(R (R Z7159 u46 46) u74 74),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),Z4234,(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨(R u57 Z1244 57),Z5159,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2213,(R Z6489 u64 64),Z2213,Z2213⟩,⟨Z3323,(R (R Z7596 u30 30) u64 64),Z3323,Z3323⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z4602,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1498,(R Z5476 u91 91),Z1498,Z1498⟩,⟨Z2560,(R Z6680 u47 47),Z2560,Z2560⟩,⟨Z3566,(R Z7838 u46 46),Z3566,Z3566⟩⟩,⟨⟨Z899,(R (R Z4769 u78 78) u91 91),Z899,Z899⟩,⟨Z1749,(R Z5841 u112 112),Z1749,Z1749⟩,⟨(R u120 Z2903 120),Z6908,(R u120 Z2903 120),(R u120 Z2903 120)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3833,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z966,(R Z4797 u78 78),Z966,Z966⟩,⟨(R u4 Z1828 4),(R Z6014 u46 46),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u121 Z2930 121),(R Z6991 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4046 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1124 u118 118),(R (R Z4958 u91 91) u109 109),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z2052 u39 39),Z6270,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u124 Z3101 124),(R (R Z7256 u30 30) u64 64),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z459,(R Z4334 u91 91),Z459,Z459⟩,⟨Z1319,(R Z5269 u109 109),Z1319,Z1319⟩,⟨Z2241,(R Z6550 u30 30),Z2241,Z2241⟩,⟨Z3388,(R (R Z7684 u46 46) u64 64),Z3388,Z3388⟩⟩,⟨⟨Z743,(R Z4669 u112 112),Z743,Z743⟩,⟨(R u32 Z1562 32),Z5557,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R Z2660 u119 119),(R (R Z6738 u30 30) u74 74),(R Z2660 u119 119),(R Z2660 u119 119)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3881,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z999 68),(R (R Z4819 u78 78) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1864 68),Z6074,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2946,(R (R Z7049 u46 46) u74 74),Z2946,Z2946⟩⟩,⟨⟨Z264,Z4114,Z264,Z264⟩,⟨Z1160,Z5020,Z1160,Z1160⟩,⟨(R u121 Z2112 121),(R Z6386 u46 46),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7357 u30 30),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R Z545 u91 91),Z4402,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1367,(R Z5333 u112 112),Z1367,Z1367⟩,⟨(R Z2290 u112 112),(R Z6598 u64 64),(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3446,(R (R Z7747 u30 30) u64 64),Z3446,Z3446⟩⟩,⟨⟨(R u16 Z762 16),(R Z4733 u78 78),(R u16 Z762 16),(R u16 Z762 16)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5692 u112 112),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u53 Z2721 53),(R Z6814 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3692⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z3985 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1036 53),(R Z4863 u78 78),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R Z1948 u46 46),(R Z6138 u74 74),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2982 121),(R (R Z7118 u30 30) u74 74),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u103 Z323 103),Z4186,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R Z1205 u56 56),Z5087,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2173,(R Z6446 u64 64),Z2173,Z2173⟩,⟨Z3247,(R Z7536 u47 47),Z3247,Z3247⟩⟩,⟨⟨Z599,(R Z4564 u112 112),Z599,Z599⟩,⟨Z1474,Z5417,Z1474,Z1474⟩,⟨(R u103 Z2447 103),Z6646,(R u103 Z2447 103),(R u103 Z2447 103)⟩,⟨Z3528,(R Z7784 u47 47),Z3528,Z3528⟩⟩,⟨⟨Z864,(R (R Z4753 u78 78) u91 91),Z864,Z864⟩,⟨Z1706,(R Z5797 u112 112),Z1706,Z1706⟩,⟨(R u117 Z2751 117),(R Z6865 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4020 u78 78) u109 109),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1082,(R (R Z4887 u78 78) u112 112),Z1082,Z1082⟩,⟨(R u103 Z2004 103),Z6202,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u124 Z3085 124),(R (R (R Z7167 u46 46) u47 47) u74 74),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4254 u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u57 Z1251 57),(R Z5176 u112 112),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2219,(R Z6494 u30 30),Z2219,Z2219⟩,⟨Z3339,(R Z7611 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u16 Z653 16),(R (R Z4624 u109 109) u112 112),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1535,(R (R Z5489 u91 91) u112 112),Z1535,Z1535⟩,⟨Z2580,(R Z6688 u64 64),Z2580,Z2580⟩,⟨Z3574,(R (R Z7847 u47 47) u64 64),Z3574,Z3574⟩⟩,⟨⟨Z911,(R Z4775 u78 78),Z911,Z911⟩,⟨Z1761,(R Z5852 u112 112),Z1761,Z1761⟩,⟨(R u120 (R (R Z2907 u118 118) u119 119) 120),(R Z6916 u64 64),(R u120 (R (R Z2907 u118 118) u119 119) 120),(R u120 (R (R Z2907 u118 118) u119 119) 120)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3854,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z970,(R (R Z4803 u78 78) u91 91),Z970,Z970⟩,⟨(R u4 Z1836 4),(R Z6026 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u121 Z2934 121),(R Z7006 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z208 65),Z4054,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1128 u118 118),Z4977,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u120 (R u103 Z2059 103) 120),(R Z6284 u47 47),(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,⟨Z3105,(R Z7282 u64 64),Z3105,Z3105⟩⟩,⟨⟨Z466,(R Z4350 u91 91),Z466,Z466⟩,⟨(R Z1337 u74 74),(R Z5278 u112 112),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨Z2253,(R Z6562 u30 30),Z2253,Z2253⟩,⟨Z3415,(R (R Z7694 u30 30) u47 47),Z3415,Z3415⟩⟩,⟨⟨Z747,Z4674,Z747,Z747⟩,⟨Z1566,(R Z5566 u112 112),Z1566,Z1566⟩,⟨Z2670,(R (R Z6747 u64 64) u74 74),Z2670,Z2670⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3885,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1008 68),(R Z4825 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1881 53),(R Z6088 u46 46),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u57 Z2954 57),(R (R Z7065 u47 47) u74 74),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z277,Z4122,Z277,Z277⟩,⟨Z1167,(R Z5034 u109 109),Z1167,Z1167⟩,⟨(R u121 Z2125 121),Z6402,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3205 u118 118),(R Z7367 u47 47),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R u4 Z554 4),Z4474,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1399 32),Z5362,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2320 u46 46),Z6610,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3471,(R (R Z7756 u30 30) u47 47),Z3471,Z3471⟩⟩,⟨⟨(R u32 (R u16 Z774 16) 32),(R Z4737 u78 78),(R u32 (R u16 Z774 16) 32),(R u32 (R u16 Z774 16) 32)⟩,⟨(R u32 Z1611 32),(R (R Z5761 u109 109) u112 112),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u53 Z2726 53),(R Z6835 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3712⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z3990 u78 78) u91 91),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1043 53),(R (R Z4869 u78 78) u112 112),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1954,(R (R Z6153 u46 46) u74 74),Z1954,Z1954⟩,⟨(R u57 Z3012 57),(R (R Z7131 u30 30) u74 74),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4206,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u120 Z1215 120),Z5105,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R Z2185 u74 74),Z6458,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z3261 u119 119),(R Z7574 u46 46),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z615,Z4582,Z615,Z615⟩,⟨Z1479,(R Z5425 u91 91),Z1479,Z1479⟩,⟨Z2507,(R Z6658 u46 46),Z2507,Z2507⟩,⟨Z3536,(R Z7790 u64 64),Z3536,Z3536⟩⟩,⟨⟨Z882,(R Z4759 u78 78),Z882,Z882⟩,⟨Z1724,Z5810,Z1724,Z1724⟩,⟨(R u53 Z2760 53),(R Z6879 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4024 u78 78) u112 112),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1100 u30 30),(R Z4893 u78 78),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u103 Z2010 103),(R Z6218 u46 46),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u124 Z3089 124),Z7177,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z387,Z4274,Z387,Z387⟩,⟨(R u121 Z1270 121),Z5192,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2224,Z6510,Z2224,Z2224⟩,⟨Z3353,(R Z7642 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4630 u109 109),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5498 u91 91),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2601,(R Z6696 u46 46),Z2601,Z2601⟩,Z3581⟩,⟨⟨Z916,(R Z4779 u78 78),Z916,Z916⟩,⟨Z1765,Z5935,Z1765,Z1765⟩,⟨(R u57 Z2914 57),(R Z6929 u47 47),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3873,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z980 4),(R (R Z4807 u78 78) u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1851 68),Z6038,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u121 Z2938 121),(R Z7023 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z218 65),Z4076,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1137,Z4997,Z1137,Z1137⟩,⟨(R u120 Z2068 120),Z6358,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7291 u47 47) u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z515,(R Z4366 u91 91),Z515,Z515⟩,⟨Z1343,(R Z5292 u112 112),Z1343,Z1343⟩,⟨(R Z2267 u60 60),Z6576,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3424,(R Z7704 u64 64),Z3424,Z3424⟩⟩,⟨⟨Z751,Z4691,Z751,Z751⟩,⟨Z1571,Z5575,Z1571,Z1571⟩,⟨(R u124 Z2694 124),(R Z6775 u46 46),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3644⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z3974 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z4842 u78 78) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1903 117),(R Z6106 u74 74),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u124 (R u121 Z2974 121) 124),(R (R Z7091 u46 46) u74 74),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z302,Z4142,Z302,Z302⟩,⟨(R Z1178 u119 119),(R Z5040 u112 112),(R Z1178 u119 119),(R Z1178 u119 119)⟩,⟨Z2151,Z6416,Z2151,Z2151⟩,⟨Z3211,Z7490,Z3211,Z3211⟩⟩,⟨⟨(R u4 Z561 4),Z4490,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u124 Z1436 124),Z5389,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R (R (R Z2396 u78 78) u109 109) u112 112),Z6622,(R (R (R Z2396 u78 78) u109 109) u112 112),(R (R (R Z2396 u78 78) u109 109) u112 112)⟩,⟨Z3489,(R (R Z7762 u30 30) u64 64),Z3489,Z3489⟩⟩,⟨⟨Z811,(R (R Z4743 u78 78) u109 109),Z811,Z811⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5772 u112 112),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u53 Z2731 53),(R (R Z6844 u30 30) u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3721⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4002 u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1059 117),(R Z4875 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1961,(R (R Z6160 u47 47) u74 74),Z1961,Z1961⟩,⟨(R u124 (R u121 Z3026 121) 124),(R (R (R Z7136 u30 30) u64 64) u74 74),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R Z4224 u109 109),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨(R Z1229 u96 96),(R Z5150 u112 112),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2189,Z6474,Z2189,Z2189⟩,⟨(R u124 (R u120 Z3295 120) 124),(R Z7584 u46 46),(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨Z637,Z4588,Z637,Z637⟩,⟨Z1487,(R (R Z5466 u91 91) u112 112),Z1487,Z1487⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6670 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3545,(R (R Z7816 u47 47) u64 64),Z3545,Z3545⟩⟩,⟨⟨Z890,(R Z4763 u78 78),Z890,Z890⟩,⟨Z1735,(R (R Z5821 u109 109) u112 112),Z1735,Z1735⟩,⟨(R u53 Z2817 53),(R (R Z6898 u47 47) u74 74),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4030 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1105,(R Z4914 u112 112),Z1105,Z1105⟩,⟨(R u103 Z2018 103),(R Z6232 u64 64),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u124 Z3093 124),(R Z7187 u64 64),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u65 Z424 65),Z4292,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1282 u91 91),(R (R Z5215 u91 91) u112 112),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2233,(R Z6529 u64 64),Z2233,Z2233⟩,⟨Z3372,(R Z7656 u46 46),Z3372,Z3372⟩⟩,⟨⟨(R u16 Z708 16),(R Z4646 u109 109),(R u16 Z708 16),(R u16 Z708 16)⟩,⟨(R u32 Z1554 32),(R Z5525 u112 112),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2613,(R Z6704 u47 47),Z2613,Z2613⟩,Z3591⟩,⟨⟨Z926,(R Z4785 u78 78),Z926,Z926⟩,⟨(R u103 Z1796 103),Z5978,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u57 Z2919 57),Z6960,(R u57 Z2919 57),(R u57 Z2919 57)⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3809,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z950,(R (R Z4792 u78 78) u112 112),Z950,Z950⟩,⟨(R u4 Z1822 4),Z6002,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 Z2927 57),(R Z6981 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4043 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1114,(R Z4945 u112 112),Z1114,Z1114⟩,⟨(R (R u103 Z2028 103) u119 119),(R Z6254 u30 30),(R (R u103 Z2028 103) u119 119),(R (R u103 Z2028 103) u119 119)⟩,⟨(R u124 Z3098 124),Z7243,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R Z436 u74 74),(R Z4314 u91 91),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R Z1313 u30 30),Z5233,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2238,(R Z6538 u30 30),Z2238,Z2238⟩,⟨Z3384,(R Z7677 u64 64),Z3384,Z3384⟩⟩,⟨⟨Z717,(R Z4656 u112 112),Z717,Z717⟩,⟨(R u32 Z1559 32),Z5549,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2648,(R Z6712 u64 64),Z2648,Z2648⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3878,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z989 4),(R Z4816 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1860 68),(R Z6062 u30 30),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u121 Z2943 121),(R (R Z7035 u47 47) u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z249,Z4098,Z249,Z249⟩,⟨Z1156,(R Z5014 u112 112),Z1156,Z1156⟩,⟨(R u57 Z2095 57),Z6374,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7352 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z541,(R Z4394 u112 112),Z541,Z541⟩,⟨Z1361,Z5312,Z1361,Z1361⟩,⟨(R u124 Z2278 124),(R Z6588 u46 46),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3441,(R (R Z7737 u30 30) u46 46),Z3441,Z3441⟩⟩,⟨⟨(R Z756 u80 80),Z4708,(R Z756 u80 80),(R Z756 u80 80)⟩,⟨Z1595,(R Z5673 u112 112),Z1595,Z1595⟩,⟨(R u124 Z2707 124),(R Z6805 u64 64),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3675⟩⟩,⟨⟨⟨Z88,(R Z3980 u78 78),Z88,Z88⟩,⟨(R u53 Z1030 53),(R Z4859 u78 78),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1931,(R (R Z6130 u30 30) u74 74),Z1931,Z1931⟩,⟨(R u121 Z2979 121),(R (R Z7106 u64 64) u74 74),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u103 Z317 103),Z4166,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R u32 Z1184 32),Z5056,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2163,(R Z6434 u46 46),Z2163,Z2163⟩,⟨(R Z3237 u47 47),(R Z7518 u46 46),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u68 Z581 68),Z4510,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1471 u30 30),Z5407,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u103 Z2444 103),(R Z6638 u46 46),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3505,(R (R Z7768 u30 30) u64 64),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z849 65),(R Z4750 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1694 65),Z5788,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2748 117),(R Z6855 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4015 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1069 117),(R (R Z4882 u78 78) u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1973 u118 118),Z6178,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z3039 121),(R (R Z7162 u64 64) u74 74),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4248,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1245 57),Z5163,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2215 u47 47),(R Z6490 u64 64),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3331,Z7597,Z3331,Z3331⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4614,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1499,(R Z5479 u91 91),Z1499,Z1499⟩,⟨Z2573,Z6682,Z2573,Z2573⟩,⟨Z3568,(R (R Z7841 u47 47) u64 64),Z3568,Z3568⟩⟩,⟨⟨Z901,(R Z4770 u78 78),Z901,Z901⟩,⟨Z1750,(R Z5842 u112 112),Z1750,Z1750⟩,⟨(R u120 Z2904 120),Z6910,(R u120 Z2904 120),(R u120 Z2904 120)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3835,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z967 u91 91),(R Z4798 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1831 4),(R Z6016 u46 46),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u121 Z2931 121),(R (R Z6997 u30 30) u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4047 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1125 u118 118),(R (R Z4959 u91 91) u112 112),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z2053 u39 39) u56 56),Z6274,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u124 Z3102 124),(R Z7261 u46 46),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z461,(R (R Z4338 u91 91) u109 109),Z461,Z461⟩,⟨Z1325,(R Z5270 u112 112),Z1325,Z1325⟩,⟨Z2242,(R (R Z6554 u30 30) u46 46),Z2242,Z2242⟩,⟨Z3390,(R (R Z7686 u47 47) u64 64),Z3390,Z3390⟩⟩,⟨⟨Z744,(R Z4670 u112 112),Z744,Z744⟩,⟨(R u32 Z1563 32),(R (R Z5559 u109 109) u112 112),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R Z2661 u119 119),(R Z6739 u74 74),(R Z2661 u119 119),(R Z2661 u119 119)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3882,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1002 68),(R Z4820 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1871,Z6078,Z1871,Z1871⟩,⟨(R u57 Z2951 57),(R (R Z7058 u30 30) u74 74),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z270,Z4116,Z270,Z270⟩,⟨Z1161,(R Z5022 u112 112),Z1161,Z1161⟩,⟨(R u121 Z2117 121),Z6394,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3183 u30 30) u46 46),(R (R Z7358 u30 30) u46 46),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨Z546,Z4404,Z546,Z546⟩,⟨Z1394,Z5338,Z1394,Z1394⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z6600 u64 64),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3458,(R (R Z7750 u30 30) u46 46),Z3458,Z3458⟩⟩,⟨⟨(R u32 (R u16 Z768 16) 32),(R Z4734 u78 78),(R u32 (R u16 Z768 16) 32),(R u32 (R u16 Z768 16) 32)⟩,⟨(R (R Z1602 u91 91) u96 96),Z5693,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u53 Z2722 53),(R Z6817 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3696⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z3986 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1038 53),(R Z4866 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1949 u46 46),(R Z6142 u74 74),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2999,(R (R Z7124 u46 46) u74 74),Z2999,Z2999⟩⟩,⟨⟨(R u103 Z327 103),Z4190,(R u103 Z327 103),(R u103 Z327 103)⟩,⟨Z1209,(R Z5088 u91 91),Z1209,Z1209⟩,⟨Z2174,(R Z6448 u64 64),Z2174,Z2174⟩,⟨Z3256,(R Z7538 u64 64),Z3256,Z3256⟩⟩,⟨⟨Z602,Z4566,Z602,Z602⟩,⟨Z1475,(R Z5421 u91 91),Z1475,Z1475⟩,⟨(R (R Z2450 u109 109) u112 112),(R Z6650 u64 64),(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,⟨Z3530,(R Z7786 u64 64),Z3530,Z3530⟩⟩,⟨⟨Z875,(R Z4754 u78 78),Z875,Z875⟩,⟨Z1712,(R Z5800 u112 112),Z1712,Z1712⟩,⟨(R (R (R u117 Z2752 117) u118 118) u119 119),(R Z6870 u46 46),(R (R (R u117 Z2752 117) u118 118) u119 119),(R (R (R u117 Z2752 117) u118 118) u119 119)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4021 u78 78) u112 112),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1088,(R (R Z4888 u78 78) u112 112),Z1088,Z1088⟩,⟨(R u103 Z2005 103),Z6206,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u124 Z3086 124),(R (R Z7168 u46 46) u74 74),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4256 u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u57 Z1253 57),(R Z5177 u112 112),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2220,Z6498,Z2220,Z2220⟩,⟨Z3341,(R (R Z7631 u47 47) u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u16 Z654 16),(R Z4626 u109 109),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1544,(R (R Z5492 u91 91) u112 112),Z1544,Z1544⟩,⟨Z2581,(R (R Z6690 u46 46) u47 47),Z2581,Z2581⟩,⟨Z3575,(R (R (R Z7850 u46 46) u47 47) u64 64),Z3575,Z3575⟩⟩,⟨⟨Z913,(R (R Z4776 u78 78) u109 109),Z913,Z913⟩,⟨Z1762,Z5856,Z1762,Z1762⟩,⟨(R u120 (R (R Z2908 u118 118) u119 119) 120),Z6921,(R u120 (R (R Z2908 u118 118) u119 119) 120),(R u120 (R (R Z2908 u118 118) u119 119) 120)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3861,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z973 4),(R (R Z4804 u78 78) u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1837 4),(R Z6028 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u121 Z2935 121),(R Z7008 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z212 65),Z4058,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1129,Z4978,Z1129,Z1129⟩,⟨(R u103 Z2060 103),(R Z6290 u64 64),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7286 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z493,(R Z4352 u91 91),Z493,Z493⟩,⟨(R Z1338 u74 74),Z5284,(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2255,(R (R Z6566 u30 30) u64 64),Z2255,Z2255⟩,⟨Z3417,(R (R Z7696 u30 30) u64 64),Z3417,Z3417⟩⟩,⟨⟨Z748,Z4676,Z748,Z748⟩,⟨Z1568,(R Z5567 u112 112),Z1568,Z1568⟩,⟨(R (R Z2691 u56 56) u60 60),(R Z6760 u46 46),(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩,Z3637⟩⟩,⟨⟨⟨Z35,Z3886,Z35,Z35⟩,⟨(R u68 Z1010 68),(R Z4839 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1888 53),Z6094,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u57 Z2955 57),(R (R Z7067 u64 64) u74 74),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z279 u78 78),Z4126,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1169,(R Z5035 u109 109),Z1169,Z1169⟩,⟨(R Z2131 u109 109),Z6406,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R Z3206 u118 118),(R (R Z7392 u46 46) u47 47),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u4 Z555 4),Z4478,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1405 32),(R Z5375 u112 112),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2321 u47 47),(R Z6614 u46 46),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3472,(R (R Z7758 u30 30) u64 64),Z3472,Z3472⟩⟩,⟨⟨(R u32 (R u16 Z777 16) 32),(R Z4739 u78 78),(R u32 (R u16 Z777 16) 32),(R u32 (R u16 Z777 16) 32)⟩,⟨(R u32 (R u16 Z1612 16) 32),(R Z5767 u109 109),(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨(R u53 Z2727 53),(R Z6836 u47 47),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3713⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z3992 u78 78) u91 91),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1053 117),(R Z4870 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1955,(R (R Z6154 u46 46) u74 74),Z1955,Z1955⟩,⟨(R u57 Z3013 57),(R (R Z7132 u30 30) u74 74),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),Z4214,(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨(R u120 Z1218 120),(R Z5108 u112 112),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R Z2186 u74 74),Z6460,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R Z3263 u119 119),(R Z7577 u64 64),(R Z3263 u119 119),(R Z3263 u119 119)⟩⟩,⟨⟨Z618,Z4584,Z618,Z618⟩,⟨Z1481,(R Z5429 u91 91),Z1481,Z1481⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6662 u47 47),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3538,(R (R Z7793 u46 46) u64 64),Z3538,Z3538⟩⟩,⟨⟨Z885,(R (R Z4760 u78 78) u109 109),Z885,Z885⟩,⟨Z1726,Z5816,Z1726,Z1726⟩,⟨(R u53 Z2761 53),(R (R Z6880 u46 46) u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4025 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1101 u30 30),(R Z4896 u78 78),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u103 Z2012 103),(R Z6222 u47 47),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u124 Z3090 124),Z7179,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4288 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1271 121),(R Z5201 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2226,Z6514,Z2226,Z2226⟩,⟨Z3355,(R (R Z7648 u30 30) u46 46),Z3355,Z3355⟩⟩,⟨⟨Z705,(R Z4632 u109 109),Z705,Z705⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5501 u91 91),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R Z2607 u118 118),(R (R Z6697 u46 46) u64 64),(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3585⟩,⟨⟨Z917,(R Z4782 u78 78),Z917,Z917⟩,⟨(R Z1787 u39 39),Z5954,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u57 Z2916 57),(R Z6931 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3874,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z982 4),(R (R Z4808 u78 78) u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1853 68),Z6046,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u121 Z2939 121),(R Z7027 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4092 u109 109),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1146,Z5000,Z1146,Z1146⟩,⟨(R u120 Z2072 120),(R Z6362 u30 30),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7321,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z517,(R Z4368 u91 91),Z517,Z517⟩,⟨Z1346,(R Z5293 u112 112),Z1346,Z1346⟩,⟨(R Z2268 u60 60),Z6580,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3425,(R (R Z7727 u46 46) u47 47),Z3425,Z3425⟩⟩,⟨⟨(R Z752 u80 80),Z4692,(R Z752 u80 80),(R Z752 u80 80)⟩,⟨Z1572,Z5579,Z1572,Z1572⟩,⟨(R u124 (R u120 Z2697 120) 124),(R Z6776 u47 47),(R u124 (R u120 Z2697 120) 124),(R u124 (R u120 Z2697 120) 124)⟩,Z3647⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z3976 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4843 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1907 117),(R Z6114 u74 74),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u124 (R u121 Z2975 121) 124),(R (R Z7094 u64 64) u74 74),(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨(R Z303 u39 39),Z4150,(R Z303 u39 39),(R Z303 u39 39)⟩,⟨(R Z1179 u119 119),(R Z5041 u112 112),(R Z1179 u119 119),(R Z1179 u119 119)⟩,⟨Z2156,Z6418,Z2156,Z2156⟩,⟨(R (R Z3232 u47 47) u64 64),Z7492,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u16 (R u4 Z563 4) 16),Z4491,(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5390 u109 109) u112 112),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R (R (R Z2397 u78 78) u109 109) u112 112),(R Z6626 u64 64),(R (R (R Z2397 u78 78) u109 109) u112 112),(R (R (R Z2397 u78 78) u109 109) u112 112)⟩,⟨Z3491,(R (R (R Z7763 u30 30) u46 46) u47 47),Z3491,Z3491⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4744 u78 78) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1659,(R Z5773 u112 112),Z1659,Z1659⟩,⟨(R u53 Z2732 53),(R (R Z6845 u30 30) u47 47),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3722⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4004 u78 78),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1062 117),(R (R (R Z4876 u78 78) u109 109) u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1963,(R Z6162 u74 74),Z1963,Z1963⟩,⟨(R u124 (R u121 Z3027 121) 124),(R (R Z7141 u46 46) u74 74),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4226 u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1235,Z5155,Z1235,Z1235⟩,⟨Z2198,(R Z6478 u46 46),Z2198,Z2198⟩,⟨(R u124 (R u120 Z3301 120) 124),Z7586,(R u124 (R u120 Z3301 120) 124),(R u124 (R u120 Z3301 120) 124)⟩⟩,⟨⟨Z639,(R Z4594 u112 112),Z639,Z639⟩,⟨Z1495,(R Z5471 u91 91),Z1495,Z1495⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6672 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3547,Z7818,Z3547,Z3547⟩⟩,⟨⟨Z892,(R Z4766 u78 78),Z892,Z892⟩,⟨Z1743,(R (R Z5822 u109 109) u112 112),Z1743,Z1743⟩,⟨(R u53 Z2819 53),(R (R Z6900 u64 64) u74 74),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4031 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1107,Z4920,Z1107,Z1107⟩,⟨(R u103 Z2021 103),Z6238,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u124 Z3094 124),(R Z7223 u46 46),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u65 Z427 65),Z4294,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1288,(R Z5220 u91 91),Z1288,Z1288⟩,⟨Z2234,(R Z6530 u64 64),Z2234,Z2234⟩,⟨Z3373,(R Z7657 u47 47),Z3373,Z3373⟩⟩,⟨⟨(R u16 Z710 16),(R Z4648 u109 109),(R u16 Z710 16),(R u16 Z710 16)⟩,⟨(R u32 Z1555 32),Z5526,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2623,(R (R Z6705 u47 47) u64 64),Z2623,Z2623⟩,Z3593⟩,⟨⟨Z935,(R Z4787 u78 78),Z935,Z935⟩,⟨(R u103 Z1802 103),Z5982,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u57 Z2920 57),(R Z6967 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3823,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z956,(R Z4793 u78 78),Z956,Z956⟩,⟨(R u4 Z1825 4),Z6006,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u57 Z2928 57),Z6983,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4044 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1116,Z4951,Z1116,Z1116⟩,⟨(R (R u103 Z2029 103) u119 119),Z6262,(R (R u103 Z2029 103) u119 119),(R (R u103 Z2029 103) u119 119)⟩,⟨(R u124 Z3099 124),(R Z7244 u46 46),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z446,(R Z4322 u91 91),Z446,Z446⟩,⟨Z1315,Z5234,Z1315,Z1315⟩,⟨Z2239,(R Z6542 u30 30),Z2239,Z2239⟩,⟨Z3385,(R Z7681 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z719,(R Z4666 u112 112),Z719,Z719⟩,⟨(R u32 Z1560 32),Z5550,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2649,Z6725,Z2649,Z2649⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3879,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z990 4),(R Z4817 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1862 68),Z6068,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u121 Z2944 121),(R Z7036 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z250,Z4102,Z250,Z250⟩,⟨Z1157,Z5016,Z1157,Z1157⟩,⟨(R u57 Z2100 57),Z6378,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7353 u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4396 u112 112),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1363,(R (R Z5320 u91 91) u112 112),Z1363,Z1363⟩,⟨(R u124 Z2282 124),(R Z6592 u47 47),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3443,(R (R Z7740 u30 30) u64 64),Z3443,Z3443⟩⟩,⟨⟨(R u16 Z760 16),Z4730,(R u16 Z760 16),(R u16 Z760 16)⟩,⟨Z1599,(R (R Z5680 u109 109) u112 112),Z1599,Z1599⟩,⟨(R u124 (R u120 Z2709 120) 124),Z6806,(R u124 (R u120 Z2709 120) 124),(R u124 (R u120 Z2709 120) 124)⟩,Z3690⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z3982 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1032 53),(R (R Z4860 u78 78) u109 109),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1937,(R Z6134 u74 74),Z1937,Z1937⟩,⟨(R u121 Z2980 121),(R (R Z7114 u46 46) u74 74),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z321,Z4170,Z321,Z321⟩,⟨(R u32 Z1193 32),(R Z5066 u112 112),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2164,(R Z6438 u47 47),Z2164,Z2164⟩,⟨Z3243,(R (R Z7527 u30 30) u46 46),Z3243,Z3243⟩⟩,⟨⟨(R u68 Z592 68),(R Z4558 u109 109),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1472 u30 30),Z5410,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u103 Z2445 103),(R Z6642 u47 47),(R u103 Z2445 103),(R u103 Z2445 103)⟩,⟨Z3514,(R Z7775 u64 64),Z3514,Z3514⟩⟩,⟨⟨(R u65 Z851 65),(R Z4751 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1700 65),(R (R Z5789 u109 109) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2749 117),(R Z6859 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3730⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4016 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1070,(R (R Z4883 u78 78) u112 112),Z1070,Z1070⟩,⟨(R Z1974 u118 118),(R Z6194 u30 30),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u124 Z3083 124),(R (R Z7163 u46 46) u74 74),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u68 Z366 68),Z4250,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1248 57),(R (R Z5165 u109 109) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2216,(R Z6491 u64 64),Z2216,Z2216⟩,⟨Z3333,(R Z7601 u46 46),Z3333,Z3333⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4618,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1531,(R (R (R Z5481 u91 91) u109 109) u112 112),Z1531,Z1531⟩,⟨Z2575,(R Z6685 u64 64),Z2575,Z2575⟩,⟨Z3570,(R (R Z7843 u46 46) u47 47),Z3570,Z3570⟩⟩,⟨⟨Z903,(R Z4772 u78 78),Z903,Z903⟩,⟨Z1755,(R Z5845 u112 112),Z1755,Z1755⟩,⟨(R u120 Z2905 120),(R Z6913 u46 46),(R u120 Z2905 120),(R u120 Z2905 120)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3837,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z968 u91 91),(R (R Z4799 u78 78) u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1833 4),(R Z6018 u47 47),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u121 Z2932 121),(R (R Z7000 u30 30) u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4048 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1126 u118 118),(R Z4965 u91 91),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R Z2055 u39 39) u56 56),(R Z6278 u46 46),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u124 Z3103 124),(R Z7262 u47 47),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z462,(R (R Z4344 u91 91) u112 112),Z462,Z462⟩,⟨(R Z1335 u74 74),Z5275,(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨Z2243,(R (R Z6556 u30 30) u46 46),Z2243,Z2243⟩,⟨Z3412,(R Z7687 u64 64),Z3412,Z3412⟩⟩,⟨⟨Z745,(R Z4671 u112 112),Z745,Z745⟩,⟨Z1564,(R Z5564 u109 109),Z1564,Z1564⟩,⟨(R Z2665 u119 119),(R (R Z6744 u46 46) u74 74),(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3883,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1004 68),(R Z4821 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1877 53),Z6082,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u57 Z2952 57),(R Z7059 u74 74),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z275 u78 78),Z4118,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1163,Z5027,Z1163,Z1163⟩,⟨(R u121 Z2119 121),(R Z6398 u64 64),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3200,(R (R Z7361 u30 30) u64 64),Z3200,Z3200⟩⟩,⟨⟨(R u4 Z548 4),Z4414,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1395 32),Z5339,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R (R Z2318 u46 46) u47 47),Z6602,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3469,(R (R Z7753 u30 30) u64 64),Z3469,Z3469⟩⟩,⟨⟨(R u32 (R u16 Z770 16) 32),(R Z4735 u78 78),(R u32 (R u16 Z770 16) 32),(R u32 (R u16 Z770 16) 32)⟩,⟨(R Z1603 u96 96),Z5697,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u53 Z2724 53),(R Z6825 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3707⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z3987 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1039 53),(R Z4867 u78 78),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1951,(R Z6146 u74 74),Z1951,Z1951⟩,⟨(R u57 Z3010 57),(R (R Z7127 u64 64) u74 74),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z328,(R Z4194 u91 91),Z328,Z328⟩,⟨Z1211,(R (R Z5095 u91 91) u112 112),Z1211,Z1211⟩,⟨Z2176,Z6450,Z2176,Z2176⟩,⟨(R Z3258 u119 119),(R Z7562 u46 46),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z603,Z4567,Z603,Z603⟩,⟨Z1476,(R (R Z5423 u91 91) u109 109),Z1476,Z1476⟩,⟨(R u16 Z2472 16),(R Z6652 u64 64),(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3531,(R Z7787 u46 46),Z3531,Z3531⟩⟩,⟨⟨Z877,(R Z4756 u78 78),Z877,Z877⟩,⟨Z1718,(R Z5801 u112 112),Z1718,Z1718⟩,⟨(R u53 Z2758 53),(R Z6874 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3737⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4022 u78 78) u112 112),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1095,(R Z4889 u78 78),Z1095,Z1095⟩,⟨(R u103 Z2007 103),Z6210,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u124 Z3087 124),(R (R (R Z7169 u46 46) u64 64) u74 74),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u68 Z379 68),Z4258,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u57 Z1254 57),Z5185,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2221,Z6500,Z2221,Z2221⟩,⟨Z3351,(R Z7639 u46 46),Z3351,Z3351⟩⟩,⟨⟨Z657,(R Z4627 u109 109),Z657,Z657⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5493 u91 91) u112 112),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2582,(R (R Z6692 u46 46) u47 47),Z2582,Z2582⟩,⟨Z3577,(R (R Z7852 u47 47) u64 64),Z3577,Z3577⟩⟩,⟨⟨Z914,(R (R Z4777 u78 78) u112 112),Z914,Z914⟩,⟨Z1763,Z5862,Z1763,Z1763⟩,⟨(R u120 (R (R Z2909 u118 118) u119 119) 120),Z6923,(R u120 (R (R Z2909 u118 118) u119 119) 120),(R u120 (R (R Z2909 u118 118) u119 119) 120)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3866,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z976 4),(R (R (R Z4805 u78 78) u91 91) u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1838 4),(R Z6030 u74 74),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u121 Z2936 121),(R Z7015 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4062 u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1134,Z4992,Z1134,Z1134⟩,⟨(R u120 (R u103 Z2062 103) 120),(R Z6292 u64 64),(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7287 u46 46) u47 47),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z512,(R Z4362 u91 91),Z512,Z512⟩,⟨(R Z1339 u74 74),(R (R Z5285 u109 109) u112 112),(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨Z2264,(R (R Z6568 u30 30) u64 64),Z2264,Z2264⟩,⟨Z3420,(R Z7701 u46 46),Z3420,Z3420⟩⟩,⟨⟨Z749,Z4686,Z749,Z749⟩,⟨Z1569,(R Z5570 u112 112),Z1569,Z1569⟩,⟨(R (R Z2692 u56 56) u60 60),(R Z6769 u30 30),(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩,Z3641⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3907,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1012 68),(R Z4840 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1891 53),(R Z6098 u64 64),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u57 Z2956 57),(R Z7084 u74 74),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4130 u91 91),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1172,(R Z5036 u112 112),Z1172,Z1172⟩,⟨Z2136,(R Z6410 u30 30),Z2136,Z2136⟩,⟨Z3207,(R (R Z7394 u46 46) u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R Z4486 u112 112),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨(R Z1418 u60 60),Z5381,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2391,(R Z6618 u47 47),Z2391,Z2391⟩,⟨Z3475,(R (R Z7759 u30 30) u46 46),Z3475,Z3475⟩⟩,⟨⟨(R u32 (R u16 Z778 16) 32),(R Z4741 u78 78),(R u32 (R u16 Z778 16) 32),(R u32 (R u16 Z778 16) 32)⟩,⟨(R u32 (R u16 Z1614 16) 32),(R Z5768 u112 112),(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨(R u53 Z2728 53),(R Z6838 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3718⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z3994 u78 78),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u117 Z1056 117),(R Z4871 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1957,(R (R Z6156 u46 46) u74 74),Z1957,Z1957⟩,⟨(R u57 Z3014 57),(R (R (R Z7133 u30 30) u46 46) u74 74),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4218,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u120 Z1221 120),(R Z5131 u112 112),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R Z2187 u74 74),Z6462,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u124 Z3291 124),Z7579,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z620,Z4586,Z620,Z620⟩,⟨Z1484,(R Z5430 u91 91),Z1484,Z1484⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6664 u47 47),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3540,(R (R Z7795 u47 47) u64 64),Z3540,Z3540⟩⟩,⟨⟨Z887,(R (R Z4761 u78 78) u112 112),Z887,Z887⟩,⟨Z1729,(R (R Z5817 u109 109) u112 112),Z1729,Z1729⟩,⟨(R u53 Z2762 53),(R (R Z6882 u47 47) u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4026 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1103,(R Z4897 u78 78),Z1103,Z1103⟩,⟨(R u103 Z2014 103),(R Z6224 u47 47),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u124 Z3091 124),(R Z7184 u46 46),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u1 Z392 1),Z4290,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),Z5207,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2230,(R Z6518 u46 46),Z2230,Z2230⟩,⟨Z3357,(R (R Z7649 u30 30) u47 47),Z3357,Z3357⟩⟩,⟨⟨(R u16 Z706 16),(R Z4642 u109 109),(R u16 Z706 16),(R u16 Z706 16)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5502 u91 91),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R Z2608 u118 118),(R (R Z6698 u46 46) u64 64),(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3586⟩,⟨⟨Z922,(R Z4783 u78 78),Z922,Z922⟩,⟨(R Z1788 u39 39),(R Z5958 u74 74),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u57 Z2917 57),(R Z6956 u47 47),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z984 4),(R (R Z4811 u78 78) u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1854 68),Z6050,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u121 Z2940 121),(R Z7030 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z225,(R Z4094 u112 112),Z225,Z225⟩,⟨Z1151,Z5001,Z1151,Z1151⟩,⟨Z2083,(R Z6364 u30 30),Z2083,Z2083⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7339 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z526,Z4374,Z526,Z526⟩,⟨Z1347,(R Z5296 u112 112),Z1347,Z1347⟩,⟨Z2270,Z6582,Z2270,Z2270⟩,⟨Z3427,(R Z7728 u46 46),Z3427,Z3427⟩⟩,⟨⟨(R Z753 u80 80),Z4702,(R Z753 u80 80),(R Z753 u80 80)⟩,⟨Z1573,Z5586,Z1573,Z1573⟩,⟨(R u124 Z2701 124),(R Z6778 u64 64),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z3977 u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1018,(R Z4844 u78 78),Z1018,Z1018⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z6118 u74 74),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7095 u74 74),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R Z306 u39 39),Z4154,(R Z306 u39 39),(R Z306 u39 39)⟩,⟨(R Z1180 u119 119),Z5046,(R Z1180 u119 119),(R Z1180 u119 119)⟩,⟨(R Z2157 u46 46),Z6422,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z3233 u64 64),(R Z7500 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u16 (R u4 Z564 4) 16),Z4494,(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨Z1447,(R Z5398 u112 112),Z1447,Z1447⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),(R Z6628 u64 64),(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,⟨Z3498,(R (R Z7764 u30 30) u46 46),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z840 65),(R Z4745 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1663 1),Z5774,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2735 53),(R (R Z6847 u30 30) u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3725⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4011 u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1064 117),(R (R Z4877 u78 78) u109 109),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1965,(R (R Z6166 u64 64) u74 74),Z1965,Z1965⟩,⟨(R u124 (R u121 Z3028 121) 124),(R (R Z7142 u47 47) u74 74),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4228 u112 112),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1239 57),Z5156,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2210 u47 47),(R Z6480 u46 46),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3317,(R Z7587 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R Z646 u78 78),(R Z4596 u112 112),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1496,(R Z5472 u91 91),Z1496,Z1496⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6674 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3550,(R (R Z7831 u47 47) u64 64),Z3550,Z3550⟩⟩,⟨⟨Z895,(R Z4767 u78 78),Z895,Z895⟩,⟨Z1744,(R Z5826 u109 109),Z1744,Z1744⟩,⟨(R u53 Z2821 53),Z6901,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4032 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1108,(R Z4930 u112 112),Z1108,Z1108⟩,⟨(R (R u103 Z2024 103) u119 119),Z6242,(R (R u103 Z2024 103) u119 119),(R (R u103 Z2024 103) u119 119)⟩,⟨(R u124 Z3095 124),(R Z7224 u47 47),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u65 Z428 65),Z4306,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1302,(R Z5221 u91 91),Z1302,Z1302⟩,⟨Z2235,(R Z6532 u64 64),Z2235,Z2235⟩,⟨Z3375,(R Z7659 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u16 Z711 16),(R Z4650 u112 112),(R u16 Z711 16),(R u16 Z711 16)⟩,⟨(R u32 Z1556 32),(R Z5543 u109 109),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2634,(R (R Z6706 u47 47) u64 64),Z2634,Z2634⟩,Z3594⟩,⟨⟨Z938,(R Z4789 u78 78),Z938,Z938⟩,⟨(R u103 Z1808 103),(R Z5990 u30 30),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u57 Z2921 57),(R Z6970 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z3803⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33919 ok33919)
