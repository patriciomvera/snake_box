import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s35677 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424613) (lf 936838887815757860) (lf 90117)) (node (lf 87421510402190) (lf 14362001436) (lf 87421510402190) (lf 87421510402190)) (node (lf 97926090784102505085681668) (lf 138552156323916) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859755) (lf 6789140486433576091660) (lf 1859755) (lf 1859755))) (node (node (lf 1646745) (lf 86870478733342) (lf 127556502716476) (lf 1646745)) (node (lf 15637881001) (lf 9297969755648862617644) (lf 15637881001) (lf 15637881001)) (node (lf 121510062301325) (lf 138554572243056) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056437) (lf 990879888481452046) (lf 2056437) (lf 2056437))) (node (node (lf 14027202705) (lf 138547391594550) (lf 14027202705) (lf 14027202705)) (node (lf 11216124826914660876304) (lf 117659421818926) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 134705007239381) (lf 1022413882771505178) (lf 134705007239381) (lf 134705007239381)) (node (lf 16980484317) (lf 792714902438805524) (lf 16980484317) (lf 16980484317))) (node (node (lf 14564139161) (lf 1144040758250029158) (lf 14564139161) (lf 14564139161)) (node (lf 66524279119897) (lf 116553870327862) (lf 66524279119897) (lf 66524279119897)) (node (lf 138553297944788) (lf 114355853721660) (lf 138553297944788) (lf 138553297944788)) (node (lf 3359023) (lf 990879889286758426) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1204359) (lf 3441009) (lf 936839987327385638) (lf 1204359)) (node (lf 12013887651) (lf 6641611579735509680158) (lf 12013887651) (lf 12013887651)) (node (lf 118210990497987) (lf 16912449614) (lf 118210990497987) (lf 118210990497987)) (node (lf 16175177901) (lf 828739301277106188) (lf 16175177901) (lf 16175177901))) (node (node (lf 7453250302387237781643) (lf 94566926286892) (lf 1044943978355015748) (lf 7453250302387237781643)) (node (lf 6862972516324592599178) (lf 11543363628) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5302181903) (lf 124809334849548) (lf 5302181903) (lf 5302181903)) (node (lf 8389599349) (lf 1044931880103051278) (lf 8389599349) (lf 8389599349))) (node (node (lf 1220629) (lf 1135009369605242938) (lf 1220629) (lf 1220629)) (node (lf 3959857203) (lf 1144009971320422446) (lf 3959857203) (lf 3959857203)) (node (lf 48934106587159) (lf 1022424878290599968) (lf 48934106587159) (lf 48934106587159)) (node (lf 3383707) (lf 936830091722735636) (lf 3383707) (lf 3383707))) (node (node (lf 981871590588432522) (lf 94561624227868) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 102816351084699) (lf 126450683117622) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892579) (lf 1022431477776384068) (lf 1892579) (lf 1892579)) (node (lf 3227961) (lf 120956614328346) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1613957) (lf 3391869) (lf 936845484885508144) (lf 1613957)) (node (lf 1368103) (lf 963857187447881758) (lf 1368103) (lf 1368103)) (node (lf 14027399367) (lf 1135023662652227668) (lf 14027399367) (lf 14027399367)) (node (lf 16175194287) (lf 990910674673270796) (lf 16175194287) (lf 16175194287))) (node (node (lf 25840603766799) (lf 11678031918) (lf 25840603766799) (lf 25840603766799)) (node (lf 792728653582860428) (lf 9372080991117006307372) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1080978823225868432) (lf 1022401787740766228) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8121147479) (lf 1044949472289357838) (lf 8121147479) (lf 8121147479))) (node (node (lf 84022336846697872777953286) (lf 14228185172) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 33538661720085) (lf 1135006070466002996) (lf 33538661720085) (lf 33538661720085)) (node (lf 1108004270018969750) (lf 1022413883576811558) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3178773) (lf 7674566193072293806102) (lf 3178773) (lf 3178773))) (node (node (lf 10478020867438799962124) (lf 954862082686615580) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 11658900734476825231388) (lf 954865382295502906) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 9076870068535266394310) (lf 6051171644292049518604) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178821) (lf 1044931881311010848) (lf 3178821) (lf 3178821)))) (node (node (node (lf 335897) (lf 98964972404764) (lf 120958627577912) (lf 335897)) (node (lf 1384489) (lf 86869472477214) (lf 1384489) (lf 1384489)) (node (lf 13758980235) (lf 14630715482) (lf 13758980235) (lf 13758980235)) (node (lf 16175177905) (lf 675618013457858574) (lf 16175177905) (lf 16175177905))) (node (node (lf 3288473615) (lf 981883683739484212) (lf 3288473615) (lf 3288473615)) (node (lf 97318524477583) (lf 7822257252446690033710) (lf 97318524477583) (lf 97318524477583)) (node (lf 14295916691) (lf 127558583746580) (lf 14295916691) (lf 14295916691)) (node (lf 1693419988130136120) (lf 720657308266528788) (lf 1693419988130136120) (lf 1693419988130136120))) (node (node (lf 5972893719) (lf 16107233392) (lf 5972893719) (lf 5972893719)) (node (lf 1098977826827436180) (lf 98964100382772) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1794139) (lf 936845487771353136) (lf 1794139) (lf 1794139)) (node (lf 3211553) (lf 82467533324310) (lf 3211553) (lf 3211553))) (node (node (lf 34636696870927) (lf 138546787041308) (lf 34636696870927) (lf 34636696870927)) (node (lf 1450145) (lf 9298239979323086733370) (lf 1450145) (lf 1450145)) (node (lf 909411) (lf 1044916486805815308) (lf 909411) (lf 909411)) (node (lf 3375445) (lf 6789194542823244169252) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548871) (lf 3408231) (lf 792724797909237798) (lf 548871)) (node (lf 1297054836638056472) (lf 15435874332) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 117111747322053) (lf 963886874261880910) (lf 117111747322053) (lf 117111747322053)) (node (lf 9224444023323630321834) (lf 7969732107153134878732) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1006739467) (lf 86870479274014) (lf 120960238354492) (lf 1006739467)) (node (lf 3959791659) (lf 11543167020) (lf 3959791659) (lf 3959791659)) (node (lf 130306960629901) (lf 139654889193596) (lf 130306960629901) (lf 130306960629901)) (node (lf 2056439) (lf 7674584203072756809742) (lf 2056439) (lf 2056439))) (node (node (lf 1812111379) (lf 918836587491065914) (lf 1812111379) (lf 1812111379)) (node (lf 132503030849709) (lf 11677761582) (lf 132503030849709) (lf 132503030849709)) (node (lf 134704738771093) (lf 1022425977399590938) (lf 134704738771093) (lf 134704738771093)) (node (lf 17114783983) (lf 828743699323617300) (lf 17114783983) (lf 17114783983))) (node (node (lf 50029859676187) (lf 138547525812344) (lf 50029859676187) (lf 50029859676187)) (node (lf 12416622745) (lf 116554944118838) (lf 12416622745) (lf 12416622745)) (node (lf 8523571287) (lf 14764761148) (lf 8523571287) (lf 8523571287)) (node (lf 3178801) (lf 747682204699901978) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597579) (lf 3391859) (lf 990906278371524646) (lf 1597579)) (node (lf 55528357437477) (lf 783713204634501150) (lf 55528357437477) (lf 55528357437477)) (node (lf 1035937878814244998) (lf 117661971955796) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1957999) (lf 76969975185420) (lf 1957999) (lf 1957999))) (node (node (lf 80999653353768227677749252) (lf 1144008872278605868) (lf 1044953874765119568) (lf 80999653353768227677749252)) (node (lf 33538393350157) (lf 117659287601196) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535523155985) (lf 1022408384407977998) (lf 44535523155985) (lf 44535523155985)) (node (lf 8389566565) (lf 78069486813198) (lf 8389566565) (lf 8389566565))) (node (node (lf 83417800140907063963435012) (lf 1080976069681348684) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12550840499) (lf 98961281433652) (lf 12550840499) (lf 12550840499)) (node (lf 5839052823) (lf 124809335013408) (lf 5839052823) (lf 5839052823)) (node (lf 3260681) (lf 1044943975133790228) (lf 3260681) (lf 3260681))) (node (node (lf 18143888236565) (lf 1080958476085461020) (lf 18143888236565) (lf 18143888236565)) (node (lf 1126002723126591642) (lf 126451891093558) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 13134604257418382426148) (lf 1022431477910601798) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3440955) (lf 990906277566218266) (lf 3440955) (lf 3440955)))) (node (node (node (lf 319495) (lf 3506557) (lf 936845484885524528) (lf 319495)) (node (lf 88858040197222780681601030) (lf 9298113863140357341214) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564270277) (lf 1144030862041350228) (lf 14564270277) (lf 14564270277)) (node (lf 1144046262788341934) (lf 6051198666989325418510) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 81605370651179753903570950) (lf 1080959577006932014) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1062944631225090188) (lf 9297969756748374245422) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728595) (lf 1022418280415428628) (lf 1728595) (lf 1728595)) (node (lf 8523800631) (lf 675621312126959636) (lf 8523800631) (lf 8523800631))) (node (node (lf 87421443301523) (lf 14362001413) (lf 87421443301523) (lf 87421443301523)) (node (lf 93091568025196665124454420) (lf 117659824472116) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 66526426882121) (lf 1022424878693253158) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293461) (lf 738672806287671318) (lf 3293461) (lf 3293461))) (node (node (lf 18144022454287) (lf 1035926877187244060) (lf 18144022454287) (lf 18144022454287)) (node (lf 34638576082975) (lf 117660227125306) (lf 34638576082975) (lf 34638576082975)) (node (lf 132506789404873) (lf 639588117061419020) (lf 132506789404873) (lf 132506789404873)) (node (lf 3162439) (lf 87965091463200) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1187975) (lf 102258473926663) (lf 127555697360952) (lf 1187975)) (node (lf 3288670245) (lf 783720896786710572) (lf 3288670245) (lf 3288670245)) (node (lf 44535388921925) (lf 1144034160576233562) (lf 44535388921925) (lf 44535388921925)) (node (lf 16174948529) (lf 6125012664882062114830) (lf 16174948529) (lf 16174948529))) (node (node (lf 5435957261) (lf 1080962875541815348) (lf 5435957261) (lf 5435957261)) (node (lf 792729753094504590) (lf 9371783754641110941742) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 14698569923) (lf 1022408384944848918) (lf 14698569923) (lf 14698569923)) (node (lf 1007675) (lf 1044923084412551188) (lf 1007675) (lf 1007675))) (node (node (lf 3825475609) (lf 1106040) (lf 3825475609) (lf 3825475609)) (node (lf 34638441930791) (lf 9298239976024551850036) (lf 34638441930791) (lf 34638441930791)) (node (lf 121510733373595) (lf 127558583975984) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178789) (lf 120956345876502) (lf 3178789) (lf 3178789))) (node (node (lf 2080563215) (lf 102262634922012) (lf 2080563215) (lf 2080563215)) (node (lf 13356277955) (lf 9372080998813587701818) (lf 13356277955) (lf 13356277955)) (node (lf 614443) (lf 990874390789013516) (lf 614443) (lf 614443)) (node (lf 3227993) (lf 990888686051000356) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 286739) (lf 3359083) (lf 828753595062485030) (lf 286739)) (node (lf 10805829777) (lf 17046683676) (lf 10805829777) (lf 10805829777)) (node (lf 954875284410613892) (lf 14362001486) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7584194605) (lf 990883186882166796) (lf 7584194605) (lf 7584194605))) (node (node (lf 10403029131) (lf 94566925910060) (lf 120959432949822) (lf 10403029131)) (node (lf 11611234467) (lf 102266124582956) (lf 11611234467) (lf 11611234467)) (node (lf 8707854109071898132620) (lf 1022405085738827788) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056419) (lf 7969741115451901263886) (lf 2056419) (lf 2056419))) (node (node (lf 12013707411) (lf 981886982274367546) (lf 12013707411) (lf 12013707411)) (node (lf 11879686313) (lf 138550143057966) (lf 11879686313) (lf 11879686313)) (node (lf 9003002018649834406084) (lf 138003474497562) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2072817) (lf 1044936278552281108) (lf 2072817) (lf 2072817))) (node (node (lf 102815008776339) (lf 86866653331484) (lf 102815008776339) (lf 102815008776339)) (node (lf 33539064487963) (lf 14630469686) (lf 33539064487963) (lf 33539064487963)) (node (lf 8523571231) (lf 124807723647038) (lf 8523571231) (lf 8523571231)) (node (lf 3309873) (lf 7674638252865355120666) (lf 3309873) (lf 3309873)))) (node (node (node (lf 7158066364012550996100) (lf 3375481) (lf 828759092620623920) (lf 7158066364012550996100)) (node (lf 99517145063587) (lf 9371756724247253647390) (lf 99517145063587) (lf 99517145063587)) (node (lf 1646665) (lf 14227898452) (lf 1646665) (lf 1646665)) (node (lf 7584210991) (lf 972854491232043020) (lf 7584210991) (lf 7584210991))) (node (node (lf 112711552835723) (lf 95661135872007) (lf 112711552835723) (lf 112711552835723)) (node (lf 90673421238057828838834188) (lf 131952938975276) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12396576851988690042896) (lf 124804099719182) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7852564533) (lf 127552878772238) (lf 7852564533) (lf 7852564533))) (node (node (lf 117110136283283) (lf 1105998) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550824083) (lf 1144013269854765108) (lf 12550824083) (lf 12550824083)) (node (lf 119311441649815) (lf 1022418281489170468) (lf 119311441649815) (lf 119311441649815)) (node (lf 3244301) (lf 693636810013884438) (lf 3244301) (lf 3244301))) (node (node (lf 33537051025429) (lf 810743593928343580) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570860085) (lf 1144052852273938486) (lf 68723570860085) (lf 68723570860085)) (node (lf 13208400242012121219110) (lf 1022435876628267088) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3195197) (lf 6789140497428692369440) (lf 3195197) (lf 3195197)))) (node (node (node (lf 1368199) (lf 3408255) (lf 7969876242132420296752) (lf 1368199)) (node (lf 96218610196643) (lf 9371927861033094037534) (lf 96218610196643) (lf 96218610196643)) (node (lf 15638143177) (lf 126458199326806) (lf 15638143177) (lf 15638143177)) (node (lf 13577312605488510795824) (lf 666610814203101198) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 6420178585566483398790) (lf 1144009971319816199) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 26941189316623) (lf 981880382318624814) (lf 26941189316623) (lf 26941189316623)) (node (lf 5704933395) (lf 124804502372372) (lf 5704933395) (lf 5704933395)) (node (lf 17114783975) (lf 693635710502256660) (lf 17114783975) (lf 17114783975))) (node (node (lf 711652314142883974) (lf 14630821978) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 101716973625493) (lf 981883682867068980) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441764553) (lf 124809335062566) (lf 119311441764553) (lf 119311441764553)) (node (lf 3227927) (lf 7305658333195195957270) (lf 3227927) (lf 3227927))) (node (node (lf 34636831121431) (lf 1144013269854748700) (lf 34636831121431) (lf 34636831121431)) (node (lf 69823216672815) (lf 12483067962) (lf 69823216672815) (lf 69823216672815)) (node (lf 1080992019110232232) (lf 5682263784414951669772) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3342663) (lf 936836688792502304) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1187973) (lf 8926298140) (lf 107756703432764) (lf 1187973)) (node (lf 11879653543) (lf 810742494550982700) (lf 11879653543) (lf 11879653543)) (node (lf 12249124497688531386380) (lf 983140) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 958515) (lf 693632412101591054) (lf 958515) (lf 958515))) (node (node (lf 9731956877) (lf 102263507337270) (lf 9731956877) (lf 9731956877)) (node (lf 1071953480082833550) (lf 11677581358) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 48933972369429) (lf 1022425977131155478) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056379) (lf 7231862348601457147924) (lf 2056379) (lf 2056379))) (node (node (lf 10805780631) (lf 17046741118) (lf 10805780631) (lf 10805780631)) (node (lf 34638307581975) (lf 1080966172666970166) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224362949183415074970) (lf 1022431476971077688) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326245) (lf 972859988790198294) (lf 3326245) (lf 3326245))) (node (node (lf 88521357615247) (lf 112156897542172) (lf 88521357615247) (lf 88521357615247)) (node (lf 8338874188302428700867) (lf 117661435084876) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2056429) (lf 693631312589963276) (lf 2056429) (lf 2056429)) (node (lf 3391835) (lf 7674674287159932289060) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204357) (lf 3539307) (lf 936839987327369254) (lf 1204357)) (node (lf 11476967587) (lf 139646433427484) (lf 11476967587) (lf 11476967587)) (node (lf 56630687948871) (lf 819278) (lf 56630687948871) (lf 56630687948871)) (node (lf 8389501005) (lf 7674638245168773726220) (lf 8389501005) (lf 8389501005))) (node (node (lf 11476787339) (lf 954857687928700972) (lf 127557308121150) (lf 11476787339)) (node (lf 12550791339) (lf 112161729380396) (lf 12550791339) (lf 12550791339)) (node (lf 5436465223) (lf 124803965485068) (lf 5436465223) (lf 5436465223)) (node (lf 1859763) (lf 792711603769704462) (lf 1859763) (lf 1859763))) (node (node (lf 14161207443) (lf 12483354682) (lf 14161207443) (lf 14161207443)) (node (lf 16174686353) (lf 9371981913024715604014) (lf 16174686353) (lf 16174686353)) (node (lf 9003002017000365523092) (lf 1022413883174158368) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3227907) (lf 972858889278554132) (lf 3227907) (lf 3227907))) (node (node (lf 120409073901723) (lf 1035914782559158300) (lf 120409073901723) (lf 120409073901723)) (node (lf 94905178124558541550665754) (lf 16107044918) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8523472927) (lf 15235514430) (lf 8523472927) (lf 8523472927)) (node (lf 3408183) (lf 84666556579866) (lf 3408183) (lf 3408183)))) (node (node (node (lf 565253) (lf 3473785) (lf 1044936280431329328) (lf 565253)) (node (lf 774711505958748292) (lf 86869472100382) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 5436416069) (lf 138552693194836) (lf 5436416069) (lf 5436416069)) (node (lf 8523735119) (lf 127552744570892) (lf 8523735119) (lf 8523735119))) (node (node (lf 7527046280383705464964) (lf 95666437734446) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390243469) (lf 1080958476085919788) (lf 97318390243469) (lf 97318390243469)) (node (lf 132505178579145) (lf 1022435872199081998) (lf 132505178579145) (lf 132505178579145)) (node (lf 138554908508340) (lf 120955809021966) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 954862087049461892) (lf 138547525812302) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 31339638579221) (lf 9297996781644673400884) (lf 31339638579221) (lf 31339638579221)) (node (lf 1108004270019068102) (lf 1022431475628900388) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3244303) (lf 1044919786011836438) (lf 3244303) (lf 3244303))) (node (node (lf 33537319477261) (lf 98959670804508) (lf 33537319477261) (lf 33537319477261)) (node (lf 33538661785629) (lf 963872580610670650) (lf 33538661785629) (lf 33538661785629)) (node (lf 135805324288167) (lf 124809335472216) (lf 135805324288167) (lf 135805324288167)) (node (lf 3162431) (lf 990883188224344096) (lf 3162431) (lf 3162431)))) (node (node (node (lf 204807) (lf 3539327) (lf 1044949474571059248) (lf 204807)) (node (lf 8486285992611741450374) (lf 10604183582) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6107553867) (lf 139652339056726) (lf 6107553867) (lf 6107553867)) (node (lf 16175194321) (lf 990873291411587086) (lf 16175194321) (lf 16175194321))) (node (node (lf 783713206178758790) (lf 918833288956182580) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 91277957943850287122169894) (lf 1080959575597170734) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6107586579) (lf 1022431474555158548) (lf 6107586579) (lf 6107586579)) (node (lf 1693419988264583224) (lf 990876590349172756) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 963857191810515078) (lf 15435874311) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 828761849185206420) (lf 12080578612) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 119311374647448) (lf 138000520937520) (lf 119311374647448) (lf 119311374647448)) (node (lf 3375389) (lf 7674638250666331865110) (lf 3375389) (lf 3375389))) (node (node (lf 4228128799) (lf 117653515976732) (lf 4228128799) (lf 4228128799)) (node (lf 11732696719070564040734) (lf 138550948364346) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 909421) (lf 666609714825691148) (lf 909421) (lf 909421)) (node (lf 3178833) (lf 990906277968871456) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1253521) (lf 138547391594524) (lf 14764458044) (lf 1253521)) (node (lf 12416524453) (lf 7896017206044386557996) (lf 12416524453) (lf 12416524453)) (node (lf 112713566560397) (lf 15436021862) (lf 112713566560397) (lf 112713566560397)) (node (lf 811059) (lf 6493974567954688507918) (lf 811059) (lf 811059))) (node (node (lf 10805715085) (lf 1105974) (lf 10805715085) (lf 10805715085)) (node (lf 11215841098488869093392) (lf 954858785225736238) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 121510599237843) (lf 138003474464790) (lf 121510599237843) (lf 121510599237843)) (node (lf 1711436586065756220) (lf 747678906030800916) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 12416393365) (lf 138547391594596) (lf 12416393365) (lf 12416393365)) (node (lf 1515577) (lf 112155421147190) (lf 1515577) (lf 1515577)) (node (lf 139103053766861) (lf 127558584041528) (lf 139103053766861) (lf 139103053766861)) (node (lf 3309863) (lf 127558114000918) (lf 3309863) (lf 3309863))) (node (node (lf 720663361889681550) (lf 8053702684) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 46734412161093) (lf 13691027532) (lf 46734412161093) (lf 46734412161093)) (node (lf 2056431) (lf 720652910354235404) (lf 2056431) (lf 2056431)) (node (lf 3318163) (lf 936838887815741476) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 90119) (lf 3457381) (lf 1044942876695887908) (lf 90119)) (node (lf 1318945) (lf 1035945568885194780) (lf 1318945) (lf 1318945)) (node (lf 112713432342723) (lf 139651667968076) (lf 112713432342723) (lf 112713432342723)) (node (lf 2056395) (lf 738667308729532428) (lf 2056395) (lf 2056395))) (node (node (lf 1646761) (lf 837756401169678366) (lf 936857579513495612) (lf 1646761)) (node (lf 8560118009301034123428) (lf 9371756731943835041836) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 130306155323533) (lf 139654083887216) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007267) (lf 1044923084009897998) (lf 2007267) (lf 2007267))) (node (node (lf 7674638256168252850316) (lf 138547525812278) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 97318524526761) (lf 119858445107246) (lf 97318524526761) (lf 97318524526761)) (node (lf 121510599237781) (lf 1022418280818081818) (lf 121510599237781) (lf 121510599237781)) (node (lf 1139548161054703836) (lf 7674638249566820237332) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 7969822190145161576596) (lf 1135039056419192944) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11511025036863824265240) (lf 639030) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 138553297944780) (lf 124808529051708) (lf 138553297944780) (lf 138553297944780)) (node (lf 3440943) (lf 1044923084815204378) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1597575) (lf 3457393) (lf 972868784883220518) (lf 1597575)) (node (lf 8338730055520019054755) (lf 6862972508620426952734) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023060679) (lf 17046683726) (lf 127008023060679) (lf 127008023060679)) (node (lf 16980484301) (lf 7674674273965792755724) (lf 16980484301) (lf 16980484301))) (node (node (lf 1155085) (lf 1080958477495304236) (lf 1044949475913236548) (lf 1155085)) (node (lf 1417261) (lf 94566053691436) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 127558583681036) (lf 1712209) (lf 1712209)) (node (lf 8121131109) (lf 828740400788733966) (lf 8121131109) (lf 8121131109))) (node (node (lf 29139004497941) (lf 1135009369739460666) (lf 29139004497941) (lf 29139004497941)) (node (lf 3959873587) (lf 9372080992216517935150) (lf 3959873587) (lf 3959873587)) (node (lf 5973401671) (lf 1022425977802244128) (lf 5973401671) (lf 5973401671)) (node (lf 3178761) (lf 120956211675156) (lf 3178761) (lf 3178761))) (node (node (lf 981886983952621714) (lf 837764092583575580) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 137451504287914) (lf 8053882934) (lf 137451504287914) (lf 137451504287914)) (node (lf 1859779) (lf 1022435875822960708) (lf 1859779) (lf 1859779)) (node (lf 3309881) (lf 127553684095002) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1105927) (lf 3416479) (lf 972874282441343024) (lf 1105927)) (node (lf 56628540153895) (lf 10603839518) (lf 56628540153895) (lf 56628540153895)) (node (lf 14564270279) (lf 1144030862041186388) (lf 14564270279) (lf 14564270279)) (node (lf 17114718439) (lf 127558113918988) (lf 17114718439) (lf 17114718439))) (node (node (lf 43432789811215) (lf 11677319175) (lf 43432789811215) (lf 43432789811215)) (node (lf 1062946280693907620) (lf 810743594062610478) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 131955422757008) (lf 1022405086275698708) (lf 131955422757008) (lf 131955422757008)) (node (lf 8121147447) (lf 5903633724897170210836) (lf 8121147447) (lf 8121147447))) (node (node (lf 84023517438318590189256710) (lf 116557158842452) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 64324987297813) (lf 1144013269854961716) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108003719927611542) (lf 1022418281623388198) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3195157) (lf 990879889018322966) (lf 3195157) (lf 3195157))) (node (node (lf 10478020865789331144716) (lf 981883680853491740) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 34638576148527) (lf 8855392020763685584954) (lf 34638576148527) (lf 34638576148527)) (node (lf 9076870068535266394278) (lf 6124958620587021942796) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227973) (lf 828750296393383968) (lf 3227973) (lf 3227973)))) (node (node (node (lf 598041) (lf 98959536390151) (lf 127555697344568) (lf 598041)) (node (lf 2751782949) (lf 1134993975838277662) (lf 2751782949) (lf 2751782949)) (node (lf 14698504387) (lf 138553095848026) (lf 14698504387) (lf 14698504387)) (node (lf 16175145169) (lf 675618013592076302) (lf 16175145169) (lf 16175145169))) (node (node (lf 5435957263) (lf 12080685108) (lf 5435957263) (lf 5435957263)) (node (lf 131403519221903) (lf 102266258800686) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698602707) (lf 1022401787874983958) (lf 14698602707) (lf 14698602707)) (node (lf 1024123) (lf 720657308400746516) (lf 1024123) (lf 1024123))) (node (node (lf 2214797333) (lf 983045) (lf 2214797333) (lf 2214797333)) (node (lf 1098979476296204436) (lf 1135006070466183220) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 12765696388194831515674) (lf 1022435874480783408) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3244321) (lf 891795194289553430) (lf 3244321) (lf 3244321))) (node (node (lf 2080595983) (lf 918836583665713180) (lf 2080595983) (lf 2080595983)) (node (lf 12349472928) (lf 9372026955618059157562) (lf 12349472928) (lf 12349472928)) (node (lf 909355) (lf 5903633720499123699724) (lf 909355) (lf 909355)) (node (lf 3424597) (lf 792723698397610020) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 155659) (lf 3424615) (lf 990888686185218086) (lf 155659)) (node (lf 1297054836638023696) (lf 16107044892) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 7822338331541218279556) (lf 14227767374) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7584194661) (lf 6494001588452941152268) (lf 7584194661) (lf 7584194661))) (node (node (lf 1812045835) (lf 1134993976576671774) (lf 127557308121148) (lf 1812045835)) (node (lf 3959808043) (lf 1135001672419295276) (lf 3959808043) (lf 3959808043)) (node (lf 8707854109071898132676) (lf 138546787582052) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023651) (lf 6789149494732342476814) (lf 2023651) (lf 2023651))) (node (node (lf 1812127763) (lf 102263507501114) (lf 1812127763) (lf 1812127763)) (node (lf 11879702697) (lf 126455514972206) (lf 11879702697) (lf 11879702697)) (node (lf 134705007206597) (lf 1022431474957811738) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204511772910) (lf 828743699457835028) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 32437539397643) (lf 139646903238776) (lf 32437539397643) (lf 32437539397643)) (node (lf 101716906541208) (lf 1135023662652096566) (lf 101716906541208) (lf 101716906541208)) (node (lf 6107619359) (lf 15235514428) (lf 6107619359) (lf 6107619359)) (node (lf 3211569) (lf 990883187821690906) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1335443) (lf 3424627) (lf 1044949473899970598) (lf 1335443)) (node (lf 55528894341157) (lf 9371729702649489375262) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486466154191170060422) (lf 119860995244116) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584211047) (lf 882782497342455820) (lf 7584211047) (lf 7584211047))) (node (node (lf 81000833945388945089052676) (lf 810743599364210734) (lf 127558114476112) (lf 81000833945388945089052676)) (node (lf 33538124849165) (lf 119858310889516) (lf 33538124849165) (lf 33538124849165)) (node (lf 62127843434513) (lf 1022413881966198798) (lf 62127843434513) (lf 62127843434513)) (node (lf 8389566549) (lf 891790796243042318) (lf 8389566549) (lf 8389566549))) (node (node (lf 83418980732527781374738436) (lf 112159112495180) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12148170915) (lf 12080037940) (lf 12148170915) (lf 12148170915)) (node (lf 119311441748167) (lf 138003474546720) (lf 119311441748167) (lf 119311441748167)) (node (lf 3293449) (lf 1044949472692011028) (lf 3293449) (lf 3293449))) (node (node (lf 18143888236557) (lf 94566053412892) (lf 18143888236557) (lf 18143888236557)) (node (lf 1126002723126591642) (lf 1144040757645852726) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 107598678076771388835266596) (lf 1022435875957178438) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473723) (lf 1044949473094664218) (lf 3473723) (lf 3473723)))) (node (node (node (lf 581639) (lf 3539325) (lf 972874282441359408) (lf 581639)) (node (lf 88859811084653856798556166) (lf 117658348077086) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012101) (lf 119861129461846) (lf 15638012101) (lf 15638012101)) (node (lf 1974385) (lf 6124985643284297842702) (lf 1974385) (lf 1974385))) (node (node (lf 81605370723245044590043142) (lf 95666438078510) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 1062946280693858444) (lf 9371756733043346669614) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5839167571) (lf 81370504724500) (lf 5839167571) (lf 5839167571)) (node (lf 7986798679) (lf 7674521155976508391444) (lf 7986798679) (lf 7986798679))) (node (node (lf 118207768879251) (lf 14362386518) (lf 118207768879251) (lf 118207768879251)) (node (lf 101716973740197) (lf 9298122882434240004148) (lf 101716973740197) (lf 101716973740197)) (node (lf 66526426882073) (lf 1022425978204897318) (lf 66526426882073) (lf 66526426882073)) (node (lf 3326229) (lf 1044925283570057238) (lf 3326229) (lf 3326229))) (node (node (lf 34636831121435) (lf 1080962874132037660) (lf 34636831121435) (lf 34636831121435)) (node (lf 69823216705583) (lf 119859250413626) (lf 69823216705583) (lf 69823216705583)) (node (lf 132506789404841) (lf 7305550241306580729868) (lf 132506789404841) (lf 132506789404841)) (node (lf 3211591) (lf 936836688792485920) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1253511) (lf 229381) (lf 1044942878038065208) (lf 1253511)) (node (lf 3825541157) (lf 6862972516317008347180) (lf 3825541157) (lf 3825541157)) (node (lf 42336231399437) (lf 9372081016405773746266) (lf 42336231399437) (lf 42336231399437)) (node (lf 8892402629997261095088) (lf 6493947546356924235790) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3288604689) (lf 98964972961844) (lf 3288604689) (lf 3288604689)) (node (lf 1071953480082866342) (lf 112161863598126) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 14698569875) (lf 1022418280549646358) (lf 14698569875) (lf 14698569875)) (node (lf 2072827) (lf 6493992585651732906004) (lf 2072827) (lf 2072827))) (node (node (lf 5972959257) (lf 16912523388) (lf 5972959257) (lf 5972959257)) (node (lf 34638441930775) (lf 9372080995515052818484) (lf 34638441930775) (lf 34638441930775)) (node (lf 1126020867820241098) (lf 124806918275128) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3195173) (lf 127553415643158) (lf 3195173) (lf 3195173))) (node (node (lf 4228112407) (lf 1135009369000722460) (lf 4228112407) (lf 4228112407)) (node (lf 13624713411) (lf 13690847308) (lf 13624713411) (lf 13624713411)) (node (lf 109412288176133264657432618) (lf 1044917586317459468) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3277145) (lf 1044931881579446308) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 548899) (lf 3391851) (lf 7674674288259443916838) (lf 548899)) (node (lf 88521290481808) (lf 1135039055815114780) (lf 88521290481808) (lf 88521290481808)) (node (lf 954875284611965060) (lf 1144031961552699470) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 8389501029) (lf 6789194529629104635916) (lf 8389501029) (lf 8389501029))) (node (node (lf 11476770955) (lf 837764097616855084) (lf 127556502716478) (lf 11476770955)) (node (lf 12550774955) (lf 8855274919476792344620) (lf 12550774955) (lf 12550774955)) (node (lf 8707854107422429315212) (lf 1022407284762116108) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056403) (lf 990883187016384526) (lf 2056403) (lf 2056403))) (node (node (lf 14161191059) (lf 12482723845) (lf 14161191059) (lf 14161191059)) (node (lf 11879686289) (lf 139649654702126) (lf 11879686289) (lf 11879686289)) (node (lf 8117540287063797563540) (lf 127558583795738) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17047716080) (lf 81368021696532) (lf 17047716080) (lf 17047716080))) (node (node (lf 120407194820755) (lf 963857187447488540) (lf 120407194820755) (lf 120407194820755)) (node (lf 34638576115755) (lf 1080983764853276726) (lf 34638576115755) (lf 34638576115755)) (node (lf 8523538511) (lf 124808529051710) (lf 8523538511) (lf 8523538511)) (node (lf 3375413) (lf 990888685379911706) (lf 3375413) (lf 3375413)))) (node (node (node (lf 106501) (lf 3408249) (lf 7231952435987167510576) (lf 106501)) (node (lf 99517413499043) (lf 954849988058726430) (lf 99517413499043) (lf 99517413499043)) (node (lf 4899528773) (lf 126458065109076) (lf 4899528773) (lf 4899528773)) (node (lf 8523735143) (lf 120955674787852) (lf 8523735143) (lf 8523735143))) (node (node (lf 112711552868493) (lf 837765197128482862) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390292645) (lf 11543707692) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553901283135817486237712) (lf 1022424877082640398) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16980549845) (lf 891790796243058702) (lf 16980549845) (lf 16980549845))) (node (node (lf 117110136316053) (lf 131950321729614) (lf 117110136316053) (lf 117110136316053)) (node (lf 837768498751226002) (lf 837768491972378676) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 135804250415255) (lf 124805576097828) (lf 135804250415255) (lf 135804250415255)) (node (lf 3260685) (lf 693636810148102166) (lf 3260685) (lf 3260685))) (node (node (lf 33537051025421) (lf 11677319196) (lf 33537051025421) (lf 33537051025421)) (node (lf 33539064438813) (lf 918836583800078394) (lf 33539064438813) (lf 33539064438813)) (node (lf 108203214782563297027211302) (lf 124809335406672) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3244349) (lf 738678303845810208) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1630343) (lf 3441023) (lf 1044942877501194288) (lf 1630343)) (node (lf 127005338443943) (lf 10604019742) (lf 127005338443943) (lf 127005338443943)) (node (lf 5302231115) (lf 131955757547606) (lf 5302231115) (lf 5302231115)) (node (lf 1657386792661942320) (lf 666610814337318926) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 711647915559436422) (lf 1144009971924451374) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 34637904994319) (lf 11677384750) (lf 34637904994319) (lf 34637904994319)) (node (lf 6107619411) (lf 1022424877485293588) (lf 6107619411) (lf 6107619411)) (node (lf 17114783959) (lf 693635710636474388) (lf 17114783959) (lf 17114783959))) (node (node (lf 7895918115861830975622) (lf 119855693889626) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 134702591025317) (lf 12080414772) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441764505) (lf 127558583894054) (lf 119311441764505) (lf 119311441764505)) (node (lf 3277079) (lf 7674593214670058078230) (lf 3277079) (lf 3277079))) (node (node (lf 2214846487) (lf 102258474139676) (lf 2214846487) (lf 2214846487)) (node (lf 69823216672799) (lf 126456320278586) (lf 69823216672799) (lf 69823216672799)) (node (lf 128108541313192) (lf 5903624713299868942348) (lf 128108541313192) (lf 128108541313192)) (node (lf 3440973) (lf 120957016981536) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1253509) (lf 126450682527751) (lf 108856349278268) (lf 1253509)) (node (lf 12416524455) (lf 6862999537914772619308) (lf 12416524455) (lf 12416524455)) (node (lf 12249124496039062568972) (lf 16912449636) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 974947) (lf 990876589946519566) (lf 974947) (lf 974947))) (node (node (lf 10805715087) (lf 8926117942) (lf 10805715087) (lf 10805715087)) (node (lf 1071952929991475342) (lf 1035923578652573742) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 46734814781461) (lf 1022431474689376278) (lf 46734814781461) (lf 46734814781461)) (node (lf 2072701) (lf 7674584206371291693076) (lf 2072701) (lf 2072701))) (node (node (lf 12416393367) (lf 17046683655) (lf 12416393367) (lf 12416393367)) (node (lf 93696104730989123407855654) (lf 102262634922038) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1126020317460381850) (lf 1022435875017654328) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3162407) (lf 127553415659542) (lf 3162407) (lf 3162407))) (node (node (lf 88521357582479) (lf 112158239719452) (lf 88521357582479) (lf 88521357582479)) (node (lf 1613893) (lf 119860458373196) (lf 1613893) (lf 1613893)) (node (lf 1941707) (lf 7674539165976971395084) (lf 1941707) (lf 1941707)) (node (lf 3440987) (lf 990893084097576996) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 972868784883204134) (lf 1335429)) (node (lf 12013838499) (lf 1144052852273938460) (lf 12013838499) (lf 12013838499)) (node (lf 98530627489893313900199942) (lf 15435874382) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8389500973) (lf 7969786150348663422988) (lf 8389500973) (lf 8389500973))) (node (node (lf 13624270987) (lf 981879285692973100) (lf 120960775290942) (lf 13624270987)) (node (lf 11745452171) (lf 918828890037256236) (lf 11745452171) (lf 11745452171)) (node (lf 44535523106831) (lf 1022424876948422668) (lf 44535523106831) (lf 44535523106831)) (node (lf 1728691) (lf 7305703364793423233038) (lf 1728691) (lf 1728691))) (node (node (lf 12013756563) (lf 102263507681338) (lf 12013756563) (lf 12013756563)) (node (lf 8855234388183685070992) (lf 1080959576134516782) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9003002018649834291348) (lf 1022418281220735008) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3416479) (lf 120956211658772) (lf 3416479) (lf 3416479))) (node (node (lf 120409073868947) (lf 86869471903772) (lf 120409073868947) (lf 120409073868947)) (node (lf 94905178124558541550600218) (lf 983094) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1859683) (lf 16846127166) (lf 1859683) (lf 1859683)) (node (lf 3424567) (lf 936833390257602586) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1155205) (lf 3187075) (lf 96761184485424) (lf 1155205)) (node (lf 810740302977712260) (lf 102265185058846) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5973286981) (lf 139652204838996) (lf 5973286981) (lf 5973286981)) (node (lf 8523735087) (lf 1044942875085275148) (lf 8523735087) (lf 8523735087))) (node (node (lf 918828891447050372) (lf 954858787440328750) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 130304007577765) (lf 1144008871808630828) (lf 130304007577765) (lf 130304007577765)) (node (lf 132505178579089) (lf 124809334865934) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023543) (lf 127552878788622) (lf 2023543) (lf 2023543))) (node (node (lf 954862087250813060) (lf 14227767301) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 33538930286629) (lf 9371783757939645825076) (lf 33538930286629) (lf 33538930286629)) (node (lf 972895731106496662) (lf 936838890701586468) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3260687) (lf 6789122477532624715798) (lf 3260687) (lf 3260687))) (node (node (lf 33537050976269) (lf 837768490630152220) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570810925) (lf 12482887738) (lf 68723570810925) (lf 68723570810925)) (node (lf 128108608413863) (lf 127558584303704) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244351) (lf 1044926383752790048) (lf 3244351) (lf 3244351)))) (node (node (node (lf 204817) (lf 94566925828124) (lf 127558114213936) (lf 204817)) (node (lf 1035920284480454790) (lf 138549069316126) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5302214667) (lf 14630551642) (lf 5302214667) (lf 5302214667)) (node (lf 16175194289) (lf 5682272792713718054926) (lf 16175194289) (lf 16175194289))) (node (node (lf 1187857) (lf 98964972617780) (lf 1187857) (lf 1187857)) (node (lf 91277957943850287122169870) (lf 95665565122606) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14430150867) (lf 972858890016981012) (lf 14430150867) (lf 14430150867)) (node (lf 13872496543863466033208) (lf 1044919785877618708) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1677910037) (lf 15436144742) (lf 1677910037) (lf 1677910037)) (node (lf 1098979476296319140) (lf 138550545711156) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 977398781112287384) (lf 1022424879364341808) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3490077) (lf 828744798835245078) (lf 3490077) (lf 3490077))) (node (node (lf 17044242358287) (lf 119852807667740) (lf 17044242358287) (lf 17044242358287)) (node (lf 12416589985) (lf 139650460008506) (lf 12416589985) (lf 12416589985)) (node (lf 893027) (lf 7231790286609372577804) (lf 893027) (lf 893027)) (node (lf 3211601) (lf 1044949473497317408) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1384593) (lf 774706006386376734) (lf 15569764412) (lf 1384593)) (node (lf 15637749925) (lf 98967589650476) (lf 15637749925) (lf 15637749925)) (node (lf 121509793849485) (lf 138553901154406) (lf 121509793849485) (lf 121509793849485)) (node (lf 679987) (lf 720654009731645454) (lf 679987) (lf 679987))) (node (node (lf 11879456909) (lf 8926298166) (lf 11879456909) (lf 11879456909)) (node (lf 11216124826914795126824) (lf 8486457132691753697326) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 119311307530437) (lf 127558583762966) (lf 119311307530437) (lf 119311307530437)) (node (lf 1711436586065690684) (lf 747678906165018644) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 14563877013) (lf 139646903238756) (lf 14563877013) (lf 14563877013)) (node (lf 66524279136309) (lf 981896874993221686) (lf 66524279136309) (lf 66524279136309)) (node (lf 139103053717709) (lf 15234220092) (lf 139103053717709) (lf 139103053717709)) (node (lf 3440941) (lf 720660606801412122) (lf 3440941) (lf 3440941))) (node (node (lf 87971601793174) (lf 14227767324) (lf 87971601793174) (lf 87971601793174)) (node (lf 55530505183301) (lf 126457528238156) (lf 55530505183301) (lf 55530505183301)) (node (lf 1958091) (lf 7674566187574735667212) (lf 1958091) (lf 1958091)) (node (lf 3514795) (lf 972867685371576356) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155655) (lf 3506533) (lf 1044949473765752868) (lf 155655)) (node (lf 10625473221738958618640) (lf 14630469660) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 117111478853827) (lf 1144026463994675276) (lf 117111478853827) (lf 117111478853827)) (node (lf 2056363) (lf 7231862344203410636812) (lf 2056363) (lf 2056363))) (node (node (lf 7379454317793767374980) (lf 10604290078) (lf 972886377069330492) (lf 7379454317793767374980)) (node (lf 1400875) (lf 837764092583657516) (lf 1400875) (lf 1400875)) (node (lf 121509793800333) (lf 16912449656) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007251) (lf 6493992582353198022670) (lf 2007251) (lf 2007251))) (node (node (lf 1204243) (lf 139646903238710) (lf 1204243) (lf 1204243)) (node (lf 11879702701) (lf 981880384332185646) (lf 11879702701) (lf 11879702701)) (node (lf 134704738771141) (lf 124804905009178) (lf 134704738771141) (lf 134704738771141)) (node (lf 2089087) (lf 990888684977258516) (lf 2089087) (lf 2089087))) (node (node (lf 1269787) (lf 1144046255673950320) (lf 1269787) (lf 1269787)) (node (lf 11511308765289616048152) (lf 981901273039798326) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 138553297895628) (lf 118753900298300) (lf 138553297895628) (lf 138553297895628)) (node (lf 3457327) (lf 738675005310926874) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1204363) (lf 3482023) (lf 120957419634726) (lf 1204363)) (node (lf 1351717) (lf 7822203200455068467230) (lf 1351717) (lf 1351717)) (node (lf 127008023044291) (lf 126451891093582) (lf 127008023044291) (lf 127008023044291)) (node (lf 16980484269) (lf 990893082486964236) (lf 16980484269) (lf 16980484269))) (node (node (lf 24740957921293) (lf 94566926450732) (lf 1044953873959813188) (lf 24740957921293)) (node (lf 33538393350181) (lf 116559775957036) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535523156041) (lf 1022399588314824718) (lf 44535523156041) (lf 44535523156041)) (node (lf 8121131093) (lf 828740400922951694) (lf 8121131093) (lf 8121131093))) (node (node (lf 46731190542357) (lf 13691297868) (lf 46731190542357) (lf 46731190542357)) (node (lf 3959840803) (lf 837768490630168628) (lf 3959840803) (lf 3959840803)) (node (lf 5973401623) (lf 1022431475360464928) (lf 5973401623) (lf 5973401623)) (node (lf 3211529) (lf 127553281441812) (lf 3211529) (lf 3211529))) (node (node (lf 981886983952621706) (lf 918828887084204060) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 137451504287898) (lf 138546787418166) (lf 137451504287898) (lf 137451504287898)) (node (lf 1859747) (lf 124809335308356) (lf 1859747) (lf 1859747)) (node (lf 3359035) (lf 990899680496353306) (lf 3359035) (lf 3359035)))) (node (node (node (lf 122887) (lf 3441021) (lf 120958090706992) (lf 122887)) (node (lf 56628540137507) (lf 1144001175227056158) (lf 56628540137507) (lf 56628540137507)) (node (lf 15638012103) (lf 9298239993616737894484) (lf 15638012103) (lf 15638012103)) (node (lf 16040911023) (lf 5534689832924518449166) (lf 16040911023) (lf 16040911023))) (node (node (lf 43433863667727) (lf 11678048302) (lf 43433863667727) (lf 43433863667727)) (node (lf 8707655931444491223180) (lf 6862999539014284247086) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 131955422724240) (lf 1022407285298987028) (lf 131955422724240) (lf 131955422724240)) (node (lf 8523800679) (lf 6789077440436839301140) (lf 8523800679) (lf 8523800679))) (node (node (lf 84023517546404981246148614) (lf 116557159006292) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93091568025198314593337380) (lf 7896161325630509187124) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1777753) (lf 124805710315558) (lf 1777753) (lf 1777753)) (node (lf 3227925) (lf 1044923084546768918) (lf 3227925) (lf 3227925))) (node (node (lf 1302559) (lf 12080021532) (lf 1302559) (lf 1302559)) (node (lf 34638576148511) (lf 954865383637680186) (lf 34638576148511) (lf 34638576148511)) (node (lf 9076843046387410583718) (lf 6493893502061884063756) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3260741) (lf 7674674284960909033504) (lf 3260741) (lf 3260741)))) (node (node (node (lf 598057) (lf 98965106622492) (lf 936849882932035640) (lf 598057)) (node (lf 3288670247) (lf 1144001175227236382) (lf 3288670247) (lf 3288670247)) (node (lf 14698504331) (lf 139652607492186) (lf 14698504331) (lf 14698504331)) (node (lf 16175145137) (lf 990874390923231246) (lf 16175145137) (lf 16175145137))) (node (node (lf 2214731789) (lf 98964972798004) (lf 2214731789) (lf 2214731789)) (node (lf 96218744414351) (lf 837765196256067630) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430134467) (lf 1022405086409916438) (lf 14430134467) (lf 14430134467)) (node (lf 1040507) (lf 7674566191972782178324) (lf 1040507) (lf 1040507))) (node (node (lf 3825410069) (lf 1089656) (lf 3825410069) (lf 3825410069)) (node (lf 34638441930803) (lf 9298194940028278063156) (lf 34638441930803) (lf 34638441930803)) (node (lf 121510733439179) (lf 124809335144496) (lf 121510733439179) (lf 121510733439179)) (node (lf 3277089) (lf 936831191234347030) (lf 3277089) (lf 3277089))) (node (node (lf 4228112411) (lf 12482723868) (lf 4228112411) (lf 4228112411)) (node (lf 1597507) (lf 1135009369001230394) (lf 1597507) (lf 1597507)) (node (lf 811083) (lf 675616913946230796) (lf 811083) (lf 811083)) (node (lf 3178841) (lf 7674638258362913259556) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 286731) (lf 3457383) (lf 1044931881713664038) (lf 286731)) (node (lf 1297054836503805968) (lf 983068) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 918844288368394372) (lf 1135023662652096590) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8389533805) (lf 747674508118507532) (lf 8389533805) (lf 8389533805))) (node (node (lf 1812062219) (lf 783720902088310828) (lf 120960775290940) (lf 1812062219)) (node (lf 3959775267) (lf 1144008871808253996) (lf 3959775267) (lf 3959775267)) (node (lf 8117504253868195217548) (lf 1022398488668962828) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023635) (lf 747675607495917582) (lf 2023635) (lf 2023635))) (node (node (lf 10134659219) (lf 954865384510095418) (lf 10134659219) (lf 10134659219)) (node (lf 11879702673) (lf 131953073193006) (lf 11879702673) (lf 11879702673)) (node (lf 121510330671253) (lf 1022435873004388378) (lf 121510330671253) (lf 121510330671253)) (node (lf 2089213) (lf 7674674278363839266836) (lf 2089213) (lf 2089213))) (node (node (lf 50031738724379) (lf 1144052852743716988) (lf 50031738724379) (lf 50031738724379)) (node (lf 1531963) (lf 1144030862041055286) (lf 1531963) (lf 1531963)) (node (lf 8523571279) (lf 16846127164) (lf 8523571279) (lf 8523571279)) (node (lf 3244337) (lf 792718200839471130) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597587) (lf 3539315) (lf 990910676418101286) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 810734797969588254) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1035945575462789254) (lf 981901275053113428) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 8523751535) (lf 891789696731414540) (lf 8523751535) (lf 8523751535))) (node (node (lf 81000834017446539126980612) (lf 95661135872005) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90673421238059478307651620) (lf 11543543852) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 62127843418185) (lf 1022418280012775438) (lf 62127843418185) (lf 62127843418185)) (node (lf 8389566517) (lf 936826793187835918) (lf 8389566517) (lf 8389566517))) (node (node (lf 83418980840614172431630340) (lf 117656804573262) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12148170899) (lf 98962757828660) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748119) (lf 127558583844896) (lf 119311441748119) (lf 119311441748119)) (node (lf 3326217) (lf 127558113984532) (lf 3326217) (lf 3326217))) (node (node (lf 33537319477275) (lf 1135001672419213340) (lf 33537319477275) (lf 33537319477275)) (node (lf 33539064504365) (lf 131949449314358) (lf 33539064504365) (lf 33539064504365)) (node (lf 1892455) (lf 124809335324742) (lf 1892455) (lf 1892455)) (node (lf 3506491) (lf 990910675612794906) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1171591) (lf 3359103) (lf 120958090723376) (lf 1171591)) (node (lf 88859811120682653817520134) (lf 9371909846634584522782) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14564335817) (lf 9371927891819419615318) (lf 14564335817) (lf 14564335817)) (node (lf 1657386792662171728) (lf 6493920524759159963662) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 81605370723245044522893318) (lf 1135002772535476270) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1433647) (lf 837765192095285294) (lf 1433647) (lf 1433647)) (node (lf 6107603027) (lf 124804502355988) (lf 6107603027) (lf 6107603027)) (node (lf 7986798647) (lf 1044917586854330388) (lf 7986798647) (lf 7986798647))) (node (node (lf 118208171548823) (lf 14362001415) (lf 118208171548823) (lf 118208171548823)) (node (lf 101716973740181) (lf 9371909858729212428340) (lf 101716973740181) (lf 101716973740181)) (node (lf 12691760790363645214744) (lf 1022431475763118118) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3162391) (lf 747680005542428694) (lf 3162391) (lf 3162391))) (node (node (lf 2214846491) (lf 98964099989532) (lf 2214846491) (lf 2214846491)) (node (lf 69823216705567) (lf 8855419042361449857082) (lf 69823216705567) (lf 69823216705567)) (node (lf 131957033582792) (lf 7674485122781442850828) (lf 131957033582792) (lf 131957033582792)) (node (lf 3227975) (lf 120957016965152) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1384583) (lf 229383) (lf 1044949475107930168) (lf 1384583)) (node (lf 3825606697) (lf 95669054717996) (lf 3825606697) (lf 3825606697)) (node (lf 44535388872717) (lf 15435874404) (lf 44535388872717) (lf 44535388872717)) (node (lf 974965) (lf 6789095451536813932558) (lf 974965) (lf 974965))) (node (node (lf 5436088337) (lf 1135006071070359604) (lf 5436088337) (lf 5436088337)) (node (lf 8781442908838841073806) (lf 9371864819434403758126) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1744981) (lf 124804636573718) (lf 1744981) (lf 1744981)) (node (lf 2089211) (lf 738671706776043540) (lf 2089211) (lf 2089211))) (node (node (lf 5973155865) (lf 16912449543) (lf 5973155865) (lf 5973155865)) (node (lf 31339772698647) (lf 954865381221548086) (lf 31339772698647) (lf 31339772698647)) (node (lf 1126020867820241050) (lf 124806918291512) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3260709) (lf 891795194289569814) (lf 3260709) (lf 3260709))) (node (node (lf 4228112399) (lf 1144016568389681180) (lf 4228112399) (lf 4228112399)) (node (lf 13624729795) (lf 112158239735884) (lf 13624729795) (lf 13624729795)) (node (lf 1958125) (lf 5903651734897633214476) (lf 1958125) (lf 1958125)) (node (lf 3342681) (lf 828752495416639524) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441003) (lf 1044936279760240678) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 1144046255204073500) (lf 2617548835) (lf 2617548835)) (node (lf 1630279) (lf 14630469710) (lf 1630279) (lf 1630279)) (node (lf 7315693645) (lf 792710504258076684) (lf 7315693645) (lf 7315693645))) (node (node (lf 13624254603) (lf 918828890909671468) (lf 936857579513495614) (lf 13624254603)) (node (lf 11611234443) (lf 9297996777246626889772) (lf 11611234443) (lf 11611234443)) (node (lf 8707854109071898083468) (lf 1022413881831981068) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056371) (lf 1044926382544830478) (lf 2056371) (lf 2056371))) (node (node (lf 10403111059) (lf 12483338298) (lf 10403111059) (lf 10403111059)) (node (lf 16174686381) (lf 1144009971320258606) (lf 16174686381) (lf 16174686381)) (node (lf 9003002018649834406036) (lf 1022407286104293408) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3162371) (lf 882786895388966932) (lf 3162371) (lf 3162371))) (node (node (lf 102815008776331) (lf 10603446300) (lf 102815008776331) (lf 102815008776331)) (node (lf 34638576050203) (lf 819254) (lf 34638576050203) (lf 34638576050203)) (node (lf 5839118367) (lf 118753900298302) (lf 5839118367) (lf 5839118367)) (node (lf 3424565) (lf 828746997858500634) (lf 3424565) (lf 3424565)))) (node (node (node (lf 172037) (lf 3424633) (lf 7674674293757002055728) (lf 172037)) (node (lf 99517413531813) (lf 963857187447685150) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436416071) (lf 131955623329876) (lf 5436416071) (lf 5436416071)) (node (lf 7449927759) (lf 127552744554508) (lf 7449927759) (lf 7449927759))) (node (node (lf 774698310208405636) (lf 837765192095219719) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318390292621) (lf 138550008840236) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396716465226540187664) (lf 1022425976594284558) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16980549813) (lf 936826793187852302) (lf 16980549813) (lf 16980549813))) (node (node (lf 810731505810817156) (lf 8926462030) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1482805) (lf 102266661453876) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 1022424878559035428) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293453) (lf 7674539171474529533974) (lf 3293453) (lf 3293453))) (node (node (lf 18143888187405) (lf 1135002771930857500) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723570860077) (lf 8043699252721969889338) (lf 68723570860077) (lf 68723570860077)) (node (lf 131407277777095) (lf 127558584238160) (lf 131407277777095) (lf 131407277777095)) (node (lf 3277117) (lf 1044925284241145888) (lf 3277117) (lf 3277117)))) (node (node (node (lf 57349) (lf 3473791) (lf 7674737344151785357360) (lf 57349)) (node (lf 127005338427555) (lf 126454441230366) (lf 127005338427555) (lf 127005338427555)) (node (lf 6107537483) (lf 14362280022) (lf 6107537483) (lf 6107537483)) (node (lf 1657386792527724592) (lf 7231790287708884205582) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 783705509597364358) (lf 98964972421172) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 34637770743823) (lf 95664222945326) (lf 34637770743823) (lf 34637770743823)) (node (lf 5839151171) (lf 1022425976996937748) (lf 5839151171) (lf 5839151171)) (node (lf 16577781975) (lf 7231817312605183361044) (lf 16577781975) (lf 16577781975))) (node (node (lf 963853893275631750) (lf 1089636) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 134702591025301) (lf 126455917625396) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311374647496) (lf 1022418282294476848) (lf 119311374647496) (lf 119311374647496)) (node (lf 3293463) (lf 6789194535126662774806) (lf 3293463) (lf 3293463))) (node (node (lf 34636831121423) (lf 112155286749212) (lf 34636831121423) (lf 34636831121423)) (node (lf 69823216607263) (lf 131953878499386) (lf 69823216607263) (lf 69823216607263)) (node (lf 1080992019110232232) (lf 6051198665889813790732) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3457357) (lf 127554086748192) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1384581) (lf 131950321729564) (lf 114354578505788) (lf 1384581)) (node (lf 15637749927) (lf 7527082324569524437036) (lf 15637749927) (lf 15637749927)) (node (lf 121510062301387) (lf 17046683748) (lf 121510062301387) (lf 121510062301387)) (node (lf 974899) (lf 1044919785474965518) (lf 974899) (lf 974899))) (node (node (lf 11879456911) (lf 116557158711350) (lf 11879456911) (lf 11879456911)) (node (lf 1450033) (lf 95665565319214) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 1022435872735952918) (lf 48933972254741) (lf 48933972254741)) (node (lf 1711436586065756268) (lf 1044925283435839508) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14563877015) (lf 17046757502) (lf 14563877015) (lf 14563877015)) (node (lf 93696104703966975552176150) (lf 1135009369000722486) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 121510733455565) (lf 124809335210040) (lf 121510733455565) (lf 121510733455565)) (node (lf 3227943) (lf 1044949472826228758) (lf 3227943) (lf 3227943))) (node (node (lf 87421577519247) (lf 1144026463994478620) (lf 87421577519247) (lf 87421577519247)) (node (lf 55530505150531) (lf 981896877006602316) (lf 55530505150531) (lf 55530505150531)) (node (lf 1941675) (lf 990876589812301836) (lf 1941675) (lf 1941675)) (node (lf 3473755) (lf 1044936279626022948) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1597573) (lf 3375473) (lf 120957419618342) (lf 1597573)) (node (lf 11476983971) (lf 94568603549726) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821732469624815622) (lf 16107044942) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315497005) (lf 990888684440387596) (lf 7315497005) (lf 7315497005))) (node (node (lf 11476885643) (lf 11543814188) (lf 15571058750) (lf 11476885643)) (node (lf 12550758563) (lf 9298077842039919706156) (lf 12550758563) (lf 12550758563)) (node (lf 5436465167) (lf 1022425976460066828) (lf 5436465167) (lf 5436465167)) (node (lf 9224480056518695862450) (lf 7674638246268285353998) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14161240211) (lf 1080966174076698682) (lf 14161240211) (lf 14161240211)) (node (lf 1466419) (lf 9372026949020989390894) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 124805307662368) (lf 1761367) (lf 1761367)) (node (lf 3449251) (lf 127553281425428) (lf 3449251) (lf 3449251))) (node (node (lf 120409073868939) (lf 1134993975837704220) (lf 120409073868939) (lf 120409073868939)) (node (lf 94905178115550791936065562) (lf 16912449590) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 827491) (lf 15571116094) (lf 827491) (lf 827491)) (node (lf 3522871) (lf 120956614311962) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1220741) (lf 3219847) (lf 882802288551755824) (lf 1220741)) (node (lf 810742502000967812) (lf 9371783745845017919518) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5973352521) (lf 1035944469373681748) (lf 5973352521) (lf 5973352521)) (node (lf 7449731119) (lf 990906276626694156) (lf 7449731119) (lf 7449731119))) (node (node (lf 918828891648401540) (lf 981880385204600878) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 130304007577741) (lf 9371981911925203976236) (lf 130304007577741) (lf 130304007577741)) (node (lf 131955422757064) (lf 138003474399246) (lf 131955422757064) (lf 131955422757064)) (node (lf 8523817079) (lf 7305793436785970806798) (lf 8523817079) (lf 8523817079))) (node (node (lf 1237015) (lf 14228168788) (lf 1237015) (lf 1237015)) (node (lf 33538930286613) (lf 112162266251316) (lf 33538930286613) (lf 33538930286613)) (node (lf 1108004270019068054) (lf 124809335046180) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3293455) (lf 720658407778156566) (lf 3293455) (lf 3293455))) (node (node (lf 10477894764999764770828) (lf 918833285130780700) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 68723570810909) (lf 1135009369000886330) (lf 68723570810909) (lf 68723570810909)) (node (lf 131407143297191) (lf 15571116252) (lf 131407143297191) (lf 131407143297191)) (node (lf 3350935) (lf 792721499374354464) (lf 3350935) (lf 3350935)))) (node (node (node (lf 335889) (lf 95666437472284) (lf 101159230996536) (lf 335889)) (node (lf 1035923583082487942) (lf 139648580960286) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 13758980291) (lf 126458467762266) (lf 13758980291) (lf 13758980291)) (node (lf 16175177961) (lf 5903633721598635327502) (lf 16175177961) (lf 16175177961))) (node (node (lf 1140973581) (lf 98965106835508) (lf 1140973581) (lf 1140973581)) (node (lf 91277957943849737030778894) (lf 1135002771930923054) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14698586323) (lf 120956211978260) (lf 14698586323) (lf 14698586323)) (node (lf 13872496543863466033208) (lf 6051252713483388846100) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 2214797335) (lf 16107217008) (lf 2214797335) (lf 2214797335)) (node (lf 1098979476296319124) (lf 139650057355316) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 119311374549144) (lf 936845486160740400) (lf 119311374549144) (lf 119311374549144)) (node (lf 3522845) (lf 7674674279463350894614) (lf 3522845) (lf 3522845))) (node (node (lf 34636696870935) (lf 442396) (lf 34636696870935) (lf 34636696870935)) (node (lf 1515697) (lf 1144016568390025274) (lf 1515697) (lf 1515697)) (node (lf 893003) (lf 7674512144379207122956) (lf 893003) (lf 893003)) (node (lf 3244369) (lf 127558114082848) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1646737) (lf 783713205641134110) (lf 891820483057057852) (lf 1646737)) (node (lf 12416589993) (lf 8486313016404165951532) (lf 12416589993) (lf 12416589993)) (node (lf 121510062301381) (lf 139653412798566) (lf 121510062301381) (lf 121510062301381)) (node (lf 111830139851395718072385586) (lf 720654009865863182) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14026940557) (lf 131950321729590) (lf 14026940557) (lf 14026940557)) (node (lf 11216124826914795126800) (lf 8855392014166615818286) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 119311307530389) (lf 1022405086678351898) (lf 119311307530389) (lf 119311307530389)) (node (lf 14020088513050675347516) (lf 6789194534027151147028) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12416458905) (lf 1135033558861054054) (lf 12416458905) (lf 12416458905)) (node (lf 66524279136297) (lf 13690830902) (lf 66524279136297) (lf 66524279136297)) (node (lf 1135028616763703500) (lf 124807723647036) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 3457325) (lf 720660606935629850) (lf 3457325) (lf 3457325))) (node (node (lf 87971601793166) (lf 116554944118812) (lf 87971601793166) (lf 87971601793166)) (node (lf 55531042054213) (lf 131955086458956) (lf 55531042054213) (lf 55531042054213)) (node (lf 1958059) (lf 990879888347234316) (lf 1958059) (lf 1958059)) (node (lf 3375461) (lf 120957285400612) (lf 3375461) (lf 3375461)))))) (node (node (node (node (node (lf 286727) (lf 3359079) (lf 127558114115620) (lf 286727)) (node (lf 10625473221738958618640) (lf 819228) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 117111747289283) (lf 9372026965513663807564) (lf 117111747289283) (lf 117111747289283)) (node (lf 1663147) (lf 7674584201973245181964) (lf 1663147) (lf 1663147))) (node (node (lf 1138699) (lf 10604306462) (lf 120959567183932) (lf 1138699)) (node (lf 3154485291) (lf 918828887084285996) (lf 3154485291) (lf 3154485291)) (node (lf 130305886822541) (lf 17046683768) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007219) (lf 738668408241160206) (lf 2007219) (lf 2007219))) (node (node (lf 1543675923) (lf 139647037456438) (lf 1543675923) (lf 1543675923)) (node (lf 97318524526737) (lf 9371927869829187059758) (lf 97318524526737) (lf 97318524526737)) (node (lf 119311307415701) (lf 1022424877887946778) (lf 119311307415701) (lf 119311307415701)) (node (lf 14093884496544902529086) (lf 1044931880505704468) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 32437673631771) (lf 138547391594616) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416622761) (lf 14227767350) (lf 12416622761) (lf 12416622761)) (node (lf 6107619407) (lf 124809065988156) (lf 6107619407) (lf 6107619407)) (node (lf 3522863) (lf 6494001596149522546714) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1335435) (lf 3359091) (lf 127554489401382) (lf 1335435)) (node (lf 55528357404707) (lf 95668115193886) (lf 55528357404707) (lf 55528357404707)) (node (lf 963880284776317062) (lf 139646433427534) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906480301) (lf 1044936278015410188) (lf 15906480301) (lf 15906480301))) (node (node (lf 42334217805837) (lf 1135001673023848492) (lf 1044949476047454278) (lf 42334217805837)) (node (lf 26941055082509) (lf 954857685714108460) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843434573) (lf 1022405085873045518) (lf 62127843434573) (lf 62127843434573)) (node (lf 8121131061) (lf 1044936278149627918) (lf 8121131061) (lf 8121131061))) (node (node (lf 46732801187861) (lf 112159112331340) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959840787) (lf 918833285130797108) (lf 3959840787) (lf 3959840787)) (node (lf 48934106488855) (lf 1022435873407041568) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227913) (lf 1044942875622146068) (lf 3227913) (lf 3227913))) (node (node (lf 981886983751221386) (lf 11543085084) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 137451504222362) (lf 139646433263670) (lf 137451504222362) (lf 137451504222362)) (node (lf 13134604257418382426180) (lf 127558584139844) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3391803) (lf 990900780007997466) (lf 3391803) (lf 3391803)))) (node (node (node (lf 188423) (lf 3473789) (lf 127555160473648) (lf 188423)) (node (lf 56628540203047) (lf 116558836432926) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027399365) (lf 9372026969911710318676) (lf 14027399365) (lf 14027399365)) (node (lf 17114718383) (lf 5903624714399380570126) (lf 17114718383) (lf 17114718383))) (node (node (lf 81604190059559036492267526) (lf 95666437914670) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1062946280693907596) (lf 98967723868206) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1080978823225868432) (lf 1022408384810631188) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8523800663) (lf 675621311992741908) (lf 8523800663) (lf 8523800663))) (node (node (lf 84023517546408279848181766) (lf 981902375571374166) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 93091568025198314593337364) (lf 116560312827956) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 66526426882133) (lf 124805710331942) (lf 66526426882133) (lf 66526426882133)) (node (lf 3277077) (lf 6789140491931134230550) (lf 3277077) (lf 3277077))) (node (node (lf 18144022454295) (lf 98962757812252) (lf 18144022454295) (lf 18144022454295)) (node (lf 69823216705591) (lf 9298113878533520130106) (lf 69823216705591) (lf 69823216705591)) (node (lf 9076870067985174806694) (lf 639588116927201292) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342661) (lf 1044936279357587488) (lf 3342661) (lf 3342661)))) (node (node (node (lf 79791760605869320014184452) (lf 102263507337244) (lf 972878680487870520) (lf 79791760605869320014184452)) (node (lf 3825541159) (lf 1144001175227400222) (lf 3825541159) (lf 3825541159)) (node (lf 1679437) (lf 9372026973210245202010) (lf 1679437) (lf 1679437)) (node (lf 132506789224625) (lf 5903651735997144842254) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3288473613) (lf 1035926879402246196) (lf 3288473613) (lf 3288473613)) (node (lf 131403384938639) (lf 9297996778346138517550) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134419) (lf 1022407285433204758) (lf 14430134419) (lf 14430134419)) (node (lf 1007707) (lf 990879888884105236) (lf 1007707) (lf 1007707))) (node (node (lf 5972893717) (lf 983047) (lf 5972893717) (lf 5972893717)) (node (lf 31339772796967) (lf 9371981916323250487348) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733439131) (lf 138003474677808) (lf 121510733439131) (lf 121510733439131)) (node (lf 3326241) (lf 972859988790181910) (lf 3326241) (lf 3326241))) (node (node (lf 34636696838159) (lf 1080966172666970140) (lf 34636696838159) (lf 34636696838159)) (node (lf 4765294659) (lf 1144016568390189114) (lf 4765294659) (lf 4765294659)) (node (lf 811051) (lf 675616914080448524) (lf 811051) (lf 811051)) (node (lf 3211609) (lf 7969786163542802956324) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 548875) (lf 3539303) (lf 828753594928267302) (lf 548875)) (node (lf 10805829785) (lf 16912449564) (lf 10805829785) (lf 10805829785)) (node (lf 954873085387358340) (lf 981902372551442510) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7584194637) (lf 7674593209172499939340) (lf 7584194637) (lf 7584194637))) (node (node (lf 9597722763) (lf 810742499852582956) (lf 15571058748) (lf 9597722763)) (node (lf 11745468587) (lf 8043618180232095678508) (lf 11745468587) (lf 11745468587)) (node (lf 8707800064226900869260) (lf 1022401787203895308) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023603) (lf 7674593210272011567118) (lf 2023603) (lf 2023603))) (node (node (lf 10403094675) (lf 963872583899070522) (lf 10403094675) (lf 10403094675)) (node (lf 16174686383) (lf 11677925422) (lf 16174686383) (lf 16174686383)) (node (lf 134705007206549) (lf 124809334964250) (lf 134705007206549) (lf 134705007206549)) (node (lf 2089201) (lf 990893083023835156) (lf 2089201) (lf 2089201))) (node (node (lf 50031738740763) (lf 1144052852877934716) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638710399003) (lf 14362001462) (lf 34638710399003) (lf 34638710399003)) (node (lf 6107553823) (lf 15571116092) (lf 6107553823) (lf 6107553823)) (node (lf 3260721) (lf 792718200973688858) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1597603) (lf 3252619) (lf 828759092486406192) (lf 1597603)) (node (lf 88255274414891845003001860) (lf 98966650126366) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1035945575395639430) (lf 9298140914424935563348) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584211023) (lf 936825693676208140) (lf 7584211023) (lf 7584211023))) (node (node (lf 95117487743115) (lf 95666437537838) (lf 95117487743115) (lf 95117487743115)) (node (lf 90673421238059478307651596) (lf 126455380754476) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 62127843418129) (lf 124804099702798) (lf 62127843418129) (lf 62127843418129)) (node (lf 7852564565) (lf 120955809005582) (lf 7852564565) (lf 7852564565))) (node (node (lf 83418980840616371656237060) (lf 1089614) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12550824099) (lf 1035926877187260468) (lf 12550824099) (lf 12550824099)) (node (lf 135804250415303) (lf 1022408385884373028) (lf 135804250415303) (lf 135804250415303)) (node (lf 3195149) (lf 5903651740395191353366) (lf 3195149) (lf 3195149))) (node (node (lf 15944730714125) (lf 1144008871808172060) (lf 15944730714125) (lf 15944730714125)) (node (lf 33539064504349) (lf 139646433427510) (lf 33539064504349) (lf 33539064504349)) (node (lf 13208400242012121219142) (lf 127558584156230) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3522875) (lf 127558114033690) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1237127) (lf 3383707) (lf 127555160490032) (lf 1237127)) (node (lf 88859811120685952419553286) (lf 119857371365406) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15638077641) (lf 14362116182) (lf 15638077641) (lf 15638077641)) (node (lf 1657386792662171696) (lf 6789068429939049660430) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 96217938911371) (lf 1144009971790233646) (lf 96217938911371) (lf 96217938911371)) (node (lf 34637904994343) (lf 954858784151748654) (lf 34637904994343) (lf 34637904994343)) (node (lf 5704933443) (lf 81372115337236) (lf 5704933443) (lf 5704933443)) (node (lf 7986667575) (lf 5903651739295679725588) (lf 7986667575) (lf 7986667575))) (node (node (lf 118208171532435) (lf 14362402902) (lf 118208171532435) (lf 118208171532435)) (node (lf 99517816152213) (lf 119858847760436) (lf 99517816152213) (lf 99517816152213)) (node (lf 12691900403601495359512) (lf 1022435873809694758) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3211543) (lf 747680005676646422) (lf 3211543) (lf 3211543))) (node (node (lf 18144022421519) (lf 1135006070465789980) (lf 18144022421519) (lf 18144022421519)) (node (lf 34638307647519) (lf 9298140900131284402234) (lf 34638307647519) (lf 34638307647519)) (node (lf 131957033582760) (lf 990869992742436876) (lf 131957033582760) (lf 131957033582760)) (node (lf 3260743) (lf 127554086731808) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1646727) (lf 1105948) (lf 127558114279480) (lf 1646727)) (node (lf 11342766245) (lf 9371729710346070769708) (lf 11342766245) (lf 11342766245)) (node (lf 12249124497688531386436) (lf 16107044964) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 958563) (lf 693632411967373326) (lf 958563) (lf 958563))) (node (node (lf 5436219409) (lf 1144013270325116980) (lf 5436219409) (lf 5436219409)) (node (lf 1071953480082866318) (lf 954858784151945262) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 48933972369477) (lf 1022424877619511318) (lf 48933972369477) (lf 48933972369477)) (node (lf 2056411) (lf 738671706910261268) (lf 2056411) (lf 2056411))) (node (node (lf 10268893333) (lf 17046683653) (lf 10268893333) (lf 10268893333)) (node (lf 34638307680295) (lf 12482723894) (lf 34638307680295) (lf 34638307680295)) (node (lf 1126020867820175514) (lf 1022424879901212728) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3309861) (lf 936831191234363414) (lf 3309861) (lf 3309861))) (node (node (lf 88521357615255) (lf 13690830876) (lf 88521357615255) (lf 88521357615255)) (node (lf 14161600707) (lf 116561923440716) (lf 14161600707) (lf 14161600707)) (node (lf 1941731) (lf 693631312455745548) (lf 1941731) (lf 1941731)) (node (lf 3359067) (lf 828752495550857252) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138821) (lf 3457387) (lf 91263626346534) (lf 1138821)) (node (lf 11208532131) (lf 138546787581980) (lf 11208532131) (lf 11208532131)) (node (lf 56630151028807) (lf 1144034160575987790) (lf 56630151028807) (lf 56630151028807)) (node (lf 7315693613) (lf 792710504392294412) (lf 7315693613) (lf 7315693613))) (node (node (lf 10403045515) (lf 94566926106668) (lf 120960238354494) (lf 10403045515)) (node (lf 11745452195) (lf 9371783753541599313964) (lf 11745452195) (lf 11745452195)) (node (lf 5436465227) (lf 1022418279878557708) (lf 5436465227) (lf 5436465227)) (node (lf 1859795) (lf 6789194530728616263694) (lf 1859795) (lf 1859795))) (node (node (lf 12013723795) (lf 12482723847) (lf 12013723795) (lf 12013723795)) (node (lf 16174686377) (lf 8855473078959908634670) (lf 16174686377) (lf 16174686377)) (node (lf 9002984002601856041108) (lf 1022408385615937568) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3195139) (lf 936830091722719252) (lf 3195139) (lf 3195139))) (node (node (lf 120407194820747) (lf 86868129726492) (lf 120407194820747) (lf 120407194820747)) (node (lf 94905178124558541550665770) (lf 15435874358) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8523538463) (lf 14764761150) (lf 8523538463) (lf 8523538463)) (node (lf 3473717) (lf 990893083426488346) (lf 3473717) (lf 3473717)))) (node (node (node (lf 303109) (lf 3449251) (lf 990893084902883376) (lf 303109)) (node (lf 6641602578041397330052) (lf 10603642910) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5973286983) (lf 14228062292) (lf 5973286983) (lf 5973286983)) (node (lf 7449927727) (lf 120955674804236) (lf 7449927727) (lf 7449927727))) (node (node (lf 918813498284261508) (lf 918829990421299246) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 95119232770189) (lf 139649520484396) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396716465226405969936) (lf 1022431474152505358) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16443416757) (lf 972855590743687182) (lf 16443416757) (lf 16443416757))) (node (node (lf 954846693886673028) (lf 138547391594574) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 31339638579237) (lf 8855274923874838855732) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804116066455) (lf 936838889090973732) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162383) (lf 990876590483390486) (lf 3162383) (lf 3162383))) (node (node (lf 33537319477269) (lf 1144009971319816220) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723570860061) (lf 112162668904506) (lf 68723570860061) (lf 68723570860061)) (node (lf 135805324288199) (lf 120960775381080) (lf 135805324288199) (lf 135805324288199)) (node (lf 3309885) (lf 6494001599448057430048) (lf 3309885) (lf 3309885)))) (node (node (node (lf 139271) (lf 3506559) (lf 990906279042613296) (lf 139271)) (node (lf 783718705347707014) (lf 131951999451166) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5302214723) (lf 138552827412566) (lf 5302214723) (lf 5302214723)) (node (lf 16175194345) (lf 7674512145478718750734) (lf 16175194345) (lf 16175194345))) (node (node (lf 783713206245908614) (lf 837768495663366196) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 34637770711055) (lf 1035923578652377134) (lf 34637770711055) (lf 34637770711055)) (node (lf 5839151123) (lf 936830092997951508) (lf 5839151123) (lf 5839151123)) (node (lf 1693419988264583256) (lf 7674539170375017906196) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 963857191877664902) (lf 1106020) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 134702322458773) (lf 131953475846196) (lf 134702322458773) (lf 134702322458773)) (node (lf 977398781112287384) (lf 124806381404208) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3326231) (lf 792716001816215574) (lf 3326231) (lf 3326231))) (node (node (lf 2214846479) (lf 5234933788) (lf 2214846479) (lf 2214846479)) (node (lf 11732412989545260630046) (lf 12483231802) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 131957033337000) (lf 666609714691473420) (lf 131957033337000) (lf 131957033337000)) (node (lf 3490125) (lf 1044942876427452448) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1646725) (lf 8926461980) (lf 118753161887804) (lf 1646725)) (node (lf 11879653541) (lf 810742496161595436) (lf 11879653541) (lf 11879653541)) (node (lf 114912724082829) (lf 131956831289446) (lf 114912724082829) (lf 114912724082829)) (node (lf 811091) (lf 6125039686479826386958) (lf 811091) (lf 811091))) (node (node (lf 14026940559) (lf 1089590) (lf 14026940559) (lf 14026940559)) (node (lf 62125695688749) (lf 116559910174766) (lf 62125695688749) (lf 62125695688749)) (node (lf 12544308436063486623764) (lf 124809334931478) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 14020088513050675347516) (lf 6494001592850987663380) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10805780629) (lf 131950321729636) (lf 10805780629) (lf 10805780629)) (node (lf 93696104730988573316399126) (lf 1144016568389681206) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 139103053766869) (lf 138003474743352) (lf 139103053766869) (lf 139103053766869)) (node (lf 3260711) (lf 1044953870872805398) (lf 3260711) (lf 3260711))) (node (node (lf 720663361889681550) (lf 639004) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 55531042021443) (lf 9371927886321861476428) (lf 55531042021443) (lf 55531042021443)) (node (lf 1958115) (lf 720652910220017676) (lf 1958115) (lf 1958115)) (node (lf 3539291) (lf 90164114718756) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1138823) (lf 3408241) (lf 127554489384998) (lf 1138823)) (node (lf 12013854883) (lf 9371720695450234617886) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768226848774) (lf 983118) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16175177933) (lf 1044931879968833548) (lf 16175177933) (lf 16175177933))) (node (node (lf 13624369291) (lf 11543830572) (lf 7674737355146901635140) (lf 13624369291)) (node (lf 12550758539) (lf 9371864818334892130348) (lf 12550758539) (lf 12550758539)) (node (lf 5302214727) (lf 1022431474018287628) (lf 5302214727) (lf 5302214727)) (node (lf 2007157) (lf 990888684574605326) (lf 2007157) (lf 2007157))) (node (node (lf 7748434236364146507923) (lf 102263507845178) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 1135002771931463726) (lf 3691421747) (lf 3691421747)) (node (lf 48934106587207) (lf 124805307678752) (lf 48934106587207) (lf 48934106587207)) (node (lf 3547567) (lf 882786895388983316) (lf 3547567) (lf 3547567))) (node (node (lf 837756402512576650) (lf 810742494416699420) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 94905178124557991190806554) (lf 17046683702) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 843875) (lf 1022425980218163268) (lf 843875) (lf 843875)) (node (lf 3178809) (lf 127553684078618) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1351813) (lf 3375485) (lf 891809487940714544) (lf 1351813)) (node (lf 810742502202318980) (lf 112160789856286) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 13490512069) (lf 1080980466318475348) (lf 13490512069) (lf 13490512069)) (node (lf 16175194343) (lf 1044949472155140108) (lf 16175194343) (lf 16175194343))) (node (node (lf 1171471) (lf 11677319173) (lf 1171471) (lf 1171471)) (node (lf 130303739076749) (lf 9298239971626505338924) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912656949392) (lf 127558583697422) (lf 114912656949392) (lf 114912656949392)) (node (lf 8121147495) (lf 7674728318260832927758) (lf 8121147495) (lf 8121147495))) (node (node (lf 47832447049751) (lf 14227767303) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339638464533) (lf 12080234548) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076770979996205891734) (lf 127558583877668) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326223) (lf 720658407912374294) (lf 3326223) (lf 3326223))) (node (node (lf 10478020867438799962132) (lf 98961281417244) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 68723570745373) (lf 116560715481146) (lf 68723570745373) (lf 68723570745373)) (node (lf 135805189808295) (lf 5903597691702104670220) (lf 135805189808295) (lf 135805189808295)) (node (lf 3547567) (lf 990888685782564896) (lf 3547567) (lf 3547567)))) (node (node (node (lf 598033) (lf 95666571690012) (lf 936849882932019256) (lf 598033)) (node (lf 1035923583015338118) (lf 1035914782559731742) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698520779) (lf 131956025983066) (lf 14698520779) (lf 14698520779)) (node (lf 16175177937) (lf 6124994650483552600078) (lf 16175177937) (lf 16175177937))) (node (node (lf 2214731791) (lf 954862085975212084) (lf 2214731791) (lf 2214731791)) (node (lf 97318524510351) (lf 1144009971319881774) (lf 97318524510351) (lf 97318524510351)) (node (lf 14295916739) (lf 124809334915092) (lf 14295916739) (lf 14295916739)) (node (lf 1693419988264353848) (lf 6789122476433113088020) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 3825410071) (lf 16107044871) (lf 3825410071) (lf 3825410071)) (node (lf 9002839869819446395028) (lf 1035926877187637300) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311240331416) (lf 1022431476434206768) (lf 119311240331416) (lf 119311240331416)) (node (lf 3178785) (lf 1044936278686498838) (lf 3178785) (lf 3178785))) (node (node (lf 2080595991) (lf 131948911968284) (lf 2080595991) (lf 2080595991)) (node (lf 1515681) (lf 1080966173204283450) (lf 1515681) (lf 1515681)) (node (lf 892971) (lf 990873291277369356) (lf 892971) (lf 892971)) (node (lf 3342673) (lf 747687702123823140) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1384601) (lf 810734803405406238) (lf 120959432949820) (lf 1384601)) (node (lf 15637815465) (lf 810742498980167724) (lf 15637815465) (lf 15637815465)) (node (lf 114912724033677) (lf 16107110512) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023669) (lf 7674566188674247294990) (lf 2023669) (lf 2023669))) (node (node (lf 14027071633) (lf 8926462006) (lf 14027071633) (lf 14027071633)) (node (lf 11216124826914795094032) (lf 9298113871936450363438) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 121510599237829) (lf 1022407285701640218) (lf 121510599237829) (lf 121510599237829)) (node (lf 16980549853) (lf 792714902304587796) (lf 16980549853) (lf 16980549853))) (node (node (lf 14563942553) (lf 1144040758115811430) (lf 14563942553) (lf 14563942553)) (node (lf 66524279136281) (lf 1144026463994478646) (lf 66524279136281) (lf 66524279136281)) (node (lf 121510666338508) (lf 124807857881148) (lf 121510666338508) (lf 121510666338508)) (node (lf 3522861) (lf 7674566195271317061658) (lf 3522861) (lf 3522861))) (node (node (lf 87971601760398) (lf 116556286296092) (lf 87971601760398) (lf 87971601760398)) (node (lf 55531042086981) (lf 13691191372) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859787) (lf 1044923083875680268) (lf 1859787) (lf 1859787)) (node (lf 3391845) (lf 127554355167268) (lf 3391845) (lf 3391845)))))))
set_option maxRecDepth 524288 in
private def p35677 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26c06951ef809a01441764bcf8dce1ba45e742ad8c2e08ac15651ed80a614ea8f5cc210b26315a8f4c4db0a2d479e610858d18c5479671b8f23036a3f4a8f1c44308920fc28f0c01f004206823d2c6e30f49477e1e583c31209476e2cf86370d9a476a8eec6a90516475e1e591d6a3b7091c2d851d9862a0b2a8ebc63b0e0f1b8c38342d98f060b62860c6e32181475635486130def1b8c37b51d3862a0a4c1624fdf9fda3d241b68fde8efb20943be5125835e33f237cc6e30df142fe14590be8e0f1bdc89287069bef43746fb81af1ef543760d481b51bdd1e9686e87a48a5714ac34e51d186661a728e7c6e905160f0c1cb4803868a1e5e40188250f2d47361318d52a39718fc2e151c9904a200a8cdc6330b5d1c9e417872700cd12d625a919b00cd471e1918b9ea33b019c8ce822ca38b200441b8844a38705cc04251c18a6207fa8dfc7e50e9b20ec3a64829908620a433e51bd840e46ae8d587508fcf1f9c3a1c83d0e8546ee54183b1152d46e63b1820c8e7b1e443fc873ca36f041c0a151b5a36a308c2c38c58a36b16242c68c10a36730542c98c4aa36305d40a851a396ea468c5d8479b906e1e6a415c837105619f23f4c82f0fd146be3af873790761cda8d6c7e9235720bc3b151a9901a1eaa8d3c3c317611f6e3ed872f907a1cba8d2c3c723470f2c56e51a181fe02123f0c7e109ed467e4aa8957010946763b587248e53019c39487eaa3371c9c41787dca3330134179519781ee02120d2c1810109068e0d280250345465618c83170109464e14483b507354646184851b8c820bba289c5130d0a146a8c7c3ef07d214428c6c331065e453a8c0c6cf23010a36144828d0459462e08080848fa71ba40c687d28f5f1efc3d75189860a0baa8c3c30505dd2036412880ca25f1ba41e3912e909b1ba419183c5072d1c1e42687a50dca1c1c33a8396a30b435c41f51318b3e44c28c1c0f501a5460609f8376a2ff10642d7517d8d0e0cbc2888407006142c62258084a15f117c26e85750ae10ea637890af075242c4197833122a945ee3b291798e52019a857c6f10c0e0a7414f90ae8f4320bc3d047a38ff21e8a8bbc5bb0ba5205e40b85eaa2a3190417548418de21a6c197833122a215ca38dc71b108145d62538650a2e71bc414c83a6a2e30a64304516f8d0e1a6c28a516d8de20a6432383a30d1e1c2a3f7c84f0fdd45ae378829f033a0ea28b4c07d0102084a865c6f12195459e08a8158a2cb1c1438951638d6614522acc37905ea0f8a2aac555010215628b0c4df09c200c289ac6f10e150eae37883aa8f0344943c04f4f827e0f3c1238f4e8a831bc489a453b8a821a3429d515f8c761b9436483d10e0d1bd637286f522bb1e1c8adc6e50d8a18cc383515984fe174a2d9c59f0b6520462d085a504b11c8639088110bd51bf637e91578bd620fc42788108fe3210c3f8515588ca45428a9c09f033645462318030a29f118422e8030a29b00b40d0514b8c4a0b0a8a4c80b10a5451e2d185a500611f5641287d4a28b18442538453014e11c28a1c64f22832104421881ea27f42d440e51338c2244cc3278781109e207289ec62721fd44ee31691398dca1c1a89bc21f04bd44d60cc90ba8f0f4494426471f8e3e1e1a3c1c783101720dc4055133850e0bdc16c4813902617aa898c4190b6544be1918396a25b0a2c191839ea2571834894c6e30de9173e26e85cea24f1fbc892c84f107d1e164128784a247095c322825aa243014412b864521c11ca640d8728a23f0fa42144363807e09bc10b823a86b30d6434383628413058c0848129041244763a1883d0ec1446e271856ca233044c088869ca22f0ca41d151158d1e444e34d8538a1e716ec22290f2a223085c11c510f86b209ec2e9510d86ba1adc207510580a64412885c5a308194426138826f05853f5e7eb84391fb5441e69184351a4944161f68426a20708741505101887e110424550ff8de20a4c30450f380a243ca87ec05104e6021287dc10f026943e61368382a1ef043c0bc8134a1eb0a3c31390e588be1822000c269001a0004152822d21ca0be2879c25b005e10aa878c441098943be0298445010943b62d086ed0da21a72875c10f06a204d2874c0b5016e189c16150e7889e198c2ea40b5807602d2872c78b0ed720f43b550e184de4382871c3db20754386028821704b5437e028827104b91f2641d87c8a1bb1c84860c83f0df91f4e1ce867b0ac51c7611583b90e391b1e35586e50d8e132c2edc5db0dfa20fc39087a5104e0e5c2f3867c8bb7176c2ef867d072e20ac41b87a88ef70664868471d87fe1abc053859d0b56200438e877b0fa643042f48472a1b7064c0cb8030a1b3138c377857308c610a286bc84f0f49130e37283230d920e7c8618706897b12f403e84c2a1ab114c23850ada15a15ca869d0711c5211b483a50d18de20a4c1d350c18c3a4302867c625058d42f62ce86b10c2e42f2866c32906c1432e1d283a70d0e17d438150c98dd6188c22f87030d0a15c2863c3b90456049c77650c58d5a186c1dd86f6a18721443d3c8430f4d430605382b0a17f0c841cb50bd845616aa3ecc73710761f6285dc4e30ae5204e4218812a1730c8c1ce50b7865e096a85ac84f109942ce3598702a16315c434d83a8a15f15c4856c4e909d600c22e7c5770ad517362e680830b9d) (ReplayFast.packedGroup 6 0xa3c30452af84560d1255cc6130c362ae2956c32923fe445a955c6d50d394aa630c8bfc85fb1e3c17e52a78c8e1c2a952c61b22512c5e31d8b16a4771ab491d52a382de0542950d14923b54a7e36a85c2a53b167c366882aa5370ca41d250e98c7a43a294cc29f074d4a5e14c9116a52b0ef435686f885b7031431e82daa5271ecc3a28128a52305648b3811707494a3e396883ea2f745ec102528d8e4e1ce28c0c32323014a2e041807f0abd4a261f48516a50f181c163528586460e62941c17502ad2da607c848e966f2cdc5b483af17c12cde1de83b7166d4a06139825ca4ff01ec03f8212a4fb091c80b527b80fa103293cc4db0a2949de35b835ca4eb101c288527380f2131a938c187073149be194835ca4db1b4c385526ba4421c2a934c17102a1499e3a18722a4cb01e42af45dd8bba44a2931c4dd215e15d40ce90d8a4c30a4c1d1525f86521a7292ec6130d5244a292dc293222d496614e829f22c1495e04980b4a4ab08cc1615253804e0cca928c851249f1c6c894524d89ba14423c3c7870ded492e32285c0a4930fa421352478dee46141cc52458c861b4422184510b81490e32186d10b8e170413a85d6a483136c288523f82a2009406c523d84ea095a91dc3bd0ded48e620087bd00cd48de41d86d7246b1f3c418523386f20d6a918c09701a148be38d8832a45b114c37e522b822a48a60b98150a44f06042af52258d461b62911c2810ba948862fe83a6a43f0bbc178829704b51e463c88724a43b05e409a521b85320e8a90cc09701b1485e88c8134a42b1c94909c79105fd443630a910ca423186c37b520f828a48363a68718a40b025c069430d822a067a185c30d061602128fbc57523b313742b551d38c3244a28dbc28b076e1bdc8cdd1850735464e07f82128dfb1b8c14583b70df945fe2bd840e8ba309fc2e8517d86260c440425133822a0542896c7250f220c02888c4e30ad544361ff85a6a1d703d406b50e9850e205286ec5470dad4366198917ca17f010488645db8dc6176a85cc04d24091f4e22a87d2a15b0bdc899420983520822427c6ef2159210e01f9110907b00ec874483b8d9645fa41bc05321b1130e1e384c2906b167c8fb482f836e4372416c6e9217d209e02391b6904b167c8cd48238c42476240dc62123a50a3601b828c90331ba48c94817878644b2403c17921d50e6e374839a8b4f16742d34129806a04a22d7c59f0b5d08be01b822e845b00dc116440180721002056c033015902a601980a8815700cc0554145808e05120a1c0470285051e02381468283011c0a0412d806a04b2063c045018d032602280c8819b011406640cb808a032a125c04904950936024824c84930124124412f806a04ba127c049049d04ae01a812a8fff1ba485c441d8096107220dc04b0835107e025841e8ff7210c3ff472d909e1cb23e7c84f100d1f1640d87c48eef206c3bb476d90361db2399c81b0e651e3e40d878e8e77206c39d47cd90361f3a00ac82f00291f0e41787c28eeb20bc3ba4751905e1d423a2c82f0e891efe41787cc8f3b1efc3ce477f8f7e1dfa3aec7bf0eb91f5e3fd87d68eb71fec3ad4815904a205a400c82510451fe641b88348f2b20dc3ca47e3906e1f8a3e3c83710011ef63de87c68fdb1ef43f647df8f7a1f7a3e8c7bd0fa11ede3fc87b68f231fe43c847798ff21de23b7c7f90edd1c5e41e87168f6320f43d8471590761c523dcc83b0f711dce41d87728cfb20b433e472d904e19f22f5c8190bd51cae40a85ea80cf1cb403347258e56019a391c72500cd1c663918066802b1c6400a47178e2e0052905c62b0b63167c2d843978dd20e5a1cfc6e9073d0e663748398873b1ba41ce46fb8dc61bea2b1c6e70ac516a62ce85a88b5716742d5471d8c3a1c728f8c04d23e1478e2d191e2a363013c8d85183809a460a8e5c5a1239546461479190a26f014489b512184de4482891c051224542ce37590b2a23f014c88f514b8526452a8b3c04f22cd42ee37790baa2371bbc88d51178de2445a904c26f222143de01e90f6a1e709d487950fb807a43ea903c28121cd095e028825684b3014412c425b80a2096a12fc05104bd10ae029842a885f014c217442980a610a2213c053084d10b6029842c8e171bb4385425d80a2097211cc03f047142de02890b68adf1bbc2b7456d8dde15b22b9c6ef0ae515ae377856a8ae31bbc2b845cf8dde173a864c579219102ee01d80ba816f00ec05b42238b4a088a1f8c5a307e104e601e8138826f00f409b4135807a04d206ac04d01a9036602680d88b8f16842e34153809e054a0aac04f02a90566027815882af013c0ab40d7809a035a068c04d01a1034e02680d2817300ec05c40bd807602f20a8c04f02a104ee01e813a8b8b16842e245c38b42170a2e0c5a10b8108de01f8236847f00fc11f423b807e08ea11ec03f04791036020840c88170104205441180821042207c041081d104e020841287471bc41d143a58de20e921d3c6f1074d431637190c48e071bac38151f5809a47d25e7c6e3179d42be37790ae90230144408510b8082442a38ac7150029481606880990137026c30452038856168c1f7869ca4031a7408f91faa3ff180414f829d0d3a47f627284e7006147ee30085ff0142451a8fcd009205e0db47ab51f78c6616c28fac0f723e147ce87082c4a3e3)) (q (ReplayFast.packedGroup 6 0x5cca2fc68b0d2e16842d184290a7d51762d085a504b5516e2f48562a8b31694a2bc27b0475219669084f51a4d21862d184ff081d217e43088650109217642e885f0109515623e9453888e1032a19c03d2865514669f8ce1067e35e298ec44d2639513e0bc813aa89b111c07e847f098d512e38b878aa89332840da8cdea6b703f49ad541d8e4e50723c8c79105f151160c0808504fa5112a23c36305d5511613c82c4a88703f425f54418b26290aa1fc1970326451aa1ec599182150ee3458697009e014c2a1894f0b2624c2a1cc279047550de429915aa3671c148da91b2a86b346c68a833f198550ce0878091228d50c628192e0a85f0404262542d8c5a1af489c542b8b122f228bbc44522ed1ca6394854ca8531c943d190f8a84f17b42fa82eea84b1f343f5533182ea4cc2a11c10d026950860ba85310886156a8bbc27522ed16fe2df825a8a6b14d429b869ca83f1d0c094541d8ec6082aa0dc27304b55066086816f02a9505e10b8236a82b03ec05a541385ae4022a08c27104fe1712a07c23b06c609ec2e1540d865e0a741d1540b82ee04d2a04c5c7247a1702931c1510a8205527c2d263215d3bb67c28e03035e3bb2931c57524c5501e31382c8a80b067494c5263803a0ca434d868724c6101c28c940382f643eaa00c6a30b4d2da607f8b68a7ff187c25c8403091d4ff633483e2a7f703cc91853f995e2166451353f7809e013410053f5833221049f9c19927e20eaa420c69b10814fc6303829d053e213a9f7c6c922714fb636a92aca7d7168436a92c0a7d3145c2428514a583136c960483b8b3e20ea9f3c1e71cf54f960b88152a24f449c2b153e3a2524f8691786d6a7bf16bc36b84150a8a14e245ac6d1116948de317859f246d4f760b98156a7b71f3c41f53d9908e200432648418ae6119442053d789c614e29eac71b0ded46e639391b8a7a715040cc860707554f462bd90b2a79f02441d353cd83320e929e5c577216521663d7885922714f2622f90baa78f4e742d453c5827e3d829e1c73101514f069ce86d6a77f1b5c91a85aea77b44e42f18396a7771e543fc882b068e13c436d53b98db24ede3fc8820a76b47243fa433986721cb29d9c31f0e594ec642486faa75f0bd432753938c5a1af49c99138a75b0b0c1648313016d4eae22f846308194ea620383f0a467215442991c90ff216a436c822524654e9e347835aa74b183437d5397a72e21529d1c329219a0d6c0bc8136a7431fec40f5307a60e214a9cfc5a90db24e763fd8832a57f472495f539b85960b1c119829500614e661db86faa72f200432753958d5a0ec437b52ad8de24ab29c9d13f0c991e768ed8247101e1e741bb5391805600940a592f6a71f44649b9538d85ae09229c5c0df039208129c4c155270f046408b869c8fa3106c3e8873e8f7f038c05587310f7e126c20d5385852e4e0e12a93818c8a0baa9bfc50326e54df627a8107025912562f685fb091d123624a85f309194dee244847b0c114de6197829d07554dde1c193758f461d223dec43307ce04ac3de8400a6e705dc09b537181ca00cc0b1812f0e8e1ccc8bc800301554dbe3a68773028209240e282cd01a14db601980e90e314dae2db852f08554da60728033008e041c391874326c94d9e2fa860709214d960da812aa6c704240d4812aa6c311442e947578fa21d5a468c4f507ce100245ac6430e1522c646888b5078e22c29afc5d526bb01fc2ae535b8902131a9acc0fd09894d5e0a08011049147de22f91f6a6ab19fc3468514a6a717b42fd8490a563189c95847bd8f7a1d2a9a8c17f0ab94d3e041807b09894d3608a91b0a28718348a1534b8be6181c1615349870e0f8a9a3c6250d6a1c0a241c477090618229a2c167020e149c0a25343865a0e2a9a0c11b0d394cfe0168426a67b041c095533b843608ea99cc5310ab90d3e1a7813486af09ec015911906ae08ea99bc26f04ad4cd628381368e6b018c02f8065045a1dbc3a48735266704a400580a8a597018c02f800d00224b2a998c53102a94cbe2db85d2a65b043c09b52cb81524b2c095532b821206bc0955329812202da993c09d03414c9603c84bea5af04a496b8142a6470fa420753218cc6131298fc503026d4c76262931b80f2157298cc505081d4c5e04780f101a54c563398679262744e4861d0c3072d4c46049930f81fa02da986c2770475450e8a19128a61709e411c50b1808242c2984c4e30a794c1e3fc86d8a60b176489c53038e5a20c2980c3230bb54bfe8e285a6a5fb02340645051887a10e482849c189ea270297dc035007200dc7784e55806a00e472a52f98d7e1a8436c88391066203438d85af0bb21bda97bd1fd0a794526362915b2292209297ac68f0d3614f2979c11f00614bc63fc8852a5df085411652ed857208e2975cce1068234fa974c6ff0d66103c24552e7808200ec24752e5877e4b8e30d86faa5c305ec09d52df86620eaa96ec0f901794b6e0b88156a5b303cc06b52d78e861d3a96ac795068d4b4e0938346a5a31a8437c52cf877e4b363559210a5971ccc3a352c985320eaa239c45508e547fe8ff83a28fb71f6c05652c78c321bea962c11502a54b0e14382daa5831adc34e52bf844a16a295ec4510bad4aee11586b10b514ae618f882a905b0ec441652b78d7e20aa95ac28f058d4ace14782eea563) (q (ReplayFast.packedGroup 6 0x3c404780d09a9f0cd419e942319c121ce0b485a10216071c102875f0e9a05041b690e11aa521963d9948d116250a45a287b3291a35e418888728f6f1ecca4688b1168a189430082c9058e09dc6b1917f1a0a06ac64c47b38c02189443287b3059209dc16347b38c4a1804432910900fe01ec03685a30d061c0c3d9948d11622d14a4b868b0bee1a5c2d082a30de602449949433228e15ec24081150abe4a4c13b866b19c210a429f87b728f206dc6a78d6aa52701fc0368601292e45f416148658b46189434187030f66442ca4688b104062d1434c85a52526013c029806900d6526499494810af60d742af823b10c952660358021003e189434187030c021a642d282c904760d7409b857729230e8c0d352938c4a2d146b6948d11621804a4b86f329324a4c6c781b7292152663128b450d0652344588601292e1a642d282a3059208ec19a835d021e451c04394991b1e526e0dc8ca2a92f00fc01d82c88f6752344588b450c4a1a0c30086990b4a0a8c379806f00ee020c3d98d6d292e4a4c164823b066a0d740879147010e52666c786f307821ed43998ca301ca02a2949c2a305720244a199147020a363ca488d7902c6331494983c0a92f363c0dc81b719465246a198ce09adb180434c85a50d060b1c16194331ad91ecea4688b10f6650a66c7917f835a344a3d9c083291a2d143d98d639af221cea4688b1168a0a8c37986990c020eac2d28d8f1a2621cc11d8d3f067626ec1c78d9c90e7363c34c85a50d060cd41ad83c125da1ed4651873301ca21a604580a88f671a6430083ab0862020ca4688b1168a189434187030b42169415186f30586358c11d83351af205a46c78da71ad2344c01c826d01d60f043d987b50f421c9c3c7838521f2011c434887305f21afc191838f0f3922c62d0917f11624564a1488b09a07169498648b18c4a1a0c38188b122fe523c34c8b4506ba17dc30085a5058e0b0ca2c823b06c601ec03f855f27a24ca405b808f05da340aa47c17b0a06157a8bfc6250d061c0c4588b450c021a642d2807d0102020c8bf948f058e0b0c05b823b004a4c7c1ae548f88a250a28bfc8b108a2020c3128683168a180434c85a522fe0d7411d82c328530f84696517f8c4a1a0c38188b10af61554221868b0d2e52542a1510ba2fe10326b6c35d047522c631286830e062d144588d630e220f84a494d638c021a642d285a30d060b1c16184851382442c1ae8083047522c65a286250d0617dc34b86010b421694388870d0b9a52441f082c7058603e445893d10a2e4ca405b8177004a023c09a92b3046a0964681cd790d3218041d18d8f1ad236746a98d13059e0da4a4b48b18d3218041d1862505860b1c2d085cd168a1a0c38185a51a060d7411d8363010609849ad88b11af216842e68ce11a9f16842e6833d1b1d22c62d085cd1b7652142d085cd1af218042fb82eb0b4217340b68da71ad236746a98db508760b3c45883691ac5340e3128601058e03e401d82c3168a1a0c38185a10b4a523ca4a8177290251cc9b983350042009412d8085016e10c42408cfb0c0217dc175947d0d320e8c6a794291ad635546a18d6d1a060b3c1b89497871e2b32a14c161008e51f46d38d691aa6525c6da4d6381de50a26a7c0471ae636c46d18d4f1ac6057ca4bc0ef00720db4a1454918b421c44a48549582de043409b54938b4252462e68d2c998b5244666833b1989524619e833f1a65523e03f823502752d165a2948d8b421c442e6548b890202daa44c039006e34d28cec2152339521ea4381b7035a3302a43cccd03523412a40c10f265215ec09b4b4587be1c445a24c9f81ca03b464f53338e4e1c8c3988bc58e864cca5a2c6250c022f141ee82c293831434242841090cb219467086830d320d846c786970d06145c0db8da71b764bac4e048658d2e1a0c28b868b0a7e1a641b08d1d1986348c68a8ce510ca349c293834116892f1631286830e062f14a4084810979521601a803919a5520630083dd058d2f161ee8bc4a8f315544fd8a01141a151c6dd5461a8c232640da8ccca8c306dca404bc5a8720d4419a8279178a16842d282a304b61bcc69687b7a8fa36d46a98ce10092058c01a80ed1b5e51e421a87b70e49347e00f8069016d302634586970a72330c6928d231a4e21946044bc58c4a1a0c38186011a3e2f141ee82c3288b0d44a1c4d1f80a618042d085a3088210ac9ad82c9058e00fc13c8101288a51840424bc58b4216942d184290106096c312860107ba0b1c2d085a3085210fc221842f0d061c0c5e280b10122347aa3dc049008a32a268fc6970d06145c2ff90bb0afd2f162d085a3085218042fb82eb28fa1a5c2218683087e145c217851d086201dc029868b228e14f408a947b178a330c68b8d1f10ca34641678af6978b36d46708dbb01da00d40b187290e4e13d45e287631a0e33440e58206a907023c06a5481837232329dbd3b70c9d51fe6da843d1b7551f66b482651aa551e6a3c8d8ea8f701246a95479836e0f02a3bc18128eb110c2af53938ea6050a668cd210352341a616c60b2725302624c852318112f1666884f51b2127fe4ff8c2d031a2f12a39c177027551c63ad87aca8df050c8df854ca8db043c09c542382de508aa35c737018d50e62d29438a8d3122ca33c025016d51960ae8142a8c702dc0128134a8c3) (ReplayFast.packedGroup 6 0x150c2aa474b80ca16fc19692768b7f00ac032902f04d63f8c130823a80cb411c0108019005600942df916104c2355c6ac874b1dfe019481f84452a2a40241318fe304764cbc1a5474b826254b2032c4b31eae09843a583352a42410c29382610b7e13b42598f5700ca018402e952120860e2c0be91ad1f791d2e2df84ed09663d5c032806104c20414096874b0fda538c81e93432086149c2a65343889635640c093432a3554ae9f585d2a9c716fc2598f5704c23564a9b90430302546c2289343aa42174c9a193ea8b7f538c77f90472a560cd42df903f09663d5c01694bf207a54dc82181812a7311442af54e3a08e54ac19682610056355c6ac811306aa538c34e90090b7316e412d55378a4e0194030937d09ea1f9aa9ac1f1262d54ce98b92b2841b08345e28760aa631214822552f804a02d2a95c5bf2a5554b60bc838aaa5712cc7ab903f04c25484821806100ba0414012838b00f205e40be8eff1f7a548c3af874d295e549e0e281c92a2d54860c0838aaa2b16ec12d533f8a3a109a2dfd5210b7e3bfc99f95148b7f09840158d571ab205e488c838b29c616fc804533fa8ee410c99f851d09663d5c032806100ba00b482394bf207a13d48d6d1ad2a454cfe2598f5700c2017413095230ec21d0c99f8081087e0e2c81e833526f95486a3b82612a420e2c0409527267d54a612b9008aa4f1a1433f84b30a7954969028e98aa47083410581b529e63852a90c6850cfe355c6ac834b1fc6098c8049177208d54060d79500aa3f1114215551b8302544e228855caa0f06bc70a80f9283f121405b50e3830211442ad44b384c212cc817817321c5210e07c80b68967043477f81151f1a01841308105005600b46ab8d5904ce09ac8048fe3208e096c2dd85b9207e4e1c1b186b7297e40f4259808102ea05c48218fbd09ea06a43de84672a0d12ce82382610056099c804825b0b7640fc016826b1fc6355c6ac85b9270e0d8c35b94bf207a0f9c19a85ad021a3bfc0328061020a12cc82184f5025a1d043e48523083912ce016826b1fc6411c6ab8d5904c200ac133900904b616e49c383630d6e52fc81e810d10860a8c2dd903f1dfe04547c684510ab612cca0f950f83523ef2a0fc2610a3a507c81790e3a1c60e2aa0fc10d1dfe01940308261020a00ac133826b20123f8c823825b0b7616b481f83e706c6107419a941f0f955436094911d040912ce0108019010a175c3ed80f301fe192c70a8e992082126c25950e382e6411ca868335021a3bfc08a8f8d0232098408280210032355c6ac90e32012098c7f1834b0daa055ca879513010a08447de50e3866a043477f81151f1a018402e810521c63ef40d481290e861d8410281cb2075438e130802b2246095c19a802521c6546c0f9951d81e6034aa8dc2cd021a3bfc08a8f8d00c2017408280251d324acc0f08dd10e721d1409481af1c2a546607c80b4aa1b411c19a810d1dfe01940308261020a0094a8685d2aa2f034c74c551587be3ef2a89c06100ba06a409487430ec254460e68204aa1f01940308105004a543603e8445089e1144225903f2082410c81e84f5025a1d1c3e288d108ce11b4a85c0b71c29542608c802b069608eaa83c167005a5414082812b0e861d8402e820c8393073c0e48f57022a3e32a82c4ed09ea102c81e550387d210fc20545578892155aa80c08b015553fe1ef902ea9fb10d420d51bd82ba071c8de8142a9f711b482284ff207953e63d18754a58b07bc96254f78886109aa7ac761041953ce0e281cf29e34c5c74c54ef822a0552a76c08f01e202daa75c27b21dd53a60868154a9cf13742b654e5889a1572a71c26704c640bc1a88fe2a9c3024441e54df821e4c7aa6ec01900420212a6dc21b0665536600b801f0109535e88c813686970d4c1a5869c978b1cbc5e254d582ca0cf487c9375a6ea04baa69c44d01fe12faa68c48509fe102aa67c04b07ce48e2a66c34b0475532e14085d2a993074ca32536382c64d8aa63c11d09ba069aa62c093012a1822a61c035041a1d843b187430e4e001409554c1893a075c06454bf8896103aa5ec2d7018d505e1379416a977126c06454b983b64bf23c7c0350f1d52de01a8167087a1e3aa5ac1f3262d4cd60879334815b022423680aca96703c405a54b189b6150a3edc03b01f20212259c43901c611b404487db09650b8e22684c685bf0b7c17186088f8310c403e87c111a2119c05b54af8a4e050aa56c109067e04a2432c26710c952ae22585d6a35b46b42a654a98e4a529e3d183828fcf1f9c2a654a584d60dac1c154a38052035298fc17b263d08be1318215045d5076075941ca943131425f949f8c3e124aa4ec09905be0352a4cc207223a04aa924c43f2491520601c843b22f151e6223847d0a1a102a6e8c08d018d20be4178dd1035a375a9c5c6b504754d6e2938cfa8ff716a43fd8808a527025c8a34d4f8c02353a662ccc51a6235ac1a08cc8a39b037c65b517f88624d6c3db4d4f8592340c1634b458a065252458c33d02ca04a2439c15b020e0502432c36907051ede6d384391b691ed68e68d3e8f670d0497747b18cca17323c7d1790e8e04aa1e0c6250c020a8c3798b45116252343d987b710ca0b0ca148d7902d2363c6b48d1304da03ac4398cfb1a9e0f043da87b10f1e1d8417c938b040a0b3465f81c51ac7)))) (q (q (ReplayFast.packedGroup 6 0x1a7481e852f0872533c81f505181fe410406d815b008e00d40328105087a45e43a3812d067e53fa165ceff015a052420f8f570f7a3854822815b008e3f8c01a8065020a00ac0bf817d208640bc1ac833f025a1d1c3b682cb045a4bbc00990090186545481f40c3886e030a165c065014a029c8bc9481087a40f4820847d16790b0616085f505951ef60ad8fe300ca0414012802100561f6c07c80b502fa20f4151902f051e0cfc09687470eda4bbca9444b3883e3d5c0ad8065004a00840d78e15208a1f6c07c80b5016e1204a83817f02fa0a8c2339041207a410c8179051067e4df43a3876d0f8a08b40098400883f008408a8f8d035206bc7de8e1502e21f6a0a4c07d086211142278451089640fc8209043207a059c20e8f57022a0524a878f8c883b11448218167089640f4222903f07ce113c820843100fa0414012852709661f243a694fd07f352bc24d841c829300d40328025022a3e340d78e15296a02dc74c8467221d02b677f803500ca009401080ad1eae04547c683f902923ef40b890bf0f7a107c0d78e15208a1f6c07c94b5016e1204a8384451d32119c820903d207e443e07194ce8f7b05c401684ed297e40f427a95392085107e77f80ad1eae42fc2dc81491f7a05c41fc8065020a00940108019083e1e3c81e80db010a43bc227903f20821ef407484672a1542fe6ab8d5902ce0594821902f2a121d2e299951a8b7300ac887441f815a3d5c0a48fbd02e20fe477f8065020a00846ab8d590b7242c481f80db00961e3a0a4c3f9015a3d5c08a8f8d02323bfc032802b005a06a40a4903d089652fc206874b09da08ec23383350d6e4dc49f48e1482933bfc0568f57022a3e340d4816307f201940828021003200ac85f841f2082113c04281750292410c27a910f0f1e039406f94f11c29443e0258049207e5454804441fa17e0fe40568f57022a3e3477f80ed221e410c0ba8451083d443e07681a902c60194082802509ea1e3ca4c8045083942fe77f80ad1eae04547c681a902c60fe4082807d00f2036c85f9041083e410c27a81cd2931107e77f80ad1eae04547c681a902c60fe40328105083e13b43c7855d009614c481f441f815a3d5c6ab8d5907f2045c77f803500ca00aca10855b207e1474299804b2a121c6411d910f09321f242d6841ea17f036c03c807d022a3e340d4816300ca041407b8e99008a1e3c27685bb89ea157c82143f9815a3d5c0168d571ab210c485f903f0b7240f421d904306a714c421340ad9dfe01940828025003200b46ab8d59027a056c1a9903f088a16e481e80ad087610e4821904101823ef493b90ef0302538c3aa877907f23a6421480d50b5a16ec166900923f2093a1fcc15b0876410c00c81050872410422280c11f7a49dc87794e30e9e355c6ac83f91c2a1114015802d085216d425f8239056e120a1fcc08907f149de0e984392082017c0ad80f701fa3a6470a81b501120fe43b0820687f306d402f872f0e8602ac1fc9364818305fc07f94dc815b35646ab8353207e16e481e84451dfe056c023803500ca0084015802d01824dac93b807901b61c64393874d0e6254949a28fbd0fb603fc0798e1520823a6405682a3047154960128021003200ac6ab8d592a3647f41a5838aa4ef11140ad8047006a019400c802b21de060481794e30eaa1d4c3d1917924ee08ec19a8382a9c705fc7de8181268b041409e81d32992050428e90f323f103060609042a65f01e41c547c180f21f6c07f8e1508da4102060cd591aae0d4c81f85b9207a111477f815b008e04f401a8065020a00ac11d8335065a4df43a087470e9a1dcc8bc80db0f82443c1ae85ad0b761a1480491f9023e050412781c5018254923e0c02b047611140168d571ab2174c2db834b09ce109a2dcc445004a008400c802b005a52fc8b0823b065a1adc997869c86a73bfc0ad8047006a0194082802500420064015802d217e0d4c82185b9207a112ca5f840d09da458411d83350d6e04b428a93e90e8e11f470a91790b7f03a482045b982b600d401583e70b72030e293804700ca041401287410e8e1f243a69179083652bc06d80c3083b0714a8b4353a17e16fc77f815b008e00d4032802b1aae3564228874b207a0f9c93b87190f9208ec3e0832d06a6443c2d6841d268714742aa52778042006406d80850302439e817836b207542fe21b843320861d2c81e45bf9dfe056c01a85bf20861d2c81e8529217d438e2409044a17f0f9c228804700ca04140108019028a42fc3a985ad22f2036c042817f1f7a03b48739040a17f05143ab841c86a70cb422880250042006401590e306a6174c8fe92aa8f830cb42288d590d6e0d74a95951a8e971144015802d297e08ec1969343217d16fe0ad8105005600b49a2874f0e8616fc81e94bf09da08ec19a812c8b7f4d143a7874302b616e63a5937c8967056c0238065004a113c2259041207a4db43e08e1480cb00ac13084b31eae0194817826b1fc6411c2df844508a2112c81f9043207a16e477f95370e970cd411d45b980ca40bc823826b1fc6099c80482610056355c6ac85b88b7f0194817904704d63f8c133900904c200ac6ab8d590b7e16e62dc83568b7f1d2c2df51ad82fe1f6a3a5c02d00ca40bc823874b297e40f477f8267201212cc7ab8335065a0d74887867f0d0a16ec81f95372086) (ReplayFast.packedGroup 6 0x3ef4076810d1eae05740878f8d038e011c032810524ee1c643a684b3028640fc28e94af208605eca89527780c600ac0168039006e40f47f194bf026208ea259c445020a018c0878f8d021a3d5c1fc8fbd005a05740e384b28ab710c421a9047207e355c6ac8439087a40f49a1904287f3018c0898111004200b46ab8d5902ee49dc82083f929ba1f6c70a855b087210f421a9047207a410c81f9343a6324dac34e455b821e3e340868f5701e63a640ed808b0066036c02380650ab640fca5d8739208a1c9c0b0948f2085156e0878f8d021a3d5c0ed8033008e0194082802d2622410c0b0855aa623523c82243f987f2410c228904687f30fe481f8445208d0fe6031810d1eae058403e92772082043c7c68105004a0fe43a694af261f07140ed951687f30fe481e810d1eae0584218807d008e0194012936d0f810fe60868f570a4e0584218807d020a00941f3930f0f921d341fc841aa61f0f9c01c810d1eae149c0b0804700ca041438c936d01c6385474c9317038a1264a57875729f949de03181770042006407f8085089e411a031c063208d489e07994dca21f012c8dc45bf8a4640fa165c4ed09ea40f4822843f2a060b2c23e85bf1c2942fe23e904491a3209c0e281e92a2d1f1623f80b68f8338543dfd41f20891d2e0e282128b73385487180b68ab71c64259c74d04974cfc0a141c98c9612f2061c1c5018505260da8e15208a049607e948a818700940e48e9901ee034a056c49d0191018e77f802100c602b40b181671f7a107c82140ad80c616e409280ad1fc63bfc01a8065020a008400c80c32086114420f8fbd029202142ae80db01e203f428e8e992082072412588271eae04542988f8d207e023421a928d2975092e3a78743025613b42af4149820a05d40c08f57205e0cfc09487490f4612ca061c0630b72049477f8065020a006401680c102561d043a387730f8a030c0a484672a6240f421d948111a2100481f8013088a43bc8bb85d3201216b4125824d059a156c7de80df29063a622adc17102fa47e20a4ceff024a16e4031802d0182519c061c065020a036c07e94b72081030627684f5207a411422584850815018e77f81250b7238540a480c300c6410c0b387bf020a04ac33f8065005a03043a5855b0f1e10dc3dec427207d156ea6e904302ce039406e8fbd1d3205c42ad87bd207d1efe03281050862113c2df878e8e97147470a8149024a041477f80c300c6410c0b3812b0e821d3434386850cfe0304a6e814b1eae047c0a181450a7e071401592052a2a3a648fc81c902fa3ef2060c10502ce04ac3a385b900ca00b406d94b72902410481e85d709761032031c5b900ca04140108019005a114498c903d00c63d5c0ad812b0e821d343a580850aba036c28e878f0872410406094c91f791d2e0ad806502fe538c7de903f08664da2031c4510b7201940828021003205d404280db00c61e3c2199339207d018e08a8f8d01160064228802102ea0214031816302ca3ef481780c10f8203cca8d90411d321474298903f07ce1efa061ceff1aae3564061815b02ce05947ab9043205e1d2c9c340c39c2a05240928eff020a008400c802d0256030c06d80e501d203747de90411d32113c0608085208605c43de903f083a156a3decf570e821d340828025295e0714069455b804200640169391084d030e70a8149024a041477f85b9015a3f8c032802d0f1e10c406184670f7a10ec2ad47bd9dfe02b47f181251c2a052406184670b720414032878f086204ac3a0874d005a410c3de903d081613fc82247bd886204140168d571ab210cc21c903f20824dac06093871f7a3d5c9a294c90a3a546a1fdc46708620fec2adc40d2079030e2dc810500ca1e3c218812b0e921e8c3a38733004200640168d571ab202ac007808b01123e3474c8115023a046c7ab869d0186410c9b5903f086a410407b8085030240bc19f84b3a94a40ea061c10500ca1e3c218812b006a00b4061903f083b16dc21441499dfe00b42768149208613d4a5f903c829313b409280ad1fc63bfc822845102923d5c0ba855e8293056c2288035020a41447de80e5029204a419f9227205d0526023845100ca041401687410e8e1d348bc814929c640fc2198435207a410423e840a829341447de855b0a3a5322092c0ad1dfe05242768125096638540d78f8d022a3d5c20e87bd208641460bf855e8f7b1074276802d09ea103c81e44b3804a008407c80b7083e410c27a95312079107e22891ac824b0494276803500ca0414012802d1f7a06a40da8f8d1c2a411408a87bd1eae011c20e94f30596410ca68903d083e410421c91790ea64d0ca32441f81fa1204988883c859713d4a828485207905260568fe31dfe00940a4841f1eae0b2c7de81a9036a3e3470a9045023a046c25990430f7a414421e843b208240f423e930ea0a3056c023803500ca45e43b295228f7b036c076932909024102259cfbd29e6056c023803500ca0414012802d29a240f4259903f08661ef405b807901b645e43a9855d0a3a51923dec43308ce1204a6780ed208112ce6ab8d5902b60414016936b0d3a14042af94e303021d3c8178743067e04b2165ceff0292107c7ab815b015a3f8c01a80651aae35642598f8d023a046c3de8e15208a0b2ca6e80db01fe410482890430abe157428094fb09fe)) (q (ReplayFast.packedGroup 6 0x15ec38945b9909e066c01845ad82e246822d5c6f124bd11be229846e8b1748ec18f928e8ab7168c2d086970d1614e4205c44108510fee1fd8a4d148a161c52843fb87f6304c2c78c4c87f716542c58c1685e301f498d42e985e217f417443f98b3e18ac39043e788be188c2b586850e050d4e88b86b50bea1c0a165c28f060a509c163424f818a394a02fc05f091509361da89e48497211c8e485aa845f168c207414981e6481208cc30f0a35033607c80c3812202d2060c60d2729019614584c280c747ac644405f8c4e02d4246401982b64cf2009c019010601fc009851d0816004c2df80130a3a0932009c14900c63d5c0868eff00320414009903f00be411c13d828101863f8c8179043067e01943f3812c80cb0064823827520120124009903f0186410c02f814900c63d5c0868eff006a04547c6808300ca00b416580c12a0a1c8c70a84670e5e540205cc02d06a5017e823802d00c63d5c08c81170ab6410402f8149021a3bfc08a8f8d003201ec0328105004a09d413d828120123f8c817833f0186410c127812d0e8e1ccc3b692ef045e0a8c1fd95010876385481e847f0171030e0318f57003201fc04193388027018c7ab801900fe020c0168d571ab2004c21b8433208640f498c855d0a664e1a009c0190186012c00c807b004a004c74c80d30292018c7ab810d1dfe00d408a8f8d00ca07140f98fbd035241148bd8fbd003201ec01280ed01ca2344820401380c63d5c08a8f8d011a0f9c0e2903b09420b5c12580cd00261f421f3c4a100c63d5c0258149021a3bfc01a80650496004c20d87c90e32037c7de927f0031092e025814900c63d5c0868eff006a04547c6801900f6019401285ad08360f9c823903d04f60a047f1902f049645e439287470ede52b41fc81af1c29092e00c807b004a038c06e824a8b5b018c7ab81151f1a02340258149021a3bfc01a801900f6019408280250f961f2438b871907ce038c06e903d049741043e28e148293018c7ab810d1dfe00640b28149205d018e03180190106147403f824b08171574821424d803200b40418426823b04749a0424b80c6147400c8083005a149c3de411381121f02031c40b0496410c0b080631f7a006408281130286071493f41138eaa1de4089801900ca40ec1b5904704ea09ec33190091fc6085412685ad0b99093e00c8083005a13d4a8290bf2079092e082824b205e057c00c807b00c63ef403f8213038a050c3a9873b0eaa1e8c3bc85b91d3204f40418065005a1d3c77f903b06d60e0c19f8fe304de40249c682d7001a033412784a10b751d3e00c807b00fe084c08782008b73092c817815f00c63ef400c807f00f6020c0828213038a07c40a18f8d0e9e1d0c2af84ed0b724c4477f45b98226006403d8025265616e2468d48b1c291f0606e80aa8b7716b4214903e82274104089815f081740bc125c01902930a048234113808e006403d8065020a009401681491dfe043c08881131f1a156c20585bb02861d4c3a6824b26da1f0481e45bb803201ec012930e89670adc30440c381864022205c0e31d3203a470a801900f6009405a9483051e20f413d90468293006403d808300ca0414016840b01d2038c70a8e99262e520c0e282cd028640ec3aa87530ef21f340a4900906e2093c12485ad002610a481f849929f9102e023801900f60094468874f0ea61d0c032824b207a0064082802d208e09ec1408fe3205e0cfca5f84ed02590fe619f92ef054602d20a4c019018709d48234063808e006403d8065004a00b40ae80631f1a047408d810f1dfe00d4061904101da156c8bc87532a4e209a061c0631f1a043c77f815d020a0094061814928ca1d3c3a1812b09da102c1fc903c881713b400c807f010616ea1fcc019010600b485f840a80c7018c82083f901ca12cc70a47bf842a09223b2c483016d12ce00c807b0106438c25f43f980c64104023815d020a071ca3287530e9e1d0c00c808300ca00b41fc903d007245e4219903f208e10a42e5934e87f3411400c8083005a11f4a3c840b1dfe13b49b14063808e057408281c728ca1d4c03180ed2379092e01c843922f1018e00c807b00ca009401681a903563bfc70a90450222044c3df80b7207a120401c904101da156c8bc401980ca04140168063021e04347c68f57008e0fe47de81c702ba12cc82087651d32037c1259043003203f470a8033267e40fc29494650ea645e4219934520794cfe1fc8fbd00c6043c7c684b32082092c821801901fa38540d5936b0eca3a640868f57020a00b499f80df2379092e9b583f91f7a1d9474c80df09664104031810d1eae05740878f8d038e011c0328105005a4da481f904528f240f4a40875304954da61fc8fbd0eca3a6406f8063021a3d5c0ae810f1f1a071c0238065020a52bc3a9948126d240f29b5c3f91f7a1d9474c80df09664104031810d1eae05740878f8d038e011c032810508821134223903f208640f4a5794810ea51d96259904101ee1d9470a90e329d91d96031810d1eae0fe47de815d021e3e340e380e503561d941034019804200640bd844d01091d969b4903d0072018c0868f5707f23ef40ae804700ca1d8c3b28727290210c4821817b29b94da6259904100c600b49a2d479208912ce2599046a687110c0425277811a52ea259c02d00c60444089855b07f2) (q (ReplayFast.packedGroup 6 0x567e2ff869c8bb70c8c35585daa2ab0cac8aa559d8e4a1a722edc4cb0bb54ebe12a93aeab37049c791559983320e9aacbc453102948b630c863d24590fe631e8814872b1fbc30686e32abe11641ca83f88bb71b3c2ed5595831a557aac9c6d709de4cf2ac8d0d70fde13340c685e88b8f014402985c6ab1f181c162477784921ddc3a9558d8c56193a980c6c32601562e42286f8a7771b0c18f93baab13085c12c45b18c561afc2d855878da64f5a8d7c0c9235e081aac2c6bf0db11b2e2cf86caab07446409c51d1805a00bc8e8446f894e11baac0c6af23924432abfc46508c61c94018823306b555f61fc881caaf7138c34e55798c6a1c8286ec6a521b917a62b185e9073554963529524aad318bcab4557787fe4cf2abac013035206d47c68e152ae702440d35571804a04da86ec6c121b955be08e81a6aadb020403f85d6aad71844115939f0b5219d44015569894e19329d0c62f0c160ffc253933d27421932a27d061289e3c6aa82c28f2a0a53fcab3d12105851b2e365882aa76f182c9db94aaa9830caca6055658c861b442e144f78a8e13daab1c2851029558637487f30fee20ac3d785e7073d4eee35293baaabf133422c8562aabb3a0c0f48f44a9830a44a60555b8be6181c1645559807e00ec1605557805200b40cf50e58c3e439295cc6c32571472e36a91caaaab4cac0fe42af814e187415755539e023e3c0d78e16aaa33c6c71981b51f99553e30e8814aa9b39ec0f48f3caa9706ec7e64e819d0207a47a1554983a6075c73055479d8607a47234de39b7e07a46f1417982f24cb2aa2c29306520eaa8bac62f22e948d61239234aa870eac2fe86070e161a342b94f059e0a3e4c0d78e1c890f11e42438608aa831334a9f539f8c164e7a6f0c1b703723782a9fc4550ac554f6a6280b6aa774eb404882c8aa6f182c99e9531a742193aa96c0fb017954ae2f685fb09150fae1f58410aa53112420753b58d5e182c26683ff08aa169c9da8562aa4f18c4327514d80524532a92c6c10a8e1b6aa91cf0f1f2e06bc712551b80a6109401855178bf615caa8ac0fd01851f3e3e7881caa1f4814174550b82ea054aa84c255006152eea5d856aaa0f027c0488490aa0b0b1ca7682e8aa0313342b154ff858e53b495954fd809e01340ff54fb85d6460c17952358d7e18ac2d892350db153ce37384cd10511f4e9f88841075517ae22a85eb102a1ebc3fa87d2a9e3024405d52bf8d46182c9cb942d05ea215495f82c2a7470ca49d1810f219a4c2c1ae53a386524e8c11c807f04f204dc1ae53a78cfe4e9a92ac29124a9538e1bc86d8a75f19149d782eaa9a304340a953dda7ba055c0b7835ca99f184c35485a8a99b117c2b751558d360cb48aa8572a2d70ca48b5819b09c6451c2d5456d8ada15bc27594c388ca00c2274c4e908c615aaa60c233044552ee34b8608909b1bdc8c2884ca96f1884a59c29305854c1e983942c85b3091c16c91daa72f18b43059397285952be320828f061218841758363058552b614786210c1152ae358948aa61b189ca03930d058d529e013802b03415296372863b05160f2c40a87ab0fea0e7c33d8562a7734ee4327539d8c2e1ac4a45939d2575527605383b91c054f3e05d8093279d1fee30587fb23b54bc61e8948b0eff4bc4a1642ad87760a1c17b90c5055a1dfc42547878f0e44e2416d395230a20b2a4cc321075e49c2a45c37b29071b0c36c548182c6530a8ffc6f123fd436634d90d8a56b183495a528f8c1a4a3aa3cc68724c151ae13594a6a857058ca4c54258866533a6b6c5ef1ad948de3659236a5d3188c974520380a6480a42cc6c910b112c621e84b0a80350ac5e5539180e64e42951c10d25454ffe1409360a6bf11449af479d8d9a1e7298ac5e1262942b631890ac841300d4104530f86464c3a965c64325954fbe31693ee949b10dc52645ad809e16b21f3c57907cd4f460b294aca4ef038c93b538d82c252ba3d9c2630f654d960b19364a6fb1afc9124d5982ea35629b8c27b18254db60bf94e4a6d709e4a66533582f64cd29b4c27b29554d161409520a683112c20652ef84c64bba99fc45d27fd4cf630594009a9f17bc6a7483b8c6a20ea976c27725d92ae63068ab8906b1b1441a482782b6209a412c6c51049205e3748816900f00f4403533981c20bfc99bd46b0f114cae04794b2a64705dc996531b887e4c8a98cc0f1290521862248860a623188c9e85121842e448288fc43f223d482601f920890b30f1c42c912ea61f0a241e38396a5971b44a0452b5a4a24fba392c32d0e494a3e3c393eea4bf0c2495a523b876e27ea8decc2b0b1a302a8d0c7111869438e40685b0a17f1c3c61d503f8bb2177c989503da07a30e43098c30a07b1c4461a860b1861069613e81a4a01309dc11b4fbd84fe175a6acc53302a90d560bc813b06aa535a6abc43d01de1c62626c0fd0179304e22585d294a3148c52694250a99293629184990835291636a85c491a300ac0aa47e781ea0354a4e809a85cf0a6c173809a8fa312740f480ca8963127425847c38c4219aa200c0390f861c9c00484008f9703ec06147c981ea48c23e2c0dd01121274a6087d909611cd696587348f8303f424093288f7b17b42fe82c28ef303dc06a476f813e0274304474f81fa1f12392c32b00611c5e10b93368b7f03dc25f45bb897a) (ReplayFast.packedGroup 6 0xa245888ab5061e190417590e1058547ae19186a509da47ac50883b72c0620fc86b8399260b0614927d0bb2236117c2c251eb86461b0c35291eb076e585cb0151eb872228248ad965910a10e4645a871307222e7464486c323d62e74276924f180216146cb8c210c7244e442a88512c8a1e9c55a8621062a58fc40b92cdaa0a2c42927c63f0b421bbc22f90e5050a178426186c78c7230822f0c18521750e4638986a509da58542aa85e113ba2e3c5cf83b72c06151c36086c7107e42d486b83912c211786b0a85e12137284462c83b70bb5178636184ed2c2a155435285e10b0a426c92785470c7230422f0c323259a1b0cb0a85a10d4a592c92795e10bc218ec98284cb16015856352961513ba2e7cb0186bd107e42d489c86391705585631f85a10dde1a9427686c30646585450883b72c0620fc86b839707320a140c290e50b0a446ab0ac323249e176431c912913ee20fc1db9614a49f44e4b2e88510bbe493ab2ed13910b221441db96598e36578a871cbd90d4a438cb2e8bd32cb2437638790dd17a9597645a90e32cb72f245ed95b78b262eea871cb6f0d862f6435295b717a6596438795ab24da58145718629108e091c871565997b22f6c37a861317a156de45a8bdb2b6e20fc85a91390c722eea86ec60d17921a9486e9653a49e20ca95ac62d256959063529640ac9713b42aa86a51552592cb2956578dd2308c589965585165872b29cab71552132c9825651a1c20baab26c847108a20343fc9649116a2e5ab24c6a50c5643742d786d7171e10542a29586ab2313b42aa859f1b2a151c628545b979e1a9427685811b2e5924b2684cd2b221b0c41587a90fe62114b28945b17b24c14b02870f17b5516e0c6945aaca3283c98296052c9f1c3c508545ba8b60e7ab26c4ed0b02318c5e58a05076e41e2b24c6a52c9a564419195d50e1e5922ac8cb9d13ba56445b7564d97960c8c5c8564b8a8e3652966c289076a4b348c28396a7834f0499e56498d4a0c8c5ec8bd50c1a44a442287f92c965614b24564b8d4a0c8c5ea860d2252211c40683670b62592645a8bd2ac8f51b409c83310749591637482892a9d590e22f85792221553e229954eac83132c2a38d95105558fe0c2911aa9ff1a9488647838c8243d4a7f42dd8f060b72b1ec2470b6158ee0cc884127a54c163718829105621444229304ac734ecc41f5637a3fa546c29f95390b8158d63b781a6a6071a942659302ac6702444214797847a431a1a4c22b25761e5c1a4563187aa44e2af3c6232bcd58be1d783b314f54c4e1e5863b05164c4ab16c193006158ae3b7819e8fc31a9426585470e5a1f82b14c7112c4f1c3464143378c1618b442a8337100229ec56382f70c9d0cde30586bd0d4a0cdab12c2f7272d0cde42a88532b2647243fc85a9066e1b62ac9c59d0d7a1b94352885510a647243fc95931055588e93685fb222158860eb8ea8ac3f316452e85951845587631e84530e410fe622c83f887230e4483b561b8bfa0b1ab0cc62105890e4e319859f101a0e4c40a849f10494c169829128a98713a4a61856aac2f20fcb0ad0b521ae4ef2b09d1290df2186c53d83bd134d584689c85e30735583e31082c6aaf3167cabc51d7876a0a2430d91d6ac1b16245255591876e5642b05c18d142117763f8871b0bba54028cdd19b0df158263528b5518a2049c27b54778a7a51dc2a1560786420a2c1ce5605a25258143068bd4ac0b44a437c860d076e282ab01c3b70df1580622f91109b0b1a9426585470d8236144154559ab0a156432752cd876a4b32affc4a7211157f63058814abf71a94a92958518a157e61e4882cabef09c418d4ab9957244a2904c68324120d6a16dc2f705b557d66008c21094e3202af7d5ef167957ce10d869cabe3181c2318465292e00c2af7cb57094e2cfaaf6c0bb29e202542b855a18332446aa81c6d30d3953464f783ff140d1c766018c7514221c745ae5071ab4242ea278d0771af613b434e831d0cfa13bc27890711e26540ca4a853e9c8300fc01e83608feb05bca684473830a55043fa87d529e213b430e80a72bda390427a8472abdb51b4a788ddeabd71a3c3854327a7762112192c327064a1c543b4822cab231be4ac8883eabd3165c62554ff861253faaf3c5790e0519f6372867ca88318ec89c543da87a165ca20543da87a292aaf2c62d0c1a1e1aaf1ca0f24ba281aaf0c6ef0c8243d2aefc7a92bbd19f698a867d10561ebcaefc85327794c562f39314abbb02fc16e55dba9e62142aebd5d72bb616642c88c14abb731942c78c22abb307fc0fd809701a943a622c90e8abaf2974527858d148545c63209170abab2f2c5ed95d38b1a2eeaae8d1e7191152b632094acab9f11242af55cb8abe572aae6c6850a85572e29e853b09ca10a2ae4c9712b8f2544ae2c58d125d570e376864722e157060ce819b228d56fe376864721e956f65ad92b91739550e0cc9542a26b1b4c89a52e780ee010401d807129424b9aaddd12924ba56e630c8bf8ab6f2f6492e8bd0ab6b13343f8871b2a82158c2ee8c00aadf1dbcab74ded837637b2ad9d51b281156c640685b0a7671b0c9d955af8c861702981c6c126064372ad6d07120ee104e2248412ab571b4c95355a98da614e227bc4cb09ed569e22f8490ab4b167c31a845910294ade2cf92b6ab47531405d55a1a2aa))))) (q (q (q (ReplayFast.packedGroup 6 0x13b43868c751422308c9d08c032bce1ad45ae837b075e049ca27439187ce0e44b13824287cf4ebc1f387158e2a2e42a2dca05286f16344fb53af893e0c8c9d783c7285a564c428862d07ce1af41c886a518b653cc2f384c3031a4c0a9d7c39107ce317c278c58d18390f9e27883e71729426e84d8b8ea62b0cac8aa842521b54aae27192aa92af129c5c143e789e20e445cc824307ce255c5be53018d0a15aa4abd3a1170513c6278849f12ae0ebc1e3832307224c0a4abc37b078e0c8c35e86e92bbe4c549dd44f1893e0f1c19183910486178435a84f12bce255c42a8851239220343d3930322b64c14980959318da476c987c6250cfa2c22980cc6f29fe2ff28adc3b3261d255ea16915b18ed17865ab930116a513c624f83c706461af41c886e904861bac27686b52bce13c49828625260619f42f085551b2a255ca16959310a65904627495786461af43748c53161a1f84145863b262606c426145e18b420f1c19186d509c61a74195832d275e50b4ac9885112ae2c243d395f1051617841cf53af92c22c34af8828b0c761784261467d860a5412278c2430d6a579c24f8289078e0c8c35e839104861bac3529303076619f442c84c9099618b462986d509e14c165589301155913c61e384ed05120ecc42c84f10c5a15146378bfd07fe56b2981ca0b140e4c06ac9942ca3e70a2442c515d848e1ea43cd83728e3b1c7455b50f58b122aa2871c4cd0996312a6cac4ed0aaa16746ca8547189d36de0a6820f2bb13616015819e893f090c386849e89a3129c5dd44cf8d86202c3fc85b106d21b6224fcbbb093e2f2c2c68bda893f2f6c26782432c862eec5db871117aa4e845e84395aba62f2a1c9c59917750e4638882438d4a090c1c8839309a2127c5ce8b910e1e2e643069129107e22d45cb83951705127e121839109a21ba419183c3093e2c44ad58c5722ba22d4268449f84860e446c284d1072622d424f95ab09da155419186c30dd21a94871884521ea132c2a3882b0b0236da24fc6a5093d361638784d187261344390cb91173e1c562c68b8289a30e4c35286c3078e32246328715099a0c8c3748845107e20ac3f785e52c1654021c9c6a5072613446c28b9d171e1b043878b992c9a1c826c2c4d107261ba41918d8518ae22d48aecc7b0b3e4c0a6c2c8b50dd20c8c38784ed0aaa438c42290dd076e361487ac8450ff2211c4068c5118a616c41b495faa1c71ba4352960321bb50dc2cf8a0889a30e4c2688b8f173e426e2c98b828e43580c4ee44d187260f1c6448c59078e1a942688715ac062842268c4cb078e0c8c36186e90d4a2114415859d18e90e4e1c98b9d078e0f0c64495ab16210e4e35283932b5649b438786290c86127c5cc8ad3172e18348949143108e0b3cad8449f87862c34585860d2252211c422880d0ff21c821c9c6a509da0e4c84d88f711f22e7c5cc86bd07960f34306862d15a628dc8948847101a200424f8b970b5e193424c8b82893f191424f84d1084a1c5284dc3930d4a13b41e283c7078629746418b130c1a44a44238845101a20043fc909b0e4231f284dc97512e219142688425184618bc24f8715a1b6493a1c9c6a509da426c47b88f9173e0f2c1e68ad3146e0c3c3208715172e167c319924f13ba0614a1f83b72c06211c41f90d707262df42c29111170617cc303964505de0bac54494ed23e50e4e1e58ad30c821bbc37490e521ea0a14544839d0c360e4c5c1509b878a0f1c1e18a5d162613b44b889750e2a190418786ef0d4a493c9828a11287e0edcb01883f21ae1ffc142828921ca0bbc1758ab729da4384b0c4715861e1c521c8cbd907222dbc35290dd2b5649b43878ae30c862f545e98d578c1a44a44a6d3db23b50e465ed8391099f56dc5e4439197b657545b7824307a22b8c1e98a3b17b2245435284ed07222f54b02860d0c5a211c422880d10021fe49278193032e133c5e98721ab0a0da42d844cf8c8a1344a8d849f852e4eba1c8cbd904862dbc1e98a3b07a22b8c48a89190d4a13b4187871517a6127c5db91d3108e47241c8449f8c66167c5b783d115c6190418783d314761bbc371891512321a9422f90bb287e133caf090e50df22a441428847107e186c390880d129a127c5dd494d8c662dbc36185ae8e2b190427185a109a2109438a85850ad6446c30384650326542417547158c821bbc22f90e52176027414b962c89a31b5427185430a7217040a69538899f27941df8a910c425784a824391a9fe2f42122d4ed0589090e871945b0d4a0e4484d870f22ba56441218b9d13ba2e3cb0185470d824f82121c6e9064650dc121930318ad090e19186c30d4a0edcb0185db2602211c422883f129a25246298c5109a2133c40688010ff2435c306862b0b62193c32695fb0dae0e64121824506fe062c38a8d56a86f4c0c500515d89c656ac93685fb0ae606148ae8b9d13ba2e64569860d236d45768ae8c7b162247ae40b91a923b545761919605107e435c1cc8817076e26ca84dc3910dd21a94276915d0d860c8c8f585552136322462b943718f5426e84d83230d861ba43529611076e176c81f86f518a15846276855514022824a1bd641286d45765ce89dd173e2e5c8ae9602a3d71c4c1c891eb191231ec8ad88552392584460094ff18e5584663d915b10a21e9c319845f0c3e17842618817050a) (ReplayFast.packedGroup 6 0x4acc1b18337a62e0b0216dc6a506e6090c06c870d05b613b4b2385810e3a584c41f8845281a0cdc871879306de1e140c283268f0b13b42aa87ef0ff21b8c06c86c30d4a54042f288b525721cb412f95fb16920d9c2a3902c86df1b8c5a7836f15551c7655a8b5b141e049c1dc8f1a866f0364369824324d60dcc06c82db0f261c3c0c2833686cb17f438542db8486036416d8327874e0e942fe95ea85b7090c0cc879306ca13b41b99647281a0364386823d1b2a1c7436186a50dc6584c1938847108a1e143fc86d906f629ec5178287079e0b6a3c9c24322da036238ecab516b6283c8638c728bc317f489a437381b2090c88b85fd06520e94a0684ed0e1619fc9d143658e1e036219bc0d90d4a1b8c45a8ab9108e211441f880d0ff21fbc19b84cd2a02179495c8ac7068f476c5aa4337969e52ac62d40d9848613b41b283371b122d741a390d128f206145089647024e17845898c2306e63194a02877b14ba0364127c3cf049d0dce18f86c30d4a0dcc41994ab18e90d1e19b8d8916ba0c7c1bd897512e2090c1b286a509da2adc5089647024e0ee46678f13068e332c3c993b3099a132c6328c592c7629741e78b1324361a1caf3871c967b01e418d43379b120d9419b862504861c44a3c870324c20c748688293281a13b42f08b3d0afe54ec0cc936b047609dc93f83e2967b061436186a52bce2cf46cb83e722e32c0c2c68af09b2f1a94428959306e6316a59ecb0d18be0f9c1b988508bc3498419890d1052650349d783052bce4c348a580b106c64dac0d082e903e20f8a19bc3651b120cda1b9c7f1099a158c2f294f285b72b1c51782db167d0cde121871109da591c1b98243281a08f46ca8337158e29b49ce8b08866f1b0c1e883e7066e281c5a98d9715590dce121940d047a1c44276917324360614a368687063a36542f092cf07a645c40cc8373167a2ab49da8a98967b1a9459e9541276a1fcc5038b530f2a049c1bd83b9068d2cf659e939d17f14b3eaf383730b1a2cfc60c939d15411786121921b063a13b48b9946d260617849828d97824e0ee47894d9596ae2ac450590c718dd36261218365281a13b4239c6b524b60ca49d183a486e7316c5a7939d15550dbe1dd90c51b1258e21b2c373099a1b9c2b086c304861a9427684731912365c2c08a111b2a496c55b940d077e4b3c83c8d89108a20ac1b2836f20c240741c382569b2f11cc12192971b2917761bd831f077a4b4a239c3730bba11cc2b084ed0b02133437386c30d4a51dc19383d107ce365c429885125721c6ca7f547796b62c44639831f07ce1674aed447386e6090c14c85dd0e260c3c320950505de0baca76836310361584276858104861a948b9921b030a025c347869b066256d40d0883303ea07c41f1837928ee54942aa90f5140211cc5f8550586e6158412195c90532190418791ef0c3e486ca68d18d27f117761b986c304861a9494b8329074a06142b095d10b1a1774578885107cd4eee4229294a5ab0cc40cd83a4a4c718b431c8c1c82fb05f4109517194a628749ce8a2ea16f03147545077809e01340fb4d958d4a32245088b5d06f60c7c94a8127077a4b5442243eb87160f8a1c8c55f0a7d0dce36182430d4a13b485b83eb0aaa0dcc1c88c8918ea316450886e30b3a184c26585472252162c4228b5d0ff220ac92d952506ca2adc1df907687230e4437286c30d4a0c9c1e883e71b2a214c428871b2bc6541462b84cb2b790e461218329074a0664a1e437387d61c4c1219297061e0e441b994af0e390e4630f845f22e10dce372824305320c3c32082eb04824a5c36186f10d4a13b48b9921b033251b418e869921ca16141b988450722578cadd812718ae33743f043738d861e6c3fc926306f654941b983d31495498e5a48597145d42de361824318c6319462d8a050b3a4974422883f0a8242d45a783e721234a5c58143eb84861a9427683eb191225c463a8a110b3a184c8948847108a20342a08b5d252e496c194911716265034a0283a50bfa476c0cd93a318fa19fcad945418dc60dec1de93ba87d71c4c2a0824309da161437286c30d4a42dc931832722220f441f3860707d621441d390910e3651b4a68959b0721498e27685850486138c88b86070ad542dea02940d2b4245cc14c921b061e19048f782eb05de066c347920500f601c403c90b722a6498cb1b45418a821c4a8b8c6f1053219048f782eb22e216942d0869904b60eac03a95c08a83117c30f86e50d86090c352854127f20c9c1f3885310a21fe438d95e32a0a522c5ad5505a52a53fe92e8b52864f26cc5888b09158e54142ce837b077a0c9a9fcc6f124361a648b8454184865014a06845f0a821b0c276929724b60ca488b83a50bfa066c9d1867f27f20f9c42a8851101a1c6caf195772b6653fc92e92cf155955de4b59509a4ba2552a82cb1124ba2c22a7fd1db18f50f9e1e8944087232d6c8e98b3c8487090c1f38391289f1c345cf514598ee314c8a28b56a7430dec91a449f8ff2538a1c8c3e7048620141c884cd093e0c8c36183e70dd2090c352859d10561fcc3868a112b2a308a8a2c1270b3e1f82402c70d18e90e461f3824307221c3463243918722127c1f382430e1a31d4508859d0c164e842bc8c032aee1ff440287d72cae4ebc55b914518454ebe312867ca7430e4424f83e70486)) (q (ReplayFast.packedGroup 6 0x8c7c2510d80d64e4238ec6ef0e391abe357910ca4cb185c95d421b84364daa919c6a32465162e356858aa1c70c1487151db80f6175a401c617257608ac40151cf8c4a42ca8d4d5d901ea07fa8d0c3af07662a0a8bac771235258f28aec32322ba1dc28adc44d097d451636895ae94570f141e18a2a8fe71fcc3fb882b0f5e179c1ce50d5875a2b026dbc21d04bd316e1e2839e985b08d41614bf380fa49924fed1850ee1253619183c524e11fb61e18aca85bb091c16e91da8f07253492e47718646473a363c10725ad185630791748bbf0fa420644f18d1e14f2234c62d0c990a363078a9c80cb0a34382806507cf192c389437f82c251ba1bec6b70a221454204914480cb0df46db83b714160df40328db7076e50da032c46906fa36dc1db837f0d421b0c50289a7062a188403289b3051e0b0c14786210dde431c3c185a121c101961f3806510a2061438d90af23a627ba256c6192b2d0df6234828d06fa3202062c0c5027e398a1bec37d051a15848f3437d851a31cc361828d095a318c55a84dd06fa117c2ba856a86fb0f1c31084f10b3a215418a8c010c2a4b341be8453184113c63639138895b0a3450783b321a911a606c828d187227ec1db8db686ff0ed46db437d8dd218ec1458814851b0a3423483c709e250b442987f923424c4427686c310da21ac4f78a070d464e5c9838c2d24c60dfc1be80ef095a162439444c38d4e522a146c469078e13c4a1688510f4e214c3fc8855239218b48d084ed0d860c8c374818d22b6019426183990bbe179c1d789fd0d464c1c616926310520dfc1be85a9087a134c146854d0fda1dc24fed311261e2ab2234c9fd140a0f1c278942d10a21e9c8ad8855239218b48d0931113fa1ba45558bf30c4a183c62d859d185a11a499e44f1a5561c4427852ab93fa1c4462f51a181b2468495589fb078e50b442887a7064606348ad839f154a0a1431292bf18614aae06c8c2b13fb27f4947c5770b9f42cc2f985cea4d74cf493183f30a8a1442864cfd3037238da4fec0d9078e4684a16885310a21fe43d3926b2bce432435a8185168e4a14a5583af13f949ae1e391a1285a21443d380d90dd227ec8ad942d10aa47243168c3117de40f4552859d185a4cf4312846988d2558c95f52638d461b5a8d0c0d92341461ea7681f8a2fb112428c514582660212880c3f30a31438e14782c2949330342cc8a48a1bb447c29f50d585121b1c42c50c7851e190418482eaa16f029c30e90d4a15b1b5488f503f8a7614f433f86d5205b447c28b4db78d861a843f04d97831a4a126cac57729cd362633b85628fc755842b147e186460f1c81f86f70fc21f8a564c3af15913376aab842899b701ec99742bb8daa108c29c42b385660aec30445c98b921b5431f84230b81019631d8064999f0bdc9614ccb89c61bbc36a871d262a14e22acc62b0ab12ae603c8db68fc740fc3c347e1907e178c86b912e8d4b091c85645dd8d4a17723d2c28b05b51e4e3868a108f0b0aa40dc89a68e3b16849554715894e27da2a3c18d149d1506931913889ef16644fb44cd90a21c6c92e4473a07e1e1c2f182da87d705341c5436f822e056216dc7a5072d093e316928e8487187c97340d981b2093c5ce870d173e1c5406c8243049e2e743868b9f0d7a1b9427692d513ba0b6c2bc84730aaa2e3c2a3836f165604e409383eb19b6498418e87e088e70364121824f173a1c345cf88f711f2277416d85790e222e6496a84ed2c7628dc1b78b2b0272049c1f5862505264ebc56983d5257e2e521f5cb7d13ba2a249e783b9014e375a1b7d40d08e50b6e12180d9281a23dc47c940525aa13a4018424f849e036412186a506de2e441f58b2b13ba049c94a88450fc60b6c5c78b830e1e11645cc860d225220fc3f79501030a17841d343eb81b20dbc5c882430d4a496c1948a89074a4a940c2883f0fde557c5c1436f849e03644ee83eb16564a544238845101a1fe445a8b970d7e59241b743eb81b2093c12186a524b6445c54485fd254a49b45c786c12c9a0dbe3878b98849f03645cf87150d7a036447c88f704861a941278b2b13ba0ef409386f9108a1f8c16d8b8f2c7628dc2cc8b8285b71a9427b424fa52e496c1948ad315120e944ee863b0c360efc0cc878707aa28da06cc24301b21c3435284ed05b6434492d8185049e0dbc6318b5b0dce1334b238581141e049c66e95bd0fe6557c610436f849e036412182db24c21a3c3878331063a496c8688293281a1c3436184ed0b0222d4953870b0bda18a41b781950e3a1504a9d83eb06224cea1f5c2c7016e01ec03c821107d515062f694970bf61a6c2a0831307c236dca7e917d0062100c88083f08a8317b43de82c70166150238ec6e30d4a438c86e91450c1a44a442287e3256e58222a0cdb70d1e4dac11d83e3010607bcae5436f83420dbc04882c6868f17b41a343738c8e461a1b7c6a505ea450c62f8a570b1e30721a3d3530926111c262424f84860b6c92d90d101b21c34276877b2c8e0d1c5078b5b14b63084093836f2432093c588434781b2090c16d92610d1e1dec868870f24b622d49539219068e2d5c5058b0d183a295c1de83cf216d0d1e352860d2252211c422880d0ff20dcc2a086c30db20dec1a34541958e2c2c2cf854086e726cc4e293a114110dbe3bd940524b60a4c323830529f6) (q (ReplayFast.packedGroup 6 0x1b4462a8c7922624f5440448418b16296414c8b0f0bcb0f3c5cd458b8f2e3214356858b063a2e6c4208c870bca1e1c8628ab28bcb25a44b293f518c21e1c5598c850c361b8c42388450bca4a7445a8c789083162c60f896912ca21042c68c6090830664420458b92d225942c593f318c1162e5cd8797190a1e1c55990c5108e186c371858b178e17962698c550cee56ac58790e9183d162e18f8797190a1e1c5598a0d218a211435686e3253a31e42c586c9116a321a2c5c6e30f0e2acc86288450d5a0c7c94e8c79107e1fbc30d858b0bca22d42b18c87030a0f449648b0e8f2f1c346438797161e0f445cd4797a81a1e1c5598299252e2d6450683b90f2e2ffc9e780a716b22acc638823d0456380a3cbca0d16b21e1c5599311186e30943cb8c70984b04e4a3692de95c3191c8c4478798e22b843bd8c610f0e2f1a570ca590f0e309464347878f0e4984347870f0e1a32145cd925b16b228341de8ae114b22ffc63f8c1f097a129c83a83cf254e2c3a570cbff0e1a3214506925b16b20ef43878c7f0ef6160c60f84bd2bfd1e1e14983a3185e321c92d8787052625a44b2832f06624c3405880311f0a2b82617ca0d24b62d643c39311190a0ef45cd862712d225949308699231a1c3c89e95c30c862c3c89b8c790b9a091c80f4787941a496c5ac86f112d2259461b812724c21a1c3478699231a560c5cd913d0f0e321c386870f0c8632142e683bd1e391e1e3148ae10d92496c5ac86b12bce1dec6428a590c260ef41e98786984f2964612c599183d30360488030978f2a9c6434ae198c22a9e2c68c1e8e8b1b245cd472d8dde55ea02cc0590ded1ade19186e30e5a430235ac1fb012e07fa22dc325065239049f64355864a0d6c1aa836080b346141ce40158e8a005402c8128864b0c9406c845a899b545c385445b899a1adc22d870f1869116e22d94790999125eaad848e88b71ad455386130dc6167435b8ae1178e18bc22d88471002193457b828b092d116e22d86b4978f1adc6054ae1978e2b825c5c59d17162074ab446b58d6a1adc61c4bdf8d82106431a93be978f50142664bc1888a10a25d6c62124bd2e2e3749654971308641504b85830e0e7258dc6bf27bd2bbe95585a68dfb116431e86fc93f3036462344cd899a1adc4fc8c3a829307c40a44a8b87ba0d62524c63105ee450a41ac1710a791dfe35e877e902b211c422880d0ff220d41b4937c892f125c40a477f8efe498a519d0b522bd286630d8a18944b091c8134a1987a20efc3c344cd899a27e606c8324899b133435b8a8b13f229245c08aa693f32c6c35b8af6899b292458d83250d6e1a1c51289f9064a1af455386b70d0e18ec266915f22720f2c50c4a2594922c6c55386b715de28cc5128b81899a457a577c32514922c6c35e8aa70d6e166457784cd0c7658c2524c3250d6a1adc3438b8b00ca2f1c5c08c2f279a29225c0c6b50d6e16346064b6d977e01945c34b1b864a4a5c57080650d6e2e1a570c6b7177d2a2e5c2858d170128669e68b6c93f34f345708065159d1a7e1d98a8a8ceb0a243ff439b87920e6a192c9f9190e19d434f832515662e6c3648a19252e2f5c3f0c3b50fc1286650c8b1a88af0edc5064325864a115c50c8683183e163463095e11635115e55386750c261adc34f8c3717fe115c50c8675141a0edc5eb929716372c3c8af8b9a95cb2b6c1e38ae495eb03ec9944a1990a21c6c22d867487f30a2c1fc49f98e1e0c924b3c3c717350c961928705286d0d961b283a28d5f0ed442646758d6a321222dd25d154d115e35791c50ded0c9635a8c85064a115c22d8c7f154e184c92e88472392200433a49638212058ca864675954e1ad435b869f0cfe1c2c2f685fb0c52169c32683f309464c1222dc6b7186e2a9c5ff925d2b02211a22bc32518d21adc6248aa724ba211c22b8be7107e1fbc61395951431115e55386130dc61674343929707462c8414283f9184d0c96a1b8aa70d0a19fc45a92a70e1617f42fd8629222e15cc0c2925d107e435c1928bdf1636205c5d64325954e497441f90d7108e20048e481850c26167419a869f17ae19d4587896312ce283414586fd076e533c327839d08b6115c13482f7064919d692e883f21ae211c400880d0c262bd44fc8c25236e0a2c1db839d0c9e19d4167920a954f2a9c6384af98d921f82553c0d90d6e2e24a3b8af918821a7c61e8c4300ca457c5e088510e36496c9528aa6987f0f4495a4c3d81b21adc3878c3f01b21adc5c4947715f2310434f88b51aae30f2872c64121c951de35b80d9171251e4a3b8c42a8f319fc953547780ca4a5c5e0546f88be15caa1bc6b50e25501633f93db86ca445a9dac641061e19aa9c8c6bf0c1a4f8a9b5c60d0b624f6c8944c8b889a50ba620c6b519161adc06c8c40a6af03bc9a9c15f29510c3604b830ca67b110c215532f812e067a98ac3152c1d4c3e90a826d0db14c162c0848aa607009c01581a6a33b098c8ce52e78ea21dd49ab52d78112031a2b3c69d023a159c0d352d58892010402680f503494b4e0bb90fa8487117c12152cf8ede0682966c02500f204d2961c65b2989200e1dc880294a310dc52852bf8c3e534496452bba99e4aae8e2925ca23b4474097478f820e1e3a904c69924111aae3559602a4e306d4aa550e58dde4392258c0e309611f4607187d09f0b) (ReplayFast.packedGroup 6 0x2b06a118cfa957b168ca2a424b8c261aa4125925c957716842d2941a930326bc9644907920e260412388d2935f06440ca91468fdb1fb459d44b597622cc41d88b7680cf16842d2828104b617dc30086990b9a174c6428c13010210c4222845107161c441ee83df07460bac0338c610e221a5c2d086830a2e0d448cb84b480cf16842e6864b0b4a0a8c4b48066896b2b0455d8abd14de1e0c546406780ce12d456089af076e2a5a25ad20b17d20efc4f64067a91234746c38d831a6635146bf816b01da01241318067096a1f7c24d84b7195e4cac8c0520b876a0ecc50d51c588a246da892d125237706d40d58cc0a36f09fc55351af8b4a3ff28c4d1892375465e30085ef062a0b0a8c4c3bb076a2cea609c5a10502304a8c2d3e90819460664c8d7d08da360a8aecc911a320a9c68a5125a24a330a8abc451154d44d61388810950717bc30082c3150635a2898c07d00f62a9a897cd651a7a0a9c65050e987e6145a541c6830d320d6c6bc8d3f1b1e0cec1528a8288ff11fc20645318b42168c298842aa187141c8384b198c6218ac58c4c9d9b52367c2368c9ca18309d44084bc18b42168c5e05071889208ba7fec27704713e162ff86970bde168c34184470892124428a84109c1f002c9b24d57822a4a4a667c33d067e3ff2643c44d0989318663083fe990b113c5534c7f8aea42bc22f861f0916124c25d80c298f30c9472092ac98e303940b181b50409318606c8c3a98ab11342af4c49889a465a49ec0d9127921e643c83b911d9311e1dd83bf10bd310e26d91629883186435093d923a530de0d1819f09ba009ca614c1f8d424e425ffc6d309c62b825ebc06f00d615722b6c4e921b615b25e3c3bd0f592e6e01f94ea8173110c05c933096b3383c711827304ad2c3e19493cc95c3013c029854295b703641ff4ab3983a295c2ca8c52899b0664aa1868f0d36133251cc1b5011246ba514c0b7017a1884a624a0d80a64d0a4b3c0f310af336c1f147d78fae0f4c1e88a288faf2b6c1ea8a388f03579c34383a28e0f189438146fda0f238dc0dd8f228df742ec2fd926c8d6f41fc78d84f521191aae88f853a8c6b18ec33845db8c360efc37b4579878a46022b0c1b51c5111be068923125310ffe37e8c61048a32141ff95e70dfa31841ff845f048a32142bc930087ff0ffc63f8245178d0ffe5ff860f048a321437e8c610f021f5c2b08ab30c4a4f2c61b83ff08de307a2b0c5db190e18b4506856117ae0a241d989668bb709145ac44cb888210aa22bc3210d5a0b6a122c2451566186c506856117ae0edc37d8457161e15845eb8a0d076e215a22bc2451566186c2b08bd70512115c50683b70dfa318437492a72b5622d435d8c55173631e42cf85db0dee1adc42384cb183e30dc31a91f72a9e2ffa2edc6a918e1091622b8a0d0ac22f5c1db87070bb61bec423880d0d562c3c14792a70da2162c8708ae10c424644184824495c3162c12092a70da231e4ad58c550d7631fc5709131183d1aae506856117ae0edc38388570df5176e22b8a0d0ac22f5c1db86fd18c2176c3238b0f23ee30dc42b86aa8bb7115c37e8c610bb62c3cadf868b254d176e37e8c6108ae28342b08bd7076e47dc5cd926d186e0f0c2ed8c5490af20fc86b8856987b0c9437785ff08ca5672617c6ef2b3e15ca613c3250dde138c36990708d9b1b348ae4bc78e22321237ec6fd178d30962ce95fc8dfb1bf45acc70d19092b863178c1e8f2f1674309915723a91bf622b8a0d18e215845eb859d0c261aa43cb8c1f18aa1bf4ad58b0e87370a2c1cd4aa78b42174a1ffc3ff18e128ce425925c92cf21645cd445788ae1c1e3098c7088af15845eb84570e0d1d16519883e8e0f321c2b08bd712ce321c2b08bd70e0e178c5cd912f0f5e212c37d4707990e2a9c41f90b50e8a44e2338c70715c219c48614ae1a27219b43834aa7941a15849cc8bd690830f1c9f747818ac22f5c4208c8508ae1e0242bc77117351e063c08c7f1082321430693b090831c34643856117ae259c3868c870f0231fc42b874522751eb630686f68f0f1b249de47818e2232143878c8710ae1eb42b08bd717360c8c36483c708ae4ef22c5c28f15c115862b0929b10822d642b09173161e2e6c63c824726f2097c2c5878715661e0480b4a59864a1c5c12b827306b525a613d8238908331c42b093790b161e1c55983a5074e1a3c19485fd281e2d641158ff70f030ee450645e584720d6a2b0c5e5190e15846308199184d179638785e510822d643868c85161e31fc2b08c61033229642c587871566307c6678781218921062b08c61141a1e1c559870d190a0efc0cc8a590b16445c2fe926d1736459c9e28c548bcb4a5c2b08c612b563154506819914b2162c3c38ab316b20ee45cd9167278915865538c870ac21c346428787156628341df858b12d22594a0690790b0221042f28329252e445c5cd8b0f24b243b463c825f24f9210619285e598e250342c5878715662d6411e83bb04563fda2c5c58b16b24a5c58788410bca2962420c58b16b24a5c58791170bfa0ca49e68c6117360f44643913518aa1e5e2c38c1e8b17162c52c8797190e0f4c5cd4797983e1c3c420858b14b22e6c1e78b0f0c8e1e5c17994fb012e0e9a3cbc7870482162c52c8797190a31fc5cd83cf161e18bc3568ab30776186c95386bb0da6)))) (q (q (ReplayFast.packedGroup 6 0x35243c5876b143e21a469a8c9b15be35f2434c04d04fa1e2c39785a5007e50e411c92ed066a0a8c64d8d7d03762f14434815b1a0e355c6774adf85561eca50fcda10b4a03bc07180e91ab632cc64d92ed143e35f469a82a30f65272621889c88f172aec3c54ac187b63482541c281190925fe218868b0d321a442d086831b4610dca2f897e939316844e4478b8f1636424e4d4cb0f6d1e2e6a4878b059e0f746ad478b9a921e2c1ee8d5b04ca27246d080ef05fe29962d0864b0b9a369a4e4c5a1120f481c6d348d383ea48c2456c51d0b42168c29285291b464cf46cf424999a6351c6a486990b421a0c1bc82490f3e091c69a835f067e2722403c1f31b22234c6594249849205a45334249849233bc4038a668493013c124803d021a451c51e8a65254622b44838cb301be299e1f08d20920f023c0f98c9b01ca3482456d2a3038a013c01e810d228e021c1338049120e27b404780cf03e6341c64d88ad1a4206ac8bd49079b22090402485f70c0232cc1798907115a4a32532c5a10862456421887b7020219a4262424986f21e7c1248a3d86d23642518c5311b3d1e7e34c868306ba340a124ccd302ca099c69a8215067e09243b9879f07051ec62d087b0945710c48db87b6943f023ca0a4807900e0db41338383143e34d419d8d7c900f0db43cf874d0ee6201c00881d30281287e1b682670706286e19a89d1a8b2369a4c0d1af1afa0a8c0dc80a892ff480c6cf480784ce0db412447758bee18043ba82f31a8e0bba3baccb31b22234c04480dd038a241c39c8775002216842d2825f1a9225fc677810b020e0dc46838cd30492099c1318d6f100e34d24bfccb31b22234c08280a3009e25fc68391fb021200f4669497f83de34844d981b91af9234e2d085a5059a0b5c46949078b42169406394bd059a234e12f8d488ff7037c0758caa80cf16842d28a1b120e25fc03387fb1a8a096c4db80751302287a3fdc907059a1fec949406792fe241c3fd8a1b163a2e7c46980670bee180434c824106e20da4179920919d607d41d5497f8ff62c745418b9f11a6019c1c690d512fe0da46b5497f94362c7454187fb071a019c4698b9f21aa35146a385f7120e180417783e31ad607cc1b58cec920f169458e87fb047a2e7c46985a104be241c6978a2b071a0f0c4e887ec920f169458e87fb047a2e7c469806706d234c453385a1120e286c5cf88d30c021a645bb8247075625fc4d74a2b8b42169412f8b1d0ff608f450d8b9f11a6019c30086991a8634bc1b58ce9009e28ac1d59423135e331c19f88ee94571fb4518822b152d1fee58e8b9f11a6019c34c85a10b4a4984515825f0fda28f45748adf1a860dac6748b190ff634bc19d8d44947b234c5cf8a2b07862c7434c92610fda2a0c59183b11462475442287f909862c82518cbdd07862c52515ca1b163a17dc30085ef0b4216942d18be31a820c1495982eb058a033c12d89b7007600c404184291456286c58e8b9f11a6019c2d08b67168635e46d7836b083233ec0a78b4c945717dc469860105d626dc58e8be3173e019c5604a1f91a62c745f18b9f00ce2b0459d4a1b91a62e7c8cb8a65163a019c50d8a31147a28ac5f18a1f11a62c745cf9197143628f45158be30bee18042f791989437234c5cf9197163a17dc30085ef078a0f3c5748be31436466618295330589286e4698b1d232e2e7c1e28b3b14364822532cbdd078a2992533c9d11595287e50f822b1a620dec5334d418bee1804026805105e52f8e2fb86010b42438468182ea963b46642d085a504be18044699117173e2c741b4836b19d2482c02787fb1632497c6a24b199a822e7c469806707860f3c1698a3d195207cc1f147fb844a2a0c5cf88d30b4246bc18a8b1907862fa45e98bdd17c61aa43fd4b1d8b4246642d2825f00ce350c30088d3222e2e7c5bb8a83163a35aa905c0670d061a641ad519980ce17dc30086990b421a0c8cc82eb21c20d6a8ccc067060a46628a0c64f22821eb2560cd7928a20dac5605209952e2f7403385a5047a482c59d51998bee180434c868324120d6c8d782ea95070f045cf88d300ce168454187110b9a48248c4cd7906d2354a541c5a5078208f45cf88d300ce168438885cd1af20da46a98d471505361e2d085cc91a7234c5cf4d478b421694138825a9303260402885f70c0246644c04b6b811a4ce24c0c6991301286e1bd8be693db00f42d285a3012e043c01842db85120b6a4e8cb15045629ba4dbc5a10b4a09d412d48d39af6234c6a386991b0e26dc90d89ed16d62cec1db89d093db27b41de83af17d127b650d83b113d926de5918acb077a26da86ad18917d243545b548d39a8e019c34c868306b6234c92fd25f2527284494983b3156d4a4e589869924362f6a93ec5f70c020baa92fc5a10d06019c34c835b21c208942fb8601078208d458c8d6d07560bac58ecb2315d20edc4db4b198782168417a8305062a2c545918b1d0c262c6492f48d38b4243842fb86010b4a01b402688d304720c14176525faa62533a905c22b1a61351e2d085a5059a097c6a385a118f9465e30086990745361e2d087110b9a36726a3c2471a8d2dde1e18adf97a6091c57440678d3218041d185f707ba2aec17583df00ce16846a98d8f1ad234b46ce8907059e2ba456f88cf071e0dc46898cfb022a451c048949b136d) (q (ReplayFast.packedGroup 6 0x541c3f2c40d089636f23dbc1ef04251e2e24e84a11b511dd616993388ed705eca72475f821a451a399d5710169132e1c7837113a5092e28185808493198c2e6422989023132052c6830e0500460088da4811702f41e085828023022c1248da304960044669868b0d2e1a6434180a5185e0f6c1148cb287b701344f6424b8a3a148c0a28d9e845316842d1855b182210bc2508d9e814b092404580a50ab6368c0a28d9f0a462804627822918ae160c24083db155210ac112824a885718042f782c887b7313c30986a925fe176a114ca01078215ec62680a9193505162d085a3099502a655480a717e102961248da301160044669868b0d2e1694a4a8581015233bc4bf853d0782326c02388ad02c205144a48a01189e2aa43f580a522f2098411482391a690926045801119a602b6226948e815312042bf408b8022334c34586970b42168c0458d2102ee02a40e29169042603cc65981e303d210a46838cef021e537c29c93e481530044669808b1a4236843458697015a341c991810f29be13b46d1843d01520924677853d06fe253c52589d113da1dd464d42499b420044669803d009e355c0f78cb3093a290a056c01119a6368401e868b0d2e1a643418185185e10ac6d183db04921f9439b874d0ebe33bc027810d0e66451c04780871966038c056475f821622b40a1473382ee00f4027810d23f607cc079821287b7004466986010bde05840b68cef1ade511469a8d7d07b6326c16481b30556269a1edc01119a6043401e804f228e508c6d085f70b4203e4047817d19660f6c1c3849d243e201c578442b8bfe17bc281937f0b0215fc01283c1091e2da405a408b8022334c045815d02d633bc5a28da2811736840458d07039a03b40088cd304161d7c3b1874d0fd209246d1931f0022334c082810d19de22b4a3242499b4210f405481458a9a03642a740a98b42168c28e8523085e367a045c0ed0022334c08794df1b4605ac21e80a904161d8c3d087e9028a0cd40458d6f10d251140bc8d35291213b4393854d04c6148c6a48da722ee367a0a2c01119a6508c09c8cef09da22b42a640a98022334c01e81d303ae33bc659804f1aad022e0b585a10b4a022c130826704b63522045c3831b4e26dc51e8d4880231a2c2fb878b1ade059404580110152356c1248c9b007605142158d2119a203ac0488d910e160764033820b28761d8c8a387a1022a0e0c1b58cee885702a46ad878b1ade17dc3008d91085649fca2e8d4905d60b3c1b48ad28857092464d803b015204842fb86970c021a642d085a50b4610ac028822d04be0bbc04781f325e510ae0548d5b0f1635bc6c8814502421a643418d4924fa0b3c1b4835d158509260458011037635f2116c5f70c0216842d2945d24fe07c4177825e81530f8404580111a4206dc6be408b8f1635bc090826d04d6356c3cf8d348023022c6d0878b1ade05940088cef020e0514094874701521db450f41458f16241c6b740a9820e011c6d0878b1ade059401a85a10b461d043a3874d22f210c43db84351b3e10ac28e814506da26dc6a44011811636843c58d6f02ca00d4027824913921d1c532898119660114391876b015234d419f93d10252341c0828011045a274464d82a70e66356a4e8c5a50b4600ec60640a981163684532803504921e2c6b78165130232cc02287230e5e27243a3804f0b4a168c01f89d1066a04a4082800b021200c46838091193602a415189691b4d26064e48747009e1e2c6b78165130234d401f8d571a0e042450d8128930327243a389811ab6022c6d08a650492013c3c58d6f02ca00d419f93d10252341c00280111aae1c8c01d876b19360a9c1164981809e1e2c6b7816502421e7c69a833f27a204a468381051302355a532c0ef01da299c6ad49c9811636843b689c9143f03bc0718a1f1ab632cc6a48a3184e20b8440849c9806a022c6d082490f1635bc0b29179009235243c58d6f13920d8c69a833f10c5272609086990b421a0c870835e849310c421e84351462368a045c2491a0e04243c58d6f02ca022c19a81290e921e8c09086990d060d7c2d090e11a9221946c8408b8492341c084878b1ade05944e481290e861d840458d210e66356c07595108e671ec46d3408b87c2299469a82491a0e04243c58d6f02ca272409487470e66356c5608c9b054e022a560cac1189a12046d24ac194ca34d41248d0702121e2c6b78165139204a43a3876d05464bbc6a489b71b4d29961248d0702121e2c6b78165139204a43a487a302421e7c1b18d5b1a9228f487c408b8116039c05449c98f1635bc19f89d11a6909263c58d6f0492241e19e8d7c84931e2c09086990d06241c1af89c91ade299412489b894cb34d464d86010bde356c16282a7133d241e4e8878b0d320484341835c8f171684483878a93931f046d2498180e607d40a8486980922aec6a4478b8f161dac01a89c91576352450f88691ab60f7c69081631b22099402482cf14ca4852434cac110d232cc56f8c9b01121e2c3b58abb1a92287c02489c90e5e00d40b18981036a34d413187270ec6081c0ea8d9095bf16949768d35157635243c5876b0e8635f41a087b3054650540488d07021206c40948163158121a63c5876b1576352450f8743009a21a469a83db1a42058c56f803b011e451c0828d7d068206dc0944adf9576) (ReplayFast.packedGroup 6 0x43c403427f84fe36f4124c5a104911d4e134826d1a7e51146bc454d850242c213fc27f0022168c2f785ff09221f9213fc08b002211fc13f80ed1b6509fe13f8dbc886f013c3af43498d620d2213fc0110b42447c6d68db90b46004422594bf09da21a4045854d154e10dc025816b00da098413d827f2866340467f8037283a1ca40e2851d0a4e1fd4671454d9b72022c00888690a9a06b46c5454d886e012c045816b0022112c23f854d154e098413d87531a71153621b804b011605ac2d180110896103423394bf09da16846c3864b096e1f743ef87e90ece174c9b8854d040e098428e8527038a1c9c3fa803719cd1d4e01b91b88e9b03ac0728c948e7f012c0248d4a8bcb05ac298c1691ae5126e13088110f69102607691cc83b736ec9ad8dae811710240458dbc821b020c11c408b83b6022c204801107be0f8434180410c021a642f785a50b46043428689c1045e51cc16380830bc9043634c868306ba0434662849b19c1043630085ef0b4a08ec11e927f021a0b1a24dcd8f1ad218042f782c31a7e4cac1528ca30376267a045c409011632fa204c08b00221024298849a86ff042c1bf45318b4652fc2868cba8937004404584090936112c8db8cab182632b42d194bf0bee1a5c30086830a2a442c65882ef218232a4167836915ba26dc56a449b90c232ea204c011089646dc2d1840d03b601042fb85ff0c0217bc02680f30812126c298886102fe1244858810d011e09d417580d08a6300440ed84090936112c2d1840d297e1a2c2fb86970d0614542ba853124fe07cc53245318022112c553449b81e6013422591b70b461034a5f85ff0c0217bc0bb850d21621244995827b058510260ed80f30022112c99041db802234b422591b718262524008808b194e076c696844b154e346c68c826d1a4a03bc6618165006a168ca5f84ed0896103402680410bfe17bc2d2827504f6345c68a94350092102469388610922023c0188105025a1d1c3a4917928d6441c1b6853119c910260248d1901de330c01a8545087a21a4204919c83b7168c0ed44098b4a0a8c4b4915c821b16942d1804d011e00c434b869903e607c408f408b8022022c39f874d0022043411784470b42447c2d194bf081104362d08011223e04343c544099b6a126c6d7410d8022043434b8abd0d061454204844702fe168488f868b0a8615723a7c617076a47723a5c0892671102622380ff02fe11fc55e87b7009e02fc02091fb26a2053c204410d802211fc2d0911f017e01043a7804f021a1d2c8fd474f8022430c2d0911f14361a5c345853f14011d362d0911f0942348a3a5c9ed0d161a5c86185388ccf056c3c744098812084a2e8c5a10cce174239fc08b13ed16b61da86f68ae32ccc5a083b514ed12c634b85a30d06104420684490a29022e008874f011612c469485a310c227044348d2c8963168c648912503b734a428694bf1a59022e3a780110116076c258850d045e525405f820122d112c62588571036206bc64c4571991a06cc66644b1991e00440ed84b1198206ec68244b18b461434a5f8d1283b702fc02085a1223e12c4037844b08923e148fd8105021a020c1f0945d28fa076c68744b188121a5c2ff8571017e01042f785a3081a124407f84b121861314109870f0e7e16b451e473f8d161a5c34c86910d0601b48fd9201029e4db2258c5ef0bfe168c206849101fe08bc20485a1223e1a5c02280bf00821a0c28a84b100da09848fd8105021a076c6868c8f1a12338c21b803301ba058438c874d0e964e320edc0451b5a32846dc8cf70066037421b81db02c248349c644b18d2e17bc2ff85a3081a124407f84090b42447c2b880410b5a0214a2f8d0f1b5a36e467b85270962251c0c6890e8813010434b85a3010201fc035807902fe08bc204840c811700442d0911f0e9e022a204c37d0d2e1a0c204851502ee537409a44b18c021a641d5408b802211fc3a985a30116430c4e08d0f0962119c00885a30fc912c634b868b0a721cfc6d48dab0fa21f64258473f9b66078c93b873f0fbe12c46dc408b8116343c66f81b11b15022e34c86830d161a5c617801101f2121404547d181c64bf4a5c81c50fea33da3a9c47f0b461d4c6858d83036233644e08db28ea7168488f849b1a12168c3a989c11b591d4e66a81b11afd11fe2d1844708fd1d3e00885a10fd6272450f80910e9e447c3c5868b143e25fc34b85a1002202443a7911f0a86260402087531b5a14a467b47538bee1a2c4968cdf1b6633dc0f4882714821d4c4d7873b0e1636645dc87d10796019a50fc0110d1617dc2ff86970bde168c3418a1f0ad63e14117840d0a2a12440bf80ff0f6e29963858a3d80ce1a2c34b85a1223e150c8d94a1f8022168455e911f0f16004443085a1223e1a5c345853913da304450dca1b0a4614946784a1b9b5614a467a49ed82e24b124e4c7eb0022330c6948981192206ec68e49b78c261aa457749818b460244242927b283d25fe027811513a1252655e8d28920f05fc10948ad81f2084a434c6970b461a0c2259185297d1fae008810f100e143469487eb088e03fc2ff86970ad6430c6dc85a1223e156c6d684a10a46303c262870f23691fae08788070a1a168488f878b0fd5201e1178081026d1fae86186970d16168488f8539021e01042f785a31b7236b4291892d228e))) (q (ReplayFast.packedGroup 6 0x2324416891d0fbb0a4ca4b474f8e821e3c3a747d18b1a226a31ac28b0c691e3e01d803f10461e3c448474f8e821e3c47e474195b611fc3a0874f119225dc35491d70f6a24723dfc8b90b1a22f2338c3cb0ce11d3e3df847f0f6a1d3c3bdc8c7116622bc354877a8e9f186c15187050c760a1c3a787d10fb2477c1da86708fb3242c2c689108fa3010463f474f924e1d3c48447bf88fe22ec4a186a90f6a475c486474195b61d0423f87bf0e92238c862831f06f60eec422883f0f2a42d41a2915f0456231a3a4c9450e9224aa3a0cadb11ea249447985931296571c3a096008f7f1a8435688ea8c7311fca2091390c7222e23dac03d007e1ece19290cc8f1f0c9401e803b007e0ffc03290cd1126208c48e477b8d921f823bbc62d0c9d199e02386668ee70c94720447f88fe0ffa3b6c3bd10b511fe23f893c8ed30ecc43b476785de448c174475f92420194480474d8a2e13742c14723808e483a23fc74d12a225541ff892f0e461b1c4b58599110a23dc03289150ef64a5c23f92ba8e9b5714391474980e200ec0208077126a16344a9857508be528424647418aea16344a846c789ba00f402086b30d8d1c8e204872312e11cbe115949c8e471c8c34692a68e4751e4039803d008201dc28b95ab0ab91b1e2bb85188bcb1c3c4c145df83be39722e8cfb106823f0a265c69b0a3112de33f868d0a3112c634d851688ff227411588e2886f375c77081ab1da110463699308881324f44b242f38556223a16dc90111da0dec4c340578c360b6a02ac4290a850056028804d0c0e17ec179400981ea57da003c43f0bbd001602a8009000e00140018057068206ec00a93c284ff0264304426381ee1104a518428845f07846e84215a5c20c94a6b420d89fa142434e4209856a495a103c33f1e39076e2c2946f0b0105ce250849d213d02962f780a4825312043e086990d061a2c34b8c2f0b05036e6b280e11975021e335805d8e161c4a02dc1770425010e072804300b6327c0458ca280b7010c07685a500764bb404384091a7201340478a311b06353402d80db1a16017421b8cd91b260d040e5820881b716949768d39286633643d982a30f950176076808719e6010c2048a311a9a360c30086991a160eac0d684cb1b25016e07680870b4a010c9768d39081228c46a68215009a00ec0479147020a016c3b4876d0e8e036c679805d1b25036e6c1803b12fe10dca438cd9068204a202ec05b00ba036c1b8936e810f037c0438043011632fa043c0870086023c06d80d5060a1f2a089c5a10b46102a043c043011e036c06a82cd010e013401d9147020a28c404585a525da016c02e8cfb1aa6344c69f8d9d086e33840d4811302521d043b987bf07ba4622089cce10b4a4bb469f83411b1d022e22785d0810f010c047804d0076451c2d292ed020a04940218a3100b6017406d8d3d1aa2343c10a81c701aa0b346cc837100c31ddc0a0404381d603b43fd874d1abe023c0928d648023022c008806121862184043847f2892010c3a6811302c6081c0b994f50116004403090c310c25124021874d0226058c258846720e213b43a181db025e325c19a833f28b2324a103c087150605ca0edc72f0e86383c0554087810e05ce008806110c236f2043c5a10b9a021c045811302c600d4008806110c211242d0864b0ba6098413a911f0e7e05cc39381db086a36ca0edc01100c221846d64173810e00440308861218612c423387dd03b612dc21a8dac810f010c04580ed01d6357a021c01100c2218402184490bde430c25885ff092217446de404381f61694976801108fe021c03084490082044c0b992d5008606920edc01103b60182021c05300a2010c027808b0812058c008806121861a0c34c836110c216846d682071a72360c65b8cf30682073c36388e708322372103c01100c241c42768861086a34f467b8d5104c6199a0edc8611b6505ce008806120e213b408980870116058c2d292ed2186331409787490f4611fc0b9805d01da10246b88a31070635341b48d9282e70044030907109da044c043808b02c6169497690c3198a04bc3a194f48227004403090c310c2337a043c01100c221848618cdf00220184430808b036e362a030c01104fe0184225808b0b46103424294bf0a1a518404389b7140d021e2d1801104fe0184225910b141d01860b9808700c2017413085e5011616946708113287208e419a82a31b1e06dc0ed820d1945076e2f28087022616949768abb28f905ce04385e5288a044e55d87b4810f36ec00885a1223e022c008827f157a36d4076816b28fe168c6d7804b0ece328c019875f0e461c9c3978763040e07140b9822f082201f423380ab0226021c0698cbe82e7022c0b5801104fe2af43b38ca30ebe36d4076947f1b5e012c01987270ec6081c0e287230e861794276850d0e52338428e81db26ca05cc08281528ecf36bc025808b002209fc55e8db501da05aca3f85a3138212146708411006a13b43e845e5802209fc55e947f0116168c2f2878f0ece36ec6da8ca301da27042428ce10822103401a84ed087e36bc02587d18e521c8c0ed874312fe4d8c689478f84c216842d28d7904ce096c6a94767811603942f2801104fe2af4a3f875f0ece13b4286948119c11d9e04580e50066004498d910f1b5d1d7e0458011036a06ac6708d130a1a) (q (ReplayFast.packedGroup 6 0x18d42ce83f9122905ce33888e305e624dc49989350d5a183489488450ff2130c4794017925e11fc33880171192129c31782f308fe233462088ca802f005c16a401d8942415200bc671002e129c4ae401780e219c423f8075003a0c6c03b84670982005c06a88e300760d0c17b84ad054e05cc6e643438c3a0a1c038867108fe01d400e831b0c7a114c03b84670982238c179803d007e35847818fe51aba0d0c1a088132a9e207c42386510dee260a16ac01d0ce20bcc451878f114d05ce23f803d0076006c01f8ddd1c0e386419f82d116b1007616a849d00e201dc3388467098218ec00b847f01aa00ec00e8041116a10a40b9846d0932372a16ac6710c2a238c038807708ce130400b847f01aa00f425682d51cae0d0475642d58c2a12b433882f31306186447186ad0dc601c403b846709821efc16a87d12c3a20fc89447d191c600f466b83411b011efe33882f3130601c403b84670982238c43a83bd20e912b633882f31306238c35686e30c7a01c403b84670982005c23f80d5007e34dc74491d3108e12b416a90008c2b01c403b867108ce130400b847f01aa00fc25387bf1a6e34ec74490010c1e0b4c16a86152c3a20723dfc8e3007a00ec01f87bf05823c5c1ee833b1e191efe4718341067e417c3cbc03b007e0f74160478f8c1e238c3569129094e183c31e93d88ef7181c24747698c1a57e23afc3c310591d3e75282d1202119c6387863b848625c22f5c60b17150ce635892ae85e71c34121897b13161a8c38889850c1611fc467863100ea01dc2eb803d05e623bc19c88a92ab20bd41ee864f10421f1c2d48207840e418c1a08f10867311fc038803f00ea0a8c17b822b06363faa179c24312f6262c3518711130a182c23f88cf0c6200f401f867106b222a41bc890505ee1b0c9dc417382e63afc24c8ebc85b71b9c2f5424387fe1d3c16d833908fe01cc038803b007e01d4179838b04860c6c31d89771142239417b837b205e3f841558e128c770b6c19c86a30c761d7c17b92f1111d1d7e03a8073071600ec01f88e9114608ac1bd8fed0552380231dc2db0672457c42987f907a21af49cb88e906f64892121c2f300ca0ce41e8874f04861894aac949705ea0a4c3b4939712350bce121875f05e618943ee42f3867218ec3a786bd00ea0b6c03b85d70ef601c423f831b0f1e23ec01d803f0d46182c7f593b91c3e411c19d82f28f1f0b6c47e477b85b623f417a955906720bdc448475f80ea0b6c03b85d70d7a1d3c19c803d007e1da43af82f505ee55644508893111e1a8c1e58741260e0cec3b6c33d1de91da635e82db067224744748741075e21d23afc6bd0e9e0ce43af891b11ca1d041d788708ebf01d416d80770bae1af419c863b007a1a8c30593970c9e4ee41e5882111ae1f1c10385a88e9f0b6c19c863b007a00fc33887b506b20de43a786bd0ebe23f447d88910d46182c17b93b88ebf0b6c19c83d100ca2474449962512351d3e3da8671067218ec45288ff123e1da48f94243848625aa379c627091d1b1e1a0833f1c410b6e38882430e9e1bcc47686c705b608ac4bc42db84861c443a786f300e600fc03a838b05b63fb23a7c2430e221b1c01e803f130e1d3c4768325219a1d7a3a7c243066a21e23a0c32126251bce19c86c7050e18ec12187b51202216449046c7848600ec01f87111046229a279c569034d0ce627983388ce300f401f8a8b2ab113ce192847f007a00fc86688af11660194465433988fe090c46683390e22232219cc47f1156090c46688c70dca01cc038807500ee18b43058339117613cc115888d0c4a2174338847f00e201dc03a807310ba189436388bd118e16749889497116e0a1414985eb116519c623f83af292e0a4c45944f38e82192c121847f119a01c401e803b007e010403b84f3262222dc3388dd51de211b42638ef28ce311fc46386b1067a4e7c46544f38c9600fc03a80770bae3ffa19cc47f115611fc463860b0c5a192c358803d007600fc03a807709e6223416082f51196175c19c86bd2772081e19d820689e711fc463822b067311fc463860b0c961ac42ce86e5007a00fc020807500ee232c2eb86bd273e16a477a90030ffa13cc19c4635807600fc149940688d70f2c31a42438486192c379916484872574121847f1181090e3a7867104862284447876d23aa20fc85a915f1121090e338824311ca431441f90b522be23ea121c07300e201d403b8c47050e18ec12186e500e601c403a807723aa1e5c42391c90ef6029c23590bd10bd1dee8ea883f216a457c423877d04860a1c30c82b104562352338c74f08fe1ed4338877b111919c63a782430f6a186431d878f1142246c14383b50ce11e3e3da878f0d52475c3df83bf10cd1efe35491d723aa20fc85a915f11e11d3e01d803f10451d0623f86bd119518e626e857284872b6c23f803b007e1d043a787df048622dc46c88950f7e0f2c31c47bf924e184c23f88b7007600fc416863990362422121c6391132225c12187d08c7318e43f082430f7e0f2c3f287d88f7f11fc3df47e5807600fc40d47e188fe00ec01f88bb0796206c48646398c72184c3a4c07300e201d403b919e8c7318e446f88db0b1a2384121c575048518e6356874924a218e23a4c6bd0e911f7e3a78741125223a4451862712ee184c3ef847f11920f4447e47df88fe) (ReplayFast.packedGroup 6 0xeb4566461da36a1872209c4ff082523f62c68aa091f75364a6e81a68c3b46cc63242db8512187416d48f7951a0f0c53748f587960f1c53448f3875e1d022b0c5611e2523c6195823891db138c40d48bb88c622ea474d11f2b51239634e851107e600423b2c6c110161fe495b85af0a3e1b5a328c3b9152d0b26a2782c90e1a2d7447487650e1a4a5c388929b24b606146418b13156e319422a88e50ca123a61ff88ed0e2223a2477c33103220e92474c6c30e1a4a5c92d88e90652301c54f8611180a301c5768a9f11d6208446b48ed8e1a0b245ae48eb8d461f1c3fc85a90db208941bc835a91d34c4463048e7980623962538c22903f0a4c86748139c4606e47e24805a0be41d41b490188fe33b8c0dc8dd88fc33c4c78483691df110061bd86c30db50b263868c7507fe513c3f0870d080208943df87ed059227e23f6c62505261fb2164d14b05ea189414982c90eca1c3403386eb24c21a1c38193b70afe18a49bd44018d860dec20096288fdb4c44a9d90d08fc32014a2787ed0e1a0ffc18f837b0fc22842328c6110dce0a1c31882f70ca2207c3f88d8910251d9694787648fdb1c3455b47658e1a318239cc08124e5153e13d828106bd14568be8514856f18cc3168b1680030a9400041618fda0f1c1e88ac48003038413482d305f2000499b414186b60cac12b40c781fa0adca62876480ef0dac10591ab028101860b0854f237e01da006c5f30bf611eca628842801709949738739018e002c00680608aaf05ec283855691c709dc1ad48e1888216fa1cfc323031a0e7a33dc67b0731237e0c6873a91bb115489391d291b71acc28b48d98422083c04248d785ee549a46ac45d07e1233e09a802b046d04de016802f07e221c409b48cda8e20e72465c091033d130622384c087370edc1cd48c983ba057c1b5814129f243e2463c25d04be020c0178428802f005c62448c1802e26ba45ec017184d22ee00b8c3c9173005c50648b7802e30da2b6c0170ad922ce00b92be86fb005c1be48b1802e56ca457c01719951f4e00b87d29157005c86d48a9802e530a453c0172c75229600b957e9147005ca8d48a1802e4fd244ec01722a9226e00b916a8e4b005c39245b9802e16e20d2c0170349226600b93f0912f005ca1f4895802e4e6a449c01724b1224600b92f6911f005c8ff488d802e47f2185c0170615221e00b91fa910b005c8c64879802e465243bc01721b10ea600b83a890eb005c8a94873802e453a438c01722c121a600b9146909f005c4274867802e43f2430c01721dd00c600b8030810b005c042485f8de21bbc0d1485d802e18849cd485b855244b242cc2a9054a3702416c2a9054a381a40ecae507a20f2c5b948158d2e4404008474589861d1441846f58c261a8c92e88150de9206e376950290230bc417142598c8e190c12c4807802e11348c5414182be0502401c0f512cd0b7631b82dc8ffb06dcaba421582fe08523fdc32918f1115e1d884568fd7182cab447e98d462f7a3f2c0d916d90fe637383f88fc31ac440143498c2e0d223dbc1710f6d16b630d85ac8fbf1ab45e347dd8d424daa366c3c30d99169e08485a680130b840044005855600123ecc0dd25ad1f46192926e8b570c942d5435b864a0d6a1b0c32506c10d76192835c8d730c9435c47cd83e24fea3dfc315296d1ed619292328f2f0c949d143478bf60d1a3c7c6a72ad51dce19293dc8e931a8c9e047458d4e4eca398c6a725711006351939e86e71bbca5d40ab80725092007c28f06e5000e23684010e6202ac001800f003503260f4815b020e14a406493928e770edc8cd47198e8a474a1cdc18707350e460358053009e01bc33f86850d660e4231dc63b12e91b760ea81e71e8119c6491890300ca262231ec065110518ee44386358b3224c230ac16b02d21b6a2f2c67f0a7d169e0d888b086bf0c941af441b95b6291a10ad1690ab908360bd820d0429032639d87cd0192003c20d44ef8066037438c44ad8de20ca49f5447f88724282204c7f909850d0ea7c814686730b4c168902485e73a7c74982cf1d710b6618292b305d244843de42d5863e0dec19c4245805200b40d34243a3ee069a0b9ca5d146e0f1c51d4143864a0cb41b0407782c2050a020c29905d500fe00b804f238500f61b58872803700e423684392471005e00b801b063a1dca00dc01b0e921aa4121847f007a2414457803f00ee224201fc797007d00f601e801b02e60ed40204173808200f401f801b076e1e5c42d40758bda17f41644041807a1d2400d91d5107e435c02088450ff200fc1bc86a92905010623f88cb0ee223fa01ec03d2a12006a01ec01700ea23c448f86c3007e0de400d87490d52184c2ce86e3064a00f40208847108a47243fc882b0992169c36e84ef0a8a145c486403f802e00f401f835880ef1c3c52488fc80eb1ed400b40739cf20b5c7db40719c9a3bdc16b8f0080370bcc121898d0bca0bcc23f88cd00360bd417b9559114d006e325807500ee175c179847f119a18c4121898d002e006c03a87b51242095c480828b0786559416c897c80773a8482782d72019005e338895d05e6005c1228986802f005c179860d12d5005e00b892511c61a9c0b9807100ee19c426282f300760104246896b0c5e11fc039807100ea01dc37191292286211c460840905ee15d444e919f12a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2da6a6d9137050500067748fc11f6a3f547e78e83068200025b2c03110e20fc25b0c92320d240e41698ea691a305d42ae808311a208ea5a5cad503f9299e5a08b6510762d2a076c5d101da50ac53345d18ba23b7476f833b1dc12d66895925d0d422d823a1cb590e863c5c19f8ff896b31d0c19e833b1de51db63b68ff49507081c7ff428d8c1a18441464a698d5a1eb23a1cff11e1a0d0482f46558caa1d0a4ebca6907fd27264c689d71f8a3f447e58ee513923d024ebca8313ad2af601a80390066376a54ec23b26762af20aec15d02d23d7a526ca4d1d86057c76f4a21969a1344491832105ee0a2c4848a21153a1a9c02c4a8792122a1a5a6c64b2bdd2d0e79589ef20da0cfc8024b3d8c9617345504ae583b2074c7b94abb84c209744d74aa1957640e455d8aa0840b192ca49401981da081400c4037806a00dc0198dd494d3192c26895ef0d4e1b5c41c883310021c6cac680c118f525f618291a892073f5c4818fd51fb63f3c7da8f451f8e2a0c19d804706d64d4a3d4c1cd03a63ce23b0c97d15c91d0e3a18fda88ff10243d4443584f20e2a055c0ab1e0d081621a847e8033194c8bd820514d200643b041cf839e3b0240ac6831029298653090651ede0db48104a63974a2e8460f8ba294c329847ae83691ea529861b583712025297e5318a61183e297a59dc3ff145e28dc9db8a52963b26042ef44cb8d0e132a58cc64b0b9a1344491874307923f540eb8eba962f11349ac4b1589f2140445a81810dda0e2c041855d0da652c457784288e8713444918a53147e17ac52140198e860062579c64b0b9a134478e8edb071e3c92577c5a323a12bb618d89350ab92b960eb8e7495bf07747bd4ad581e2023c506412f839a2b5200cc019025d2a2e0238a8a95ab074c79a4a9f807203b454f4a97808e2a5a566c8b50c8e487a097ca65025d2b0636988b51581194e0b186529583447c2a14109821250aa55dc26904da2aec7fa4aa395464162550cabb15412af62d2869c95770d8c4d74aa38872414a550c26b1fd52a7e21c91b8870b09ac19f8384952f012c0248f50951701240228e5e93af128c7eb89d6950703a46ff4a6b9a0609dcaf9823a94cb29947a383411eb517462e8833d067e3eca534cf1104d63bd2533c2071de9299619e833f1e9101d603a870a949f013c0ba94ef0aa20212526c16502c6056c79d498192fa26040ea81d11cb5292611a838706b1037e25784ab17d5037606f8a4901b9195632a8e7e949303a40718dbe81bb37ec06e8e7e81bf039407680df1b991b7681a836b2091195636e8fd08ca705a40ae8ec48bb319542ec8652948318343509140947b0cac196872511460fc2516c3250a9e43b42ea4a219536129c5514a1f8c0e0fc21c2c16526ea0e1204dc29b01360bb24f6cf0d13da3b2a491c64b12462baa21fc053087e02124f7cf2b1c7e3dd484c81d113dd285636a90e093f301444fc40ab81d63b3477a8f271e52057413480aa87df492421383ef0a31283695380d493f31c94018821706c1073e0e781d51ee527be0b1911d18e127b676b810b1e41276e16782d31c95131e07e84c6919305d40aa410b821623224ecc16526ee04ba4ebcee90cce3d123f8c7f116b9272619e803c938317bc2ff848e936f26dc81b82691fe526de135826d1fd126be4d789b704ca40524dbd039135f099c136900c931b3eec1338fc693170cf41a08fee931322e4228924a807b056c1b5803d29f20e0a4c3d299006120be21b81b9105d261636a853e930706c40d98dd2886f37dc21b49819e663df40e78e7080170b44005497d839a177e4be81e30bbd25f673381e91e5d25ee60d8bbb15e21b345c149798a461264608497790b23a646e282ab1d09032625080c8800710e4001495d80ca28523c9c9dd12ba1e4c4b8c06507fd25ae203803092cf2f4c4b2c2470fb9257619489e492ab21cc247495393ae27642c389da92a319f431086250e25252e14782d9058203c4a7049498c4219f24a3c87322791e1e86b90b506460f1c3c34945a18a211c8e4926492874a848af437f89b6154428b4017809a005a064c0dd01910186085843d06fe0364030409d812e0274177493d806a4cca3abc4852651113e22793208a4f149c5268757299124de9c393e4926b01fc59e492d9da63df40da8df091ef009c49648f591ea23da10fc21f04b5040ea7881029267020409a8514925f43d4555492b864224aa47bc8f7152d16460d781ab1dc5060e10781828a8f1ad40d34189830e26542a38a3a830f061c4f281891795061e0c3818f14090fee2c883fa925b0094199492b863e2dba494c05104ea0212493c11d0d3a494c0d34915905a2452492c6310c5e18ac57947f1969e16245a445918b2257a452745918b2258322b0c5611bf23f240dd8ee28ac315840db87f092472c342538af09243282c38ac71513dd24262538aa082e705cc1e68908923f129c486491d82c22c9218dc07d01060c6a48dcbd509a313445db49159ff20a9c717491180fa1edc2b9490f854e38c242cc8591d0e0a9c6e342db87660b6a486cb83078e308a485cb97078e31f2484cb9f078a2f6a482c90515860f54516490587a20f4c51048f794d60f4454248f591ea23da481c039006e00cc702490192022f6c5cf83c3162524064808ae307a22dba480c3cb078e2b4a47fcac314d2) (ReplayFast.packedGroup 6 0x1c6c5ac8a668de7081c3b68a8289470acc00782f1016e025427c857309451956376811d0e1218222ecc6ed023a16a40d0864729de57622d4d0ff2add128e3868582892f3b940dd8dfa886f20bc21b89831bda3b3a159c8b5001e13fc281864b05e21bcc1ee82b3092e0d74347870b190e125224bc2b30c4e1bcc0078a4d09fe128c027817511a2201c24b44a3856647dc313800f09fe192c9af8a4d0de60f7417a8bc709f2140428185450caa25f4aad848f0946240c50385d90c1616a24becd4f0c4e297c18286ed14d608ec384802b2c6a07ec41787e7163a264232ac6f3001e29346a782b323ee189c27f864b26be297c5e384f90a02140c2a286552ab6322c24746558c4e0c1438686ed044a29ac11d8709005658d40fd87e713390ace007864b26be29343798a5f060a0f745e382f10e1a13e428184ed1022160c159833506ba1a3c38585fb0ae6293c8d49231163227ba159c00f0e1a160c325881109fe4d7c52686f314be0c141ee8bc705e213e428184ed0566556c2b990df149e1954481897d168648c458c49039bc238d40da8f1c8cab263448142b39a9e003c38685830c9620449af8a4d0de6297c1828bc705e213e428085030dda151453588d10e120acc2b481fb01ae2c648458b1d0caa2f744c84a5f8526498488b868f267601d2379cbc7001e1c3427f864b26be13e428184ed0de526762ef8a5f25763e0c7e78ee903622672379c2c1044a2e8c5d28a4d07c6060410d838b21c2157493083350466162c22686f30aba478c226806f05e21c2c35d85450b062cec2b994ef1156035c4f7d08b0caa27bc5eec1b7037237725e3c00f149a1c34325935f0a0615141f0936d07be0b045d182250e16438434786bb0b1649841ae823b11a2086416386271676298484585eb13ba2f161d783bd16e92cee1ff8a6394fa1fa2526c08326b928e62fb868b0e15285e8928c91237632340d48c8e941b06e46fa49cd9f9a37f40d98f80870b27341c249e9938a283c1d889e4939b285c4f483b1139907767a18fd303ba3e024a2ca07128a4aec50b433986720bca501c2cf05a639da4cccf0303623e424a5caf11602161c58140c995463c0c74e8e1920aa03247ac494594fa1b0435f8a028d630c949c445a990421f1c2d486a30d6227322d4c5a9040e27121f7d565084e00bc12b40e58e2a29844a9400f81ca142438384fd02f653a428386ed0a8a2664178876b2a2615740378083248a0fbc10a83df001e251498c808f00be162c870934a928b1dac3838545058212344cd8944801f05eca74855d01064914037876b0e0e1bb42a2800f0402097487d810f1ada530492d88a9034e0244160848d128b08941a786bb128a29f41ff494594c62ca43f4cc19094e2fe21f7c3ef0fd207ec4a247e9812e03542c590e112950fbe1f781f91fba1d8452f83ff14aa292c3f48a42933717bc30082c6869f05ec88c834f04192666072817b29d215141f082f10aba01bc92283052352035c1f78997963a29545298a4b14861fa41ff43efa1f6043c1f74487803e067a23ccfdd1c8606e484743ef83fe496c45b41098e2a29844ee40e58c960bc464380e502124914921855d07de4924213807f064a00a401783ed0476017c160410981ca04240c0817f07c50426072855d089212dc24384790211264e2468ba102a5121e2ae8449096e132c32580e505e2321c0848997090e08541ef835d04021c2c46887bc890f192c178855d089212dc4cb935f090e07e47ee8761149a2652243c1fd250504265d1870a81cb22d424383e10c960bc4643935f085a03942ae818102ea042423c8ba102a6189c2488461060a03520a9c7152155042617a81f91fba042415c8359060a26044928b3a8213264c1f9899a81cb192c9af848707c20bc464384ed089212dc0a98ad51742123438a8fdd1c7e3cac7d581cd01ca04220a9c2f10c960f7422484cb06ba12dc216935f090e0f8417a8c8713260af4953892502a607f4282cb1d1675121e45a83e105ea192c1788c87102a4d7c216899907e61124282855d02ea266c3768091056a4ca48fb84870e12191c08e95d90341266e5d083ff140e28243159536933312dc4cb8993012e28324cbc09100be17ec38549939742037424687151fb638fc79590a71d82058c0eb84a11471017e02f80b688f3205437694ed15aa4c6438484b708f24ac24c8c999132e264c4c887e913352ee67ee908f036e3cb25d2c5f3250d2e8e2f6961a97432e8c5d08ee6974755440dc81b71bbd2e869388dfc971712747554b779f9e3ba40dd8dfe949b3f747d781a91e59194e3298a4c96e70a5406a442d888610b258bc17b242d1b8645a86472ca1054e17881750aba2c5c22484b715aa1c2c0fe85fb28d2054a36fc091298d19b636f866d0dc12db6a7781fe965b0a0c1758a7f843208f253ec60b14f31a8c9e3926294ef29e45568a7f14fa1fa453b474f8e9e40c2594cb292131199e7f1902f067e3bfa06fc9af01be26bc5308b6c81bf2d3406f823f0ccd2ca6836836b1ee9251606b80d30b16009c12d46dd8dba3d623f0d0e71ead0e167ef87e1070a0dc67ad905d06e2403a259cb95151225145ce42bf857e12ca593c5f32b1d13ee27d8aef0819199e1038ef50cce3d2a2f5cb2d164e2c9459485eb15852db64ec8f2b20da535484549d99e06410481a833d13b1)) (q (ReplayFast.packedGroup 6 0x4d7c385868f06c208e401394a701a610dc15c40778c9600dc03b80ed0d1e1a3400c83250a2a28b43688009250647dc10a854526ce032488b80e480ef141c03b40ed806e192c07640e583460392076c2f1068e1c2a01bc009042a0064376864b102200dc27e850302f604c43fa855d00de0424347868b0e1203b445b80dd0e2a26540978f7f03ca3f42076c3a30bea03b2084c03702f61574922806f2a260bc400487f5003204c428182150a8a4a9c9ed80d7019222dc0a140eda81a0e9445492ce81cb1ea47ee40dd939a037471981ab1f3903760d68a0c819311e44c84037916a192c4088009042a0bc49af803709f21c342c19283051a1c544ca80c9240a47c42b940c9839e3f6a01bc0370c964d7c4088009042a264a01bc00909fe192c9af8811042a260a004c009006e141c28180778ed61232004c03702f6140c32588112a2600241ef847902a5002601b817b0032140c3258811001e151403b83e315da53a40ff92a700121aec9d38225167629843b689dc80ef00dc0bd855d086201bc1788a4d1172544c8a285030a0e192c4088019064a0cd400783e1056653a406493a706b64a9c195821f0ada2a5c4d7909d20b63de4837807706d64d5a064ca4d0a061bb42a28225047216941a786bb167642aa03bd02920ae425c167894a806f006400782f1149a00dc3de818107ba0324347807706c1032637692a70e1657642fb86b080ef08e401582191ab21b84aec4037949a003c1ef87bc803300640bd8a4d07160064a11817b026a544c28385030ed6123401b802505e2034c10a90fb1fba03740828b1d094605747ba909900ee41b201bc019284605ec87d81fb0032003c0bd8a4d119e544c87d850329ce192c40884fd0a1204d408890ed0056508c1ef825b01ca19548038b4d20de0cec8474019801e0324084801901da4a0c01b40ed949a548201bc64b040a47dc01b80ed034610da102ca4d257903b68fb864b006e068c5268545047e03b436892a7040903b64c887a9070500de8b68aed07c50066084864b05e2321c52680c909da003c0e2801902ea02e4a89855d228a112411f848d0aea0554a77802b020a0e2c21b825b12a600dc84c902b06d241b201bc0ed138900660e281090c960bc46438a4d0e1a0324276800f0a8a47dc45a81fb07de576435a870b26be10b48b686bb034e08fc015803704b62a5c1468953140e0e1427f8b15139200645944385891a4d9c1f982eb0e920f741c243838ba22712146c90316ed0426526870d001e15140bf935107be544c922823f0de5037e4e789bb076a267a064ca4d2a4222d4325935f01920bc4408800f0e0a1c341f1828d05ea2bb4953916d0d76042406f83830e2a26544be9205130d0e0e2a289d721162f747ed410982ea2344a7784370e2a1d0c4e240df8c962bb416682f5051a07fc00481090ca607142a2856113ae29841ec87bb0f42422c5ee8813178a26341c140c9949a0bc43258811001e1bb42a2817f26a208541ef83e12a2622e4922870d01921edc0f988d1105e2b3406f850109f2160c488815504ba17fc9c386bb096e1d0c2f58a77100a24542b8801d803a3a7206fc0df0e2a26cc82b874305ee267a06fc655169a2d846678af281930bc49a89245089210c4526817f117208542a280df09f2160c26686dd030a0524566825d021226748458a61019223fc5e282f714e12676146864b07fe2d34491891b0d4e0a2c1d78321144201648fc8b9c8dbb13b42b985fb0e1608fc59e86bb096e1d0c53b89150dba41044cc89d8896f2d341038b3a81bf293427684b7254e097406f8e431e5a06ec847498795ca55724c1d09d1fba076425190aa92fb0f8c58e91830012009c53090090e8626e24b5c29f01a925162f785ff09151ef63de835c91e321cc4b58b64905f23bc0aa4807a81a23bc4c347bd91e20d623b6cfd9211206e471e47618372387232acfa9211206cc71e4643821641122efc2d7201517660d88f808b531c941ae457ba1c2087c1ad43418cce0d0419e8fe08a0b503401844a3947e129c521449b86da002a1f7c6472bb10ae60a18990856700e40198e3a801f003c2aa4205a48a0fbc8a241438ec2177a007ca39001e0bc41598205265215d423d86270122140415c83df0302050c38485d88287024428186ed21fe0afc0d38143022a2c5215cc00f05e20acc10293290aea11ec313809109fe13e428086ed093617f438486430caa1a7421681a703420fc4a0682b916ca1ef41f094fc8937003c32582f105660814994857b0aea11ec3138a4d0a02140c3768545057e16a41ac86d1257a1bca102c00f149a0bc432585010a0613e415984ff0a8a128c05886270af614142d0860126be45fc24d83df07ba08141619487044a251224dd4850d16180434c86ed06ba2a7441e8cc507c20c1489a9319093651ec6708d2d1af236740b18043231252a2282c4a30c4e003c27c85010dda1db42fe87090d3a14141ee821b0585141600782b3094611ec27c84ff0eda190c21683f10e122b5437685010d3a18a4058850305721ef417a83e103fa4a0c0fe83590a090ae652682b9153a0f8c392806f26a11db600784a3056611ec52685030dda0afc385868f0da20d84a90864b001e293495e84a30af6140c2a286f38de61db41ff8b5f183e2d8a3b6c3590de62cac1ff86a30d861b5c41c8833101a) (q (ReplayFast.packedGroup 6 0x148c500812716910d5e500859313ed08ce8fb817909d2093411990fb010228e4213897884671374af68ac282f32c940c981970ada13a414883570656530411989f906b605e48ec91f70be64eb21abc357166e1c4a4bcd08d211225e48434b3783f252bc4c0435786ae1c4a2cbc3ff18c2106c06c859718512c96a1e961e86af47648fb83568f6b214c3fc885523921ed434d926a963323fc1ff4b1594260ef41df8a7a849b09344f4c9e9077e0edc54849e9956a0ecc5ec41f993d207e44f483b7077a2cd254ccab715120f1c5484909953224245584af38c2656e2576c06517210d5e18a835695cb2ad45ad8c010e5e31ca564cbb7180601945be4ac3974226e64dc83fe849b283c12689a6953b19841f1417382e62f6c51d83d316dd299e4e283bb134d284e55a8a0f07722d6a4f5cbbf154a0a2481e8bbf18722d1c4f586ad064201624f5cc39177e0ec45a3448381fa120c626490f94ce3fec487904293cf0b4c1678e908907495c241449b893634aa4d6c9eb139e0eb44d649a993ce284c1da89a894ef020453b4a9781020e2a541d0c920f129de03c84c494eb0ebc5de44b5896a2f1453983cb158529ce5e28b2493972cdc4e58a130762279a538c0fd265129ae03e91da94cf299c70d82ab1fcd299e15482a51c11046614c811894bf4b0ca0a422197120a84110835a949f111c22083f0948709541764a3f877e29ca514c3b5077626ea1abc6210dde17ec231934b174a28a406380790f864d0492685130cfe0c941ab8134936b26d45648ae6875306641d448e791ce320a51ec29721c90866870821905d20a8225dc4bb0972021251cc081264928b6148803086ab08cc1aa44ef8e6e13ba4c0c3ff01b2318481e8bbf130230e247fc8ff17b125f632c897c917b0c9427188bc9183180434c88c10755277e59191a717d125761ff89e712ba277a510c0b111e128365da806516f527be7918fa1035e38da4edcc7517a201945ca46cd97b62d745cf8c7d0d9a2c4a47fc8ff191127665ec8bdb17a62dbc37a8bd093af300c0538ab6939b320c5ea8065173127260328a36937328444d5c9dd00ca27924cec99d0bb3176416782d31b8517662ec8dc8933b264c0d78997932e0b3c1698e68932f39c41688f889327276c77d82d11ca5264619f82a714e926362c68b9093072e741bd8b5a930311ac57b497d8cbe18224a9c61b125d252e228844d0cd524be144805892230ba4320825504a2487a2dfc44d0b7d240e00884331b5d1b361bd86cc91ff01945ce48d78bfe225c85d48d186462e621fcd1d50c260fe4423474b85a61d2a2e1c0271b09118623080d480ab170c02a44918bf617b4248849509fe160238ac7151d01233e0f18e7c91930734689405d8d1617dc02e48bd947a1c722f8c5f10c06123a45bc06515a522c645194b0915f0ffc06c8bee9153119406a48a5a49e160244dd0bb0b0521c699580c3040120be27f95ce903b02dc04a90ba90272b6c4fd48058e1a575a001c0e900051f96aa4954c890f4a0424341ab832206aa3ddc6e72b4913ce04f84f28c23184446b44ef808a13ba172c09905c90bce07c82f28f5305dc456400d8c0600323d0cbff11791e4e3079568803703a400d477b8c5631023bbc6d511611d8619288a48e930c9444d473d864a22ba38ac1d303ae3992384ccdb01851bcea4a81fa8dbb26ac4d1806513411ac607f84c48ccf19fcae64655a8ea150a17cc3ff0fca3182065c0e101961cf417c465381ee321a305c53303fd17ae47e8aaa8bbf516c50845d985a238322e8ce1705ae382a2b8c92f156d1426029803110e20fa428c42e585ca440a27ec81d09fa2f9c1e18bae89fb207459044f9a27644fc3bb44b7a84607ea183c5ed0bea0baa181c307060602120d6c4b709f23b9c0d68ed889f312dc0db85d8896f3c6c7e681a91f39128e3c9835c893736340d68d10890f1c5c12f832b06b511e6a6d833304420b0a216c7cb17410fbea1181f687b303fc17143858c161844556438391de4a6c09a434f8f7a08fa1a3ce591b9e06bc7394341804e087441e4339a1a2495c1d341dd83ba07340e98f3685e7519c9b942b9890e22da159c0ff190d08162c186390b0907e65ec83af16b50756667803c82a7054c33341cf81d203bc0718dc4835706540aec32f0061054e1a08efd06763baa0a1c1bb1be504be0d781b11c65042631382c681db41a483d833d1e49039632380d681930ce417985df209902ae0e881d51cc1028682287611f7d01de274914c806f057c24d40198bea1dea007c2ef284e1dea004c461014100062aa800f00124cac000817b29d20064a7880cd0122043c8fb81ff03410066000817b003249142ae4019800205eca74800f00124cac00c854503f2265a00cc20104290006004800f05e202f405a8029004e53dc01b848900ee4b2c325800f00120bc405a80bd005253dc01b848900ee2bb401280192a16085427f802708ce030c526932b09da15149af8239028600044c840778dda191c953868b2989000658e8001015606a40db8f9e8033002400782f1016a0094061932b003100de3258009001e0bc405a802929ee00940618a4d2656151495e914500320854a858fdd177226044c84019803205fc0aa8200803323240fc4009916a0064004864b263a00dc03b84ff2506125452682f10a0647dc10a800f0a8a) (ReplayFast.packedGroup 6 0xabe1db86a10dee20fc86b8847101a0abc3658771171e1b6e41d8b968d972c0441d8b0a8ceb2b6c5a3447f97b22d6c5888b9d08fe1dc2323c18d1721184e5a48b4f0b0e2cfa113cbc9044e2eea259c4b318ad162637186e917b10d5e5fd8c1b0fd631b20c5c18b06ad148614c8641061e47bc45944d7880e00620c5c18b09ab11c430e4311a62243443f6807b06224ca440f401588ca118c00a803088e306649fb88a086eb255c5be418b85f2596c1ba818b08e231645a68c6509a64c44601953f0fee1ebc5cf881716264ebc55b83b30ce9132637487f288e30dd42c483fe8803312c62e883b18290dd6947818a85631a2c47242af95e21dc45c142278b0e2f2a0c5d65b16321b2c63086cb173e3164389806307fe1b6c63a86a10d9e0c8c0338975076e1ba42ce861323aa211c422883f0faa1df43ca879b0ff220ac86b84c909aa135c2698c6506ea2d7419282270316308a113c575215e28f493a88aa83170b344b9896f0c96300c2298949156e275c14482af056211c43ff8269044e03bc0c5944b05fd0dd6367837b08020b542908ab70c8e0dd236dc6a1173e0c8c58989010516237c6328c7505160edc2ce861300b206148578c23245a300a365c3ff00ca426a323c241218d05d6a118516815318bc611406380c602a4000870f14150106323804080c7018c38680a880c702a438780a900c600045f1406382ea1554178806329ce137428184368967318c2c38c20891712cc595417581522f5c0ba88a10e1e00041ff8c531902317c35086cb0bb62ac492d8bd109151b2e0008c5307fe1b042a293e089170ffc35086e324c20c742454175815200041ff81750e1e12365e78c5319022f5462f86a1076e2344245c4d3116a31dc365958a82eb02a4000855505e20ffc031870f23ee137445a8c8117aa20445fe935f0d42173c1db86f710921d6c146818502424cd4a6f81c320fe11b43b640a986ae18742458bbd0aaa0bc403180a9062a42bc05e84370a060372054cbbd0916018c2aa90af05e2456c0fd863902ea02a2245cbbd0e222f1c178848b018627a436d83ff00c62e843b59335091a25845ef82f10916030c36d806317424cd42aa8bbd02f61dac24683ff0dbe0c3c5ac46df8152476228ad2130ea9122e5de83150c421b6c0c2855505e20ffc031873b01221b7c994848b0a2a52bc0fc8a4d19122f6c5ae8b1318ea1a84190828b0c260162245c76b266a05ec054848a8a2b0c942aa8bd70a2a14642ae8407030216a2526c2f1265215541ff91f717bd1cee3108ba1174605ec4a5855c8db7155428182f1149a0ffc2a2873b01862f9c4f481850db632245ed8c03156e1a8430c8289238e016236dc9e90d7a2b9447f86a125a221143fc86db06f21ef2572c9e9047e2b9435e8be88e772ef42aa82f107fe2f9c39d4bdfa8021626032858917211cee0c29329175a4c5414288ff15922404350873b17b62f7c5714be98d424f849684be78aea18725efc71916dd1fb693087ed24b64cea576caed18c92e2e94787128b1316245c74b89a90e34725b6c02722460bba5b0c68f27112bce129938092c3275ca788e32925b0c741ce88978f5e212c9d2459181f64c4499441a9925a16446fc81a91bb1112634b868b08911d865b681fc80c70f7c03144dda3ee4ca405b80950c71112634c8897185d02a6a898a6680c74db4031403781c200da031c9610e1e258403180a9032206540bf83e12a26299ca06935117ae1554221844916c902a60bf83e12a262d82031cb8b03e205fca89896126a215545eb83ff0422080c1f0871107f6146c533818506ae18740318193032e13748fb856b0d4202dca6f85970ec21be457988490eb607044eb8b8901512e2e0bf951312c215541f08a670c7218724b0cbbd000225845c588a117c52e2e0008bd526a211242218555000222d463b8c531416084460e841917c62f7c0f8870d19020edc5c5908297c73074629858718bd2f7e5058d95215e13746408bfd0ae60edc2ff8b43210641f42368e2c97a30ef45ab4207840e41ea5e3c1990c392ef62aa8713251e18723b0c1f9049a0d742d487610d36478a5dac0d504012e262c98bbb08d62bc25bdc25105d12dde7cc8f13035e38a25b1cf25037638e25b0c3fb074d081e7cf9063208e3dac7ff820702152d661268b5896bf388478481af1f292d66564890121a52d36632818d17b52d0e37785f30bf6117ca9e4b3d86e63df40f58f2e8b4f00d493385a696771a0c34b90e90021270600883f3138126464c8903a91cb1a0c34c869711c92646714905d21a63c4c4c88ff6966f1a648d783608d8f375c3638e02962b45cc2374ac3851e511a42dc26d10b5023604681e10ee9299e2f985fb0cd5002614d800894274de41d3829f11e127e69249105293d112e225892893d741e41548e3692f3458c38945cf8c1a4aa22cbcba30f850fee2fa85fd0cd50dce0ef81e51e7d05e60bc86830d221a6434b868b11ca0dcc1fd83a991820be21b9c1790c0217fc2f785f706e505e60bc861d0b9e165c1d482f882f318740bc83a9164922765098b1514cd1bce14993148d6f0c1490d83e304360b020bcc1790c3a2c94a7383570de606b21abc357142108ce44e835c82f318740bc823305f20c948fb924d049a13a4924945312f108ce0bc824d030a08cca3689eb0d6e49248468f1b210e)))) (q (q (ReplayFast.packedGroup 6 0x1fce06080ed0a161c342c086d30eda22d42e68bb88a17030428591f70df603b43f994f1099213723f9c0c10a1656ac55c86fb21f622d407687458b9a0a32285c0ed0a160304a7e95ab157222d436987eb21f61d145d0809115aa07fc8e0814f034e503447893cf0fdb132499447eb83f6508c0d647cf96222b4c585837b25f1142e38685830182136c369870b0bfa03b4a7e95ab157222d4285940d074e23bc0ca83a311e243ec343911f0a2e02e48e088032bb1142e38685830182136c369870b0bee17f445a80ed2b561bb428583e32352053ca1187cf048a4c0c0d3892701221404ad4930d063610a2285c70d0b06030426d86d30e1617dc2fe95ab157203b437683dd0716336c9a782792bb2508c3e7892729c2142c24a47cf969610da3dfc70317421a1c3ddc09129211e46a1194310a791e0e0a680b9105e2d92394c43d0e511db609d813925c244323b2d40d260503b606080ed09f722d438695ab086113361cb8b4088632d4c5638b2b16aa1e0c5ad41278d664c4427d40ed818256ac36988b50e1617f42fd870d07be0f84076804f03de053ca1181f321760e9c31784310b02418483c8f1b208a3abc7ce812705a627fc1bd8ace8863030445a95ab0da61c2c2fe83a70c5e10c48309079208a3abc1ff82d309230dec56944318182136c369870b0bfa0e9c2fd90bb042217dc2c1843105661404248881b11ee536c41e443181821b4c38584db116a56ac2fe83a70c5e56a488f88c70b9a10c4141876520c510c606095ab116a173455d84db2b5213b4369870b0bfa0e9c317851d11b210c42209063099a1d9611283ff08fe0dec95d8b94899b054c3a192fb01de10440b6872907fe01244b689590fba257a208cf19067e3fea076c3e107be084406095ab15721c34369870b0bfa22d41018411099a23bca0683a7074604d412f818503e21a1c34d853d15c22b042a182b3088622e40d585cd0abe09841f28283047a13b428c8ba30b06028c23387650f220ef419e80ed0eda3b323c8c1c10eba212c94a907b1ed61db61b58b9c8ecb2a2c81c8f1120d63a9c8368035024610e407092388197417c82e8ea3205e0b4c24e80ca8823084406095ab157222d4369862f0eca51cc3b6858109c610443bec5430ee34a2c45c476da0c241e47b48f1b06d6049c5c347658da61c2c2fd88b52b561bb426d94b10a7a110c214802915de03542808201222209123a2c4db11d2144a39dd4131d31082607d820926f51cc60d78f1a80173a8c7ad800b201d1b9e77f8e15035e3e3236fc70d0c391b6e14486e92af112ae2558bb2858b464414790c70c4253b41b182c48daf08943df462f877a272c1d789b5178a2f943178bd28d9f225c3b845af8b5e2f32365c3b7147d19468d0865089a7134c57346c1936a0ef41db8ac48b0f19ec2c38b388cf70ee41d783bd1529193e29185291ecd193605d92cd017918de0fd9423086d18be35393a08c271a8489545e9a5c64b449638a9a8bc7191417745cfa84643ec03c95d889930c4c42b42db88aa0b6c1d984c88b67036463445af80ca2e4a264c66f0991167e14b8a428b1346944ef4587875e0ecc540454b8d421b5a2a4c6a1125d13e635e88f2899319dc33986790992158a269cadd00ca2c7a12ad0c704aa0e62255cbed00ca2de220bc60d0d421afc3d68a41108e211440688010ff216c42d7864d2b0a1b5c1328417095605b406c8728898742142928f628967214438d92d0891b0f4427c4397877a0edc599418b876e29ca060c0570182062c50089f7099a161c50240c183161c3c0c5870d00ae0e5c5008a0b141e183450489f70c5e2794436886b07fe1a8441d92371012202c406854b0a921c6c41088390dee0304327864d2b0a07e412683b505ea2484077826d0c4e1e44a5492550b9a0b341e1824704be409a1ccc3092322431ca5694ed21c22c9a02bc0570e1a062a02bc18b0e1e015a1abc18d00c719ec2f440578316018c02b84cd07fe0d5c6298c8118be1b0435088b518ee0e645ab925b15620efc2ed8847101a2e6488b92971b6e2c3431b82470b66148c80d43998b3e1b8c2698b990e624eea1abc3ff00ae0e5c1ab8c7b0732496c55a8b9d252e2c44200d63d0f9e18421ccc3ff0b3e062c2668c630dce315c2698b5b0e8a2e721abc39707fe062c02b84cd06ad0d9eac283670ec90d5e30686a10732184c92d86e3222e4a5c1428925080244ac4238845101a1fe41ab86cb2b0a16c43dd83670db510064928aab16060efc17b8a4087331f7c4238845101a1fe426186ca872f22d40c54227a22e224c2d540578316015c1ff80d9177e30d46148c39076e1a843d68847101a0ffc06c88b5186620ec605405780ae12cc02b818b072e0ffc246822707fe22d430686a10dee20fc86b8847101a2114365840106ae133c6cb4397876e089a1abc40118a2161c60d42af8262047a02bc18b23ee015c62b8c811802183c45a8c7b0c563084afa883b0f9e193202bc18b23ee162402b8bc917aa2edc5b786cf07fe22d435091d317a6211431587dd0ff21d941b386d880af0edc0c591f70b9e16241ff86a10dee211c422883f101a200486b88b5055e015c6298c771076307202bc6cb06461a841db91f700ae133c1ab40578d4247dc1cb839900ae178c0c286390be619f4557876515511b6e608876518351b2e5c786db1705) (ReplayFast.packedGroup 6 0x11ec116940d067223bc0f881ef012203341e09261227a0b64347869b0c92228c2a1422d81da030438987010dfe002c17c80b98dd6136c988884325ba58cc01380250126025486883c10666215a005c0ed0e261bfc10880c101724b4c0f782a701da1c4c11680b903de1c0410780c1001615fc1a482dd8032123c1d188850d1e1a6c570400b81da1c4c05c81ef041e0304988800b039f20bc003853a8017030405c81ef045a50340c88195003603b4389931107c2207c11e92d30dfe0f7c2e6800b039e57bc5948b2a839f1d0c1dc890880371b54458400ba5a603041bf931109da503440f823d032a06440f781f10b9a2a84005805100620f9400d95ef14f62454820401b91d21d0c36383ff20c60e0400d9080801707142858283039e2364af783ff02a6002c1bd88f8845b02e40f792d301da1c4c37f8211018208b4153c2a70596113482842cba1e214ea153c4db26220b8c2608516845b02e40f781f125a603b438986ff0e021bac1f083df041e030411690cf07820b2c5d1956f0d1a1b54153857f05ba0064417853a854f0b0487080ed0e261bfc0609311054e151419d8a6107fe24044ed89cd0efe2e7a19dc7412bdd0a9e153853a845b02e40f781f107c2083c060833b045a15fc0078349905e0cfe98d853a845b030407683df0e261bfc05c81f106760f841749417045a1bac26d9311124e1b5405f85cd211657bc473834920c60cfc7ff433b81da02fc05c930301da083c19d882f047a0f841ef82f925a603b4389931107b324044c8433b81da0be406080b903de14ec96980ed0e261bfc26d9311054f001c28b40bf915658bc40440b987c20f7c06093f7017e053c05c857f054e50348689173074e201c1d2888514fe17f414f84e50eee44dc2e6828311b2100c5278018854f02e41d7422f957a2d7c5bb86e71dda09b419d8a7b10b2243c153804501c205b46f78e2b045e10ec946433b84da1044363833f02da039c7688f151ca208bc21d84ee856f0b4c42c400f892a003a05cc0bf03e64fdc060814f110e508c07687130dfe1c0437583e107be136c98882b71ab20f642a884ff01721a7446c833b074e287c403433b8666536c23c8b7b09f6118215bc0ed0e264c4406084db017e508c37f8517056e0e940039114856f08440768713262202fca1186ff0182136c28b84c103e60f841ef82b7275e0ba4a0b84fb06762dda27dc4fb13321d0c4168a7a89f7202caf7433b8dce2a642ee88aa856f03b438980bf28461bfc06084db0a2e07cc1f083df08c20adc160936912022d8a15bc2b72aa658bc59a833b15c511864808b76817f4fdc07687130422083c06080bf0afe118440383a50fe6139434790f10a85118605f83af81da0be21cfc461091d0ade15b88f485bb433c98d8018856f0ecc1dc891c817f080410880bf22e625ac1d340bf81da1c4c380931104220f8410080bf219e19f45b940bf817e03b438993f70182154446c931107b250c42a283df07c2050caf7880b16ee57bc40586e711ce246c1ff82dd078e09ec4e685dd150d050e3178143056e58bc32888fd151d0b761ff95ef11ce202c35e8207139a08941c28a790fd10ade31783b9028502fe06083e101da1c4c38082012622136c05f86ff0a7614f420a868f0d761b541d289250242502c016802b0b9a13ec867867d050a097c397907b05ba0adc89c885510a220343d3892f075e2094032839f16a120964128b2e925f45245e942dd8b9a2e7c83d82dd075e2b2c5128b6685bb2f4c16e8ae88e5f03b448044fb8182136c29e86d50a7603b438985cd262223841ef823d0852020c12d872f069203b41ef8a61211613ec455434987fe57bc48d806510160c844e687e906922a1a397c8e714c22e9c5bf8b310e5e2a32492c0c109b614f436a902d0a7523ce04888f29247127424c8e9a924310e485248f78876428a479d3031122053c0d348f18fee4172474c047008a3982472c049008a3a3246fc3e319b6086c06148d194ee4d3c23e838b07c650bc03784410062223446a48b396ba2cfc2c68b4e91570ffc5ae8b2b00ca2cd20a1c62f133227b40d88142914303b4389489381ee43c227dc3af07722a1224bc4fb17ba125a285d05f1eca41042858eac8e830ffc47387411235215e33e86090d3a1b5432447418d7a0ebc3a080651057248c56c42098dd602443e583c1060a082432486d5023a069ca0692611146444a10dc21b24c12046036806b071506d676381b51bc9202e1d7880987722a4219ed32b060a4c6219dc33b0e2e265c0d8899286770cf4169898b1dde0cec785433d90120cf419d8e48901339b40d88e4e8fef3aa47b08037202d048e1698e8c80173c241b8812300151fce98883a7074a0064347869b105e4c6c29f462f9f363c5c0d78e2e8bbb1b1c1538eec89f73c5c27d8fca8437086ca59455985d2156414795672565156617480f92a32495c5b6450b806e406227dc1b51c5d03b638780ec88ff333c78d40ed818213ec06086d30e1618a438688b501da56ac28587f309c611c42ee83ff0e1a1bec0c2862f0fee11fc35392950c1a211c422883f10021fe486b85592c0e2f4a2eec3ff0d4e202494a8847108a20343ca87f916362b5c2ee8afa9013036457f47f787fe1fdc4049295108a20fc3ca90d72c0e2f0c2ee8b709013036462247f781b22bf23f6c7ed29e1)) (q (ReplayFast.packedGroup 6 0xcec23e84750a2e1a04a56897d052a1de40fe433b801606a4868862101da4ed44804333817e002c38880c10666138c85d81db09ba03f45334333817e0c4c00587110b06120419941f787d607da199c0b1001618849da80b301aa43441dc80c0862702fc21b9555017f0cec19f83af072e002c19f865d0cae1c441898585066602fc2b486ef16761824148945710450e5e005833f0cba195c38883130b0a02fc2b48185072e0ebe9a283e2872f002c3888471036a1bbc0768b3b0c120a141ff88ab11fe2b2449586a70bd2186402c884508122dba19fc28d06671fb4189c0bf23ee11c41d740bf867602fc1f19345051a0f8c060800b0e22160405f85010b060e04ab9811b268a1f04048861f276a19ac98c85f90bee182c2b342bd8c3e299c24742b38356223a0c5c4fd0cda20cc418871b216a08fc968929502c2062a11fd1a30b12277c8af8ae6817f030400587110b02136c81f80c1029a07d41f1838b05020a3407d83b8801703b4060800b017e444488d823f07c20acc5c5946c856717fc2168ba106262d0a11fc00b018202fc88885f3223603b411f81ef041e1c4c8598703067a51d4333423f8016030405f91110bfe17cc88d80ed114208fca018ba121662fcc5a1423fa222119430395a12236138c17c89790d66508c2e7924d0a760af488f41d587c218da0a9c15f1d8d00f67ab81531dfe00f48174127a17617fc5a14111872e29d426640bf801603b4389857708e20be2016d5a31741002e005802d01da1c4c060812728e6136c37586b302ee04d408880a50d3a1b542e691cf25a60e0c05f908e823f139c198811e82873c6c83081d51ed1049e199800b005a03b438983e107be084406082b3024e08fc26d85512622473c85986b3017a17d428c840d000e00bca58823d0d1e0e8c122814309f6548c23f95ee847f049c01683330566002c076871307c20f7c108820f0182157ca9c928b0886199c38187070c4602f411f833f219613ec103433f81da1c4c016800b0182049c199820f0abe110c33387030bea01bc17c940d032a0e8c446868f0a85049e0168333001603b438986eb0182053c0f78d590a5a432c17c85510d66049c28c43338182002c076871318860ccc0608403067d0cce060800b01da1c4c2898403067a1c0c2fa8333074e0be2199c0ed0e26002c060851308060cf438185f50a76014c17c940d032a0ccc1d14403801603b4389802d03de432c17c43ef83de100c29e433d8cfe1a1429e42e39c661cc47ce42cba0c23c3c0d88f96857b14ec02986d52706224215ac6c5175100b600580c1005a0ad415e94230596194c0fb42cba8460fbc07b90f114ee131409a813b088e139c29f867f0a210af600581ad056b00b415e80c101da002c0168ba101fa321c53884772a2a0ad40ff83b912fe53f4048940d11de0d24930913d006207d488a842505b2192215eca7721f50ad607b81f5059500b6005802d056a03740d69423067a07da15ac00b05c6500c5d0802d085a0af415a80ed0e2616443df819105f10b8e016800b01da03041718ba1284651b487d87130102136c8e793110d6624d4288840d000e091429f868f2435100e34d84e70f750b8e01687cb057a0ad400580ed0e261c0c2c8868707460be2016c00b005a2e8419d80dc84130ffc06c893b127e1ca2016c00b01da0b8c0d68713080604e409d802d00560094040807f00f202dc10480b488074c448e7864c84131c1c11d820887af0ba4064839195e22c0c2c68b1285c7024400580ed0e260b8c1c082452606100c8e7870717e64a2ca94805f27164d2a1c0c3e3030203ea19dd0f707c50b8e00580ed0e26030417186250e0e0e0433f839111e50b8e00580ed0e260304a7880c30c4601a41c087030cfe23ca16fc52f0a5508269a592e881f710d4171400b81f603b42dd80ed05f2030407d80ed0e261bfc104800b281a23bc31b819511a212f2104c481098e0494a26857f0e72009409a837e81f7002c07680c1114203ec1eb94fd041250c424b82df0822154c2a8830b067510461d782df9142002c07d820928620f5c31b94fd0dfe1c04060940d11de465c0ca888d00620b7c2bf841306fe3ef414642df91de53f437582dd10e620bc1f4814d0a8607fc34782df24c224d2104c8a1001603ec1eb863701da082498184112846043c2a3441187ba15841ff82f91156240498883051592402405f8a99014e1b1a104c8a1001603ec1eb863729fa0304a0688ef032a00c444682092c8e43ec3c883110d1e486c49a43d781f6002c31b83d701f6228400580ed082243dc21e8496892b27341ff443d8ac20ffc17c89cd26222b2448f891a86774c4419d43d781f6228400580c1281a23bca7e83e30c6e48740ca888d006208249a2828c84131c0410483e90a721b543a2420985ba236c2bf40fb91421bfc00580ed01820f5c07d833d077103eea7e80fb281a23bc19c80910b221f2c99487570062223418288d523525084104441180160f8a201c091016a53c49888bf287af030400588a10e020e0407683b929da4c4417c43b983fe07f40a795728703237c1f18cdb06710d26a7e81ff0d6a4cac930940d06671a3c448422d845a23dc85442e399b60ce4061829329c10a9e167836907ad08b621e8920836b161c33d86ca817306d479e400b801603b438986ff0e02084406080b90afe) (q (ReplayFast.packedGroup 6 0x1c440608165281a06440ca877704bd05960768161836a240483d40c38c3e19ac15e863f01850066060800b0e22229400980bf0422083c00c8275125221842a8853a803303040058711114a136c30f8013006a02fc1ef83631046006432093b50a4211d40da820105ca081ca1887910ab61a24304413587fe4b4447f4019817e0f7c060800b0e2222940098363006a208c108820f0032196409281b5040203540128135040d0496a0688ef074e097c14f877680330fec15e83a70a1a06d41034013806a02fc107800b0e22030400986570cc619740a9801905d20bac0f981f10c0e030c85d848f0b05006601a80bf00161c4407680c10032160c2388125284607bc85d8ba502b706d42304125818211c400583df04221c4407681c5012a07c40fc810682471afc5d54095a17622a410040198182002c05f80130cae054c32e8663006a0f7c38880ed012a0064027814f284607bc45293c9024606d41628b5e82470b7488f8a128033002c05f80350026198c060865702a6025432e83df041e1c4407681c5003207c406182dd02450066060800b0e22229426d80bf006a004c331865702a619741ef8211041e03b40e281250032041c061839e82a71b542e485c70b962362092c095036a00661d283a70d1e006441790dc812b208c98a93710031004e01a80bf07be083c00587110182004c3208bad05d20c1c175804d03e24ed430390bb0b062cb425d40138182002c05f80352396025496981f103de004c38885830b0a038c1ef80ed08e20714091c1b5020f240407740e389c6083c2cb80e1a9a6030c19e8516802702fc1ef809503de002c06091cb006a083c38880ed01860af432c80e1002611c48fb8980802707140f881ef041e472c06182bd0972187c96989af0b02136c009940d0de608f4141907b007a23644628055859e048a009c24500aa1a2434596350026240447840e1801600d438881f90de62272061c82f0d55025600580c1239602fc38888a509b6025432c865f018607cc131853b0a861a2434585bf08ea09fc3bc40c38182002c38891cb006a02fc1ef82012846030c3738b5f133a0ffc24884308187002c388889d21a207e204ac0c100161c44452803501da165c53383fb21760e9c2c181b5057a14342304035817e0844005809503e24ca406180910f82187c8c8803506260fec3e1883d221218fcac44035801602fc04a81f10422030c8c8932908f6187c0f7818501460f7c101871101da071401a865701c207e40e087590eba42d442580e301df41743fb903a81c31bc40fb94b2819713f40b084b4806b02fc04a81f103de0f7c00582110186464415187570f824b4c0c280a304061c4432580ed018214740e289af01c2070428580cb0eb21d740a990b5109600d407787f706021e243dc80e3071a0a9c80f40e3847e4b4427e403595461f847ab8eff1d32041c01a80e30e45038600580950f8202fc10880c301220fec41e83df135e03048e581ef03e24644151932908ce1d5c96987110c9614740e281f903325034930858104761a1c34784ed00da0acc1f2815b02ca0494070878d0ea23c444138f5e81c30c0417d80e1059e3a2a0b2c12520d1056e4d78a8b154604947aa8e97206a3bf481980e3006a056c91c412587fe10c41de8982812b02fc108800b0e22030404a881d0b05025600580c10e2202540b2865d017e04940f9818b068209d42ac418b801602fc10880c10e2202540b281250cae508c24293c90cba229426d833907be03b40fc82232a3208b42a282c50315088e06080ed00161c4405f88a504220ce404a8165024a013c0a7942308f60c4c10784850cba02c423c833f083e1e0c13d829104450cfe26d85170cfe14e420a88610b960cfa1cbd01720760cce1688ea8824b1214060800b0e2202540b288a509b602fc108820f024a0ccc1a0805104ea24a4430841f0bca0dfa1a0c2e9218e4caa116cb3b0a2e1a04a62418b831641720b0c37b02c1049600580bf04220d0204ac1250902025444d4165872e03040058711114a136c05f821106720f7c32580ed14ce42ec2c1861f090a19ac9da85f90bee18fc98c83b915760fac33f85010a7208b446381f911ca418c82383af01de059489682a3058905960b681651e310fae0a7804f09b64fa41bf8d5911b22da434e43b980161c440608a672176160c30f93b50665033e7cf80cf208d0ebe01a80391caa3c7c0468ed481df03840778eac82a705940a9403d807a40ea1cbc00b017e0844a118341a816009405a94af06674c6410040cf811a3ac205fc0bf096e033a189d23d0e2e0d02067c0bf086e033c05f83130181033e05f80cf086d07dea2c82be819f002c06780bf01821c442c181f7114a55542288553016624a4199433f87fe07e445586cd13b213e43e7433383fa431c98c41f7817e10dc05f80c103ee0c4e9e494ed03f907de00580cf0cba195c05f8711018216042c184db167611ec9f48681298a555405994ad07c60a0406a81f6858b0ffc245837b1165033e05f800b01820b140fe80cf21764f242df8a66819f0b1406080bf066641dc18990d100161c4407685810b0613fc2a982bd08ea12ec0fe81a920ee07ec48080cf218e094419dc14f0f050b1618980bf0016030419d90bb279207f416284650ef2299a19dc0c1017e0ccc50b831300161c442c0858309b6) (ReplayFast.packedGroup 6 0x4c4439942e5802235a46da8dbb0ea605ac4368a9e851b1a642d2828d04790b769968572851b0a341ae42cb83e64a8a162c01107e634746c18c9923021f146574003802236d40018ca282871804a1c8cdb107902be00883f3128a05fc2ff86010bde03e402f80bd235a050c01280af05850af630086990bde0d6c161942310e10ad63f88571075a5002159cd651aa20b4465d42679af2099c6a940af933608d468f8085015e21a2154c2a50552324a153c16302d23322025c04b14621cfa150c26704ca3552148c0431a32039c648428d8b4a4c2a115c42b00220fcc2ff85ef091e460469989f1137a08ac4d2423f847e14c4693404b8096011465a427f802210e421d8db084c709ec1ad42558d161a5c12a87f504bb2f0429c42558d161a5c2d085a30a7a547c50d9317163a292a082c6970d1625fc29e8b3b00220fcc6048a1b262e313c4a78c2918220fdc4e8878b020a32dc65a8ca50a4e32e211fc16d02d6346a117c5ff0b4a168c0ce85b8845b2e24a438cfd0362330a111c35107c5087672381bb1b7d081e0d19327222d07de320921e83ab16dc2e641d1862e12ea0e7c32516c1072e2818554838f0d0c87c41a7887252a200dc64d2622006a0c9c23b05810596a308c911a3a06ec661416182c2059456f8f3c83170204041838a82eb140435c416583a2072c79841619f923d840e38f9882b71204a2141538c3e569a0a1c07b00fe518a09dc5831442160209cc58116764dea09ac807032a00c202ac0550e75049626d94b1117214f2091c281152e175a07dc6c3024500b601683711ec20db480b40ed89b60cf4944853a81c71a1c26d902d222900de7b88eb720ce408c01b904a81c30b4475a40cb8c7e054c94f40bf955a2a2455b8ab50dea2aba044c0272245003e0078790801714140d340098012002c33283e1062a02243e5828d0012002c04483e1061e173a044c00b00120c541f081fd26560752016c37106d60da47a6400980161c44004401b827604e403c952e80130024060801b2222568488d800b0c96071405f80cb01c200b40f88ba5036a0222016c009017e0304005801b2236032c88885ff0bf617ccad096010dde03b401694fd23ca15b412a890081975804a11946d280614ec19e8007249902fe06080090036446c88885ff16865804b1984e3099257b2044c0e30df9006e00d80090016192c06081c5017e022407080cb01f607c437986fd113a038a07dc0090182006c05f8089174103861ef8ba0819703b4044801b01c2032c17c40e3a0c241147578e3304da1d2a065c08901da002c00480c1003602fc37e81ef03e20844107864b038a032c2a888fb04c2038c0da90451d5e1d2c71940e3975a2402070c0c1001202fc5d040898182006c04480e101c60f8c07d8381029a0d22071c20f042207bc066926105261a3c34d877d07dd038607682f90113006c06080090112038404883df10221c241c087ed10ee4982070c0bf0322136c048940d07c607bc06692610d0e1a3c2848542811303040058009003602fcab9814f0196154c044838b07be336c13983412bb10226060801b2ae6053c00480bf0112032c2a880c1003655cc0a780210016002405f80ed038a0f8c10881f10fb600d413081f920f20f5c38b814281970cf493c40bfa84651b4a01808d89b614ec19e853d215a1442044c553030500f62698b228037002407680c1007a084400d9173074e17f4092808903e60f5a044c3a7053e45cc5da401b803600f41ef80090016192c0e280c3017e508c0f989ef1e0a0d1c136808d0eea02246fa40bf801200f41ef801b0186002c32580ed018214740e280bf059a2eb40da90451ed238cc83c826d06d6057c0738515028d030e8308f970366389205fc1f9120241e200dc03d0422002c06181f3006a00240619423007a0f7c16581f30016192c07680bf03f2006c38b83d6818700f4108800b040221c4a579318817f41340659044807b00243f54035a322495c28d401b9d5e3e7483c89b70119006635e86c90569004e271853b0a7a1b5441b400f89b61db2004c00b01821c4405f820f0422004c00485830b0a138c00786570cba09d4494844b10c2252c9eb853b0cfe05d2007c0c100161c44004858309c6161400980bf0422083c00792d303e207bc0c981970032146c1fd821d0036038200cc00b0e2200242c180c1017e0844009800f0ad2065c0c981ef25a6014446b84710dde161401a801912fa0874150801b01c5006605f80c10016084400980090e22160c00781ef25a611c401a83df041e03b42cb9417036a073c1ec400fa176181c53394d3097e020c2e4844104ba14ec0f9851a8013004c01a80bf0422083c00580c1003207cc00486570cc609d42258153001e0972004c0c1017e00640f7800b0e2222940f99423006a004c30f805107be0d8c411803d059a4ed42908911001211f423a81b5067608ba01ec035001602fc00980c10e2200640f783631046508c076803d0cb204940b0403d87f60e9c0ad4019801602fc10782110026187c06080190cae09d44948861129614ea00cc0bf0016004c1ef820f006a00640f892d3030a187c02882030e22192c07680c10a3a0714061865908ea12ec130826f104605949fc82cd036a00f40c5875d109604d20c5c1bf0382039c17f878d0f121d4439b88270fb239820b2c00b1046))))) (q (q (q (ReplayFast.packedGroup 6 0xc960420980064e1a0d8c003271d069600190b88307000c88c416b800618220b4c0030d3905360a681330712060a09bc13707fd059e4ea806513e5034e0ac8157004a01e40694165831a0b6a0a2c029005e118c42740b983d602e2052c0a50ac1050e1e993ee827728a44d183b1133d04d6a068134826f16bc6334105820a50b2024c6a1225621143fc88471002183460f87dd0ef65634ac2804904ca12bc09b400ba536065400541398d4244ac42287f90dc618ac1b387dc801f1a1c347800f23d104de0b6872882532fdc2538c168227034c58e41059082133c5e940fb9006034a06fc3290f660d7413c926101b7503411c40bf83d607647a0404b80962cf40e98f32815f22d466e86fa814b07640f6821d1cf5022e35e86d8810f076459e406780ce07940ec81ed1ccd019e03388cf1ef9019e0e681d71ce1008e014802280bb0dbc3b9404b839a0dca022c32318b50016040800480871af407d40398c8a167a011c023026d006e21681ac800b020c4c44003800a000a008c9ab07fd000e0018dbd0006004404388150086180434c85ef0b42173489891c508a2455c48394cb04f60294460870f00ce09240578d8b058e0d6c89781b50db90046001801b1b7a00441f9800300b9006e00d80030d220ac402185a10b9a44c401c8cdf00b61c3c1d44039800600e46508011008a11b41248db2808b000c6dc801109ea1a441588bee807316842e6864b0022000c6dc843b0d220ac4021803925ba53b417982a3062a32ec06d8cdf1aca01140b3912d04da0f7c6ba40438096000c045881502f636f40018d290086004401c85a1238a1734898845122ae359432594cb1252098413d8d751aa205a402480bf225a485489782cd26320aca05fc003002210cc21c8dad022636ca045c04b010f000c94591571b79012e00d800300220fcc025805d84922512025c2490d22000c15888af0b42168c6948db91b66010c0b5804b2a3e11148bb851d236e532c6a882a10411012e00180110d220ac41ff80d918620fd46948db902d629446d6401b9b7a000e001800580a6013c345869715c22f5c50d894e8007021c1f0808b01be021c002868b0d3201741e091af00060f7411f835b001e05146a3804b1206099c6968043002200e439387631b3a07641054003810e01741e091af0116037c0028699017e08fc1ad801b1a5a351c13383ff01b2363c65181b9000502fe1ee808680bb021c02e870f232e0c3c18a824d120235ea045c7b1010f021c1e08005020a05dc04580df0b4a1c3405f82390106168c34586970b4210a429c861c817f1a643008105010e0f040028177017e0e8c386806707be022c3458d8f06b6003c15a4105810e0f040828229017e35a46968ca30f0a363a082c0df017e00146968d8f05ca50a40dc94331945037e002868b0d2e072ca478443168a150a05fd48d010d022e00285ff0d2e15dc16e4087800a1a2c2fb8683017e05dc04380ad23261124385808a810f021c2fb85ef0cd60172043c005017e021c00883f30bfe17bc341913100b611242c1844f091d02fe00280bf288a0f8a05fc0df0d1617dc38580870c0217bc1638d691b1e0aa42d080bf07fd037e04380050bfe1a5c30085ef058e09244e085850b06140c2b9827f07b608bc12682c48117156c30e40878d1617dc2f78129010e001404580f902ee1ea434b943303b61a64341868b185e16941ef82bd12d251645cd81310275022e00286990d061a5c3459433185e092c09485f70bde021c00294330d161a5c12a825d0181001600283e1000a022c1e080df020a0a346b48d8f05521a641e0828d06c20f7c6628a7a820b523404540df87821a642d280cd07be0d7411e948d1ad2363c69f8ce11a260a940d88142811718042f7808b058e037c1468d691b1e0aa434c828d06c218040a183a30369037e04591310492270400286830b0a160c59d8449120d022e34585f70bde04a4043800501f21a2c34b86010d321a0c1ef835d28b2538461781db167604e40048906800b001406f808b02ca04141e091af166e0f74662899f0556363a082c0df02ca00140458699020a1e7c1ae8cc50856271c4cf89cf1b1e069495d410587ba0012045c01107e61a2c34b85a1238a022c8db8b3b138211141ff80d9186622bc29c8c9d1852106460540df800a169497687b10d320d8400883f301be1f2c114822d14560f74662886304d5037e00283c1062a0172002c6010bde037c08282c702ca0a441468d2d1ad2363c1548aad0552004469f8ce119464bac134800502c624f41fe873482874bac4cf410587c6037c34585f70bde041414683c10252021a082c0df0d3234b41b08043020a08b46c78ce11a2623249758962820b02440a140df849216842e686010d3217bc2d28105058e05944e0896906c208ac38886990b4a25a41b081650bfe1a5c2d085850b062cec2b993ff045e331406f410584921a2c34b85a10b4a09d44b4827b0782174c2288445167614e40ed80c1020909d689885a10b9a1a2c34b86010d321a0ca708c2f045a1c4409cc6010d3244c4a7083ab0bde0b0c05e932b06c217dc2cd86910b4204e422893ff154e331413a899f139e271c4e189bb137e0bb41da83f9136109ae6c78d2d1af234fc6708d1300860a9c13585a6855734fc0d2c2ab19450406080844d03490bae0bb80f925ba) (ReplayFast.packedGroup 6 0x46600f889881bf007c44a4085803e42c2037c01f111d01b600f888c80d7007c1854069803e21e2031c01f10e9014e00f887280a3007c4274031803e00c2027c01f0109013600f850d02622552010c18d107e1fbc86b8062803f21bc00f80510691007e00f804d009e07fc0288040803f007c010805317fe1c4a029c02110de01ac03482130012007c036806f00a623ec88b85e10e25014e035806927ee084a010c18f00d601a4109806f0abe4a3c9fb806b10de01a41098009004201b403788fb06a64c7c06f405180a6013c028853b129e16544984051838a01ac026804f00de014458e91e10aba2ffc0e2863a80a301a40358212803f007c387834710de01ac0348051009a084c00489750182032c47c895b0d9218cc1ff86a100ca246408c832924c2231450c889e803f007c010830906a253f40d0435186aa0d44184804107fe23e40cc806512310d5631a83518e1e25d21a5c1d31cf90c263878975009a013c83b8b1d11020d1c437804d061221ec1df92e5107e42d43c3915f1106046443e4309868e21bc184887d22be214438d929510fe551431e88888693015c02043478e221c3c4378347131e0d240048b0f23cd0d264c7888b0b3224e21a3c7110e1e19c44c74309851e0c2432091ee82bb4d5428980070a71046e08d815d033d0d16243802c868727f437c433f864a1c940b4433d86460f0c145863123d658f412381850f3a203c09e871f2bba080219dce371c3a0b3c708433783ca077c7b0431f81e6016a189c0970fc90bd638685df251e204a16ad31f0a79082693492db0da60822138c2710a664a0a127d28f05b904e630686a1076e1e92020c2d5132a0c4c52d804114760edc09c8a270d9e28da09cc9950626296c0208a3b076e0b541278a1d0272297431691f3146d04e61898a5b05aa4a9c45a83ff146e1b4c52a81391495093e1898a5b14a61aa4182828f132a0c4c52d804114760edc16a824f05b21b8419b404180820bd45139297060a0b64a0693170d6e49fc0c942f58626296c17a8a5d146e457c428871b24ba294a17aca370626296c16a916d116a289c1ff896514a901061898a5b05aa265450e83bf063e297445a83ff14aa18ac52087dd05ea0bdc1208041144d0c7e16a83130e0a0f9a189c2dd0e1a4a3caeb42d585aa29743878a5685ab0b5452b83ff0626272451d431394a628dc189831f1702289a18fc995063e0ef419f431f87fe1a8c8ea88450f2a4a5c517837b063e1b5c1a242d594ae265450e833b14760ffc3888a5b077e1a8490888450f2a294c19e8a27146e0b5419fd297145d0cf650e8995077e1a84908883f216a457c51b433b93920ffa127ca3702e6093c52e4339a73a0ffa189c71114b50c1e060899486030cb41ae42ff801226ca030c52500c10bee0478477112609243bc42f9866a0022179c2c117462b0a176c11503de49a202fc02907da017a173c5290a463dda09dc1b5027509c610491b0828309c40a042dd87fe036409f418f809e47b20a1c139161504fe16e8c3b0e1a031609f80c5148d04fe0a18aa5027e2efc92d82e6818b063c57b813f177e050c5528b87079e071486882ed186a0b7461d82f31816486461492910189050e61c89fb077e30e409f8bbf07fe1a841768c3502861eb2176d0bf05bb0bec523813f177e27ec060800906524f4c8de418f831e0b7461d89fb00120bec52342dd831e1c3461c89fb0e1e30d41768b86831f04fc94b8bbe827f0e3417c813f1852063c1ff8b870602291c1e28323207a1c3461c86a12476491a09fc307154a2e1c1ff86c30602291c1e2832305fe30d416e8b470dd2147409f80010e1a0c4c61c805d0bce0a2c3508af70b163dc412083771ee61e6487988290a3e3db2189c70d18722e1c81e8301148e0ffc350923b10990c1e1ff8301148e2e1c81e82890e1a30e435086ae831f0c0452382dd168e06140c787a118550c063868c39170e0bfc61a83ff018256ac45a8af7186648ec8ba42ffa17e1c141c682f885bb0cd416e82e7148d0b7616e8c390e1a1c4461d83ff186a0f34a1688510f4e52644fd42dd85ba0bec61d42dda07a4e5441f90d7108a1e6cafc8af707620bfc55282dd13f50bfead58c290b1609042bc8b8685f716646054143907e42d4423880d07fe03646058b8702860bec630414387fe03644a081430b1a164c20d8c2b114e30a217dc3ff01b20bcc45a8c29107630ca179c3ff01b22e1c1ff80d912821b4c3fd870d1872204c176c67507fe1a84176922f0fbd0bb61ff80d90cea0dec45a958518650b9e00489fa85cb138c45d90ba85bf1a8435e95e485bb0c841448b8485b706cc71c41418e2e0502162c295145901ce5018072827704ec4d642bf809648fc03342bd8d424f8a043c2732a1d012e043804a856b50641ae416782ce278a159c6311849073e32784c2817302e42b040038006073a158c00305bd0aae0019216844f000c11342a980060e62153c00314bd0a9600183548543000c2414291800625f2146c0032c5509fe001953c84f7000c15f427580062c5a136c003128d026e001809a84d7000c49b4269800623b2063c003018d0036001800c84cf000c40d420d8006083212ec0030e590956001876e8493000ca56423f80060b9a117c0030fcd08b600185aa823b000c08e422b8006535a114c0030695087600185348417)) (q (ReplayFast.packedGroup 6 0x12416682dd013a031426d86d30dda22d409c92a300b202bc29e804b0d0e09d41f092d9090e032209cc0450082012416682dd013a031409c80d725b201e415f41398da61c2c2fe80450e1a010402482dd013a031426d806707c249fc8b483a7030e04e40c78371106904e62fe83a700222e8c1268b771cde0b4c7c640c58da6453445a81352546031209ac4db0a7a150c2a88428818b22d437680c50d0e09c407140c58da60d940d140afa546083429e409d85ba47dc26d86d30dda1c2c37d85ed0bfa027457a84dd012258cca7883e3275a08a4264409d808a012416686fb24321b4c38585fd0dda0b74b11805900221c3402080a522d202743438175074602bcac3409d8da61c3c45a80450dda0b74b1180590022010402482cd0df64864052916924fe175438585ed0bfa0f8416383df0e1a09a43de889d20f644dc02a405989b6143c951818305a90126ad580490e1e2c32024c6d300b2012402280410da64a9c581858f15e10126369851d254e22fc45a82dd07fe2c2c27691f700922baa02cc70d254e2c42022c6d30a3a0044ad580090e1a22d438793db07fe1c2c3148045117e230c5888b0b15e22c3457183b7082d0116ad588b500121bb4369870d07fe0314105913727b61c3c04e804516de259c5ec4045818a00240228b9d067a31ea022c28b0dda1b4c105831d0c1a1a8409c83b700b20f0c0228646813b320463b8b9917aa091c1db83c3202d011619287a104d206144964011855a01140ae89b3055627940088a0b116a0ffc504833d13b9011615589e502ba26cc145809d0022282c020813513ba01143d7884b0c260ffa0aec2ad2b56057209ac15d055a04d415581850f420622156c2ab137104d615589e5013a0044505860d05ea07e409a89b3055a11ac50842ad8556279409a89b3138a0c8404e86ad05ea07e40088a0b0c1a0bdc18386d3055a1e9217bc2ab13ca04d418189b2826b271404e801114160aac17a81f905ee29a4423880d026a269c2c583ff048216c450486d1254d0bde04e89c50d5a0aac17a81f913ca0bdc5084303938a0274008876914150bde57c89dc826b0aac4f28289138a027435682f503f20044505860d08ae16b441f813514221e1c4ee4135938a04d44ee42ad855627940088a0b013a21ac43692a713660f243188307116a14744fb8a09082e0ffa09ac2ab13ca02740088a0b0c1a0f143af8135060d0aae15589a724b602741ff86a10022282c4ee82f5138a0dec15689b3246a282417b88b514210bde0088a0b07fe02743508c3e855b486c34792a70e250aae4ee83ff0022282c17a82a3055626cc94b89c5113a0dec3c78a06855727741ff809d0d42004450588130de2100450482ab06524fac18383cf055a4ad450842ad8da2089a155c09d0022282c4e282ad140d0046b2784f70e1e177cb27804108e20042143d4a5079619dc33786730cf21f8a059c303051e189c08482c3016608d402742578ff21f1c192926b0d3623aa0d5c1ab05ea0f9a11ec74d0a2506ae45a815d10260ffc28e84ed013a21ac0248a0882bb27dc5008595060d04d6ad589b282471bb419287a103de082204ec2f5141d021624f884480d723bc09a403f89b60234a11815c803308040fd80f301a9003e004925b0f2e4a6a003c2dd000e0b24402831107fe00fc035940d06221c442e682c9001e097c00c8b0d18ee2e641e88a2480330b2400c9311070a021404e8aaf172e0bdc246409d8dca250c5448b7d0c220a1c22a957c810b0b24316859d26221b945368ad315d60ce422a8ac70652445c47582850e5501ae5c88aab18ba4e745a78943212100fe1ff88050622001c3888aad18da2e5463784011612003e94b800905e9001e359870d0dd61b7c26d86d502d20cc4003800f007e5042007c0070dd61acc36f84db0daa05a4198832f0e22201409a84250a7215442a992bd00d6095c2e240078dd61acc36f84db0daa05a419884ad26221c44386800f024648740038273148a00fe21281352bad001e66d818b09b6548401f91e9000e2612007c6df013a42cc37586b309b61b540b48331065e1c44386823d001e1094451829f074e06acaeb400f865e1b54007917324425022007c32f095a0e841f181490bc6095c5228a6b2ada4af4042800e847b1b7c04e84db0daa01ec15583c10bfa08f41d383e30f6e150a11ec6df013a1b5425686eb05560f0435984db02d20cbc2de85b505060c4411e43c18dd61acc36f84db0daa05a4198832f0eee0a7c12a83a685570a64579409d8dd61acc26d86d502d20cc419784ad26221c442f685f50e0224cc04e807f0556132c0038af32811027636a85d7253e170412b88a3013a45ca1dcc19d061102c605880de818b036406243b18c7e172c129929e875f17f42fa80f70349046e19287b4803f007c08d433f803e0cfa172c01f05c90b1600f82c4828b007c0a24135803e04d2119c01f0465040600f81008017007c00541d1803e07421d6c01f11b1089e00f82268753007c5104399803e22f20bcc01f02f10e3600f84ba8607007c181438b803e16a20d5c01f03550e0600f8b6484db007c136437d803e15321b9c01f10b90dc600f91ac86db007c45d4369803e15b21b3c01f08b50d8e00f837c86ab007c39e4353803e1f4a1a8c01f114d0d1e00f87488617007c3924309803e16e20c7c01f0fb5) (q (ReplayFast.packedGroup 6 0x3f40808023064a15740e580af222e181c14f829d005e0c24aeb406381ba06dc0dd8de2802f008c22683290de205ec0568063009e005c62a80ff0ed605d40f0409f8c0e0a7c14e838080c70ca40bd83250de2018c303829f053a027c0d08c5483fb0a0413141a18262141c1c0409f889a0ac42ae406386520eac08780230de20e1c1ad82910462027c03181a08397072c2af406f84e609bc1ad402386520c943789297222e4a6c0358607053e01bc0bd933500461de4158936d0ec101be2268329064a0d741b0818104f2013c00b80ff0aba182c03741af84fa238a0aac03102aa08740d7412d825a25720d5c1ab13e9072e26d826683530b041c5823a8327127424c8eb281370a6c04d823f05dd016602c81eb03da079472d417f9ce607a479b416fa81a064a0a9c9971f1d021e03d808682670a4c1d38153015e03e4149963329c205bc03f823525a622b4acc926104461a1c34d813327d216020b7c0af01f20a4ca70925b267649820a9c0af02fe496c456814d80120042099c329065e0cc407c82932c6654d4a7088ad04da0b6489080c905fd02be149960f015e207c38940af974602ba06ed54703ae074c72240afabd64982052c1fd00ce010203bc61f091d00fea6f8503039642ec2be401b814a0c541f0870f00360b7403b8179007e508c046403f87c20c6418a830f014a196c38786610e2219a416e8077007e05e426d801b07ba0c5c192813306c64904a96843f01ba14e43b28ffd274d00fe0bc86ef29ce13740a991d909d2095401f860706160e8c480824d015e38a203bc2dd07c20c54052801b02f605bc06083490fea012c08790fb00ee0ae4103940d0451029618a8317014a05341ee87bd035105be2a9855100d1053605281a9014a0104388816f0299074628181cb249e092a0a6c669029a0f84187831903a207f40fd94950a1a088410285f30bf608ba110c61f073d074618a826882df1c440a683e1062a180c349820503b6143409981d12aaa17c20a6c3150f96053437586ef10be16042c180090a1a04cc0e885f0829b0f841878319029a234c8d487c8829b0f84a6f80a5061e0c541ff80d900820d2409f80090e1e136c0a6850f0e2201a415d822106f20d340ff816f043a093448090731d5212844bd4221814a01040048711021e05bc187831507c22a7432d822082df0f8418a87cb03fe05bc034806b03324cfc2c1422184aa0884279816a814b0c3c0e282750f92029495183e10cca261a052c275038a0c5418787cb0f920f84052427587c2019c0e2830f21d5090e9699323021e0334b19809124b6090a02fc05f1b3502760b9809c835b069c0d642698cc20a9a074c0e91351091e42f828c8453018c1dc42098dda08220a6c5530299088e3c08006841b11749d44045808a0302105c605075d01f60fa830c80071a54001400580fa0012073c0e710b5031e06382a083c31c5402041af80da0fc20d6c9d313c20ed44d041a7834e0edc34f41a7950a0efc5ba403d95c60edc01e418f89b61544211898483130e0c0cc8006828f0bb40a3417787aa0f3c5d741678d0e12c20a3c3a5066249a209cc0c5027206ec6e481e91bcd050619286ef036208ca097d2a3060249a2096c1ab02cd042e19b8f9903d63cc2078c1eb03da3982074c0e9076e0ecc55f40e995260efc5f040c382a2055c273811704cd02ce35e83cb09665102047c0471a22126c3788cbd0c0a17e41f08d9b1ace0bbc6c681e105a60e3c511405f9a22042c6b34047825a011c004812f028e05dc98c932b29da189c0a081fb041e4d1c04780f101d202cc30e805f00da030c29d9539089a4ed43894141916a050498c90e121c505dea6694ec828f4caca768627296a06b498c83050446438a0a0c58b2631017e99594ed0c4e023c07882fb00be050436a9319223e0c1414790e32a5659420a0c30b067e082c152806c80bf0fa402f412f825a0024023932b21a253b431380f10dda1bbc6888d9b093636341c781f3041e2d3437786930d121814a0085430a7a22e41f08c2c825b4c5c023410b99f2042c6bb40e9a4aa0b84a6040c3810615441b1404781ba030c09782cb1f423cdc023836b031d011e0a38189001204bc0bb80f301860b2c0c78f37008e0cd46fa803302be04b429485251f4e3eb40a088b90aae3ea41308fa501d2069a096cf371f42071409641478312002409780c305963cdc7d081c50a3a063c1b5812d866a0de40af81470eaa1e8c87c88651f2604b47c54189825e0c7c0c4418f87be3e5a0c4c12f2546077402041418882224c4fc88e0825b0b840a040c381ba0f7c097818f01ba0b2c19a83e10186062409681b30c8641e20c7c12f031e508c0ee81a9801201020c7c12f00120c7a0c4cde903663da2097c18905c604bc0d98dde83133b646fa8121014606ec171412d9bd238746fa8e3702163892095c12b05f204b2030c1df00c1061e060804083070cb41ad41758a66082a017c02f04710576283932282733b240f48e52818b3d840f48ea8815f028c541409d8082004404e80af0272019c93f916902e2063c0ae80c51da505760f18e53035e372209cc041013a004498b81a924fe45a40b8922724d102be02c80af1da64c5c062cdf103763e62057c1df1d9206bc98b8de6813b4a8c025805b01e6016602c81e303be398a02cce7103d23cca024c0450082) (ReplayFast.packedGroup 6 0x19f401980b7012609fc16182350c92063c1d640338c4a0f8492a9347064a0f7c8678ba505820a5411a83ad006604c428680df08420e02019c37f080a06a2006c033000a4c4426d833507be147400183e10422071405e803506b20d74112868f0a7a00ec2a2800d007b00e455b400d801a0ecc1ff8bdb13b61af453e400d801a00b40538b7c806b0014101931100664a3c0908035007900367148de51c42003470a403d969a2adc4eb8bdb173e06f419183b30512233201ac0050e224c440198211017a136c19a83df0a3a000c1f081c5006a0ffc01c80a7007a140c29e853b03aa389c70f8deb001a38e201ec6bd0c1e4c4438889db023644ec12b882108d21e4c486891a806b4c4494784ab0b1a28345fa4033800a4c4438883df041e128c0c4895d025a06aa002c3df0006083c019800526460d74347869b0caa14f2002c00500661d940f8871307be000c1f080350d1e4e9c36a835d21c2090c087803d0c3e014c01f94df009a14ec00b8245081500fe046815d092500f62c183d6806b001401984db045a0914001853d041e084409281f10e260f7c1f0813501960ec42e5803b06b2060c12194df06e6416c1c88035056e27aa019c0050e260f7c00183e1041e0844100803306b20d74347869b0a7a150c01d84430196157c09a803f294500ce0018201000a00f402784db026214f498f8032809f0c9419a83df07c2160402f81b0807b000c002871307be0f849d386d5007a00fe8708341175a4a6c0278720807b08441f0800307be0804002803d0132006201ec6d5274e1c4c01e853b01aa4c6401480272c1e0434214403d83a200ce02385de800b1c4c1ef800307c2084401980952176493c11982e50c0e04c49d39151042e0012019c4e307be000c0cb803d075a00cc1ae838b0d1e118c8f1853c80671c4c01e83ad0b920f840f88033090e0d441ef8003041e08440e282432646154429d88610882165c008804f034e041a01ec01100060f7c271803d23ee065c0f8818506a21bbc389832507c2071402d836d0a7a150c0b4833f0ad600fc18e842514920d64137821922a2013c0d38b9501de23d48d184fd00aa185c2a48ae280b7000c1ef819703e206141a8871307c2080c0e2868f274e1b541ae806f046a08640909151009e069c5ca80ef037e468c3ae8a32809f0934016403da6464a2c278835c80730ffc5448065152100d62f58ab6801b0dac0af81c68007004402281ef00124a6c0f983e100060ba4480800c802b265c7c382d71cd5000e0228003001a07bc0a6929b1201000e00681f303de0f84107821122e60b64001804f1252219c130825104de03040a795ab000a177c0048359292a0054390803500720f1c1ca403987c200e4389864b019d00e638893110d62239c8454035849a1c4498886b1006a0ecc54c403592363eac0d98e3e802b00d41758712800b005485d400383e60f8410783df029a020c566800300661c4c375857b284e191401c86d50846026c002806d0a7100ce04185c903ed00361ef800c80472b8c45b8b12801b0044004820f000607cc1f0802303de0044006804500120b9417480331f1e265c1c8403380124a6c1728033007a2f2cae98b4c807b002494d82e9007a06341db8b9112e231ac38881370b6604fc98884bd025240840709048807b2b8c0c68ad1160e0194582403385d23aa481d901705a20e42006c1f307c2008c17481ef0022002494d86d30daa003401394c12a3200cc056826500d200f438885cd1f460b6c83d403d838a1c4c01e864b1f322dac754400d80220024347835d292a1b4c0a7802303de07cc1f0805b07ae0044004868f06ba5254369814f004607bc0f983e1001a01fc056d03b1f1e06cc70b407f80b60ba41c880698066265c16885d903663aa202dc1450c72119401840339f12405c0d98e0c801b0044004868f06ba525429b86d5274e1b4c344814f03e60f8401182e903de4a6c1088127001a00cc38885830752016c034824d202d01a61c8824d0665016e126903a80670044004835d004607cc1f082e90e260bac324827a804700440048033004628549d34023806600440048023292a0d741ac869b0075008e10782110066004400484db00760d6c02d8929009e0cac18e83e103de07cc0118241253604f403f825f254e0b641ff87210d860ddc83d879b049a214c388854100d101fe004835b063a090445a825307221c841ff86c306ee1e6c429915f00d32d347d1405b89b6020c2a882bb043d00ee137871721c20eb400282ba80670044004820f0005008e85d84e3029a181c2fd836d05de1c5c9d3400380060ad200bc70f0046005c1ef87d109aa00ca00bd3fd0e1e005c01181790e220e241c3838d164a2c3c2c1403381fe016a011c70f222e008c019929b22660a6410591930cc600de4c38040806717f4378829305420a7c14e806d0c0e01ac527929b06524f4c0e2829914b2008c00b864b00d20bb41f080ff0f9a14ec02783e9070e198c1c880330bb217446e24033951600ec07780370e9e00cc0b6904f212610ec073403b80760b5c169900c807700ec1678e9480d30a7c14e806d0c0e01ac527832927a60a6452c80230e2201a49a4838d009e160c07b83d680470e24011402f853e00c2011c07f06520d6c32f86590de2031c37980da802f1134194801706ba06041b08279009e)))) (q (q (ReplayFast.packedGroup 6 0x7a00bc017007501de03b803a8037006c01d40b5ac1e00ea058c2a9007502be533803a81530fec01d40958c9602da049c64b126902461b9803a8113092401d40878c961752042c63f0075020e310803a80eb1c3c01d405f8e1e007a029c107151100de01b89b300120ca4041800d0e1e49840078b2114de089c01686a10bb61aec0424037806e26ca007d40d001d00de0048b0f22e100b619491170036005c1fd81fd281a08e41ad400d801a007e8b6801f116a00ec569808300920ffc0a18b00803f017c016804100be0f840168095059a0c9c3e4801f033a024c38585fd0746014c2f6802705ba47dc9d680ae803f017c01680950126453401b926100a6007c0488074806f017c01682cd0f920f8449a831b1f7a021c0a88036810f024c198836480bf011402f927f0266503416680930e16025496c82590111017e049805f0e1617f40228087075604540248158810f22d4378868706de09c495180e305b9017e043805f012a22d41f1818b2446261a02fc2cd038a017a044c0af0065021e022804080e309f4043406fa4b605ba030c99300e1013e0f580e480172c3c005404d89c2039a023c4df041900fe0e282be807700fc01d8ab2807f030401dc0490019009e0138fc903da39ea016c0450053006c006402783b2588200dc01b00210076194835a802b00740b8821301e600540588040803b004400a80470052106a00ac0cf01320d4c00880a90d0a1a4c346826b00de117c01d814507c2005407c801d022e032c1ef80f6802b033c04c835301521a14349868d036209ac037845f0076051434d916907c205f41ae801502b6007406d810b083500761628108802b02a434d86850d261a340d8817d06ba033c135809900de117c013835300ae00ec0a2927f22d20f8400a804f0c4e034200ac011091201340b58427002a036c05a80890059005616c82c30e2e00b406a80d7007e00744f382cf002a0b4c74780611cbd00b60e7810b005a28d2068c45f028a45a4207848e809f0d4c08c402786a61a4c346868504d6117c34d83e101e64c5c013817d009e0d745d18118804f0d4c34980f30d1a1a14135927f02fa0c7c34d862702220344013823906be046606d811782160102088c68d254e2c92027c68d0d261a140b581a50232013a086c0a9038a026427580cf02b2012a083c3d3079e29ba080c0c70d422f4c0218c7d121611ca07fc3df0465027e04f911681fb0ed44a940f78282539c0288638816302c473981e51d7102c60f681e31f4100a6014817e8063189c92a80b1006103d60188131071503be1db8897129903a60e287d702ee2c82052c32504e102569ed80938da6061c38781c5012649fc36891690baa02943479261012a03a41ef852501de02bc7b540efa81a08e49d34093838a029434792610556024c07486d10096486c1d18db701de1f941df8a89155e3d3c53640ef8d1e486c90c40a58da61a3c33f8209018605648b38079004a4b2406880a481270aac36983490da203a43478092812b03a436886d30d1e03d407b8093812a024c0e2921b07464a44077808281ef0044347926101ee2a241ff86a10d76176c42287f90a9503de1ff86a10d1e498436880f7107220cc406871b01fa4a5c38782ab0bb62abc558963d14d903f61ff86a1015e1eb4908870f156103de1ff86bb0a9503d6369818681df36dc7a740e98da61a3c0749261155103a6347921b0da21b4c5c78c511602061c1e786a50e1e314a073c32d055d015e17880570021001ea6f800680af015c48340e583d20d2a070c4450839001e00381d081bf001c11e40dd800e081206dc0070275035e00386c081ab001c08840cf800e2292065c0070369031e00388fe817b001c12640b7800e57d2057c007113902b600381f88153001c0ed409b800e493a04cc0070b0102560038b9c8127001c63d408f800e2b72046c0071761020e0038b1080ff001c591406f800e1612036c6ef023a0c4c0cf405d80fe019c02581c500de01b4192805d01861b4c03c80e50e1501fe03f81d903ca3dea03fcfc9039a3e62037c067038a4c5c037880301ad01be003917302760c14179406d80ce071403680f5162a0272036c1c500960f8c9148117074a0272034c0070b05017e90c804a80b7001c1f3405590be023a029c277267501462b2836c809f00ec0b5824705360a5c028404d858a495a01fc1931d6a128484a402fa6f200bc1d54015802a054a01dc02b004a0474028401d9246007201ac3e1026500ce02a83968053077c0f18e64801b1c4c003c00d049e001a006c3ff001a00a403282dd26221c443828b99159218b4307928f001a1c141ff8ac900ca00445c88455031a05941438a89275e008a014c00d049e0e52006c2f50e1a0b741648bdb0dd200342338711251e320c5cf8c65169a11540148c75275e2c4c40b828b05661eaa014cab70152059200cc003018100363868c0326220b72002c6d505c9000e0a683df00060f841078211038a001437695ab0e1e22d4386926d0da64f6c24385ed0bfa003426d8125026a14f401485cd0a8a00641418245044a47dc06a8487097a02dc163803307fe00d41a286c314c603a201ac1ad10560154077403394c206b4285400d864a08ac1ae869b0a861dc429e400585ba00149478007000a00cc388800d092900ce98887110dd6000c1f082110c4a) (q (ReplayFast.packedGroup 6 0xd2400c86a1176e474c42288470faa20fc85a8395004e2dbc38c804115c62eec00e8001003600949c283550096000c85b8a90804b2dbc01f8bd2803b2b8c0138b6f0ff22edc48989170d7a136c8ec85f308ca0db433e80bb0daa2a4408280a7216e006c6fe8e1d094a12a430a930e8033005400c8040802b007c0e28015003a4a8c16e8027064a001caab80a501be44cc040840c803b000400f801d038a001cb1981c5000e555c2e183e105ba009c02d83df01ea009404b8091017a031200ec1c50002007c003804f265e53b408781730ac1000600f8049008a0d2400381a300ea00748b381c90002052405f80308003011400381a300ea0724024916700020074aab85c3116a013c21783df22d249fc043825b14c22e3c17390a6803f0b7400f804523ee00aa00fc01f17b600ec1ca401f80b6007a010c3ff018e0edc576802125a1007e1ff80c7076e0b7400f91f725a220fc3f790d700660d5c576403387fe031c1db92d110921d6c41f90d70fde0b748fb86a109da2404166890d005201941918b4d18ca03f41ce8459007a0a142b184d9014500a64c68b9e803f0b7404e91f7034500563778014800700a400e8003006e2c9400180370082007c0098026803f0b740018037000e15a428184ff006612b41cc86d5004a007a019c6ef05ba000c01b80070ad213fc019819b068e14bc04f4033800e061400883ff0066031c01783b717b62dbc01fc6f513b500de16e80110a0613fc1ff8545001203042388ac9018e186401b80dd032e0e6402183ff057a031a017c0c7005e0edc5e94037802200242b48051086e14cc8c3403380820ffc0b98ac9018e186435086f7107e435c05b928500660b7c5cf403387fe031c1cd88190046022401e402f82022e5c1918bd280070b7402b83df0022140c017963300060104483801301e6009c0978173027100be008800704660022014c57505b9007e01383250022010499788cb269a018c036401d807601d400f84d1012a0114020801101de0dd2009c05f0052004c0e2801d005e0f8c915804f252e4862017c013038a00bc04b80fa805f007400981c500b20f8a00ed40d07be004c01a80cd038a49fc00e801100260bb401792d3027201543e6402f80ba00fc019929b074a0cc4017801b07c6336c01b8041245211bc58e403780664a6c0a6402f80be00fc02e803321a24a6c1d28331005e0534020402f838a00bc02980ab077605840a89229009900ce02e803f00be00cc01b80411ac648c43e4802f00f60f8c03780530c36017c01f802f19b603a4350965306f2017ca71808b0d761b0c06c8227171900de019940d00ba00fc01b806b03320044004800d0652445c92d8a590036003c00b932b09ae01a405082cf203a0cec0dc8fb8806701740338041032a00340ff80110012445c3038329281a00fc52c832511de00dc02e86f10036003c1f1807300660e240db815500c21434064406780ba00fc0e28067226648ac1f180350126006a033c05f007e00bc02e807d006a014c1df801080bb017c01f805d07be0f84008927f00ce001c020802f01564a54424875b077a051ca068203030a1f3401a81bf00a608dc0668a6503ce25da033c05d24fe50341ef925b003b08e400e405d80be000c26a4059a456013a026c09307c500fe01f800d003500fea069173009a4a5c14c803f00ab45cc0268299281a49fc0a48766807f0f8c01f8cdb240900fe01f83e2809b4a5c0a6402f805e01fc1e7808c8097138c3778325010a1b5438e82e506da0cb40cb80890eed00fe038876680633dbc0e98fd0805f0f541e9808e8057068c0034013838a001e003804100ce00ac009809d0092034a015c05f0055001e0098147000e004c0b880272bae0c94061402b800e575a00ac06900a9004e02583e124fe004c00a8027009a001c02083df00b203cc18f890706ba0d648b7816700d2101c018834e802b0054009804100960164079831f120e047c07692f5005d00568b9804100ba016403c846e8027001c020801501320772003c0070c720054020810d0add001e009804b000e004c02080d300cd001e0a2846500260d4c013830b064a001c04185fb0c0e1bbc020809b0f424fac12e805b003602bc070853b254602b42a7802b0296096ca7d803e8027001c8b48353004e02d40098123013902d6232951d25b60164020400788ca02e4003804105e208540894007816a446c05c800701fe012a05cc6ef06a602940134083a3ea020a056d2a302b205448d8809b010202b405ac353004d02b622f83252756037a041c45f147201048c98066809f033c0278e6303ae3cfa03cc0f3008201e40ab8058806b017c01a802907c6016c041821a815707144828b31079e2b2a051c2a3003602d405181c30382058c3fe812b01d60bf43a3404b809607ec020407d815601f2013c0ad004e032c0a68041029202e4062c0f1018902e606582ed004f05340658011015a009a03ed3e71e79009e0208027265e01f498b810f0171033e02781d903da3972065c14d0082033c0658011019e10dc0a680cf2846012c02040cf815a053402080cf03c607b47cc40cf815a053402080cf02e2042a067c0ad019e39bc079814d0425033e0568011029a01040f2810b1d52508ca5a8b7681974c5c03340b787262f6a01dd1f705b900b6016803a801b192c006401f8c96) (ReplayFast.packedGroup 3 0x1a84001861923a62f6c5cf883f076e0c8c1a18b130032308c2298951007a1b6c07e802f030a001200cc3ff0002031c350801f1592474c424875b107e435c0018bdb076e2e7c1a182dd09da00541918041169a2bb446e87ff01fa1364142803d00b6028a001c00307fe00640328001004200a4486400387fe00641db92d1108e20040328001003e2b245c18793002a0d2401383ff0032019402083b70166000401192d1107e2e0c00f8ac90c321bbc42387d5003600749c2835506d2012c00190b700710076000801f07fe2b24229802f01621b6c01c4019803e2edc1ff86a123a6211c4008bbb0f260b741ff801f002a))) (q (ReplayFast.packedGroup 2 0x3400780170036445c05483e3002a00641c4853b013e011c0fa810306f900661b39360802b000406080028027004c000800907be1f42009c001000e0014969925b07be00b2004c0090006009a003c00700124a6c000400d835e4d22002c00d0001000e0098040800300541a48001003e0ffc01380c71592) (q (ReplayFast.packedGroup 1 0x1c002801b002e000c23881910016445c006800f0c0e02a400a8019003a08748c783e903fe01a49958076803b00040098005000e000c0c8800b0652) (ReplayFast.packedGroup 0 0x220024000803500020ca419280130de2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35677 : (runProg 6 (evenMask 217) (s35677,get4 s35677 0) p35677).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 29] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h46 h47 h48 h52 h64 h78 h91 h94 h95 h96 h103 h112 h114 h124 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s35677 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3778,(R Z7533 u95 95),(R u1 Z4 1)⟩,⟨(R (R Z757 u95 95) u111 111),(R (R (R Z4869 u48 48) u78 78) u112 112),(R (R Z757 u95 95) u111 111),(R (R Z757 u95 95) u111 111)⟩,⟨Z1734,(R (R Z5691 u48 48) u112 112),Z1734,Z1734⟩,⟨(R u117 Z2748 117),Z6795,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4064 u91 91),(R (R Z7746 u52 52) u94 94),(R u68 Z172 68)⟩,⟨(R u68 Z1016 68),Z5086,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1965,(R (R Z5848 u48 48) u112 112),Z1965,Z1965⟩,⟨(R u121 Z2931 121),(R Z6942 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4362 u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1208 u32 32),(R (R Z5278 u48 48) u112 112),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2174,Z6246,Z2174,Z2174⟩,⟨(R u128 Z3198 128),(R Z7109 u95 95),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u68 Z592 68),Z4708,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1410,(R (R Z5454 u91 91) u103 103),Z1410,Z1410⟩,⟨(R (R Z2397 u78 78) u112 112),(R Z6545 u94 94),(R (R Z2397 u78 78) u112 112),(R (R Z2397 u78 78) u112 112)⟩,⟨Z3536,(R Z7303 u46 46),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3828,(R Z7599 u95 95),(R u65 Z25 65)⟩,⟨(R u65 Z854 65),Z4921,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1793,(R (R (R Z5736 u48 48) u103 103) u112 112),Z1793,Z1793⟩,⟨(R u117 Z2783 117),(R Z6829 u94 94),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z225,(R Z4166 u114 114),(R Z7801 u52 52),Z225⟩,⟨Z1070,(R (R (R Z5141 u48 48) u103 103) u112 112),Z1070,Z1070⟩,⟨(R u47 Z1995 47),(R Z6014 u46 46),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u57 Z2947 57),(R Z6980 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z440,Z4414,Z440,Z440⟩,⟨(R u57 Z1242 57),(R Z5311 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2193,Z6318,Z2193,Z2193⟩,⟨Z3341,(R Z7139 u95 95),Z3341,Z3341⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4753 u78 78) u91 91),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1490,(R (R Z5494 u91 91) u114 114),Z1490,Z1490⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6606,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3583,(R (R Z7366 u46 46) u95 95),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3874,(R Z7646 u94 94),(R u68 (R u65 Z65 65) 68)⟩,⟨Z917,(R Z5003 u103 103),Z917,Z917⟩,⟨(R u68 Z1851 68),(R Z5777 u114 114),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2836 117),(R Z6874 u46 46),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z289,(R (R Z4226 u48 48) u112 112),Z289,Z289⟩,⟨(R Z1123 u94 94),Z5192,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2079 u103 103),Z6106,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u57 Z3002 57),(R Z7025 u52 52),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z514,(R (R Z4564 u48 48) u112 112),Z514,Z514⟩,⟨Z1305,(R Z5371 u103 103),Z1305,Z1305⟩,⟨(R Z2240 u111 111),Z6402,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3412,Z7196,Z3412,Z3412⟩⟩,⟨⟨(R Z676 u46 46),(R Z4789 u78 78),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R Z1526 u32 32),(R Z5545 u114 114),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨Z2660,Z6717,Z2660,Z2660⟩,⟨Z3632,(R Z7432 u52 52),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z3986 u78 78),(R (R Z7693 u46 46) u94 94),(R u4 Z155 4)⟩,⟨Z970,(R (R Z5044 u114 114) u124 124),Z970,Z970⟩,⟨(R u117 Z1907 117),(R (R (R Z5820 u48 48) u112 112) u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u128 Z2900 128),(R Z6907 u94 94),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u4 Z340 4),Z4282,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1161,Z5225,Z1161,Z1161⟩,⟨(R u121 Z2119 121),(R Z6162 u52 52),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3078 u52 52) u64 64),(R Z7072 u94 94),(R (R Z3078 u52 52) u64 64),(R (R Z3078 u52 52) u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4660 u48 48) u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1339 u94 94),(R (R Z5405 u114 114) u124 124),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2295,Z6471,Z2295,Z2295⟩,⟨Z3470,(R (R Z7248 u94 94) u95 95),Z3470,Z3470⟩⟩,⟨⟨Z719,(R (R Z4811 u78 78) u91 91),Z719,Z719⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5582,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u53 Z2726 53),(R Z6746 u52 52),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3707,Z7501,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3786,(R Z7568 u94 94),(R u1 Z11 1)⟩,⟨(R (R Z781 u32 32) u48 48),(R (R (R Z4884 u48 48) u78 78) u112 112),(R (R Z781 u32 32) u48 48),(R (R Z781 u32 32) u48 48)⟩,⟨Z1749,(R Z5708 u103 103),Z1749,Z1749⟩,⟨(R u117 Z2752 117),Z6801,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4112 u124 124),(R (R Z7755 u46 46) u94 94),(R u1 Z176 1)⟩,⟨(R u53 Z1032 53),(R (R (R Z5095 u48 48) u91 91) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1970,(R (R Z5852 u48 48) u112 112),Z1970,Z1970⟩,⟨(R u121 Z2935 121),Z6953,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4374,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1212,(R (R (R Z5292 u48 48) u112 112) u114 114),Z1212,Z1212⟩,⟨Z2178,Z6266,Z2178,Z2178⟩,⟨(R u128 Z3242 128),(R Z7118 u94 94),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z603,(R Z4724 u124 124),Z603,Z603⟩,⟨(R u96 Z1432 96),(R (R Z5467 u91 91) u114 114),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u47 Z2413 47),(R (R Z6553 u46 46) u94 94),(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3545,(R Z7323 u95 95),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3835,(R Z7619 u46 46),(R u65 Z30 65)⟩,⟨Z877,(R Z4934 u124 124),Z877,Z877⟩,⟨(R Z1814 u103 103),(R (R Z5754 u48 48) u112 112),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2806,(R (R Z6839 u94 94) u95 95),Z2806,Z2806⟩⟩,⟨⟨Z249,Z4186,(R Z7835 u52 52),Z249⟩,⟨Z1090,(R (R Z5158 u48 48) u112 112),Z1090,Z1090⟩,⟨Z2034,Z6050,Z2034,Z2034⟩,⟨(R u57 Z2951 57),(R (R Z6992 u94 94) u95 95),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z461,Z4498,Z461,Z461⟩,⟨(R u121 Z1268 121),(R (R Z5316 u91 91) u103 103),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u47 Z2207 47),(R Z6334 u46 46),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3355,(R Z7156 u52 52),Z3355,Z3355⟩⟩,⟨⟨Z653,(R Z4764 u78 78),Z653,Z653⟩,⟨(R Z1498 u94 94),(R (R Z5500 u91 91) u124 124),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2582 u52 52),Z6630,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3593,(R Z7384 u46 46),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3878,(R Z7654 u95 95),(R u4 (R u1 Z91 1) 4)⟩,⟨Z938,Z5019,Z938,Z938⟩,⟨(R u68 Z1859 68),(R Z5787 u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2857 u103 103),Z6887,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z303,Z4238,Z303,Z303⟩,⟨(R Z1127 u94 94),Z5206,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2083,Z6126,Z2083,Z2083⟩,⟨(R u57 Z3012 57),(R Z7044 u95 95),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z520,(R (R Z4593 u48 48) u112 112),Z520,Z520⟩,⟨Z1313,(R (R Z5383 u48 48) u112 112),Z1313,Z1313⟩,⟨Z2250,Z6418,Z2250,Z2250⟩,⟨Z3418,(R Z7205 u94 94),Z3418,Z3418⟩⟩,⟨⟨Z707,(R Z4794 u78 78),Z707,Z707⟩,⟨Z1567,(R (R Z5552 u48 48) u112 112),Z1567,Z1567⟩,⟨Z2698,(R Z6722 u95 95),Z2698,Z2698⟩,⟨Z3642,(R (R Z7444 u94 94) u95 95),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z3995 u78 78),(R (R Z7703 u52 52) u95 95),(R u68 Z160 68)⟩,⟨(R u4 Z982 4),(R Z5058 u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1925,(R Z5836 u124 124),Z1925,Z1925⟩,⟨(R u128 Z2905 128),Z6919,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u4 Z347 4),Z4298,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1176 u95 95),Z5234,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u121 Z2126 121),Z6182,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7080 u52 52),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4664 u48 48) u112 112) u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1346,Z5413,Z1346,Z1346⟩,⟨Z2330,(R Z6486 u52 52),Z2330,Z2330⟩,⟨Z3488,(R (R Z7253 u46 46) u94 94),Z3488,Z3488⟩⟩,⟨⟨(R u47 Z723 47),(R (R Z4823 u78 78) u124 124),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨(R u65 Z1689 65),Z5586,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2735 53),(R Z6760 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3727,(R Z7508 u46 46),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3801,(R Z7579 u95 95),(R u1 Z15 1)⟩,⟨(R u96 Z792 96),(R (R (R Z4888 u48 48) u78 78) u112 112),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R Z1763 u114 114),(R (R (R Z5718 u48 48) u103 103) u112 112),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u53 Z2757 53),(R Z6814 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4130 u91 91),(R (R Z7772 u46 46) u95 95),(R u65 Z206 65)⟩,⟨(R u117 Z1056 117),(R (R Z5108 u48 48) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1974,Z5970,Z1974,Z1974⟩,⟨(R u121 Z2939 121),Z6966,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4390,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1219 96),(R (R Z5296 u48 48) u112 112),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2183,(R Z6280 u46 46),Z2183,Z2183⟩,⟨(R u128 (R u96 Z3305 96) 128),(R Z7126 u52 52),(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩,⟨⟨Z637,(R (R Z4740 u78 78) u103 103),Z637,Z637⟩,⟨Z1453,(R (R (R Z5481 u48 48) u91 91) u112 112),Z1453,Z1453⟩,⟨(R u47 Z2417 47),(R Z6570 u95 95),(R u47 Z2417 47),(R u47 Z2417 47)⟩,⟨Z3550,Z7337,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3858,(R Z7634 u95 95),(R u65 Z34 65)⟩,⟨Z892,Z4951,Z892,Z892⟩,⟨Z1818,(R (R (R Z5768 u48 48) u112 112) u114 114),Z1818,Z1818⟩,⟨(R u53 Z2810 53),(R Z6843 u94 94),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z264,(R Z4195 u91 91),Z264,Z264⟩,⟨Z1101,(R (R Z5174 u48 48) u112 112),Z1101,Z1101⟩,⟨(R Z2052 u48 48),(R Z6066 u95 95),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2955 57),(R (R Z6999 u52 52) u94 94),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z476,(R (R (R Z4528 u48 48) u103 103) u112 112),Z476,Z476⟩,⟨(R u121 Z1280 121),(R Z5326 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2224,Z6358,Z2224,Z2224⟩,⟨Z3375,(R Z7178 u94 94),Z3375,Z3375⟩⟩,⟨⟨Z658,(R Z4768 u78 78),Z658,Z658⟩,⟨Z1507,(R Z5508 u91 91),Z1507,Z1507⟩,⟨(R Z2635 u52 52),Z6654,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3599,Z7400,Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3882,Z7662,(R u68 (R u65 Z117 65) 68)⟩,⟨Z944,Z5035,Z944,Z944⟩,⟨(R u68 Z1864 68),(R (R Z5797 u48 48) u112 112),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2883 u64 64),(R Z6891 u94 94),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z328,Z4251,Z328,Z328⟩,⟨Z1135,(R Z5214 u91 91),Z1135,Z1135⟩,⟨(R u57 Z2093 57),(R Z6134 u95 95),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3036 121),(R Z7058 u94 94),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4622 u48 48) u112 112),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1328,(R Z5394 u124 124),Z1328,Z1328⟩,⟨Z2270,(R Z6434 u46 46),Z2270,Z2270⟩,⟨Z3425,Z7220,Z3425,Z3425⟩⟩,⟨⟨Z711,(R Z4798 u78 78),Z711,Z711⟩,⟨Z1571,(R (R (R Z5566 u48 48) u112 112) u114 114),Z1571,Z1571⟩,⟨(R Z2715 u114 114),Z6732,(R Z2715 u114 114),(R Z2715 u114 114)⟩,⟨Z3651,(R Z7455 u95 95),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4026 u78 78) u114 114),(R (R Z7733 u94 94) u95 95),(R u68 Z164 68)⟩,⟨(R u68 Z1002 68),(R Z5073 u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1948 u46 46),(R (R (R (R Z5840 u48 48) u112 112) u114 114) u124 124),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2918 57),(R Z6923 u95 95),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4314 u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1180 u95 95),(R (R (R Z5261 u48 48) u103 103) u112 112),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2140,Z6206,Z2140,Z2140⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7087,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4670 u48 48) u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1358,(R Z5427 u91 91),Z1358,Z1358⟩,⟨Z2346,Z6510,Z2346,Z2346⟩,⟨Z3496,(R Z7260 u95 95),Z3496,Z3496⟩⟩,⟨⟨Z733,(R (R Z4843 u78 78) u114 114),Z733,Z733⟩,⟨Z1706,(R (R Z5673 u48 48) u112 112),Z1706,Z1706⟩,⟨(R u117 Z2739 117),(R Z6770 u95 95),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3735,Z7516,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3809,(R Z7591 u94 94),(R u65 Z21 65)⟩,⟨(R u65 Z843 65),(R (R Z4902 u78 78) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1782,(R (R (R (R Z5732 u48 48) u103 103) u112 112) u114 114),Z1782,Z1782⟩,⟨(R u53 Z2761 53),Z6823,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z213 65),Z4150,(R (R Z7785 u52 52) u95 95),(R u65 Z213 65)⟩,⟨(R u117 Z1064 117),(R (R Z5131 u48 48) u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u47 Z1982 47),(R Z5990 u94 94),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u121 Z2943 121),(R Z6972 u94 94),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4396 u48 48) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1228 96),Z5306,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2187,Z6302,Z2187,Z2187⟩,⟨Z3321,(R Z7132 u94 94),Z3321,Z3321⟩⟩,⟨⟨Z641,(R Z4746 u78 78),Z641,Z641⟩,⟨Z1470,(R (R (R Z5490 u48 48) u91 91) u112 112),Z1470,Z1470⟩,⟨(R u47 Z2421 47),(R (R Z6586 u46 46) u95 95),(R u47 Z2421 47),(R u47 Z2421 47)⟩,⟨Z3574,(R (R Z7353 u94 94) u95 95),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3862,(R Z7641 u52 52),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z913 u114 114),(R (R Z4963 u91 91) u124 124),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u4 Z1831 4),(R (R Z5772 u48 48) u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2820 53),(R (R Z6854 u52 52) u95 95),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z277,(R Z4210 u103 103),Z277,Z277⟩,⟨Z1114,(R Z5179 u114 114),Z1114,Z1114⟩,⟨Z2068,Z6082,Z2068,Z2068⟩,⟨(R (R Z2998 u114 114) u124 124),(R (R Z7005 u46 46) u95 95),(R (R Z2998 u114 114) u124 124),(R (R Z2998 u114 114) u124 124)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4548 u103 103),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1291,Z5338,Z1291,Z1291⟩,⟨(R Z2236 u111 111),Z6378,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3385,(R Z7186 u52 52),Z3385,Z3385⟩⟩,⟨⟨Z666,(R (R Z4784 u78 78) u91 91),Z666,Z666⟩,⟨Z1517,(R Z5533 u103 103),Z1517,Z1517⟩,⟨Z2648,(R Z6674 u46 46),Z2648,Z2648⟩,⟨Z3606,(R Z7419 u46 46),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3886,(R Z7676 u52 52),(R u4 Z145 4)⟩,⟨Z966,(R (R (R Z5039 u48 48) u112 112) u124 124),Z966,Z966⟩,⟨(R u53 Z1885 53),(R (R Z5801 u48 48) u112 112),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u128 Z2893 128),(R Z6897 u46 46),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R Z333 u103 103),Z4266,(R Z333 u103 103),(R Z333 u103 103)⟩,⟨Z1151,(R Z5218 u91 91),Z1151,Z1151⟩,⟨(R u57 Z2102 57),Z6146,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3074 u52 52) u64 64),(R Z7064 u46 46),(R (R Z3074 u52 52) u64 64),(R (R Z3074 u52 52) u64 64)⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4655 u48 48) u112 112),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R Z1335 u94 94),(R (R (R Z5400 u48 48) u112 112) u124 124),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R (R Z2291 u112 112) u124 124),(R Z6456 u94 94),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3451,Z7232,Z3451,Z3451⟩⟩,⟨⟨(R u47 Z715 47),(R (R Z4804 u78 78) u91 91),(R u47 Z715 47),(R u47 Z715 47)⟩,⟨(R Z1578 u32 32),(R (R Z5570 u48 48) u112 112),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u53 Z2721 53),(R Z6739 u95 95),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3689,(R Z7475 u46 46),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4042 u78 78),(R (R (R Z7737 u46 46) u94 94) u95 95),(R u68 Z168 68)⟩,⟨(R u68 Z1010 68),Z5079,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1957,(R (R (R Z5844 u48 48) u112 112) u124 124),Z1957,Z1957⟩,⟨(R u57 Z2927 57),Z6934,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4344 u48 48) u91 91) u112 112),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1203 u32 32),(R Z5271 u114 114),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2163,(R Z6220 u46 46),Z2163,Z2163⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7097 u94 94),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4686 u114 114),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1394,(R (R Z5443 u91 91) u103 103),Z1394,Z1394⟩,⟨Z2382,(R Z6526 u52 52),Z2382,Z2382⟩,⟨Z3505,(R (R Z7288 u46 46) u52 52),Z3505,Z3505⟩⟩,⟨⟨(R Z753 u111 111),(R (R (R Z4856 u78 78) u103 103) u124 124),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1723,(R (R (R Z5687 u48 48) u112 112) u114 114),Z1723,Z1723⟩,⟨(R u117 Z2743 117),(R Z6784 u95 95),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3756,(R Z7525 u94 94),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3780,(R Z7544 u52 52),(R u1 Z8 1)⟩,⟨Z758,(R Z4871 u78 78),Z758,Z758⟩,⟨Z1739,(R (R Z5692 u48 48) u112 112),Z1739,Z1739⟩,⟨(R u117 Z2749 117),(R Z6796 u94 94),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z173 68),Z4068,(R Z7748 u94 94),(R u68 Z173 68)⟩,⟨Z1018,Z5087,Z1018,Z1018⟩,⟨Z1966,(R (R Z5849 u48 48) u112 112),Z1966,Z1966⟩,⟨(R u121 Z2932 121),(R Z6944 u52 52),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z384,(R Z4364 u91 91),Z384,Z384⟩,⟨Z1209,(R (R Z5285 u48 48) u112 112),Z1209,Z1209⟩,⟨Z2175,Z6250,Z2175,Z2175⟩,⟨(R Z3209 u94 94),Z7112,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z595,Z4714,Z595,Z595⟩,⟨(R Z1415 u32 32),(R (R (R (R Z5457 u48 48) u91 91) u103 103) u112 112),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R Z2398 u78 78) u112 112),(R Z6546 u94 94),(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨Z3539,(R Z7305 u52 52),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3829,(R Z7600 u95 95),(R u65 Z27 65)⟩,⟨Z859,Z4923,Z859,Z859⟩,⟨Z1799,(R (R (R Z5737 u48 48) u103 103) u112 112),Z1799,Z1799⟩,⟨(R u117 Z2787 117),Z6833,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z228,Z4174,(R Z7806 u52 52),Z228⟩,⟨Z1076,(R (R Z5145 u103 103) u124 124),Z1076,Z1076⟩,⟨Z2030,(R Z6022 u52 52),Z2030,Z2030⟩,⟨(R u57 Z2948 57),(R Z6982 u94 94),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z452,Z4416,Z452,Z452⟩,⟨(R u57 Z1248 57),Z5312,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u47 Z2194 47),Z6322,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z3351,(R (R Z7141 u46 46) u95 95),Z3351,Z3351⟩⟩,⟨⟨(R Z648 u78 78),(R Z4754 u78 78),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨(R (R Z1495 u94 94) u95 95),(R (R (R Z5496 u91 91) u114 114) u124 124),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6610,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3586,(R (R Z7368 u52 52) u95 95),Z3586,Z3586⟩⟩⟩,⟨⟨⟨Z88,Z3875,(R Z7647 u94 94),Z88⟩,⟨Z926,(R (R (R Z5005 u48 48) u103 103) u112 112),Z926,Z926⟩,⟨(R u68 Z1853 68),(R Z5778 u114 114),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2843 117),(R (R Z6879 u46 46) u52 52),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z290,(R (R Z4227 u48 48) u112 112),Z290,Z290⟩,⟨(R Z1124 u94 94),(R Z5193 u91 91),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2080 u103 103) u112 112),Z6110,(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨(R u57 Z3003 57),Z7038,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z515,(R Z4566 u114 114),Z515,Z515⟩,⟨Z1308,(R Z5372 u103 103),Z1308,Z1308⟩,⟨(R Z2241 u111 111),Z6406,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3413,(R Z7198 u46 46),Z3413,Z3413⟩⟩,⟨⟨(R Z677 u46 46),(R Z4791 u78 78),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1564,Z5547,Z1564,Z1564⟩,⟨Z2661,Z6718,Z2661,Z2661⟩,⟨Z3635,(R Z7434 u94 94),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z3987 u78 78),(R (R Z7695 u52 52) u94 94),(R u4 Z156 4)⟩,⟨(R u4 Z973 4),(R Z5045 u114 114),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1914 117),(R (R Z5821 u48 48) u112 112),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u128 Z2902 128),(R Z6908 u95 95),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4286 u48 48) u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1165,(R (R Z5228 u48 48) u112 112),Z1165,Z1165⟩,⟨(R u121 Z2121 121),Z6170,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7073 u95 95),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4661 u48 48) u112 112) u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1340 u94 94),(R Z5406 u114 114),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2320 u46 46),Z6474,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3471,(R Z7250 u94 94),Z3471,Z3471⟩⟩,⟨⟨(R u47 Z720 47),(R Z4814 u78 78),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨(R u96 (R (R Z1653 u94 94) u95 95) 96),Z5583,(R u96 (R (R Z1653 u94 94) u95 95) 96),(R u96 (R (R Z1653 u94 94) u95 95) 96)⟩,⟨(R u53 Z2729 53),Z6749,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3710,(R Z7502 u94 94),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3787,(R Z7574 u46 46),(R u1 Z12 1)⟩,⟨(R (R Z783 u32 32) u48 48),(R (R (R Z4885 u48 48) u78 78) u112 112),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨Z1760,(R (R (R Z5710 u48 48) u103 103) u112 112),Z1760,Z1760⟩,⟨(R u53 Z2754 53),Z6806,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u1 Z180 1),Z4116,(R (R Z7757 u52 52) u94 94),(R u1 Z180 1)⟩,⟨(R u53 Z1038 53),(R Z5100 u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1971,(R (R Z5860 u114 114) u124 124),Z1971,Z1971⟩,⟨(R u121 Z2936 121),Z6960,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4378 u103 103),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1213 96),(R (R Z5293 u48 48) u112 112),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2179,Z6270,Z2179,Z2179⟩,⟨(R (R Z3263 u95 95) u111 111),(R Z7119 u95 95),(R (R Z3263 u95 95) u111 111),(R (R Z3263 u95 95) u111 111)⟩⟩,⟨⟨Z607,(R Z4726 u124 124),Z607,Z607⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5471 u91 91),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u47 Z2414 47),(R (R Z6554 u46 46) u94 94),(R u47 Z2414 47),(R u47 Z2414 47)⟩,⟨Z3546,(R Z7328 u46 46),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3837,(R Z7621 u52 52),(R u65 Z31 65)⟩,⟨Z882,Z4936,Z882,Z882⟩,⟨Z1815,(R (R Z5761 u48 48) u112 112),Z1815,Z1815⟩,⟨(R u53 Z2807 53),(R Z6840 u94 94),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z250,Z4190,(R (R Z7838 u46 46) u52 52),Z250⟩,⟨Z1093,(R (R Z5165 u48 48) u112 112),Z1093,Z1093⟩,⟨Z2040,Z6054,Z2040,Z2040⟩,⟨(R u57 Z2952 57),(R Z6994 u94 94),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z462,(R Z4502 u124 124),Z462,Z462⟩,⟨(R u121 Z1270 121),(R (R (R Z5320 u48 48) u91 91) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2217,(R Z6336 u46 46),Z2217,Z2217⟩,⟨Z3357,(R Z7161 u52 52),Z3357,Z3357⟩⟩,⟨⟨Z654,(R (R Z4765 u78 78) u124 124),Z654,Z654⟩,⟨(R Z1499 u95 95),(R Z5502 u91 91),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2585,Z6634,Z2585,Z2585⟩,⟨Z3594,(R Z7386 u52 52),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3879,(R Z7655 u95 95),(R u4 (R u1 Z92 1) 4)⟩,⟨Z940,(R (R Z5022 u48 48) u112 112),Z940,Z940⟩,⟨(R u68 Z1860 68),(R (R Z5789 u48 48) u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2859,Z6888,Z2859,Z2859⟩⟩,⟨⟨Z306,(R Z4242 u124 124),Z306,Z306⟩,⟨(R Z1128 u94 94),Z5207,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2086 57),(R Z6129 u94 94),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3013 57),Z7047,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z523,(R (R Z4594 u48 48) u112 112),Z523,Z523⟩,⟨Z1316,Z5388,Z1316,Z1316⟩,⟨Z2252,Z6422,Z2252,Z2252⟩,⟨Z3420,(R Z7213 u52 52),Z3420,Z3420⟩⟩,⟨⟨Z708,(R Z4795 u78 78),Z708,Z708⟩,⟨Z1568,(R (R Z5559 u48 48) u112 112),Z1568,Z1568⟩,⟨Z2699,Z6724,Z2699,Z2699⟩,⟨Z3644,(R Z7447 u94 94),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z4021 u48 48) u78 78) u112 112),(R Z7710 u52 52),(R u68 Z161 68)⟩,⟨(R u4 Z984 4),Z5059,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1931,Z5837,Z1931,Z1931⟩,⟨Z2908,Z6920,Z2908,Z2908⟩⟩,⟨⟨(R u4 Z351 4),(R Z4302 u124 124),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1177 u95 95),(R (R Z5251 u48 48) u112 112),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u121 Z2128 121),Z6190,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7083,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4666 u48 48) u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1347,Z5417,Z1347,Z1347⟩,⟨(R Z2342 u111 111),(R Z6494 u94 94),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3489,(R (R Z7255 u52 52) u94 94),Z3489,Z3489⟩⟩,⟨⟨(R u47 Z724 47),(R Z4824 u78 78),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨(R u65 Z1692 65),(R (R (R Z5656 u48 48) u103 103) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2736 53),(R Z6762 u52 52),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3729,(R Z7510 u52 52),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3803,Z7582,(R u1 Z17 1)⟩,⟨(R (R Z806 u78 78) u112 112),(R Z4899 u78 78),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R Z1764 u114 114),(R Z5724 u103 103),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u53 Z2758 53),Z6818,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z207 65),Z4134,(R (R Z7774 u52 52) u95 95),(R u65 Z207 65)⟩,⟨(R u117 Z1058 117),Z5111,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1975,Z5974,Z1975,Z1975⟩,⟨(R u121 Z2940 121),(R Z6967 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4393 u48 48) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1222 96),(R (R Z5297 u48 48) u112 112),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2184,(R Z6286 u52 52),Z2184,Z2184⟩,⟨(R u128 (R (R Z3311 u112 112) u124 124) 128),(R (R Z7128 u94 94) u95 95),(R u128 (R (R Z3311 u112 112) u124 124) 128),(R u128 (R (R Z3311 u112 112) u124 124) 128)⟩⟩,⟨⟨Z638,(R Z4742 u78 78),Z638,Z638⟩,⟨Z1458,(R Z5484 u91 91),Z1458,Z1458⟩,⟨(R u47 Z2418 47),(R Z6578 u95 95),(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3563,(R Z7339 u46 46),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3859,Z7635,(R u4 (R u1 Z36 1) 4)⟩,⟨Z895,(R Z4956 u91 91),Z895,Z895⟩,⟨(R u4 Z1822 4),(R (R Z5769 u48 48) u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2817 53),(R (R Z6844 u46 46) u94 94),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z270,Z4198,Z270,Z270⟩,⟨Z1103,(R (R (R Z5175 u48 48) u112 112) u124 124),Z1103,Z1103⟩,⟨Z2053,Z6070,Z2053,Z2053⟩,⟨(R u121 Z2978 121),(R Z7002 u95 95),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z482,(R Z4538 u103 103),Z482,Z482⟩,⟨(R Z1282 u91 91),(R Z5329 u103 103),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2225,(R Z6362 u94 94),Z2225,Z2225⟩,⟨Z3376,(R Z7179 u95 95),Z3376,Z3376⟩⟩,⟨⟨Z660,(R (R (R Z4777 u48 48) u78 78) u112 112),Z660,Z660⟩,⟨Z1508,(R Z5521 u103 103),Z1508,Z1508⟩,⟨Z2639,(R Z6658 u46 46),Z2639,Z2639⟩,⟨Z3601,(R Z7401 u94 94),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3883,(R Z7665 u52 52),(R u68 (R u65 Z118 65) 68)⟩,⟨Z950,(R (R (R Z5036 u48 48) u112 112) u114 114),Z950,Z950⟩,⟨(R u53 Z1874 53),(R (R Z5798 u48 48) u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R (R Z2884 u52 52) u64 64),(R Z6892 u95 95),(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨(R Z329 u103 103),Z4252,(R Z329 u103 103),(R Z329 u103 103)⟩,⟨Z1137,(R (R (R Z5215 u48 48) u91 91) u112 112),Z1137,Z1137⟩,⟨(R u57 Z2095 57),Z6138,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3037 121),(R Z7059 u95 95),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z541,(R Z4638 u124 124),Z541,Z541⟩,⟨Z1329,(R (R (R Z5397 u48 48) u112 112) u114 114),Z1329,Z1329⟩,⟨Z2272,(R Z6442 u52 52),Z2272,Z2272⟩,⟨Z3427,Z7221,Z3427,Z3427⟩⟩,⟨⟨(R u47 Z712 47),(R (R Z4799 u78 78) u91 91),(R u47 Z712 47),(R u47 Z712 47)⟩,⟨Z1572,(R (R Z5567 u48 48) u112 112),Z1572,Z1572⟩,⟨(R (R Z2716 u114 114) u124 124),Z6733,(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,⟨Z3674,(R (R Z7457 u46 46) u95 95),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4031 u78 78),(R (R Z7734 u94 94) u95 95),(R u68 Z165 68)⟩,⟨(R u68 Z1004 68),Z5074,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1949 u46 46),(R (R (R Z5841 u48 48) u112 112) u114 114),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2920 57),(R Z6928 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4326 u91 91) u103 103),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1181 u95 95),(R Z5263 u103 103),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2145,Z6210,Z2145,Z2145⟩,⟨Z3158,Z7089,Z3158,Z3158⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4671 u48 48) u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1363,(R (R Z5428 u91 91) u124 124),Z1363,Z1363⟩,⟨(R Z2347 u111 111),Z6514,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3498,(R (R Z7263 u52 52) u95 95),Z3498,Z3498⟩⟩,⟨⟨Z736,(R (R Z4846 u78 78) u124 124),Z736,Z736⟩,⟨Z1712,(R (R Z5680 u48 48) u112 112),Z1712,Z1712⟩,⟨(R u117 Z2740 117),Z6773,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3737,(R Z7518 u46 46),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R Z7592 u94 94),(R u65 Z22 65)⟩,⟨(R u65 Z845 65),(R Z4903 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1787,(R (R (R Z5733 u48 48) u103 103) u112 112),Z1787,Z1787⟩,⟨(R u53 Z2762 53),Z6824,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z214 65),Z4158,(R (R Z7787 u46 46) u95 95),(R u65 Z214 65)⟩,⟨(R u117 Z1065 117),(R Z5135 u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1984,Z5998,Z1984,Z1984⟩,⟨(R u121 Z2944 121),Z6975,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4398 u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1231,(R Z5307 u124 124),Z1231,Z1231⟩,⟨Z2188,Z6306,Z2188,Z2188⟩,⟨Z3331,(R (R Z7133 u46 46) u94 94),Z3331,Z3331⟩⟩,⟨⟨Z644,(R (R Z4748 u78 78) u124 124),Z644,Z644⟩,⟨Z1471,(R (R (R (R Z5491 u48 48) u91 91) u112 112) u124 124),Z1471,Z1471⟩,⟨Z2507,(R (R Z6588 u46 46) u95 95),Z2507,Z2507⟩,⟨Z3575,(R Z7356 u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3866,(R (R Z7643 u94 94) u95 95),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z914 u114 114),(R (R Z4972 u48 48) u112 112),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u4 Z1833 4),(R (R Z5773 u48 48) u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2821 53),(R Z6861 u52 52),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z279 u78 78),Z4214,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1115,(R Z5182 u114 114),Z1115,Z1115⟩,⟨Z2072,(R Z6086 u46 46),Z2072,Z2072⟩,⟨Z2999,(R (R Z7007 u52 52) u95 95),Z2999,Z2999⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4561 u48 48) u112 112),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1299,Z5339,Z1299,Z1299⟩,⟨(R Z2237 u111 111),Z6379,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3386,Z7191,Z3386,Z3386⟩⟩,⟨⟨Z669,(R Z4785 u78 78),Z669,Z669⟩,⟨Z1518,(R (R (R Z5535 u48 48) u103 103) u112 112),Z1518,Z1518⟩,⟨Z2649,(R Z6682 u52 52),Z2649,Z2649⟩,⟨Z3609,(R Z7421 u52 52),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z3978 u78 78),(R (R Z7683 u46 46) u52 52),(R u4 Z152 4)⟩,⟨(R Z967 u91 91),(R (R Z5040 u48 48) u112 112),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u53 Z1887 53),(R (R (R Z5817 u48 48) u112 112) u114 114),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u128 Z2894 128),Z6901,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨Z334,(R Z4270 u103 103),Z334,Z334⟩,⟨Z1153,(R (R Z5219 u91 91) u124 124),Z1153,Z1153⟩,⟨(R u121 Z2112 121),Z6149,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z3075 u64 64),(R Z7066 u52 52),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4656 u48 48) u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1336 u94 94),(R (R Z5401 u48 48) u112 112),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2292 u124 124),Z6462,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3456,(R Z7238 u94 94),Z3456,Z3456⟩⟩,⟨⟨Z716,(R (R Z4805 u78 78) u91 91),Z716,Z716⟩,⟨(R u96 Z1649 96),(R (R Z5571 u48 48) u112 112),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u53 Z2722 53),Z6740,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3690,(R Z7477 u52 52),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4052,(R (R (R Z7739 u52 52) u94 94) u95 95),(R u68 Z169 68)⟩,⟨(R u68 Z1012 68),(R (R Z5081 u48 48) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1959,(R (R Z5845 u48 48) u112 112),Z1959,Z1959⟩,⟨(R u57 Z2928 57),(R Z6936 u94 94),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4346 u91 91) u114 114),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1204 u32 32),Z5272,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2164,(R Z6226 u52 52),Z2164,Z2164⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7098 u95 95),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4690 u114 114),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1398,(R Z5446 u91 91),Z1398,Z1398⟩,⟨Z2391,(R (R Z6534 u94 94) u95 95),Z2391,Z2391⟩,⟨Z3530,(R Z7297 u94 94),Z3530,Z3530⟩⟩,⟨⟨(R (R Z754 u95 95) u111 111),(R (R (R Z4861 u48 48) u78 78) u112 112),(R (R Z754 u95 95) u111 111),(R (R Z754 u95 95) u111 111)⟩,⟨Z1724,(R (R Z5688 u48 48) u112 112),Z1724,Z1724⟩,⟨(R u117 Z2744 117),Z6787,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3763,(R Z7526 u94 94),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3782,(R Z7555 u52 52),(R u1 Z9 1)⟩,⟨(R Z779 u32 32),(R (R (R Z4876 u48 48) u78 78) u112 112),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1740,(R Z5697 u114 114),Z1740,Z1740⟩,⟨(R u117 Z2750 117),Z6798,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4094 u48 48) u112 112),(R Z7749 u94 94),(R u68 Z174 68)⟩,⟨Z1023,(R Z5088 u91 91),Z1023,Z1023⟩,⟨Z1968,(R (R (R Z5850 u48 48) u112 112) u124 124),Z1968,Z1968⟩,⟨(R u121 Z2933 121),Z6947,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z387,(R Z4366 u91 91),Z387,Z387⟩,⟨(R u96 Z1210 96),(R Z5289 u124 124),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2176,(R Z6254 u94 94),Z2176,Z2176⟩,⟨Z3211,(R Z7114 u46 46),Z3211,Z3211⟩⟩,⟨⟨Z599,Z4718,Z599,Z599⟩,⟨(R Z1420 u32 32),(R Z5465 u91 91),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2400 u78 78) u112 112),(R Z6549 u94 94),(R (R Z2400 u78 78) u112 112),(R (R Z2400 u78 78) u112 112)⟩,⟨Z3540,(R Z7310 u94 94),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3830,(R (R Z7601 u46 46) u95 95),(R u65 Z28 65)⟩,⟨Z864,Z4927,Z864,Z864⟩,⟨Z1805,(R (R Z5744 u103 103) u124 124),Z1805,Z1805⟩,⟨(R u117 Z2788 117),(R Z6835 u46 46),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z242,(R Z4178 u124 124),(R Z7810 u52 52),Z242⟩,⟨Z1087,(R (R Z5150 u48 48) u112 112),Z1087,Z1087⟩,⟨Z2031,Z6034,Z2031,Z2031⟩,⟨(R u57 Z2949 57),(R Z6983 u95 95),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z453,(R (R Z4486 u48 48) u112 112),Z453,Z453⟩,⟨(R u57 Z1253 57),(R Z5313 u91 91),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u47 Z2196 47),Z6326,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3352,(R (R Z7143 u52 52) u95 95),Z3352,Z3352⟩⟩,⟨⟨(R Z649 u78 78),(R Z4756 u78 78),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R (R Z1496 u94 94) u95 95),(R (R Z5497 u91 91) u114 114),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6614 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3589,(R Z7373 u46 46),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3876,(R (R Z7648 u46 46) u94 94),(R u4 (R u1 Z89 1) 4)⟩,⟨Z932,(R Z5011 u103 103),Z932,Z932⟩,⟨(R u68 Z1854 68),Z5784,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2845 117),Z6884,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z301,(R (R Z4228 u48 48) u112 112),Z301,Z301⟩,⟨Z1125,Z5194,Z1125,Z1125⟩,⟨(R (R Z2081 u103 103) u112 112),Z6114,(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u57 Z3010 57),Z7042,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z517,(R Z4578 u124 124),Z517,Z517⟩,⟨Z1310,Z5373,Z1310,Z1310⟩,⟨Z2242,(R Z6410 u94 94),Z2242,Z2242⟩,⟨Z3415,(R Z7200 u52 52),Z3415,Z3415⟩⟩,⟨⟨Z705,(R (R (R Z4792 u48 48) u78 78) u112 112),Z705,Z705⟩,⟨Z1565,(R Z5548 u124 124),Z1565,Z1565⟩,⟨Z2663,Z6719,Z2663,Z2663⟩,⟨Z3637,Z7438,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z3988 u78 78),(R Z7699 u95 95),(R u4 Z157 4)⟩,⟨(R u4 Z976 4),(R Z5046 u114 114),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1917 117),(R (R Z5822 u48 48) u112 112),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u128 Z2903 128),(R Z6913 u46 46),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4290 u114 114),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1167,(R Z5232 u124 124),Z1167,Z1167⟩,⟨(R u121 Z2123 121),Z6174,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7076,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4662 u48 48) u112 112) u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1342,Z5410,Z1342,Z1342⟩,⟨Z2326,(R Z6478 u46 46),Z2326,Z2326⟩,⟨Z3472,(R Z7251 u94 94),Z3472,Z3472⟩⟩,⟨⟨(R u47 Z721 47),(R (R (R Z4819 u48 48) u78 78) u112 112),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨Z1659,(R Z5584 u124 124),Z1659,Z1659⟩,⟨(R u53 Z2731 53),(R Z6754 u94 94),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3725,Z7506,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3789,(R Z7576 u52 52),(R u1 Z13 1)⟩,⟨(R (R Z784 u32 32) u48 48),(R (R (R (R Z4886 u48 48) u78 78) u112 112) u124 124),(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨(R Z1761 u114 114),(R Z5715 u103 103),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u53 Z2755 53),(R Z6809 u95 95),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u1 Z186 1),Z4122,(R (R Z7759 u46 46) u94 94),(R u1 Z186 1)⟩,⟨(R u53 Z1041 53),(R Z5101 u91 91),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1972,Z5958,Z1972,Z1972⟩,⟨(R u121 Z2937 121),(R Z6961 u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4382,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1216 96),(R (R Z5294 u48 48) u112 112),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2180,Z6274,Z2180,Z2180⟩,⟨(R u128 (R u96 Z3294 96) 128),Z7122,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨Z609,Z4730,Z609,Z609⟩,⟨Z1447,(R Z5472 u91 91),Z1447,Z1447⟩,⟨(R u47 Z2415 47),(R (R Z6556 u46 46) u94 94),(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3547,(R Z7333 u94 94),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3841,(R Z7623 u46 46),(R u65 Z32 65)⟩,⟨Z885,(R Z4937 u91 91),Z885,Z885⟩,⟨(R Z1816 u103 103),(R Z5765 u124 124),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2808 53),(R Z6841 u94 94),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z251,(R Z4193 u91 91),Z251,Z251⟩,⟨Z1098,(R (R (R Z5172 u48 48) u112 112) u114 114),Z1098,Z1098⟩,⟨Z2042,Z6058,Z2042,Z2042⟩,⟨(R u57 Z2953 57),(R Z6995 u94 94),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z464,(R Z4520 u103 103),Z464,Z464⟩,⟨(R u121 Z1271 121),(R (R Z5321 u91 91) u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2219,(R Z6342 u52 52),Z2219,Z2219⟩,⟨Z3359,(R (R Z7168 u46 46) u52 52),Z3359,Z3359⟩⟩,⟨⟨Z655,(R Z4766 u78 78),Z655,Z655⟩,⟨Z1505,(R (R Z5503 u91 91) u124 124),Z1505,Z1505⟩,⟨Z2613,(R Z6638 u46 46),Z2613,Z2613⟩,⟨Z3595,(R Z7388 u46 46),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3880,(R (R Z7656 u46 46) u95 95),(R u68 (R u65 Z115 65) 68)⟩,⟨Z941,Z5028,Z941,Z941⟩,⟨(R u68 Z1862 68),Z5795,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R (R Z2880 u52 52) u64 64),Z6889,(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨Z307,Z4246,Z307,Z307⟩,⟨Z1129,(R Z5208 u91 91),Z1129,Z1129⟩,⟨(R u57 Z2089 57),(R Z6130 u94 94),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3014 57),(R Z7051 u52 52),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z526,(R (R Z4595 u48 48) u112 112),Z526,Z526⟩,⟨Z1317,Z5389,Z1317,Z1317⟩,⟨(R Z2264 u48 48),Z6426,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3422,(R Z7217 u94 94),Z3422,Z3422⟩⟩,⟨⟨(R u47 Z709 47),(R (R Z4796 u78 78) u124 124),(R u47 Z709 47),(R u47 Z709 47)⟩,⟨Z1569,Z5562,Z1569,Z1569⟩,⟨(R (R Z2713 u114 114) u124 124),Z6725,(R (R Z2713 u114 114) u124 124),(R (R Z2713 u114 114) u124 124)⟩,⟨Z3645,(R (R Z7449 u46 46) u94 94),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z4023 u48 48) u78 78) u112 112),(R Z7721 u52 52),(R u68 Z162 68)⟩,⟨(R u4 Z987 4),(R (R Z5066 u48 48) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1937,(R (R (R Z5838 u48 48) u112 112) u114 114),Z1937,Z1937⟩,⟨(R u57 Z2914 57),Z6921,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4306,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1178,Z5257,Z1178,Z1178⟩,⟨Z2136,(R Z6194 u94 94),Z2136,Z2136⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7085 u94 94),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4667 u48 48) u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1349,(R Z5421 u91 91),Z1349,Z1349⟩,⟨(R Z2344 u111 111),(R Z6498 u95 95),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3493,(R Z7258 u95 95),Z3493,Z3493⟩⟩,⟨⟨(R u47 Z725 47),(R Z4825 u78 78),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨(R u65 Z1698 65),(R (R Z5660 u103 103) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2737 117),Z6764,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3732,(R Z7512 u94 94),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3805,(R Z7586 u52 52),(R u1 Z18 1)⟩,⟨(R u1 Z814 1),(R Z4900 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1765,(R (R (R Z5725 u48 48) u103 103) u112 112),Z1765,Z1765⟩,⟨(R u53 Z2759 53),(R Z6819 u94 94),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z208 65),Z4142,(R Z7776 u95 95),(R u65 Z208 65)⟩,⟨(R u117 Z1059 117),Z5113,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1976,Z5982,Z1976,Z1976⟩,⟨(R u121 Z2941 121),(R Z6969 u52 52),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4394 u48 48) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1223 96),(R Z5302 u114 114),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2185,Z6294,Z2185,Z2185⟩,⟨Z3317,(R Z7129 u94 94),Z3317,Z3317⟩⟩,⟨⟨Z639,(R (R (R Z4744 u48 48) u78 78) u112 112),Z639,Z639⟩,⟨Z1461,(R (R (R (R Z5488 u48 48) u91 91) u112 112) u114 114),Z1461,Z1461⟩,⟨(R u47 Z2419 47),(R Z6581 u95 95),(R u47 Z2419 47),(R u47 Z2419 47)⟩,⟨Z3566,(R Z7343 u94 94),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3860,Z7637,(R u4 (R u1 Z37 1) 4)⟩,⟨Z901,(R Z4957 u91 91),Z901,Z901⟩,⟨(R u4 Z1825 4),(R (R Z5770 u48 48) u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2818 53),(R (R Z6846 u52 52) u94 94),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z275 u78 78),Z4199,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1105,(R (R Z5176 u48 48) u112 112),Z1105,Z1105⟩,⟨(R Z2055 u48 48),Z6074,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2979 121),(R Z7003 u95 95),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4542 u103 103) u124 124),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1288,(R (R Z5333 u48 48) u112 112),Z1288,Z1288⟩,⟨Z2230,Z6370,Z2230,Z2230⟩,⟨Z3378,Z7182,Z3378,Z3378⟩⟩,⟨⟨Z663,(R Z4782 u78 78),Z663,Z663⟩,⟨Z1509,Z5524,Z1509,Z1509⟩,⟨Z2645,(R Z6666 u52 52),Z2645,Z2645⟩,⟨Z3602,(R Z7409 u52 52),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3884,Z7667,(R u4 Z143 4)⟩,⟨Z956,(R (R Z5037 u48 48) u112 112),Z956,Z956⟩,⟨(R u53 Z1879 53),(R (R (R Z5799 u48 48) u112 112) u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R (R Z2885 u52 52) u64 64),Z6893,(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨(R Z330 u103 103),(R Z4254 u91 91),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1143,(R (R Z5216 u91 91) u114 114),Z1143,Z1143⟩,⟨(R u57 Z2097 57),Z6142,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3039 121),Z7060,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z543 u91 91),(R (R (R Z4650 u48 48) u112 112) u114 114),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1330,(R (R Z5398 u48 48) u112 112),Z1330,Z1330⟩,⟨(R (R Z2289 u112 112) u124 124),Z6450,(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨Z3428,Z7227,Z3428,Z3428⟩⟩,⟨⟨Z713,(R (R Z4801 u78 78) u91 91),Z713,Z713⟩,⟨Z1573,(R (R Z5568 u48 48) u112 112),Z1573,Z1573⟩,⟨(R Z2717 u124 124),Z6734,(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3675,(R (R Z7459 u52 52) u95 95),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4034 u78 78),(R (R Z7735 u94 94) u95 95),(R u68 Z166 68)⟩,⟨(R u68 Z1006 68),Z5076,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1952,(R (R (R Z5842 u48 48) u112 112) u114 114),Z1952,Z1952⟩,⟨(R u57 Z2922 57),(R Z6930 u52 52),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4330 u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1182,(R (R Z5265 u103 103) u124 124),Z1182,Z1182⟩,⟨Z2151,Z6214,Z2151,Z2151⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7093 u52 52),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4672 u48 48) u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1365,(R Z5429 u91 91),Z1365,Z1365⟩,⟨Z2379,(R Z6518 u46 46),Z2379,Z2379⟩,⟨Z3501,(R Z7281 u52 52),Z3501,Z3501⟩⟩,⟨⟨Z742,(R Z4848 u78 78),Z742,Z742⟩,⟨Z1718,(R Z5684 u124 124),Z1718,Z1718⟩,⟨(R u117 Z2741 117),(R Z6775 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3738,(R Z7520 u52 52),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3826,(R (R Z7593 u46 46) u94 94),(R u65 Z23 65)⟩,⟨(R u65 Z849 65),(R (R Z4914 u48 48) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1789,(R (R (R Z5734 u48 48) u103 103) u112 112),Z1789,Z1789⟩,⟨(R u53 Z2763 53),(R Z6825 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4162 u48 48) u112 112),(R (R (R Z7792 u46 46) u52 52) u95 95),(R u65 Z218 65)⟩,⟨(R u117 Z1067 117),Z5136,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u47 Z1986 47),Z6002,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u121 Z2945 121),Z6976,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4406,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1235,Z5309,Z1235,Z1235⟩,⟨Z2189,(R Z6310 u94 94),Z2189,Z2189⟩,⟨Z3333,(R (R Z7135 u52 52) u94 94),Z3333,Z3333⟩⟩,⟨⟨Z645,(R Z4749 u78 78),Z645,Z645⟩,⟨Z1472,(R (R (R Z5492 u48 48) u91 91) u112 112),Z1472,Z1472⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6594 u52 52) u95 95),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3579,(R (R Z7358 u46 46) u94 94),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3868,(R Z7644 u94 94),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z915 u114 114),Z4978,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u4 Z1836 4),(R Z5774 u114 114),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2822 53),(R Z6870 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z280 u78 78),Z4222,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1118,Z5186,Z1118,Z1118⟩,⟨(R (R Z2077 u103 103) u112 112),(R Z6088 u46 46),(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨(R u57 Z3000 57),Z7009,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z493,(R (R Z4562 u48 48) u112 112),Z493,Z493⟩,⟨Z1300,(R (R Z5356 u48 48) u112 112),Z1300,Z1300⟩,⟨(R Z2238 u111 111),(R Z6386 u46 46),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3388,(R Z7192 u94 94),Z3388,Z3388⟩⟩,⟨⟨(R Z674 u46 46),(R Z4787 u78 78),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1519,(R Z5540 u103 103),Z1519,Z1519⟩,⟨Z2658,(R (R Z6694 u46 46) u52 52),Z2658,Z2658⟩,⟨Z3613,(R Z7424 u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z3982 u78 78),(R (R Z7688 u94 94) u95 95),(R u4 Z153 4)⟩,⟨(R Z968 u91 91),(R (R Z5041 u48 48) u112 112),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u117 Z1903 117),(R (R Z5818 u48 48) u112 112),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u128 Z2896 128),Z6902,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4272 u103 103),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1155,(R Z5220 u91 91),Z1155,Z1155⟩,⟨(R u121 Z2115 121),(R Z6153 u46 46),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3076 u52 52),Z7068,(R Z3076 u52 52),(R Z3076 u52 52)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4658 u48 48) u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1337 u94 94),(R (R Z5402 u48 48) u112 112),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R Z2293 u112 112) u124 124),Z6469,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3458,Z7242,Z3458,Z3458⟩⟩,⟨⟨Z717,(R (R (R (R Z4806 u48 48) u78 78) u91 91) u112 112),Z717,Z717⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5576 u114 114),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u53 Z2724 53),Z6742,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3691,(R (R Z7484 u46 46) u52 52),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4056,(R Z7741 u94 94),(R u68 Z170 68)⟩,⟨(R u68 Z1013 68),Z5083,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1961,(R (R Z5846 u48 48) u112 112),Z1961,Z1961⟩,⟨(R u57 Z2929 57),(R Z6937 u95 95),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4354 u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1206 u32 32),Z5273,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2166,Z6234,Z2166,Z2166⟩,⟨(R Z3183 u46 46),Z7107,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u68 Z589 68),Z4702,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1403,(R (R (R Z5447 u48 48) u91 91) u112 112),Z1403,Z1403⟩,⟨(R Z2395 u112 112),(R Z6538 u94 94),(R Z2395 u112 112),(R Z2395 u112 112)⟩,⟨Z3531,(R Z7298 u95 95),Z3531,Z3531⟩⟩,⟨⟨(R (R Z755 u95 95) u111 111),(R (R Z4862 u78 78) u114 114),(R (R Z755 u95 95) u111 111),(R (R Z755 u95 95) u111 111)⟩,⟨Z1726,(R (R Z5689 u48 48) u112 112),Z1726,Z1726⟩,⟨(R u117 Z2745 117),(R Z6789 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3775,(R (R Z7527 u46 46) u94 94),Z3775,Z3775⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3784,(R (R Z7562 u46 46) u52 52),(R u1 Z10 1)⟩,⟨(R Z780 u48 48),(R (R (R (R Z4883 u48 48) u78 78) u112 112) u114 114),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1743,Z5704,Z1743,Z1743⟩,⟨(R u117 Z2751 117),Z6800,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z175,(R (R Z4096 u48 48) u112 112),(R (R Z7750 u46 46) u94 94),Z175⟩,⟨(R u53 Z1027 53),(R Z5090 u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1969,(R (R (R Z5851 u48 48) u112 112) u124 124),Z1969,Z1969⟩,⟨(R u121 Z2934 121),(R Z6949 u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4368 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1211,Z5291,Z1211,Z1211⟩,⟨Z2177,Z6262,Z2177,Z2177⟩,⟨(R Z3233 u64 64),(R Z7116 u52 52),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z602,(R Z4722 u124 124),Z602,Z602⟩,⟨(R u96 Z1431 96),(R (R (R Z5466 u48 48) u91 91) u112 112),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u47 Z2412 47),(R Z6550 u94 94),(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3543,Z7320,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3833,(R (R Z7603 u52 52) u95 95),(R u65 Z29 65)⟩,⟨Z871,(R (R Z4930 u48 48) u112 112),Z871,Z871⟩,⟨(R Z1813 u103 103),(R (R Z5751 u103 103) u124 124),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2789 117),(R Z6837 u52 52),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z248,Z4182,(R Z7821 u52 52),Z248⟩,⟨Z1088,(R Z5151 u114 114),Z1088,Z1088⟩,⟨Z2033,Z6042,Z2033,Z2033⟩,⟨(R u57 Z2950 57),(R Z6990 u52 52),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z459,(R Z4490 u114 114),Z459,Z459⟩,⟨(R u57 Z1254 57),(R Z5315 u91 91),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2198,Z6330,Z2198,Z2198⟩,⟨Z3353,(R Z7150 u52 52),Z3353,Z3353⟩⟩,⟨⟨(R Z650 u78 78),(R (R (R Z4761 u48 48) u78 78) u112 112),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R (R Z1497 u94 94) u95 95),(R (R Z5498 u91 91) u114 114),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R Z2581 u52 52),(R Z6622 u52 52),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3591,(R Z7379 u46 46),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3877,(R (R Z7650 u52 52) u94 94),(R u4 (R u1 Z90 1) 4)⟩,⟨Z935,(R (R Z5014 u48 48) u112 112),Z935,Z935⟩,⟨(R u68 Z1857 68),Z5785,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2847 117),Z6886,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z302,(R Z4230 u114 114),Z302,Z302⟩,⟨(R Z1126 u94 94),(R (R Z5201 u48 48) u112 112),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2082 u112 112),Z6118,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 Z3011 57),(R Z7043 u94 94),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z518,Z4592,Z518,Z518⟩,⟨Z1311,(R (R Z5375 u48 48) u112 112),Z1311,Z1311⟩,⟨Z2245,(R Z6414 u95 95),Z2245,Z2245⟩,⟨Z3417,Z7204,Z3417,Z3417⟩⟩,⟨⟨Z706,(R (R Z4793 u78 78) u114 114),Z706,Z706⟩,⟨Z1566,Z5549,Z1566,Z1566⟩,⟨Z2665,(R Z6721 u94 94),Z2665,Z2665⟩,⟨Z3641,(R Z7442 u52 52),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z3994 u78 78),(R Z7700 u95 95),(R u4 Z158 4)⟩,⟨(R u4 Z978 4),(R Z5055 u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1924,Z5834,Z1924,Z1924⟩,⟨Z2904,Z6917,Z2904,Z2904⟩⟩,⟨⟨(R u4 Z346 4),Z4296,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1174,Z5233,Z1174,Z1174⟩,⟨(R u121 Z2125 121),Z6178,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7078 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4663 u48 48) u112 112) u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1343,Z5411,Z1343,Z1343⟩,⟨Z2328,(R Z6480 u46 46),Z2328,Z2328⟩,⟨Z3475,(R Z7252 u94 94),Z3475,Z3475⟩⟩,⟨⟨Z722,(R Z4822 u78 78),Z722,Z722⟩,⟨(R u1 Z1663 1),(R Z5585 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2732 53),(R Z6755 u95 95),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3726,Z7507,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3792,(R Z7578 u94 94),(R u1 Z14 1)⟩,⟨(R u96 Z790 96),(R (R (R Z4887 u48 48) u78 78) u112 112),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R Z1762 u114 114),(R Z5717 u103 103),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u53 Z2756 53),Z6812,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z202 65),Z4126,(R (R (R Z7764 u46 46) u52 52) u94 94),(R u65 Z202 65)⟩,⟨(R u117 Z1053 117),Z5107,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1973,Z5966,Z1973,Z1973⟩,⟨(R u121 Z2938 121),Z6965,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4388,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1217 96),(R (R (R Z5295 u48 48) u112 112) u124 124),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2181,(R Z6278 u46 46),Z2181,Z2181⟩,⟨(R u128 (R u96 Z3299 96) 128),(R Z7124 u46 46),(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨Z615,Z4732,Z615,Z615⟩,⟨Z1450,(R (R (R Z5474 u48 48) u91 91) u112 112),Z1450,Z1450⟩,⟨(R u47 Z2416 47),(R (R Z6562 u52 52) u94 94),(R u47 Z2416 47),(R u47 Z2416 47)⟩,⟨Z3548,(R Z7334 u95 95),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3854,(R Z7633 u94 94),(R u65 Z33 65)⟩,⟨Z888,(R (R Z4945 u48 48) u112 112),Z888,Z888⟩,⟨(R Z1817 u103 103),Z5766,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2809 53),(R Z6842 u94 94),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z257,(R Z4194 u91 91),Z257,Z257⟩,⟨Z1100,(R (R Z5173 u48 48) u112 112),Z1100,Z1100⟩,⟨Z2046,(R Z6062 u94 94),Z2046,Z2046⟩,⟨(R u57 Z2954 57),(R (R Z6997 u46 46) u94 94),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z466,(R (R (R Z4526 u48 48) u103 103) u112 112),Z466,Z466⟩,⟨(R u121 Z1279 121),(R Z5322 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2223,Z6350,Z2223,Z2223⟩,⟨Z3373,Z7173,Z3373,Z3373⟩⟩,⟨⟨Z657,(R Z4767 u78 78),Z657,Z657⟩,⟨Z1506,(R (R Z5507 u91 91) u124 124),Z1506,Z1506⟩,⟨(R Z2634 u52 52),(R Z6646 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3596,(R (R Z7393 u46 46) u52 52),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3881,(R (R Z7658 u52 52) u95 95),(R u68 (R u65 Z116 65) 68)⟩,⟨Z942,(R (R Z5029 u48 48) u112 112),Z942,Z942⟩,⟨(R u68 Z1863 68),(R (R (R Z5796 u48 48) u112 112) u114 114),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R (R Z2881 u52 52) u64 64),Z6890,(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨Z321,Z4250,Z321,Z321⟩,⟨Z1134,(R Z5212 u91 91),Z1134,Z1134⟩,⟨(R u57 Z2091 57),(R Z6131 u94 94),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3015 57),Z7053,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z532,(R (R Z4596 u48 48) u112 112),Z532,Z532⟩,⟨Z1322,(R (R Z5390 u48 48) u112 112),Z1322,Z1322⟩,⟨(R Z2267 u48 48),Z6430,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3424,(R Z7218 u95 95),Z3424,Z3424⟩⟩,⟨⟨Z710,(R Z4797 u78 78),Z710,Z710⟩,⟨Z1570,Z5564,Z1570,Z1570⟩,⟨(R (R Z2714 u114 114) u124 124),(R Z6727 u46 46),(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩,⟨Z3647,(R (R Z7451 u52 52) u94 94),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z4024 u48 48) u78 78) u112 112),(R (R Z7728 u46 46) u52 52),(R u68 Z163 68)⟩,⟨(R u68 Z999 68),Z5072,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1945 u46 46),(R (R (R Z5839 u48 48) u112 112) u114 114),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2916 57),(R Z6922 u94 94),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4310,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1179 u95 95),(R Z5258 u103 103),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2138,Z6202,Z2138,Z2138⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7086 u95 95),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4669 u48 48) u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1352,(R (R (R Z5424 u48 48) u91 91) u112 112),Z1352,Z1352⟩,⟨(R Z2345 u111 111),Z6502,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3495,(R Z7259 u95 95),Z3495,Z3495⟩⟩,⟨⟨Z732,(R (R (R Z4842 u48 48) u78 78) u112 112),Z732,Z732⟩,⟨(R u65 Z1700 65),(R (R Z5665 u48 48) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2738 117),(R Z6769 u94 94),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3733,(R Z7513 u95 95),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3806,(R (R Z7588 u94 94) u95 95),(R u65 Z20 65)⟩,⟨(R u65 Z840 65),(R (R Z4901 u78 78) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1771,(R Z5731 u103 103),Z1771,Z1771⟩,⟨(R u53 Z2760 53),(R Z6820 u95 95),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4146 u103 103),(R (R Z7783 u46 46) u95 95),(R u65 Z212 65)⟩,⟨(R u117 Z1062 117),Z5114,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u47 Z1979 47),Z5986,(R u47 Z1979 47),(R u47 Z1979 47)⟩,⟨(R u121 Z2942 121),Z6971,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4395 u48 48) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1226 96),Z5303,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2186,Z6298,Z2186,Z2186⟩,⟨Z3319,(R Z7131 u94 94),Z3319,Z3319⟩⟩,⟨⟨Z640,(R (R Z4745 u78 78) u114 114),Z640,Z640⟩,⟨Z1469,(R (R (R Z5489 u48 48) u91 91) u112 112),Z1469,Z1469⟩,⟨(R u47 Z2420 47),(R (R Z6585 u46 46) u95 95),(R u47 Z2420 47),(R u47 Z2420 47)⟩,⟨Z3568,(R Z7349 u46 46),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3861,(R Z7639 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨Z911,(R (R (R Z4959 u48 48) u91 91) u112 112),Z911,Z911⟩,⟨(R u4 Z1827 4),(R (R (R Z5771 u48 48) u112 112) u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2819 53),(R (R Z6852 u46 46) u95 95),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z276 u78 78),Z4206,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1108,(R (R Z5177 u48 48) u112 112),Z1108,Z1108⟩,⟨(R Z2056 u48 48),Z6078,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z2982 121),(R Z7004 u95 95),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4546 u103 103),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1290,Z5336,Z1290,Z1290⟩,⟨Z2235,Z6377,Z2235,Z2235⟩,⟨Z3382,(R Z7184 u46 46),Z3382,Z3382⟩⟩,⟨⟨Z664,(R Z4783 u78 78),Z664,Z664⟩,⟨Z1510,(R (R Z5525 u48 48) u112 112),Z1510,Z1510⟩,⟨Z2647,(R Z6673 u46 46),Z2647,Z2647⟩,⟨Z3603,Z7411,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3885,(R Z7674 u46 46),(R u4 Z144 4)⟩,⟨(R Z964 u91 91),(R (R Z5038 u48 48) u112 112),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u53 Z1883 53),(R (R Z5800 u48 48) u112 112),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u128 Z2890 128),Z6895,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R Z332 u103 103),Z4258,(R Z332 u103 103),(R Z332 u103 103)⟩,⟨Z1146,(R Z5217 u91 91),Z1146,Z1146⟩,⟨(R u57 Z2099 57),Z6145,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z3073 u52 52) u64 64),Z7062,(R (R Z3073 u52 52) u64 64),(R (R Z3073 u52 52) u64 64)⟩⟩,⟨⟨(R Z544 u91 91),(R (R (R Z4652 u48 48) u112 112) u114 114),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1334,(R (R Z5399 u48 48) u112 112),Z1334,Z1334⟩,⟨(R Z2290 u112 112),(R Z6454 u94 94),(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3430,(R Z7228 u94 94),Z3430,Z3430⟩⟩,⟨⟨(R u47 Z714 47),(R (R (R Z4802 u78 78) u91 91) u103 103),(R u47 Z714 47),(R u47 Z714 47)⟩,⟨(R Z1574 u32 32),(R (R (R Z5569 u48 48) u112 112) u124 124),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R Z2718 u114 114) u124 124),(R Z6738 u94 94),(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩,⟨Z3677,(R Z7466 u52 52),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4038 u78 78) u124 124),(R (R Z7736 u94 94) u95 95),(R u68 Z167 68)⟩,⟨(R u68 Z1008 68),(R Z5077 u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1954,(R (R Z5843 u48 48) u112 112),Z1954,Z1954⟩,⟨(R u57 Z2926 57),Z6933,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4342 u48 48) u91 91) u112 112),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1186,(R (R Z5270 u48 48) u112 112),Z1186,Z1186⟩,⟨(R Z2159 u46 46),(R Z6218 u46 46),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z3180 u64 64),Z7095,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4678 u114 114),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1367,(R Z5430 u91 91),Z1367,Z1367⟩,⟨Z2380,(R Z6520 u46 46),Z2380,Z2380⟩,⟨Z3503,(R Z7285 u52 52),Z3503,Z3503⟩⟩,⟨⟨(R Z752 u95 95),(R (R (R (R Z4852 u48 48) u78 78) u103 103) u112 112),(R Z752 u95 95),(R Z752 u95 95)⟩,⟨Z1720,Z5686,Z1720,Z1720⟩,⟨(R u117 Z2742 117),(R Z6783 u94 94),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3741,(R (R Z7522 u94 94) u95 95),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3827,(R (R Z7595 u52 52) u94 94),(R u65 Z24 65)⟩,⟨(R u65 Z851 65),Z4920,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1790,(R (R (R (R Z5735 u48 48) u103 103) u112 112) u124 124),Z1790,Z1790⟩,⟨(R u117 Z2782 117),(R Z6827 u52 52),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4164 u48 48) u112 112),Z7797,(R u65 Z219 65)⟩,⟨(R u117 Z1069 117),Z5137,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u47 Z1988 47),Z6006,(R u47 Z1988 47),(R u47 Z1988 47)⟩,⟨Z2946,(R Z6978 u46 46),Z2946,Z2946⟩⟩,⟨⟨Z436,(R Z4410 u124 124),Z436,Z436⟩,⟨(R u57 Z1239 57),(R Z5310 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2191,(R Z6314 u95 95),Z2191,Z2191⟩,⟨Z3339,(R Z7137 u95 95),Z3339,Z3339⟩⟩,⟨⟨(R Z646 u78 78),(R Z4752 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1473,(R (R (R Z5493 u48 48) u91 91) u112 112),Z1473,Z1473⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6602,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3581,(R (R Z7360 u52 52) u94 94),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3873,(R Z7645 u94 94),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z916 u114 114),(R (R Z4995 u48 48) u112 112),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u68 Z1848 68),(R Z5775 u114 114),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2833 117),(R Z6872 u52 52),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z281,(R (R Z4225 u48 48) u112 112),Z281,Z281⟩,⟨Z1121,Z5188,Z1121,Z1121⟩,⟨(R (R Z2078 u103 103) u112 112),(R Z6094 u52 52),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u57 Z3001 57),Z7010,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z512,(R (R Z4563 u48 48) u112 112),Z512,Z512⟩,⟨Z1302,(R (R (R Z5366 u48 48) u103 103) u112 112),Z1302,Z1302⟩,⟨Z2239,(R Z6394 u52 52),Z2239,Z2239⟩,⟨Z3390,(R Z7193 u95 95),Z3390,Z3390⟩⟩,⟨⟨(R Z675 u46 46),(R (R Z4788 u78 78) u103 103),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1520,(R (R Z5544 u48 48) u112 112),Z1520,Z1520⟩,⟨Z2659,Z6716,Z2659,Z2659⟩,⟨Z3620,(R Z7430 u46 46),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z3984 u78 78),(R Z7691 u94 94),(R u4 Z154 4)⟩,⟨(R Z969 u91 91),(R Z5042 u114 114),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u117 Z1905 117),(R (R Z5819 u48 48) u112 112),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u128 Z2899 128),Z6904,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u4 Z339 4),Z4274,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1158,(R Z5221 u91 91),Z1158,Z1158⟩,⟨(R u121 Z2117 121),(R Z6154 u46 46),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3077 u52 52) u64 64),Z7071,(R (R Z3077 u52 52) u64 64),(R (R Z3077 u52 52) u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4659 u48 48) u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1338,(R Z5403 u114 114),Z1338,Z1338⟩,⟨(R (R Z2294 u112 112) u124 124),Z6470,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3469,(R Z7246 u52 52),Z3469,Z3469⟩⟩,⟨⟨(R u47 Z718 47),(R (R Z4809 u78 78) u91 91),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5581 u124 124),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u53 Z2725 53),(R Z6744 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3696,(R Z7491 u94 94),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4060,(R (R Z7744 u46 46) u94 94),(R u68 Z171 68)⟩,⟨(R u68 Z1015 68),(R Z5085 u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1963,(R (R (R Z5847 u48 48) u112 112) u124 124),Z1963,Z1963⟩,⟨(R u121 Z2930 121),Z6940,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4358 u91 91) u124 124),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1207 u32 32),Z5275,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2173,Z6238,Z2173,Z2173⟩,⟨(R u128 Z3196 128),(R Z7108 u94 94),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u68 Z590 68),Z4706,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1404,(R Z5453 u91 91),Z1404,Z1404⟩,⟨(R (R Z2396 u78 78) u112 112),(R Z6542 u94 94),(R (R Z2396 u78 78) u112 112),(R (R Z2396 u78 78) u112 112)⟩,⟨Z3534,Z7301,Z3534,Z3534⟩⟩,⟨⟨(R (R Z756 u95 95) u111 111),(R (R Z4865 u78 78) u124 124),(R (R Z756 u95 95) u111 111),(R (R Z756 u95 95) u111 111)⟩,⟨Z1729,(R (R (R Z5690 u48 48) u112 112) u124 124),Z1729,Z1729⟩,⟨(R u117 Z2747 117),(R Z6791 u52 52),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3776,(R (R Z7529 u52 52) u94 94),Z3776,Z3776⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35677 ok35677)
