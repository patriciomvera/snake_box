import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s31698 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359091) (lf 90117) (lf 90117)) (node (lf 7046766629) (lf 125356405981236) (lf 7046766629) (lf 7046766629)) (node (lf 43435743043599) (lf 1008908577555464250) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584194605) (lf 104463000387596) (lf 7584194605) (lf 7584194605))) (node (node (lf 1138699) (lf 16644087928) (lf 1138699) (lf 1138699)) (node (lf 131403384938639) (lf 139653278580836) (lf 131403384938639) (lf 131403384938639)) (node (lf 122610110881991) (lf 1144046255204073550) (lf 122610110881991) (lf 122610110881991)) (node (lf 9224480056518695862450) (lf 990899680227917846) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12013707411) (lf 119855827861558) (lf 12013707411) (lf 12013707411)) (node (lf 34638710399003) (lf 963865983540707374) (lf 34638710399003) (lf 34638710399003)) (node (lf 15101305051) (lf 1022431474152505358) (lf 15101305051) (lf 15101305051)) (node (lf 3211529) (lf 7674737344151785357360) (lf 3211529) (lf 3211529))) (node (node (lf 120957017735308) (lf 1035951068523839584) (lf 120957017735308) (lf 120957017735308)) (node (lf 963880284776317062) (lf 1116991671688085556) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 13134568226422340206628) (lf 1022424879364341808) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3342661))) (node (node (node (lf 1597575) (lf 3441021) (lf 1597575) (lf 1597575)) (node (lf 12550774955) (lf 112162668904506) (lf 12550774955) (lf 12550774955)) (node (lf 101553901350691461298454544) (lf 9372026955618059157562) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7584211023) (lf 87970459942926) (lf 7584211023) (lf 7584211023))) (node (node (lf 1155085) (lf 981879282806915079) (lf 1155085) (lf 1155085)) (node (lf 11879702673) (lf 9371756731943835041836) (lf 11879702673) (lf 11879702673)) (node (lf 9076798001593970114710) (lf 8412724223781565628506) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114800375) (lf 90170691190816) (lf 17114800375) (lf 17114800375))) (node (node (lf 10256777027746147745798) (lf 1026922978682372154) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 4094124077) (lf 9150503890549486485550) (lf 4094124077) (lf 4094124077)) (node (lf 12913288357932668993614) (lf 124804502716436) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3195157) (lf 13288128572) (lf 3195157) (lf 3195157))) (node (node (lf 2617548835) (lf 1144039658738401380) (lf 2617548835) (lf 2617548835)) (node (lf 13490512069) (lf 8855473082258443518004) (lf 13490512069) (lf 13490512069)) (node (lf 1108016365720846502) (lf 15234564156) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3260753))) (node (node (node (lf 1105927) (lf 11678048302) (lf 1105927) (lf 1105927)) (node (lf 90673421238059478307651620) (lf 131955086458956) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 712787) (lf 8412724216084984234060) (lf 712787) (lf 712787)) (node (lf 62129454063665) (lf 118756785979406) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 783705509597364358) (lf 95666571952174) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12148170915) (lf 8265060173910305767468) (lf 12148170915) (lf 12148170915)) (node (lf 123709622509769) (lf 9371981940512506298464) (lf 123709622509769) (lf 123709622509769)) (node (lf 2089211) (lf 122056528871456) (lf 2089211) (lf 2089211))) (node (node (lf 14563877015) (lf 119855693643854) (lf 14563877015) (lf 14563877015)) (node (lf 12752126112) (lf 8412724199592309817390) (lf 12752126112) (lf 12752126112)) (node (lf 1585320401457315920) (lf 1022408385615937568) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3277089) (lf 7674737355146901635140) (lf 3277089) (lf 3277089))) (node (node (lf 88255274414894044026257412) (lf 11543167020) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14698504387) (lf 1117004865827602486) (lf 14698504387) (lf 14698504387)) (node (lf 108807751456828358694338600) (lf 15235334214) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3440987))) (node (node (node (lf 1106053) (lf 14362001413) (lf 1106053) (lf 1106053)) (node (lf 26941189349415) (lf 136353804124246) (lf 26941189349415) (lf 26941189349415)) (node (lf 186922480205844) (lf 1080981565829988430) (lf 186922480205844) (lf 186922480205844)) (node (lf 811059) (lf 108861583835156) (lf 811059) (lf 811059))) (node (node (lf 10805715087) (lf 1008905281503756340) (lf 10805715087) (lf 10805715087)) (node (lf 16443154597) (lf 8486511174787770613804) (lf 16443154597) (lf 16443154597)) (node (lf 1558297154224275482) (lf 1022413881831981068) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 140204310257855) (lf 120957419618342) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 14698373275) (lf 1080981567373705302) (lf 14698373275) (lf 14698373275)) (node (lf 125907840344261) (lf 1008905279020384308) (lf 125907840344261) (lf 125907840344261)) (node (lf 1013431976714698912) (lf 124809335046180) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3309873) (lf 14765654096) (lf 3309873) (lf 3309873))) (node (node (lf 56628003282983) (lf 11677581358) (lf 56628003282983) (lf 56628003282983)) (node (lf 121510062301381) (lf 1117012562409111606) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056429) (lf 1859804) (lf 2056429) (lf 2056429)) (lf 3408231)))) (node (node (node (node (lf 155659) (lf 3506547) (lf 155659) (lf 155659)) (node (lf 1384615) (lf 139650057355316) (lf 1384615) (lf 1384615)) (node (lf 100949364644900102929465358) (lf 8043744288718243676218) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 893005) (lf 999920072951316492) (lf 893005) (lf 893005))) (node (node (lf 1812062219) (lf 17046741118) (lf 1812062219) (lf 1812062219)) (node (lf 8781505959783715651726) (lf 136355548954736) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119311441649815) (lf 8855419057754612645974) (lf 119311441649815) (lf 119311441649815)) (node (lf 136355885383860) (lf 118757322850326) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 14161207443) (lf 125353386082358) (lf 14161207443) (lf 14161207443)) (node (lf 11584834534455804051498) (lf 1116988373153005614) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1826911) (lf 15234875406) (lf 1826911) (lf 1826911)) (node (lf 3326217) (lf 936845486496284720) (lf 3326217) (lf 3326217))) (node (node (lf 158331889188880) (lf 1117015861816655968) (lf 158331889188880) (lf 158331889188880)) (node (lf 1035945575395639430) (lf 9371909858729212428340) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1099008066820260004) (lf 11811971120) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3293511))) (node (node (node (lf 1335443) (lf 3359103) (lf 1335443) (lf 1335443)) (node (lf 11745452171) (lf 123157785346106) (lf 11745452171) (lf 11745452171)) (node (lf 132506252353741) (lf 1144026463994495052) (lf 132506252353741) (lf 132506252353741)) (node (lf 7449927727) (lf 7674593210272011567118) (lf 7449927727) (lf 7449927727))) (node (node (lf 9731940491) (lf 1026915281966759980) (lf 9731940491) (lf 9731940491)) (node (lf 11879686289) (lf 1008900880973873196) (lf 11879686289) (lf 11879686289)) (node (lf 8120901719) (lf 8486529214475047567450) (lf 8120901719) (lf 8120901719)) (node (lf 17114783959) (lf 96767761055776) (lf 17114783959) (lf 17114783959))) (node (node (lf 963853893275631750) (lf 1116994971095728186) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 69823216705591) (lf 1008901980485697582) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202699612375) (lf 1022431474689376278) (lf 140202699612375) (lf 140202699612375)) (node (lf 3162391) (lf 1802300) (lf 3162391) (lf 3162391))) (node (node (lf 11476967587) (lf 1144040757645852677) (lf 11476967587) (lf 11476967587)) (node (lf 14564270277) (lf 9372026952319524274228) (lf 14564270277) (lf 14564270277)) (node (lf 62129454243941) (lf 972881979761164350) (lf 62129454243941) (lf 62129454243941)) (lf 3424597))) (node (node (node (lf 581639) (lf 12080701492) (lf 581639) (lf 581639)) (node (lf 95119232770189) (lf 14630469710) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430134467) (lf 9371954907919625748556) (lf 14430134467) (lf 14430134467)) (node (lf 132507191877809) (lf 5903633724897170210836) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1187857) (lf 1026916381478387758) (lf 1187857) (lf 1187857)) (node (lf 837768498751226002) (lf 9371864818334892130348) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 136903762043033) (lf 9371981942711529554020) (lf 136903762043033) (lf 136903762043033)) (node (lf 25502253116) (lf 91270471270436) (lf 25502253116) (lf 25502253116))) (node (node (lf 1319065) (lf 125353251864654) (lf 1319065) (lf 1319065)) (node (lf 13624713411) (lf 9371954891426951331886) (lf 13624713411) (lf 13624713411)) (node (lf 123710025212113) (lf 1022424878290599968) (lf 123710025212113) (lf 123710025212113)) (node (lf 3195173) (lf 999920076709412932) (lf 3195173) (lf 3195173))) (node (node (lf 125906229436579) (lf 117659287601196) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535388921869) (lf 125351037091894) (lf 44535388921869) (lf 44535388921869)) (node (lf 893027) (lf 1022439175163199568) (lf 893027) (lf 893027)) (lf 3277151))) (node (node (node (lf 1646727) (lf 14630838362) (lf 1646727) (lf 1646727)) (node (lf 34637904994319) (lf 126458467762266) (lf 34637904994319) (lf 34637904994319)) (node (lf 65427317923927) (lf 1080983764853276750) (lf 65427317923927) (lf 65427317923927)) (node (lf 2056437) (lf 9932963860) (lf 2056437) (lf 2056437))) (node (node (lf 14026940557) (lf 1035926879268028468) (lf 14026940557) (lf 14026940557)) (node (lf 34638307581975) (lf 9371972904725949218860) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610379350227) (lf 1022431474018287628) (lf 122610379350227) (lf 122610379350227)) (node (lf 1148555360443547838) (lf 7969885243834116915238) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10805797005) (lf 1008926172224684122) (lf 10805797005) (lf 10805797005)) (node (lf 1026932878448541828) (lf 8043618184630142189620) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 827491) (lf 16845668388) (lf 827491) (lf 827491)) (node (lf 3522869) (lf 14765719640) (lf 3522869) (lf 3522869))) (node (node (lf 88859811120682653817520134) (lf 125356003328046) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 121509793800333) (lf 1117015860944044086) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056431) (lf 1859688) (lf 2056431) (lf 2056431)) (lf 3309929)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424633) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 14362001462) (lf 1400875) (lf 1400875)) (node (lf 62127843434573) (lf 8412697184591615311930) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175177933) (lf 666610817155891214) (lf 16175177933) (lf 16175177933))) (node (node (lf 11476770955) (lf 810742499852582956) (lf 11476770955) (lf 11476770955)) (node (lf 62125695688749) (lf 8264925065921484406828) (lf 62125695688749) (lf 62125695688749)) (node (lf 122609976533143) (lf 8855446079352376918102) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121147479) (lf 87971265249306) (lf 8121147479) (lf 8121147479))) (node (node (lf 1220629) (lf 136348368306230) (lf 1220629) (lf 1220629)) (node (lf 11584834533905444192282) (lf 7896044228741662457902) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 53332690001999) (lf 1022405086275698708) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260685) (lf 122057602613296) (lf 3260685) (lf 3260685))) (node (node (lf 1297089471455625232) (lf 1144037459715145824) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 5973286983) (lf 8412724202890844700724) (lf 5973286983) (lf 5973286983)) (node (lf 65427989127239) (lf 124807723647036) (lf 65427989127239) (lf 65427989127239)) (lf 3457357))) (node (node (node (lf 106501) (lf 3473791) (lf 106501) (lf 106501)) (node (lf 1417261) (lf 136351925076026) (lf 1417261) (lf 1417261)) (node (lf 132506252353681) (lf 8486466156383682871372) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194343) (lf 936826793187835918) (lf 16175194343) (lf 16175194343))) (node (node (lf 11611021453) (lf 1116987274514333740) (lf 11611021453) (lf 11611021453)) (node (lf 8855234388183685070992) (lf 7527109346167288709164) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 6510288969) (lf 9371981937213971415130) (lf 6510288969) (lf 6510288969)) (node (lf 66528440295513) (lf 104464342564896) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 2214797335) (lf 981896877879017548) (lf 2214797335) (lf 2214797335)) (node (lf 17114325179) (lf 1144009971320078382) (lf 17114325179) (lf 17114325179)) (node (lf 139653010940122) (lf 1022439171270885398) (lf 139653010940122) (lf 139653010940122)) (node (lf 3326231) (lf 108864402407486) (lf 3326231) (lf 3326231))) (node (node (lf 8338730055520019054755) (lf 1144046255673950320) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5302231115) (lf 1008908577555300406) (lf 5302231115) (lf 5302231115)) (node (lf 62129454243881) (lf 1022431477776384068) (lf 62129454243881) (lf 62129454243881)) (lf 3490135))) (node (node (node (lf 1630343) (lf 12483338298) (lf 1630343) (lf 1630343)) (node (lf 130303739076749) (lf 16107044942) (lf 130303739076749) (lf 130303739076749)) (node (lf 981902380672499858) (lf 9371972922318135263308) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1085498367919390896) (lf 7969714097152671875092) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5435957263) (lf 1144009971790233646) (lf 5435957263) (lf 5435957263)) (node (lf 33538661720085) (lf 1116987273641574444) (lf 33538661720085) (lf 33538661720085)) (node (lf 1008925627905540248) (lf 9372063008604333998182) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 25502253116) (lf 104464611000356) (lf 25502253116) (lf 25502253116))) (node (node (lf 50031738707987) (lf 136348502523982) (lf 50031738707987) (lf 50031738707987)) (node (lf 8338874188302428700867) (lf 9371972905825460846638) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025113761) (lf 120957017284640) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162407) (lf 114362497499206) (lf 3162407) (lf 3162407))) (node (node (lf 6641602578041397330052) (lf 126455380754476) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12249124497688531386436) (lf 139646433083446) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 909387) (lf 120960775381080) (lf 909387) (lf 909387)) (lf 3490145))) (node (node (node (lf 1646725) (lf 15301910628) (lf 1646725) (lf 1646725)) (node (lf 91277957943849737030778894) (lf 125359358771296) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 52232641372183) (lf 1117015860944044110) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056439) (lf 7674584207470803320854) (lf 2056439) (lf 2056439))) (node (node (lf 7674638256168252850316) (lf 1144013270325116980) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1482921) (lf 6862999539014284247086) (lf 1482921) (lf 1482921)) (node (lf 122610245066907) (lf 9396051980) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195139) (lf 14765309990) (lf 3195139) (lf 3195139))) (node (node (lf 14832328845) (lf 1035947769988956250) (lf 14832328845) (lf 14832328845)) (node (lf 56630687948871) (lf 918833285265195060) (lf 56630687948871) (lf 56630687948871)) (node (lf 1876195) (lf 936839988602601510) (lf 1876195) (lf 1876195)) (node (lf 3359035) (lf 14899019870) (lf 3359035) (lf 3359035))) (node (node (lf 1035920284480454790) (lf 139649654702126) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8707854109071898132620) (lf 1144039658134208566) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1859755) (lf 6493974566855176880140) (lf 1859755) (lf 1859755)) (lf 3457387)))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (node (lf 3959808043) (lf 15435874358) (lf 3959808043) (lf 3959808043)) (node (lf 62128917192781) (lf 9371954898024021098554) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906480301) (lf 82472901722126) (lf 15906480301) (lf 15906480301))) (node (node (lf 13624270987) (lf 94566926106668) (lf 13624270987) (lf 13624270987)) (node (lf 11879702701) (lf 7896017206044386557996) (lf 11879702701) (lf 11879702701)) (node (lf 8191327264458147414166) (lf 9371972927815693402198) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8523800631) (lf 114359544709146) (lf 8523800631) (lf 8523800631))) (node (node (lf 12147957909) (lf 963872583764852794) (lf 12147957909) (lf 12147957909)) (node (lf 1126002723126591642) (lf 8043699246124900122670) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 69825364451415) (lf 1022431474555158548) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260687) (lf 120959030247484) (lf 3260687) (lf 3260687))) (node (node (lf 15100813457) (lf 1080989263955099748) (lf 15100813457) (lf 15100813457)) (node (lf 7047028805) (lf 8486529193584326639668) (lf 7047028805) (lf 7047028805)) (node (lf 108203214782563297027211302) (lf 124809065988156) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3440975))) (node (node (node (lf 1155205) (lf 117656804573189) (lf 1155205) (lf 1155205)) (node (lf 33538393350181) (lf 119860458373196) (lf 33538393350181) (lf 33538393350181)) (node (lf 1080987069898653840) (lf 8412697194487219961932) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 16040911023) (lf 104463134605326) (lf 16040911023) (lf 16040911023))) (node (node (lf 1171471) (lf 95666437537838) (lf 1171471) (lf 1171471)) (node (lf 3959873587) (lf 8855274919476792344620) (lf 3959873587) (lf 3959873587)) (node (lf 8120901657) (lf 8855464099248444571744) (lf 8120901657) (lf 8120901657)) (node (lf 206716307046488) (lf 990910676015448096) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 5972959257) (lf 1080976069815566412) (lf 5972959257) (lf 5972959257)) (node (lf 1564849) (lf 8265123225404600696878) (lf 1564849) (lf 1564849)) (node (lf 53332690018385) (lf 1022425977399590938) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277083) (lf 118760007204926) (lf 3277083) (lf 3277083))) (node (node (lf 55528894341157) (lf 1144050653250650119) (lf 55528894341157) (lf 55528894341157)) (node (lf 6107521091) (lf 981896874993221686) (lf 6107521091) (lf 6107521091)) (node (lf 66527500738633) (lf 1022431477910601798) (lf 66527500738633) (lf 66527500738633)) (lf 3277145))) (node (node (node (lf 335889) (lf 13691314252) (lf 335889) (lf 335889)) (node (lf 1062946280693907596) (lf 123159664394326) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5973254165) (lf 9150666036628746534988) (lf 5973254165) (lf 5973254165)) (node (lf 974947) (lf 96766955749396) (lf 974947) (lf 974947))) (node (node (lf 3288604689) (lf 918833288956182580) (lf 3288604689) (lf 3288604689)) (node (lf 12148170917) (lf 9150548925446248644652) (lf 12148170917) (lf 12148170917)) (node (lf 1117015867454455960) (lf 1022401787203895308) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1720444884563640382) (lf 11006705700) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12550627475) (lf 1026938371845161046) (lf 12550627475) (lf 12550627475)) (node (lf 6778593349) (lf 9372026949020989390894) (lf 6778593349) (lf 6778593349)) (node (lf 123709622460577) (lf 15235022880) (lf 123709622460577) (lf 123709622460577)) (node (lf 3522861) (lf 13288407110) (lf 3522861) (lf 3522861))) (node (node (lf 8412526040113757855876) (lf 98967723868206) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12249124496039062568972) (lf 1080981565829988406) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 614443) (lf 14496325720) (lf 614443) (lf 614443)) (lf 3424613))) (node (node (node (lf 1384601) (lf 15436144742) (lf 1384601) (lf 1384601)) (node (lf 105015240155303) (lf 139653010145376) (lf 105015240155303) (lf 105015240155303)) (node (lf 103367511432038389123694614) (lf 1080990361923141710) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056419) (lf 96767089967126) (lf 2056419) (lf 2056419))) (node (node (lf 1812127763) (lf 5234933765) (lf 1812127763) (lf 1812127763)) (node (lf 2039977) (lf 8855247898978539700270) (lf 2039977) (lf 2039977)) (node (lf 9224371956933029609626) (lf 1022408384407977998) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3482023) (lf 104465416306736) (lf 3482023) (lf 3482023))) (node (node (lf 14832279693) (lf 1144034161046044762) (lf 14832279693) (lf 14832279693)) (node (lf 98531217821735768226848774) (lf 8855355988668131672116) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1876069) (lf 15235072038) (lf 1876069) (lf 1876069)) (lf 3522875)) (node (node (lf 2751782949) (lf 12080234548) (lf 2751782949) (lf 2751782949)) (node (lf 44535523106831) (lf 8043699252721969889338) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941613) (lf 747674507984289804) (lf 1941613) (lf 1941613)) (lf 3408241))))) (node (node (node (node (node (lf 548869) (lf 3391859) (lf 548869) (lf 548869)) (node (lf 7046832169) (lf 126455917625396) (lf 7046832169) (lf 7046832169)) (node (lf 52232104501263) (lf 1026922976333381690) (lf 52232104501263) (lf 52232104501263)) (node (lf 893029) (lf 108861046964236) (lf 893029) (lf 893029))) (node (node (lf 1006739467) (lf 16643981319) (lf 1006739467) (lf 1006739467)) (node (lf 7010555477762724118670) (lf 131956831289446) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 135804653084887) (lf 1144050653250650190) (lf 135804653084887) (lf 135804653084887)) (node (lf 16712114405) (lf 7969885235038023893014) (lf 16712114405) (lf 16712114405))) (node (node (lf 14161191059) (lf 123154228576310) (lf 14161191059) (lf 14161191059)) (node (lf 33539064487963) (lf 981880382318624814) (lf 33539064487963) (lf 33539064487963)) (node (lf 14832853197) (lf 124809334865934) (lf 14832853197) (lf 14832853197)) (node (lf 3227913) (lf 108863462883376) (lf 3227913) (lf 3227913))) (node (node (lf 120956615032972) (lf 1035951068658057312) (lf 120956615032972) (lf 120956615032972)) (node (lf 1035937878814244998) (lf 1144013269854961716) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13134568224772871192612) (lf 1022435874480783408) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3162439))) (node (node (node (lf 1204363) (lf 3473789) (lf 1204363) (lf 1204363)) (node (lf 11611234443) (lf 12482887738) (lf 11611234443) (lf 11611234443)) (node (lf 101553901350691461164236816) (lf 1008918473160114252) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7584210991) (lf 7674584203072756809742) (lf 7584210991) (lf 7584210991))) (node (node (lf 9887652990688889487364) (lf 981879285827190828) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16174686383) (lf 837764092583657516) (lf 16174686383) (lf 16174686383)) (node (lf 1777753) (lf 8855446081551400173658) (lf 1777753) (lf 1777753)) (node (lf 16712130791) (lf 7674593220167616217120) (lf 16712130791) (lf 16712130791))) (node (node (lf 84023517546404981246148614) (lf 1035930177802911802) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4094074925) (lf 9371864819434403758126) (lf 4094074925) (lf 4094074925)) (node (lf 123710025195735) (lf 15234924564) (lf 123710025195735) (lf 123710025195735)) (node (lf 3227925) (lf 13959299132) (lf 3227925) (lf 3227925))) (node (node (lf 2885984291) (lf 1080990363332509798) (lf 2885984291) (lf 2885984291)) (node (lf 14027399367) (lf 9150620987438333214772) (lf 14027399367) (lf 14027399367)) (node (lf 1071983720075411622) (lf 811068) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3342673))) (node (node (node (lf 122887) (lf 12080021509) (lf 122887) (lf 122887)) (node (lf 90673421238059478307651596) (lf 136353133035596) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 745555) (lf 8486511192379956658252) (lf 745555) (lf 745555)) (node (lf 13577312605488510992464) (lf 14765113358) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 79174434898054) (lf 981880385204600878) (lf 79174434898054) (lf 79174434898054)) (node (lf 12148170899) (lf 8412634126500250615852) (lf 12148170899) (lf 12148170899)) (node (lf 136904298930391) (lf 9150666047623862812768) (lf 136904298930391) (lf 136904298930391)) (node (lf 2056411) (lf 10738270240) (lf 2056411) (lf 2056411))) (node (node (lf 10805780629) (lf 119855827861582) (lf 10805780629) (lf 10805780629)) (node (lf 1597507) (lf 8486511175887282241582) (lf 1597507) (lf 1597507)) (node (lf 1585320401457315872) (lf 1022413883174158368) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3326241) (lf 891820485338775620) (lf 3326241) (lf 3326241))) (node (node (lf 88255274414894044227608580) (lf 102266124582956) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14698504331) (lf 1144026463994478646) (lf 14698504331) (lf 14698504331)) (node (lf 108807751488355205487591464) (lf 16845946950) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3473755))) (node (node (node (lf 1187975) (lf 14362386518) (lf 1187975) (lf 1187975)) (node (lf 26941189349391) (lf 139652339056726) (lf 26941189349391) (lf 26941189349391)) (node (lf 1761367) (lf 1144031961552699470) (lf 1761367) (lf 1761367)) (node (lf 679987) (lf 114359142055956) (lf 679987) (lf 679987))) (node (node (lf 11879456911) (lf 1008905281637974068) (lf 11879456911) (lf 11879456911)) (node (lf 16443154581) (lf 8855446056262632734764) (lf 16443154581) (lf 16443154581)) (node (lf 1558297154224209946) (lf 124803965485068) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 140203773386943) (lf 11140562982) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 120409073868947) (lf 1117010364258517078) (lf 120409073868947) (lf 120409073868947)) (node (lf 918844288368394372) (lf 1080962874132054068) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1013431976446263456) (lf 1022439172210409508) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3375413) (lf 122059750096976) (lf 3375413) (lf 3375413))) (node (node (lf 56628540153895) (lf 117659421818926) (lf 56628540153895) (lf 56628540153895)) (node (lf 114912724033677) (lf 1026943867054456886) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941707) (lf 2056412) (lf 1941707) (lf 1941707)) (lf 3424615)))) (node (node (node (node (lf 286731) (lf 3252619) (lf 286731) (lf 286731)) (node (lf 11879653541) (lf 12482723894) (lf 11879653541) (lf 11879653541)) (node (lf 100949364644899552838074382) (lf 8265105217603160948794) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 892973) (lf 14765096972) (lf 892973) (lf 892973))) (node (node (lf 2885902347) (lf 17046683655) (lf 2885902347) (lf 2885902347)) (node (lf 8781505959783715618958) (lf 139654083887216) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 135804250415255) (lf 9371927891819419615318) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023543) (lf 14765178902) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 126452763508790) (lf 12013756563) (lf 12013756563)) (node (lf 11584834534455804051482) (lf 1144009971319881774) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 53332690034775) (lf 16845488142) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178765) (lf 114361021104176) (lf 3178765) (lf 3178765))) (node (node (lf 1297089471455625232) (lf 1117015861950873696) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1646665) (lf 8265123228703135580212) (lf 1646665) (lf 1646665)) (node (lf 1062975421309026468) (lf 15235153968) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3342663))) (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (node (lf 12550758563) (lf 125356808634426) (lf 12550758563) (lf 12550758563)) (node (lf 123709085556881) (lf 8043744298613848326220) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523735119) (lf 91268994875406) (lf 8523735119) (lf 8523735119))) (node (node (lf 11610988683) (lf 1035922481221517356) (lf 11610988683) (lf 11610988683)) (node (lf 16174686381) (lf 1026915279751790636) (lf 16174686381) (lf 16174686381)) (node (lf 53332287348809) (lf 8855464095949909688410) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577781975) (lf 855771894291857440) (lf 16577781975) (lf 16577781975))) (node (node (lf 117657945956486) (lf 1144016568860000314) (lf 117657945956486) (lf 117657945956486)) (node (lf 69823216705583) (lf 1035923578652573742) (lf 69823216705583) (lf 69823216705583)) (node (lf 1144037465621479638) (lf 1022435872735952918) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3211543) (lf 14898937916) (lf 3211543) (lf 3211543))) (node (node (lf 12013838499) (lf 1144040758115811430) (lf 12013838499) (lf 12013838499)) (node (lf 14564335817) (lf 918836583665713206) (lf 14564335817) (lf 14564335817)) (node (lf 66527500755045) (lf 120959030550590) (lf 66527500755045) (lf 66527500755045)) (lf 3473749))) (node (node (node (lf 1171591) (lf 1089590) (lf 1171591) (lf 1171591)) (node (lf 97318390243469) (lf 15033172046) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134419) (lf 8486529206778466173004) (lf 14430134419) (lf 14430134419)) (node (lf 132507057660081) (lf 7674521155976508391444) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1140973581) (lf 1035923580733145134) (lf 1140973581) (lf 1140973581)) (node (lf 1482805) (lf 1008900880974069804) (lf 1482805) (lf 1482805)) (node (lf 136904298930377) (lf 9372026978707803340900) (lf 136904298930377) (lf 136904298930377)) (node (lf 3113020) (lf 96768029491236) (lf 3113020) (lf 3113020))) (node (node (lf 14563942553) (lf 126452897726542) (lf 14563942553) (lf 14563942553)) (node (lf 14161584323) (lf 8486529190285791756334) (lf 14161584323) (lf 14161584323)) (node (lf 123710025212065) (lf 1022425977802244128) (lf 123710025212065) (lf 123710025212065)) (node (lf 3227941) (lf 14765555780) (lf 3227941) (lf 3227941))) (node (node (lf 99517413531813) (lf 119858310889516) (lf 99517413531813) (lf 99517413531813)) (node (lf 42336231399437) (lf 126450682937398) (lf 42336231399437) (lf 42336231399437)) (node (lf 893003) (lf 124808529248336) (lf 893003) (lf 893003)) (lf 3318163))) (node (node (node (lf 1187973) (lf 15033475168) (lf 1187973) (lf 1187973)) (node (lf 34637770743823) (lf 131956025983066) (lf 34637770743823) (lf 34637770743823)) (node (lf 52232775720983) (lf 1117012562409111630) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007267) (lf 7674566193072293806102) (lf 2007267) (lf 2007267))) (node (node (lf 11879587985) (lf 1035926879402246196) (lf 11879587985) (lf 11879587985)) (node (lf 65424633159703) (lf 9371981911925203976236) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610379350219) (lf 1022435872064864268) (lf 122610379350219) (lf 122610379350219)) (node (lf 1148555359906676926) (lf 108862791794726) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 14832378011) (lf 1008926172358901850) (lf 14832378011) (lf 14832378011)) (node (lf 1026932878649892996) (lf 8264979113515059462196) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 843875) (lf 1022413883576811558) (lf 843875) (lf 843875)) (node (lf 3408183) (lf 122060286967896) (lf 3408183) (lf 3408183))) (node (node (lf 127005338427555) (lf 126455514972206) (lf 127005338427555) (lf 127005338427555)) (node (lf 8707854109071898132676) (lf 1144037459110920246) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1958091) (lf 2056296) (lf 1958091) (lf 1958091)) (lf 3359083)))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 1138821) (lf 1138821)) (node (lf 3154485291) (lf 14630469686) (lf 3154485291) (lf 3154485291)) (node (lf 44535523155985) (lf 8486511182484352008250) (lf 44535523155985) (lf 44535523155985)) (node (lf 16175177901) (lf 81373390077966) (lf 16175177901) (lf 16175177901))) (node (node (lf 13624254603) (lf 94566925910060) (lf 13624254603) (lf 13624254603)) (node (lf 62125695688745) (lf 8412499018511429255212) (lf 62125695688745) (lf 62125695688745)) (node (lf 135804653068439) (lf 9371954913417183887446) (lf 135804653068439) (lf 135804653068439)) (node (lf 8121147447) (lf 96767358402586) (lf 8121147447) (lf 8121147447))) (node (node (lf 3556941843) (lf 139646903238710) (lf 3556941843) (lf 3556941843)) (node (lf 1126004372998078634) (lf 8043618181331607306286) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 69825498701911) (lf 1022408384810631188) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162383) (lf 11812012080) (lf 3162383) (lf 3162383))) (node (node (lf 1297089471455625232) (lf 1035953267547095140) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 7047028807) (lf 8486511179185817124916) (lf 7047028807) (lf 7047028807)) (node (lf 57731273252903) (lf 124807857881148) (lf 57731273252903) (lf 57731273252903)) (lf 3490125))) (node (node (node (lf 172037) (lf 3506559) (lf 172037) (lf 172037)) (node (lf 26941055131685) (lf 139650460008506) (lf 26941055131685) (lf 26941055131685)) (node (lf 1080987069898653896) (lf 8855401037858544992332) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 17114734831) (lf 120955809005582) (lf 17114734831) (lf 17114734831))) (node (node (lf 13758505101) (lf 1144008872278605868) (lf 13758505101) (lf 13758505101)) (node (lf 1466419) (lf 8043618180232095678508) (lf 1466419) (lf 1466419)) (node (lf 8120967257) (lf 9150666044325327929434) (lf 8120967257) (lf 8120967257)) (node (lf 1693419988264484952) (lf 108862389141536) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 5972893719) (lf 1026932874152804428) (lf 5972893719) (lf 5972893719)) (node (lf 17114325167) (lf 8043744282121173909550) (lf 17114325167) (lf 17114325167)) (node (lf 139653010940118) (lf 124804636934166) (lf 139653010940118) (lf 139653010940118)) (node (lf 3162395) (lf 990906279982137406) (lf 3162395) (lf 3162395))) (node (node (lf 1351717) (lf 1144046255204073479) (lf 1351717) (lf 1351717)) (node (lf 6107537483) (lf 1116994970222805046) (lf 6107537483) (lf 6107537483)) (node (lf 66528037642341) (lf 124807723941956) (lf 66528037642341) (lf 66528037642341)) (lf 3178841))) (node (node (node (lf 139271) (lf 12482723847) (lf 139271) (lf 139271)) (node (lf 792728653582860428) (lf 16643981390) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5973368901) (lf 8855473095452583051340) (lf 5973368901) (lf 5973368901)) (node (lf 1085498367919390896) (lf 7231862348601457147924) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 2214731789) (lf 1144009971924451374) (lf 2214731789) (lf 2214731789)) (node (lf 1387141674136125476) (lf 1144008871808450604) (lf 1387141674136125476) (lf 1387141674136125476)) (node (lf 1117015867454570648) (lf 1022395190134030348) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 2089087) (lf 114360215797796) (lf 2089087) (lf 2089087))) (node (node (lf 50031738707979) (lf 139646903238734) (lf 50031738707979) (lf 50031738707979)) (node (lf 1613893) (lf 8855473078959908634670) (lf 1613893) (lf 1613893)) (node (lf 123709890961617) (lf 124809335013408) (lf 123709890961617) (lf 123709890961617)) (node (lf 3309863) (lf 118760544075846) (lf 3309863) (lf 3309863))) (node (node (lf 8412490009117514285188) (lf 131952938975276) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12248998395249496195084) (lf 981902372551442486) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 909355) (lf 124809335472216) (lf 909355) (lf 909355)) (lf 3514795))) (node (node (node (lf 1253521) (lf 15301927012) (lf 1253521) (lf 1253521)) (node (lf 97318524510375) (lf 126458870415456) (lf 97318524510375) (lf 97318524510375)) (node (lf 65427317907479) (lf 1144037459110920270) (lf 65427317907479) (lf 65427317907479)) (node (lf 2023651) (lf 7674593214670058078230) (lf 2023651) (lf 2023651))) (node (node (lf 1543675923) (lf 1144013270459334708) (lf 1543675923) (lf 1543675923)) (node (lf 1482905) (lf 810743595673223214) (lf 1482905) (lf 1482905)) (node (lf 122610245001371) (lf 15234859020) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227907) (lf 122056931524646) (lf 3227907) (lf 3227907))) (node (node (lf 10805747853) (lf 1035947770123173978) (lf 10805747853) (lf 10805747853)) (node (lf 98530627489893313900199942) (lf 7896125296833490157620) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892579) (lf 1022431475763118118) (lf 1892579) (lf 1892579)) (lf 3391803)) (node (node (lf 1035923583082487942) (lf 12080037940) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8707854107422429315212) (lf 1117019159478976566) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056363) (lf 7674566187574735667212) (lf 2056363) (lf 2056363)) (lf 3506539)))) (node (node (node (node (lf 1138823) (lf 3375485) (lf 1138823) (lf 1138823)) (node (lf 90067113590792198824411146) (lf 16107044918) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 62127843418129) (lf 8486529196882861523002) (lf 62127843418129) (lf 62127843418129)) (node (lf 1957999) (lf 84671925010446) (lf 1957999) (lf 1957999))) (node (node (lf 11476885643) (lf 963864887317676076) (lf 11476885643) (lf 11476885643)) (node (lf 132503030849709) (lf 8043591158634331406380) (lf 132503030849709) (lf 132503030849709)) (node (lf 9076798002144061571222) (lf 8855473100950141190230) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986798679) (lf 118757591285786) (lf 7986798679) (lf 7986798679))) (node (node (lf 810731505810817156) (lf 963872580610506759) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9224227823600260169882) (lf 8265060175009817395246) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825364451407) (lf 1022435872601735188) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293455) (lf 104460584468540) (lf 3293455) (lf 3293455))) (node (node (lf 1843361) (lf 1117018060839911524) (lf 1843361) (lf 1843361)) (node (lf 5973352521) (lf 8855464075059188760628) (lf 5973352521) (lf 5973352521)) (node (lf 131407143297191) (lf 14764761148) (lf 131407143297191) (lf 131407143297191)) (lf 3457359))) (node (node (node (lf 1220741) (lf 11543814188) (lf 1220741) (lf 1220741)) (node (lf 26941055082509) (lf 123158993305676) (lf 26941055082509) (lf 26941055082509)) (node (lf 1080987069898621072) (lf 8486484170782192386124) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 17114718383) (lf 107761669537806) (lf 17114718383) (lf 17114718383))) (node (node (lf 9961448974183116652550) (lf 837765197128482862) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3691405347) (lf 9371783753541599313964) (lf 3691405347) (lf 3691405347)) (node (lf 66526963769417) (lf 9371972933313251541088) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712130777) (lf 118757993938976) (lf 16712130777) (lf 16712130777))) (node (node (lf 10268893333) (lf 1117004866700378188) (lf 10268893333) (lf 10268893333)) (node (lf 1564833) (lf 8412697177994545545262) (lf 1564833) (lf 1564833)) (node (lf 53332690018337) (lf 1022431474957811738) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178785) (lf 14765506622) (lf 3178785) (lf 3178785))) (node (node (lf 88253503491431971867082756) (lf 1144050653854679160) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13758980291) (lf 1008918473160097846) (lf 13758980291) (lf 13758980291)) (node (lf 66527500738601) (lf 1022435875957178438) (lf 66527500738601) (lf 66527500738601)) (lf 3342681))) (node (node (node (lf 598033) (lf 638981) (lf 598033) (lf 598033)) (node (lf 1062944631225090188) (lf 125358687682646) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 186922882973764) (lf 9372026965513663807564) (lf 186922882973764) (lf 186922882973764)) (node (lf 974931) (lf 9932603412) (lf 974931) (lf 974931))) (node (node (lf 5436088337) (lf 98961281417221) (lf 5436088337) (lf 5436088337)) (node (lf 12148170901) (lf 9371909854331165917228) (lf 12148170901) (lf 12148170901)) (node (lf 1794139) (lf 1022405085738827788) (lf 1794139) (lf 1794139)) (node (lf 1720444884563509310) (lf 96768163708966) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14698111123) (lf 1035945568885194759) (lf 14698111123) (lf 14698111123)) (node (lf 6778626117) (lf 837768490630168628) (lf 6778626117) (lf 6778626117)) (node (lf 1013431976714764496) (lf 1022408385884373028) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3408175) (lf 990910679236673616) (lf 3408175) (lf 3408175))) (node (node (lf 1368103) (lf 11677384750) (lf 1368103) (lf 1368103)) (node (lf 12249124497688531337228) (lf 1144031961552699446) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 13355938164704931299370) (lf 15235481688) (lf 13355938164704931299370) (lf 13355938164704931299370)) (lf 3457381))) (node (node (node (lf 1646745) (lf 16107217008) (lf 1646745) (lf 1646745)) (node (lf 97318524477583) (lf 126459138850916) (lf 97318524477583) (lf 97318524477583)) (node (lf 122610110882003) (lf 1117019159478976590) (lf 122610110882003) (lf 122610110882003)) (node (lf 1859795) (lf 10066821142) (lf 1859795) (lf 1859795))) (node (node (lf 3422773267) (lf 8926117942) (lf 3422773267) (lf 3422773267)) (node (lf 2039961) (lf 9371756733043346669614) (lf 2039961) (lf 2039961)) (node (lf 9224362949183415074970) (lf 1022413881966198798) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3514795) (lf 7674728336952530599984) (lf 3514795) (lf 3514795))) (node (node (lf 87971266199692) (lf 1026943869269082208) (lf 87971266199692) (lf 87971266199692)) (node (lf 118210990497987) (lf 9371864822732938641460) (lf 118210990497987) (lf 118210990497987)) (node (lf 59930430971941) (lf 16845684774) (lf 59930430971941) (lf 59930430971941)) (lf 3350935)) (node (node (lf 3288670247) (lf 117659824472116) (lf 3288670247) (lf 3288670247)) (node (lf 61029271347279) (lf 8412634134196832010298) (lf 61029271347279) (lf 61029271347279)) (node (lf 7584194661) (lf 7674638245168773726220) (lf 7584194661) (lf 7584194661)) (lf 3441009))))) (node (node (node (node (node (lf 90119) (lf 3424627) (lf 90119) (lf 90119)) (node (lf 11342766245) (lf 131953475846196) (lf 11342766245) (lf 11342766245)) (node (lf 100949364644900102929465414) (lf 1116994970222968890) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7315693645) (lf 114358605185036) (lf 7315693645) (lf 7315693645))) (node (node (lf 1812045835) (lf 16644104312) (lf 1812045835) (lf 1812045835)) (node (lf 8781505959783715651750) (lf 136354877866086) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122610110881943) (lf 8265123247394833252438) (lf 122610110881943) (lf 122610110881943)) (node (lf 16712114357) (lf 108861718052886) (lf 16712114357) (lf 16712114357))) (node (node (lf 10403111059) (lf 123154362794038) (lf 10403111059) (lf 10403111059)) (node (lf 33539064422427) (lf 1008901980485500974) (lf 33539064422427) (lf 33539064422427)) (node (lf 15101305037) (lf 1022439170734014478) (lf 15101305037) (lf 15101305037)) (node (lf 3260681) (lf 990906279042613296) (lf 3260681) (lf 3260681))) (node (node (lf 120957017686156) (lf 1080987064797626464) (lf 120957017686156) (lf 120957017686156)) (node (lf 8486466154191170060422) (lf 8265105214304626065460) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 130307497435301) (lf 124809335144496) (lf 130307497435301) (lf 130307497435301)) (lf 3227975))) (node (node (node (lf 1335435) (lf 3506557) (lf 1335435) (lf 1335435)) (node (lf 11745452195) (lf 117660227125306) (lf 11745452195) (lf 11745452195)) (node (lf 123709085556937) (lf 1080976068271784012) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523735143) (lf 738668411193950222) (lf 8523735143) (lf 8523735143))) (node (node (lf 9887797105876965343236) (lf 1008900883457245228) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 132503030849681) (lf 918828887084285996) (lf 132503030849681) (lf 132503030849681)) (node (lf 6510288983) (lf 9150593986731289870426) (lf 6510288983) (lf 6510288983)) (node (lf 16712130775) (lf 91270202834976) (lf 16712130775) (lf 16712130775))) (node (node (lf 10256777044238889312262) (lf 1035930177937129530) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1564735) (lf 963865983540903982) (lf 1564735) (lf 1564735)) (node (lf 140202833862875) (lf 1022405086409916438) (lf 140202833862875) (lf 140202833862875)) (node (lf 3277077) (lf 14496235580) (lf 3277077) (lf 3277077))) (node (node (lf 87650737709102135901454371) (lf 1080990363466727526) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 14564270279) (lf 9371981916323250487348) (lf 14564270279) (lf 14564270279)) (node (lf 1108012517094375590) (lf 1859644) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3375445))) (node (node (node (lf 188423) (lf 12080685108) (lf 188423) (lf 188423)) (node (lf 90673421238057828838834188) (lf 139651667968076) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6107619411) (lf 8855446073854818779212) (lf 6107619411) (lf 6107619411)) (node (lf 13577312605488510992432) (lf 122055320911886) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 95667176464518) (lf 1008901982968873006) (lf 95667176464518) (lf 95667176464518)) (node (lf 12550824099) (lf 8855355984270085161004) (lf 12550824099) (lf 12550824099)) (node (lf 123709622509721) (lf 9372026976508780085344) (lf 123709622509721) (lf 123709622509721)) (node (lf 2056379) (lf 747687702123823140) (lf 2056379) (lf 2056379))) (node (node (lf 1253525) (lf 123154228576334) (lf 1253525) (lf 1253525)) (node (lf 4765294659) (lf 8855446057362144362542) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401457250336) (lf 124805307662368) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3506467) (lf 936856481612562500) (lf 3506467) (lf 3506467))) (node (node (lf 99517413499043) (lf 112161729380396) (lf 99517413499043) (lf 99517413499043)) (node (lf 981896882577490058) (lf 119852807864374) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 108807751488355205353373736) (lf 1022435876628267088) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3490139))) (node (node (node (lf 1253511) (lf 14362402902) (lf 1253511) (lf 1253511)) (node (lf 34637904994343) (lf 123159932829786) (lf 34637904994343) (lf 34637904994343)) (node (lf 48934106587159) (lf 1008926169741606990) (lf 48934106587159) (lf 48934106587159)) (node (lf 1666396739890462770) (lf 14765162516) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14026940559) (lf 1026919680013271092) (lf 14026940559) (lf 14026940559)) (node (lf 1098977826827436180) (lf 9371954890327439704108) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1558295504352788506) (lf 1022421578413490188) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 1148555360443678942) (lf 104464745218086) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 120409073868939) (lf 1117010364392734806) (lf 120409073868939) (lf 120409073868939)) (node (lf 8412634141899923931268) (lf 1144013269854765108) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1013430876934635680) (lf 124805576458276) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3424565) (lf 13959495760) (lf 3424565) (lf 3424565))) (node (node (lf 56628540203047) (lf 119858445107246) (lf 56628540203047) (lf 56628540203047)) (node (lf 121510062301325) (lf 1035951066443415606) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941675) (lf 124809468772446) (lf 1941675) (lf 1941675)) (lf 3457383)))) (node (node (node (node (lf 548875) (lf 3375481) (lf 548875) (lf 548875)) (node (lf 1384613) (lf 13690830902) (lf 1384613) (lf 1384613)) (node (lf 1712209) (lf 8855401027962940342330) (lf 1712209) (lf 1712209)) (node (lf 7315497005) (lf 9396092940) (lf 7315497005) (lf 7315497005))) (node (node (lf 9597722763) (lf 17046757502) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 139654620758136) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122609976631447) (lf 8412724221582542372950) (lf 122609976631447) (lf 122609976631447)) (node (lf 8523817079) (lf 122055857782806) (lf 8523817079) (lf 8523817079))) (node (node (lf 14161240211) (lf 126452897726518) (lf 14161240211) (lf 14161240211)) (node (lf 11584834534455803985946) (lf 7527109347266800336942) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 53332690034767) (lf 1022399588717477908) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195149) (lf 118759067680816) (lf 3195149) (lf 3195149))) (node (node (lf 158336117121048) (lf 1144037459580928096) (lf 158336117121048) (lf 158336117121048)) (node (lf 4899528773) (lf 8855419039062914973748) (lf 4899528773) (lf 4899528773)) (node (lf 1099004218327990436) (lf 16845766704) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3375437))) (node (node (node (lf 1597603) (lf 3408255) (lf 1597603) (lf 1597603)) (node (lf 12550758539) (lf 126456320278586) (lf 12550758539) (lf 12550758539)) (node (lf 132505178579089) (lf 8265105227498765598796) (lf 132505178579089) (lf 132505178579089)) (node (lf 8523735087) (lf 7674638246268285353998) (lf 8523735087) (lf 8523735087))) (node (node (lf 13758472331) (lf 1035922481355735084) (lf 13758472331) (lf 13758472331)) (node (lf 16174686377) (lf 1080958476085542956) (lf 16174686377) (lf 16174686377)) (node (lf 66526963769431) (lf 9371972930014716657754) (lf 66526963769431) (lf 66526963769431)) (node (lf 1144050661371723990) (lf 936836688792485920) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 117657878806662) (lf 1144016568994218042) (lf 117657878806662) (lf 117657878806662)) (node (lf 69823216672815) (lf 1080959575597367342) (lf 69823216672815) (lf 69823216672815)) (node (lf 123160269373654) (lf 120956346195990) (lf 123160269373654) (lf 123160269373654)) (node (lf 3227927) (lf 852028) (lf 3227927) (lf 3227927))) (node (node (lf 11476983971) (lf 1144040757645852679) (lf 11476983971) (lf 11476983971)) (node (lf 972891882211819716) (lf 102259816349750) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 66528037642343) (lf 12751495230) (lf 66528037642343) (lf 66528037642343)) (lf 3490133))) (node (node (node (lf 1237127) (lf 1105974) (lf 1237127) (lf 1237127)) (node (lf 130304007577765) (lf 15301640270) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698569923) (lf 8855464088253328293964) (lf 14698569923) (lf 14698569923)) (node (lf 132507124990160) (lf 7969669061156398088212) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 2214731791) (lf 1080959577006932014) (lf 2214731791) (lf 2214731791)) (node (lf 33538661834773) (lf 1026915279751987244) (lf 33538661834773) (lf 33538661834773)) (node (lf 136904298930329) (lf 9372063007504822370404) (lf 136904298930329) (lf 136904298930329)) (node (lf 25502253116) (lf 855774093315112996) (lf 25502253116) (lf 25502253116))) (node (node (lf 1777817) (lf 131950321729614) (lf 1777817) (lf 1777817)) (node (lf 13624729795) (lf 8855464071760653877294) (lf 13624729795) (lf 13624729795)) (node (lf 123710025179345) (lf 1022431475360464928) (lf 123710025179345) (lf 123710025179345)) (node (lf 3260709) (lf 122058944790596) (lf 3260709) (lf 3260709))) (node (node (lf 125905692598437) (lf 123156845821996) (lf 125905692598437) (lf 125905692598437)) (node (lf 44535388872717) (lf 131948912164918) (lf 44535388872717) (lf 44535388872717)) (node (lf 892971) (lf 13959454800) (lf 892971) (lf 892971)) (lf 3375457))) (node (node (node (lf 1253509) (lf 15033491552) (lf 1253509) (lf 1253509)) (node (lf 34637770711055) (lf 136354072559706) (lf 34637770711055) (lf 34637770711055)) (node (lf 48934106488855) (lf 1144034160575987790) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007251) (lf 7969714098252183502870) (lf 2007251) (lf 2007251))) (node (node (lf 14027071633) (lf 1080962875541815348) (lf 14027071633) (lf 14027071633)) (node (lf 11437512784544503578662) (lf 9372026947921477763116) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610379350171) (lf 1022439170599796748) (lf 122610379350171) (lf 122610379350171)) (node (lf 9408965512754617893054) (lf 114360350015526) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10403094669) (lf 1026940570734198874) (lf 10403094669) (lf 10403094669)) (node (lf 1630279) (lf 8412553066105004310580) (lf 1630279) (lf 1630279)) (node (lf 811075) (lf 1022424878693253158) (lf 811075) (lf 811075)) (node (lf 3424567) (lf 14899970142) (lf 3424567) (lf 3424567))) (node (node (lf 783718705347707014) (lf 131953073193006) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8117504253868195217548) (lf 1035953265466703926) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1958059) (lf 78074720927756) (lf 1958059) (lf 1958059)) (lf 3391851)))) (node (node (node (node (lf 1204357) (lf 3473785) (lf 1204357) (lf 1204357)) (node (lf 3959791659) (lf 15033172022) (lf 3959791659) (lf 3959791659)) (node (lf 62128917192783) (lf 8855446063959214129210) (lf 62128917192783) (lf 62128917192783)) (node (lf 15906676941) (lf 7305586271203111387150) (lf 15906676941) (lf 15906676941))) (node (node (lf 10403045515) (lf 837764097616855084) (lf 10403045515) (lf 10403045515)) (node (lf 11215841098488869093392) (lf 810742494550982700) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 135804116066455) (lf 8486529212276024311894) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523800679) (lf 10335256602) (lf 8523800679) (lf 8523800679))) (node (node (lf 10182836929063844724740) (lf 918836587491065914) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1126004372998078618) (lf 8264979110216524578862) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825498701903) (lf 1022413882368851988) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211535) (lf 936853181466918972) (lf 3211535) (lf 3211535))) (node (node (lf 15100813465) (lf 1035953267681312868) (lf 15100813465) (lf 15100813465)) (node (lf 5436416069) (lf 8855446060660679245876) (lf 5436416069) (lf 5436416069)) (node (lf 108203214782563847118798918) (lf 124808529051708) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3359055))) (node (node (node (lf 303109) (lf 1105925) (lf 303109) (lf 303109)) (node (lf 26941055131661) (lf 13690847308) (lf 26941055131661) (lf 26941055131661)) (node (lf 1008921229187940496) (lf 9371909871923351961676) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16175194287) (lf 78072305385486) (lf 16175194287) (lf 16175194287))) (node (node (lf 13758734477) (lf 1144008872412823596) (lf 13758734477) (lf 13758734477)) (node (lf 3691421747) (lf 8264979109117012951084) (lf 3691421747) (lf 3691421747)) (node (lf 6510288921) (lf 9372026973210245202010) (lf 6510288921) (lf 6510288921)) (node (lf 206716307161192) (lf 990906277968871456) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 2214797333) (lf 1035940073407561804) (lf 2214797333) (lf 2214797333)) (node (lf 140200551866543) (lf 8265105211006091182126) (lf 140200551866543) (lf 140200551866543)) (node (lf 139652943790294) (lf 15234940950) (lf 139652943790294) (lf 139652943790294)) (node (lf 3195163) (lf 114361960628286) (lf 3195163) (lf 3195163))) (node (node (lf 24741763391523) (lf 1144046255808168048) (lf 24741763391523) (lf 24741763391523)) (node (lf 6107553867) (lf 112155421147190) (lf 6107553867) (lf 6107553867)) (node (lf 62129454227529) (lf 15235317828) (lf 62129454227529) (lf 62129454227529)) (lf 3211609))) (node (node (node (lf 204807) (lf 12483354682) (lf 204807) (lf 204807)) (node (lf 1062946280693907620) (lf 17046683726) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5973368853) (lf 9150621000632472748108) (lf 5973368853) (lf 5973368853)) (node (lf 132507124760752) (lf 990882087907393556) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 3288473613) (lf 98964972421172) (lf 3288473613) (lf 3288473613)) (node (lf 1387141674136125460) (lf 8265105209906579554348) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 1117012018962432152) (lf 1022398488668962828) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 69826438225983) (lf 990910676283883556) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1270046982567772170) (lf 139646433083399) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 5167947843) (lf 9150620984139798331438) (lf 5167947843) (lf 5167947843)) (node (lf 123709890961569) (lf 124805308022816) (lf 123709890961569) (lf 123709890961569)) (node (lf 3244331) (lf 14765572166) (lf 3244331) (lf 3244331))) (node (node (lf 8412526037914533249156) (lf 136350985551916) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 100344827885064449117683724) (lf 1008923970718318646) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 811083) (lf 1022439175700070488) (lf 811083) (lf 811083)) (lf 3375461))) (node (node (node (lf 1384593) (lf 15435874309) (lf 1384593) (lf 1384593)) (node (lf 105015240155307) (lf 131956428636256) (lf 105015240155307) (lf 105015240155307)) (node (lf 65426780905495) (lf 1080989262411497550) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023635) (lf 91269531746326) (lf 2023635) (lf 2023635))) (node (node (lf 1812111379) (lf 102263507337270) (lf 1812111379) (lf 1812111379)) (node (lf 2039989) (lf 8043591159733843034158) (lf 2039989) (lf 2039989)) (node (lf 9224371956933029675210) (lf 1022398488803180558) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260675) (lf 11140923430) (lf 3260675) (lf 3260675))) (node (node (lf 14832378005) (lf 1080983766262743130) (lf 14832378005) (lf 14832378005)) (node (lf 98531217785703672605851654) (lf 8043699249423435006004) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859779) (lf 1022435873809694758) (lf 1859779) (lf 1859779)) (lf 3440955)) (node (node (lf 1035923583015338118) (lf 102266661453876) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854109071898083468) (lf 1144046255204073526) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1663147) (lf 87970325725196) (lf 1663147) (lf 1663147)) (lf 3285391)))) (node (node (node (node (lf 1204359) (lf 3391869) (lf 1204359) (lf 1204359)) (node (lf 11745468587) (lf 16643981366) (lf 11745468587) (lf 11745468587)) (node (lf 101553310987325458780586000) (lf 8855464078357723643962) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7584211047) (lf 6493974567954688507918) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624369291) (lf 981879282806915077) (lf 13624369291) (lf 13624369291)) (node (lf 11879702697) (lf 8264952087519248678956) (lf 11879702697) (lf 11879702697)) (node (lf 9076770979996205891734) (lf 9371981935014948159574) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986798647) (lf 10335617050) (lf 7986798647) (lf 7986798647))) (node (node (lf 47832446984211) (lf 981886982274367546) (lf 47832446984211) (lf 47832446984211)) (node (lf 33539064504365) (lf 8412634127599762243630) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825364418639) (lf 124809334915092) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326223) (lf 12751192124) (lf 3326223) (lf 3326223))) (node (node (lf 15100813457) (lf 1117018060974129252) (lf 15100813457) (lf 15100813457)) (node (lf 7047094345) (lf 9150611980239078457396) (lf 7047094345) (lf 7047094345)) (node (lf 135805189808295) (lf 15235514428) (lf 135805189808295) (lf 135805189808295)) (lf 3178833))) (node (node (node (lf 1351813) (lf 11543830572) (lf 1351813) (lf 1351813)) (node (lf 33538393350157) (lf 125358016593996) (lf 33538393350157) (lf 33538393350157)) (node (lf 8855446076609772716176) (lf 9150566957436944203852) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1974385) (lf 108861181181966) (lf 1974385) (lf 1974385))) (node (node (lf 9961593089371192508422) (lf 918829990421299246) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 3691405331) (lf 7896125292435443646508) (lf 3691405331) (lf 3691405331)) (node (lf 66526963769369) (lf 8855473106447699329120) (lf 66526963769369) (lf 66526963769369)) (node (lf 16712114393) (lf 999920074293493792) (lf 16712114393) (lf 16712114393))) (node (node (lf 10805780631) (lf 1144026464464650316) (lf 10805780631) (lf 10805780631)) (node (lf 12819243169) (lf 8855419035764380090414) (lf 12819243169) (lf 12819243169)) (node (lf 53332689952801) (lf 15234973722) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211553) (lf 122058542137406) (lf 3211553) (lf 3211553))) (node (node (lf 88255274378863047984037892) (lf 95669054717996) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14698520779) (lf 1026932871938015286) (lf 14698520779) (lf 14698520779)) (node (lf 66528037642313) (lf 1022439174492110918) (lf 66528037642313) (lf 66528037642313)) (lf 3359067))) (node (node (node (lf 335897) (lf 1089614) (lf 335897) (lf 335897)) (node (lf 1062946280693858444) (lf 126458199326806) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 186922882973716) (lf 981902372551442510) (lf 186922882973716) (lf 186922882973716)) (node (lf 974899) (lf 104463537258516) (lf 974899) (lf 974899))) (node (node (lf 5436219409) (lf 98964972617780) (lf 5436219409) (lf 5436219409)) (node (lf 99517816152213) (lf 8265123224305089069100) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232909840411) (lf 1022407284762116108) (lf 52232909840411) (lf 52232909840411)) (node (lf 1720444884026638398) (lf 855775192826740774) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 12550627467) (lf 1035945571099918422) (lf 12550627467) (lf 12550627467)) (node (lf 97926681079912863791333380) (lf 98961281433652) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8302034753247350751392) (lf 1022413883442593828) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3457327) (lf 118761215164496) (lf 3457327) (lf 3457327))) (node (node (lf 30239321546787) (lf 102266258800686) (lf 30239321546787) (lf 30239321546787)) (node (lf 114912724082885) (lf 1008926169741606966) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958125) (lf 15235514472) (lf 1958125) (lf 1958125)) (lf 3506533))) (node (node (node (lf 1646761) (lf 16107233392) (lf 1646761) (lf 1646761)) (node (lf 105015240155279) (lf 131956697071716) (lf 105015240155279) (lf 105015240155279)) (node (lf 119311441748167) (lf 1144040757645852750) (lf 119311441748167) (lf 119311441748167)) (node (lf 1859763) (lf 7674701301061115166742) (lf 1859763) (lf 1859763))) (node (node (lf 10134659219) (lf 117656670355510) (lf 10134659219) (lf 10134659219)) (node (lf 136351522816152) (lf 918829986595913774) (lf 136351522816152) (lf 136351522816152)) (node (lf 9224371956382669815962) (lf 1022425976594284558) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3383707) (lf 882802290967740464) (lf 3383707) (lf 3383707))) (node (node (lf 990879889287708812) (lf 1026943867054456839) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 127008023060679) (lf 981883680853704756) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731139018789) (lf 96763667513392) (lf 57731139018789) (lf 57731139018789)) (lf 3547567)) (node (node (lf 7046766631) (lf 119858847760436) (lf 7046766631) (lf 7046766631)) (node (lf 52232238784527) (lf 9371864826031473524794) (lf 52232238784527) (lf 52232238784527)) (node (lf 925805) (lf 96766418878476) (lf 925805) (lf 925805)) (lf 3457393))))) (node (node (node (node (node (lf 155655) (lf 3473779) (lf 155655) (lf 155655)) (node (lf 11879653543) (lf 136351522422836) (lf 11879653543) (lf 11879653543)) (node (lf 100949364581849158054887438) (lf 1144016568389845050) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7315693613) (lf 118756651761676) (lf 7315693613) (lf 7315693613))) (node (node (lf 2885787659) (lf 17046683653) (lf 2885787659) (lf 2885787659)) (node (lf 8781442908838841073806) (lf 139653412798566) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 135804250415303) (lf 8412697199984778100822) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443547829) (lf 114359276273686) (lf 16443547829) (lf 16443547829))) (node (node (lf 12013723795) (lf 125353251864630) (lf 12013723795) (lf 12013723795)) (node (lf 34638576050203) (lf 1035923578652377134) (lf 34638576050203) (lf 34638576050203)) (node (lf 123160135155916) (lf 9530269710) (lf 123160135155916) (lf 123160135155916)) (node (lf 3293449) (lf 8191291214212866113584) (lf 3293449) (lf 3293449))) (node (node (lf 1318945) (lf 1080987064931844192) (lf 1318945) (lf 1318945)) (node (lf 1035945575462789254) (lf 8855401024664405458996) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1099008066820260036) (lf 124806381764656) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3260743))) (node (node (node (lf 1597579) (lf 3539325) (lf 1597579) (lf 1597579)) (node (lf 12550791339) (lf 119859250413626) (lf 12550791339) (lf 12550791339)) (node (lf 132505178579145) (lf 1117004865827618892) (lf 132505178579145) (lf 132505178579145)) (node (lf 7449927759) (lf 90169483231246) (lf 7449927759) (lf 7449927759))) (node (node (lf 9887797121270329483268) (lf 1008900883591462956) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11879686313) (lf 981879282806997036) (lf 11879686313) (lf 11879686313)) (node (lf 5973401673) (lf 9371954915616207143002) (lf 5973401673) (lf 5973401673)) (node (lf 17114783975) (lf 7674638256163890004000) (lf 17114783975) (lf 17114783975))) (node (node (lf 83573018345606) (lf 1080966174076698682) (lf 83573018345606) (lf 83573018345606)) (node (lf 34638576148527) (lf 981880382318821422) (lf 34638576148527) (lf 34638576148527)) (node (lf 140202833862871) (lf 1022425977131155478) (lf 140202833862871) (lf 140202833862871)) (node (lf 3293461) (lf 122060555403324) (lf 3293461) (lf 3293461))) (node (node (lf 11208532131) (lf 1117019160351539302) (lf 11208532131) (lf 11208532131)) (node (lf 14027399365) (lf 9150666023434607001652) (lf 14027399365) (lf 14027399365)) (node (lf 9076870067985174806694) (lf 2056252) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391829))) (node (node (node (lf 319495) (lf 12080021511) (lf 319495) (lf 319495)) (node (lf 97318390292645) (lf 14362001486) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698602707) (lf 9150593979034708475980) (lf 14698602707) (lf 14698602707)) (node (lf 13577312605488510795824) (lf 9530310670) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 95667109314694) (lf 1008901983103090734) (lf 95667109314694) (lf 95667109314694)) (node (lf 12550824083) (lf 9150503889449974857772) (lf 12550824083) (lf 12550824083)) (node (lf 136903762043081) (lf 8855473108646722584676) (lf 136903762043081) (lf 136903762043081)) (node (lf 3113068) (lf 7674593222366639472676) (lf 3113068) (lf 3113068))) (node (node (lf 14563877013) (lf 123154362794062) (lf 14563877013) (lf 14563877013)) (node (lf 13356277955) (lf 9150593962542034059310) (lf 13356277955) (lf 13356277955)) (node (lf 123710025212121) (lf 1022421579755667488) (lf 123710025212121) (lf 123710025212121)) (node (lf 3178789) (lf 114362363281476) (lf 3178789) (lf 3178789))) (node (node (lf 125905692565667) (lf 11543363628) (lf 125905692565667) (lf 125905692565667)) (node (lf 1679437) (lf 123151745400886) (lf 1679437) (lf 1679437)) (node (lf 909421) (lf 124809335406672) (lf 909421) (lf 909421)) (lf 3162463))) (node (node (node (lf 1384583) (lf 14630821978) (lf 1384583) (lf 1384583)) (node (lf 26941189316623) (lf 125358956118106) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232775721031) (lf 1035947767908483150) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023669) (lf 122055723565076) (lf 2023669) (lf 2023669))) (node (node (lf 11879456909) (lf 1026919680147488820) (lf 11879456909) (lf 11879456909)) (node (lf 30239992635415) (lf 8855464070661142249516) (lf 30239992635415) (lf 30239992635415)) (node (lf 12765570287405265141786) (lf 1022425976460066828) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 1148555360443678910) (lf 990899681301659686) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 981886983751221386) (lf 1144031961552699399) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1026930679425286276) (lf 837768491972378676) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1859683) (lf 15235055652) (lf 1859683) (lf 1859683)) (node (lf 3473717) (lf 999920078051590232) (lf 3473717) (lf 3473717))) (node (node (lf 88859811084653856798556166) (lf 123156980039726) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130306155323533) (lf 1080987063388209206) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958115) (lf 15235530846) (lf 1958115) (lf 1958115)) (lf 3211625)))) (node (node (node (node (lf 286739) (lf 3408249) (lf 286739) (lf 286739)) (node (lf 1450153) (lf 639030) (lf 1450153) (lf 1450153)) (node (lf 53331750412365) (lf 8265123232001670463546) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175177957) (lf 7674512145478718750734) (lf 16175177957) (lf 16175177957))) (node (node (lf 10403029131) (lf 783720902088310828) (lf 10403029131) (lf 10403029131)) (node (lf 1450033) (lf 8043564137036567134252) (lf 1450033) (lf 1450033)) (node (lf 118211661586583) (lf 8486511197877514797142) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147495) (lf 10067181590) (lf 8121147495) (lf 8121147495))) (node (node (lf 7748434236364146507923) (lf 131950321729590) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11584825526706189451290) (lf 837765193437495342) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 69825498701915) (lf 1022401787740766228) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244301) (lf 14765391920) (lf 3244301) (lf 3244301))) (node (node (lf 158336117121040) (lf 1144037459110920199) (lf 158336117121040) (lf 158336117121040)) (node (lf 5436416071) (lf 9371927873127721943092) (lf 5436416071) (lf 5436416071)) (node (lf 9003074083391570215076) (lf 104460248924220) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3440973))) (node (node (node (lf 7158066364012550996100) (lf 3441023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6862972516324592599178) (lf 131953878499386) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 132506252353737) (lf 8412679180088710447180) (lf 132506252353737) (lf 132506252353737)) (node (lf 7449731119) (lf 96766553096206) (lf 7449731119) (lf 7449731119))) (node (node (lf 112711552835723) (lf 1080958477495304236) (lf 112711552835723) (lf 112711552835723)) (node (lf 16174686353) (lf 1116987273641377836) (lf 16174686353) (lf 16174686353)) (node (lf 53332287348761) (lf 9150621008329054142554) (lf 53332287348761) (lf 53332287348761)) (node (lf 2039929) (lf 10737909792) (lf 2039929) (lf 2039929))) (node (node (lf 1677910037) (lf 963882479503720524) (lf 1677910037) (lf 1677910037)) (node (lf 12819325103) (lf 1116988373153202222) (lf 12819325103) (lf 12819325103)) (node (lf 1144037465621479638) (lf 124809334931478) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3277079) (lf 7969885257028256448574) (lf 3277079) (lf 3277079))) (node (node (lf 12013854883) (lf 1144040758250029158) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 981886979388424246) (lf 1663051) (lf 1663051)) (node (lf 62129454243913) (lf 15235268670) (lf 62129454243913) (lf 62129454243913)) (lf 3424599))) (node (node (node (lf 1368199) (lf 12482723845) (lf 1368199) (lf 1368199)) (node (lf 130304007577741) (lf 15435874382) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698569875) (lf 9150611993433217990732) (lf 14698569875) (lf 14698569875)) (node (lf 132507124990128) (lf 7674566191972782178324) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 3288473615) (lf 1116988374025961518) (lf 3288473615) (lf 3288473615)) (node (lf 29140480991253) (lf 1035922479140945964) (lf 29140480991253) (lf 29140480991253)) (node (lf 1117015867454570696) (lf 9372026979807314968678) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 25502253116) (lf 11006345252) (lf 25502253116) (lf 25502253116))) (node (node (lf 1269787) (lf 136348368306254) (lf 1269787) (lf 1269787)) (node (lf 14161600707) (lf 9150611976940543574062) (lf 14161600707) (lf 14161600707)) (node (lf 123710025179297) (lf 1022435873407041568) (lf 123710025179297) (lf 123710025179297)) (node (lf 3309861) (lf 936857581124190278) (lf 3309861) (lf 3309861))) (node (node (lf 125906229502117) (lf 125355869110316) (lf 125906229502117) (lf 125906229502117)) (node (lf 59928820162573) (lf 136347495546934) (lf 59928820162573) (lf 59928820162573)) (node (lf 909411) (lf 15235416144) (lf 909411) (lf 909411)) (lf 3408225))) (node (node (node (lf 1384581) (lf 15301640197) (lf 1384581) (lf 1384581)) (node (lf 91277957943850287122169894) (lf 139652607492186) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 52232641470487) (lf 1080987063388209230) (lf 52232641470487) (lf 52232641470487)) (node (lf 2007219) (lf 87970996813846) (lf 2007219) (lf 2007219))) (node (node (lf 14027202705) (lf 1116991672560844852) (lf 14027202705) (lf 14027202705)) (node (lf 93696104730988573316399126) (lf 9372062976718496792620) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 121510733439131) (lf 124803965845516) (lf 121510733439131) (lf 121510733439131)) (node (lf 3162371) (lf 118758396592166) (lf 3162371) (lf 3162371))) (node (node (lf 14832328853) (lf 1026940570868416602) (lf 14832328853) (lf 14832328853)) (node (lf 47834058006599) (lf 9371783757939645825076) (lf 47834058006599) (lf 47834058006599)) (node (lf 811043) (lf 1022425978204897318) (lf 811043) (lf 811043)) (node (lf 3473719) (lf 1802344) (lf 3473719) (lf 3473719))) (node (node (lf 8486285992611741450374) (lf 136351119769646) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8707800064226900869260) (lf 1080989262411497526) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1859787) (lf 82472767504396) (lf 1859787) (lf 1859787)) (lf 3441003)))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (node (lf 3154468899) (lf 15301640246) (lf 3154468899) (lf 3154468899)) (node (lf 62127843434513) (lf 9150593969139103825978) (lf 62127843434513) (lf 62127843434513)) (node (lf 15906676909) (lf 7674521152677973508110) (lf 15906676909) (lf 15906676909))) (node (node (lf 11476787339) (lf 918828890909671468) (lf 11476787339) (lf 11476787339)) (node (lf 11216124826914795094032) (lf 810742496161595436) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9076798002144061571270) (lf 8855464093750886432854) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523800663) (lf 104463939911706) (lf 8523800663) (lf 8523800663))) (node (node (lf 12147925139) (lf 102263507501114) (lf 12147925139) (lf 12147925139)) (node (lf 1126004372998013082) (lf 918829986730311726) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 52232909938767) (lf 1022425976996937748) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244303) (lf 972881979022753852) (lf 3244303) (lf 3244303))) (node (node (lf 1319057) (lf 1080989263820882020) (lf 1319057) (lf 1319057)) (node (lf 5973286981) (lf 9371954894725486215220) (lf 5973286981) (lf 5973286981)) (node (lf 108203214782563847118798886) (lf 118753900298300) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3408207))) (node (node (node (lf 565253) (lf 95666571689989) (lf 565253) (lf 565253)) (node (lf 24741897609229) (lf 117661435084876) (lf 24741897609229) (lf 24741897609229)) (node (lf 1080978823225868432) (lf 8265123241897275113548) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 17114718439) (lf 9529950222) (lf 17114718439) (lf 17114718439))) (node (node (lf 7527046280383705464964) (lf 810743599364210734) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3959857203) (lf 8412553061706957799468) (lf 3959857203) (lf 3959857203)) (node (lf 8120901705) (lf 8486529217773582450784) (lf 8120901705) (lf 8120901705)) (node (lf 206716307161176) (lf 114359947362336) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5972893717) (lf 1080976069681348684) (lf 5972893717) (lf 5972893717)) (node (lf 139650796044462) (lf 8855401021365870575662) (lf 139650796044462) (lf 139650796044462)) (node (lf 1843297) (lf 124804905009178) (lf 1843297) (lf 1843297)) (node (lf 3244315) (lf 990910678028714046) (lf 3244315) (lf 3244315))) (node (node (lf 55528894308389) (lf 1144050653720461432) (lf 55528894308389) (lf 55528894308389)) (node (lf 5302214667) (lf 963882476215304246) (lf 5302214667) (lf 5302214667)) (node (lf 62129454227497) (lf 16845930564) (lf 62129454227497) (lf 62129454227497)) (lf 3227993))) (node (node (node (lf 204817) (lf 13690830853) (lf 204817) (lf 204817)) (node (lf 8707655931444491223180) (lf 119861129461846) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5570600981) (lf 9371981929517390020684) (lf 5570600981) (lf 5570600981)) (node (lf 132506990543024) (lf 7674638249566820237332) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 5435957261) (lf 837768495663366196) (lf 5435957261) (lf 5435957261)) (node (lf 11363464594523139899412) (lf 8855401020266358947884) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 9150593986187843141784) (lf 1022399588180606988) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1720444884563640414) (lf 14765293604) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1270064574753816586) (lf 981902375571374166) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 6778560579) (lf 9371981913024715604014) (lf 6778560579) (lf 6778560579)) (node (lf 123709890896033) (lf 10738229280) (lf 123709890896033) (lf 123709890896033)) (node (lf 3457325) (lf 122059079008326) (lf 3457325) (lf 3457325))) (node (node (lf 8412526040113556504708) (lf 139649520484396) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12249124497688531386380) (lf 1035945568885194806) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 811051) (lf 124809066119256) (lf 811051) (lf 811051)) (lf 3391845))) (node (node (node (lf 1646737) (lf 15436128358) (lf 1646737) (lf 1646737)) (node (lf 97318524510351) (lf 136354475212896) (lf 97318524510351) (lf 97318524510351)) (node (lf 103367511432038939215151174) (lf 1144039658134208590) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023603) (lf 7674638250666331865110) (lf 2023603) (lf 2023603))) (node (node (lf 5570207763) (lf 112159112134710) (lf 5570207763) (lf 5570207763)) (node (lf 16711590057) (lf 8264952088618760306734) (lf 16711590057) (lf 16711590057)) (node (lf 9224371956933029675162) (lf 1022405085873045518) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3416479) (lf 11811651632) (lf 3416479) (lf 3416479))) (node (node (lf 14832377997) (lf 1117012563281772634) (lf 14832377997) (lf 14832377997)) (node (lf 98531217821732469624815622) (lf 8265060178308352278580) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859747) (lf 124805710676006) (lf 1859747) (lf 1859747)) (lf 3473723)) (node (node (lf 1384489) (lf 112162266251316) (lf 1384489) (lf 1384489)) (node (lf 52232238784583) (lf 7896125300132025040954) (lf 52232238784583) (lf 52232238784583)) (node (lf 9224444023323630321834) (lf 90169349013516) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3375473)))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (node (lf 11611234467) (lf 17046683702) (lf 11611234467) (lf 11611234467)) (node (lf 101553901283135817486237712) (lf 9371972912422530613306) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523751535) (lf 7674566188674247294990) (lf 8523751535) (lf 8523751535))) (node (node (lf 7453250302387237781643) (lf 981879285692973100) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 132503030849705) (lf 8412526040109193527340) (lf 132503030849705) (lf 132503030849705)) (node (lf 9076798002144061472918) (lf 9372026971011221946454) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986667575) (lf 7674584212968361459744) (lf 7986667575) (lf 7986667575))) (node (node (lf 10256632912558071889926) (lf 1026922978548154426) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 4094124085) (lf 8855355985369596788782) (lf 4094124085) (lf 4094124085)) (node (lf 12913153249393756520526) (lf 1022439171136667668) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3178773) (lf 13153894460) (lf 3178773) (lf 3178773))) (node (node (lf 1335331) (lf 1144039658604183652) (lf 1335331) (lf 1335331)) (node (lf 7047159881) (lf 9371972909123995729972) (lf 7047159881) (lf 7047159881)) (node (lf 1108016365720846534) (lf 124809468690492) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3244369))) (node (node (node (lf 1613957) (lf 11678031918) (lf 1613957) (lf 1613957)) (node (lf 33538124849165) (lf 126457528238156) (lf 33538124849165) (lf 33538124849165)) (node (lf 1728595) (lf 9371927886321861476428) (lf 1728595) (lf 1728595)) (node (lf 62129856913489) (lf 114358739402766) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9961593105863934074886) (lf 95666437734446) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 12550840499) (lf 8043699245025388494892) (lf 12550840499) (lf 12550840499)) (node (lf 103972048137830297584074776) (lf 9150621011627589025888) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 136905708437720) (lf 14765260832) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1253527) (lf 117656804573262) (lf 1253527) (lf 1253527)) (node (lf 1450145) (lf 9150566940944269787182) (lf 1450145) (lf 1450145)) (node (lf 53332287299617) (lf 1022407286104293408) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244321) (lf 12751536190) (lf 3244321) (lf 3244321))) (node (node (lf 88255274414891845003001860) (lf 98967589650476) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13758980235) (lf 1035940071326974006) (lf 13758980235) (lf 13758980235)) (node (lf 66528037642281) (lf 124807858159686) (lf 66528037642281) (lf 66528037642281)) (lf 3391835))) (node (node (node (lf 79791760605869320014184452) (lf 1105998) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1433647) (lf 131955757547606) (lf 1433647) (lf 1433647)) (node (lf 1531272257321074708) (lf 1008923970718318670) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 811091) (lf 107762072190996) (lf 811091) (lf 811091))) (node (node (lf 9731956877) (lf 981883683739484212) (lf 9731956877) (lf 9731956877)) (node (lf 12148056213) (lf 8412697176895033917484) (lf 12148056213) (lf 12148056213)) (node (lf 1558297154224275530) (lf 1022408384273760268) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 14093884494345342271550) (lf 882796790993616934) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 14698111115) (lf 1080981567239487574) (lf 14698111115) (lf 14698111115)) (node (lf 125907840311491) (lf 981883680853508148) (lf 125907840311491) (lf 125907840311491)) (node (lf 1013431976714764448) (lf 124805576097828) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3211569) (lf 999920077514719312) (lf 3211569) (lf 3211569))) (node (node (lf 30239724216359) (lf 112161863598126) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912724082829) (lf 1026940568519524406) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941731) (lf 1802339) (lf 1941731) (lf 1941731)) (lf 3359079))) (node (node (node (lf 7379454317793767374980) (lf 16643981317) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 131403519221903) (lf 136354743648356) (lf 131403519221903) (lf 131403519221903)) (node (lf 119311441748119) (lf 1117024657037197390) (lf 119311441748119) (lf 119311441748119)) (node (lf 1728691) (lf 104463671476246) (lf 1728691) (lf 1728691))) (node (node (lf 10403094675) (lf 119855693643830) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 95662746550318) (lf 1531963) (lf 1531963)) (node (lf 123709890977997) (lf 936826794463068174) (lf 123709890977997) (lf 123709890977997)) (node (lf 3178761) (lf 107763951239216) (lf 3178761) (lf 3178761))) (node (node (lf 120957017735316) (lf 1026943869403299936) (lf 120957017735316) (lf 120957017735316)) (node (lf 127008023044291) (lf 1008905279020580916) (lf 127008023044291) (lf 127008023044291)) (node (lf 13134568226422340206660) (lf 124806381404208) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3195205)) (node (node (lf 3288670245) (lf 123157382692916) (lf 3288670245) (lf 3288670245)) (node (lf 52232104534087) (lf 963872580610670650) (lf 52232104534087) (lf 52232104534087)) (node (lf 7584194637) (lf 9395732492) (lf 7584194637) (lf 7584194637)) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p31698 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eda486c73b11d7205c38948e783161edc456c80b0e7d19c63f287768be7206438640eb81d601fa2f4c5f311ce17a4327864d0ce200f401f8deb1ad215f46db467986420c7c448467181de19c410790b90d8219e42f486c500fe3f7c00f80510b420bd4155833912422a7c49289af11d6243445681b9063e0ca47664a9f9bd635ec2c98dc28be7239c33c85e90cd242e42f9864f0c9a161c2c4820f01de00fc03f801f1243083c17a82ab03a117ce47385e90be6083c32748e78ce217a4334864d07561afa2f9c5f30d8a369c15788e68be742e42f985e90d8a194c6d388e701d2096417a8921156e2db2490c31f153d239e17a88e71f76247c18f88e491cf248418f88e6953f239c472832100fe42b454f80b104b142e63388669029a1afa55bc323156d42de38688190e55321e2878c86a16b25bc4b6807ea167017c0de87498e921c02858c7b710161e7a3a5c80b0e9526864cf89a100fd42be0a6807ea15b0abc156807ea1570a6c854c6350511429e82c8f7ca14b421c27d85f7089e113411190a3843e00ba850c2c7058a40d2823c6c10c76411a84fc6c10d4e18dc373509d86521efa189c3130dcd1ebe40987aea1370534107909981de01fa3bcc77d0ef1425e3b787e58ffe1f92809c329202520a641487710db2197418445438f9e150a84acfaf1035424e222850b09bd424640f87cea11f0584834508d82c23e9a845c81b0f2b20ac3ca50198ad64062844c6950c4a1b5a843c5ef0cf613ea818c3710b291bf637e9030a10b038c0615083881a19327bbc6c51eea0c647bb82c5058e40ea840c15520ff1cec399c8170e6541f63a087058e0a017a7bac6c50bea08ac1168f74a0f7184432643138cee0c4a83cc61f0dad41de31a86528fe31fc42ed50758c661b92839c6a90dc940de362867f058a0b1c81b84fca0df1b1483784f6a0e31b14280816109f213dc2fa906f8cfe0c6a37bc6f7103941b62088646a0d7182481050698d8a089c1978316a0cf089c2fb50658dfa407c81850638d8a089c19a863b062619dc376505f8c32417a830c22120bf02d412c501fa03e1ef282ec82b0f7940c627184e10ba240c27d4c6c502ca0f0c7d486c5045a059418c505b8c561b723e8c6330dd51efe34c86da8dfb20a441686fd0dee206c3df905a8df71bec3e8505b89c641662e586c6a0af041409650558c3e1a6436b50538c163e0a828c60b09a71b3436b44cf899e01ec269449f8c12413224cc49f0cea1262827c62d0d320cb436c504d8d8e1004825c6950c4a1b622ccc56b0b31412630486d08d9b10043665047866a1b9a822c2050b11410e2b9857703dd1fae37e87eb0bb51f1637d87c4a083182481fc51b0d8e206c37e87bd10523e6a81ec81f0f7d40ee1e19036a07302740b19037878200ba81ac3bf077600ba21cc4390f7d40ce80e882ea063196c36b502f8aea15dc017502d8d2e147436b502b90461e463ff8790a0531914813c81d103e1fe2812cf790fed408e30c8fe0a04320a480fc6fd10361b1a3b9c61f0db11d6e2b886171fc11be614886468803401c41442718ad61dcc3bb86f70df21d6c3f087f104e2166420085daa03b204c3f1501b8bda17a418947ed8fda176a80cc3710b31401636f900504dd405e2ed87c30ffe1fc280ac0b504b5404e15c8308a02317342ec864704c61022807c21905720c42806c4df07ae402e3de882b0f1940263de90079056206a3aec7ff0eb940163ae87ff1061400e0f6863903e1400607e811a9fff013c0f686391f911c163fa87049ffb0d1c1c14ffb807a08140d381d49ff304d407a8115031a1c847fbc8190e793fd622384f68207034c0c44101820604043404ff3857e0c4a7f8c3a3086d3fbe33b867f092d3fb623d84830d013fae08684f108a13fa601d814500fd3f9e0d381d2869b01441a64fe586420c327f1c207040a09521a6c34d07013f8636282210bed3f7e027820900fd3f7610e86191fb70ef42fb4fcd9f9a0a527ecc3a308753f5e76186411d6d3f5619c8ea89fa715cc36086a70d013f460b982e49f9f0cec19f8ef89f9b1d7c3a4c8190e913f1e0278fc69f9308147e44fcb86763b927e4c04f034e07c213cc27900093f1e0f8801700fd0016027820703e5000600680050002017c1b986ff0f07205c3c14fc58d821a847de4fc3884a01fa7e0c6fd1f7f206c3674fbd8c760ccc3734fbb85f20bec03f4fb99f6e1b3c40d86fd0ee2200418485d70cc93ede2e485cd0cca0c2440288130ee93ed603984d09f67110425284769f631a9426384969f5f20ac3b84fad85721a641888f930db13e5e7cb854088731bdc4164433886601dc21c4fab881e0ec41eb4fa98cfe13f27b9cf7309f93e9e3628221062d3e2e2b486071f153e9615f82e49f4712942a04fa18ae2161a7cfc72d10161c5a7cec6c3077a13ea7cdc62b076a1b5c32d84de9f330ea435f4f979ef21f327cac35f005d3e3e30583230d910c367c786fd10360c343b986f7105a1b742e386c89f2720b47c8c81f0ee53e3e3b888290616197436d4f8d856e0c227c5c1b90b050c3618685cd0d913e2636283129f0f1ef43df86fd0dee206c4168f858d8e171c36b4f838c5a084c36c8f818bb620b43f6c81f0fd93dfe15c830e9efb110c26f4f7b868e0e8434183669ef320ac4144f7789f619fc18c4f7589f63dce226844f005d) (ReplayFast.packedGroup 6 0x1ec63e987b08f5b1f4c3d647938fa61e4a3f4c7ff0fe11f663ff87fc8f97204c408476590261d923d4c8130f511e0640987d88ef71dec3c047bb8ef61eea3d1c77b0f451e2e3bd878a8f8f1f2c3f447618f961d823a9c7cb0ea51d3e3e5874e8de32064378477f90321dfa39ac8190e691bbe40b86ee8eab205c3e34751902e1d42332c8090cc91d1640386648e13200433245db8fe6176a383c7ef0bb5086e3aa821a834b1d140d2405f8e12017a380c70700bd1bfe380805e8deb1bfc02f40118dea0042379c6f300211bc63788010a2070d6c30283d90142096c0d985828b0315a42c045838ad2160a848c04b212122462ba8890953f013454f50eb8d8243aa863c6c1218d42160259084a18b15cc86250618c324182873c61121cd42ae10e90aa8fa31b043e850758d8241d2839c6c120e53ffe1028ffea007013c80150458ae24112800c03b20013ff60288ffca0af013482b502d8c5640b27fac6c31fe93fce3628ff29fcf08147f34fbd8d823ef20f6c04f03d907be02781ee83e3013c0f841f5809e07d21c2c05107090e260288388870701441c1438180a20e021c3c051070d1ba636086e88dcf1b0437346eb8d821baa372c6c10dc91bb636086ec83e7013c0f941d3807a074a27cc6c309f113de36184f686371b1418d44fd8d8613f227ac6c309e913ee36184fa836315dc0d843518aea0d42063c04b018d169e2b985a682530134094412d809a04b2095c04d0255031602580c48183012c06040c38096030a05bc039016d046e01d811a824f013409345898ae216222c6c5710b1916962b985a48b4715cc2d145a18ae616822cfc5730b3d074601e81d083b300f40ec41d5807a07520ebc03d03ad0d9601f836486c700fc1b14369807e0da21b3c03f06cd0dae01f836a862b1b1418a43178d8a0c5a18cc6c50631162e2b8858a8b1f15c42c750f1809643c2438c03d10e1440630787e2a1a3184c86850878d86421a821c04f20853dee01f8f7a9bef08f411c8df68ddf1bbc00850ff8182025c04cc0990bed43f602f81150e421c0287dcef50c823bb287cc5f1045a08ac34090f78892112c01750f59d5e3c8c29f8f24878b10d429283c4a1e706140bf808f016d43c60729090a1c719ac33986bea12302640614f998096013c1434ec98d061afa120c607037209026e1c3b1081e1022474ce3904ce3b922c3c6831f32161a472c8770ac922461d283a906a121de2658dc290e3019c00f81d480c3430417a80608ee3224c4478327112919c62b586290d3a43d2138c8ab1126223c44a856b0c521a740f282190ce101862f48871007e1f8c448806121d609c445b88e511ae23c43018219105109c62f4806121d621c4448803f0fc61dc430582711192247c4cf821310530cac41442718bd221c444880610ee220fc2f490eb10ee09c44284877807a06e47684771807200f43b890f6903b424440e4771a1d621c487190f304e30cac444406190e2224401f87e300c2005c03783250ee207b486f8877116e239446b88e90c06086415c830903ca1a74314827111b921de030806f002e21c4448877103da437c192803f0fc643c430588771192247c4c982131f1a079434e862904e2252243bc87111221dc487882b5064a3b2443b88ba9d9321c4448877121e2005c305806100de07b41928ec91f823e32764c1b921be00f47648922a1ef435444750f583ca165a879c039007a435444a4891807200f486a867911ae0c8c44a477190e222443b888d4905318b44144771864a00fc3f188f5120e22e415b8f8d03721dc441590ce90ef085443b8308912300e401e90f121aa2242878c32521c721c401c803d21aa00fc3f1888f112a22a47c688778c063f02438d0e3007a00e4876884b10e220ec191884490e300fc3f1887100de005c030803d007243b40f690df107621140dc88769f7f180c7df4877807a20fc43b81e51d8943be30186c8a1bf15cc86f50ed8556088412b50eb8d42431a874c6a1208d1d9e3b387578ffe1d5a873c039007e10a41fa50e5876a3df2871c03b007a1a147d250e186e23baa7c6c2191f19437e35190c4a1bb06e476750078c62193a414c6c9200e20a23cdc7ff0f35436e28c86d6a1b300ec01c8015002606140bd84ed02cd3f067e0877088fb11f434050d784320c9c18450d585560972869c03b007a3e92868c039007a0a6c10e82569d93079476450cf8ec60b4a338c5970ce20c223bbc75d0eed43362be8de8a19707e46bb4d699ad2017a864c05f1ad2029a863c6330dcd431631885a08f7b1ef441587cd0a81430e35284c30d7d430631a82a30c9d1f8e2b890c08f331f8c4098798a1831a0c2c347db8ffe1f6a389c043102e1c4c05e50bf8e82064285ec6250b291c0e405870300bd1d0e3d1818b0ef61d0a3a4c05f0e9206ea85dc6c921731f6440988209fef04fc03f4deb8f661ca640b87289b87133403f4db78fca1f0a075c14901d5200e40f88030cc935ee0c588ad915a1cb2390c8190e412ad618f8ab495772a8418f8aba9ad317cc3804c6d8e7e064a38dc7610f961c6a631c0f30241142e636850b0a1a143c6314c6d98da31cc28b8c9298db146428d8c5e98bb319428e8c8496db322c2888c6c956f144c28a8c5c953f0504093470d9fee1c32492c43100fd1db6409876c9243141c0c248059026201433247b79016)) (q (ReplayFast.packedGroup 6 0x463292ec5dd0bd60fc256cc4b3094a2b62859c14b09ad16be01a85af0b5242ca92dc07d00ea10ea389c0890e2540a62fe9028a4b33c4429e8f0aa4af178c2fa8254a4ab0f7c1f385f6a4a704dc079846d024549461f08434a463037c918524f82161a02926c55309a1002608a80090145492e2448128a49312441c0524780120292393c74f0e4d490e04192428e2b17cc38a520d822a48340905243817a490c38a524581f2055c090872d0e6d490e2f980a4a4831ccc385523f811a037c061523d8cb2198491dc6d91f260c2291cc20b03a940a681486c6a46f0b9491ac20d03a548ce098921f01f21c5c3968120a463023405b522f8a0a45aa916c447093548ae3e586b4a45314648bf52278b8e1b62912c2b91f71488e85c857ea443033c0668ea6a43f022405e4e1d81b6034470e4e53806600dc01a8e52a43b0e6c6e545c58e021f1c2e2521ba27e1b2a3fec695209640cc3fe52198a0a0faa415c3a11055485e0d081baa42b092c0e94c879932321c64652138d324772908c13d0255483e07080c4a41b1c84395520b8eca0b52904c2b5236d481e1008704a40b0cc4901c315062e19dc2f686e6a40318148f051ff87660f628cfc335233d47f60828128a3f7196c2e884dea3f31b742e386c6a3ef128c35f51f58d1a4772802c62d200947ce0dc8580a3e30ad440251ef888645fa8f6c31f1f1947ae31686dca3d31a3c40251e7843a09628f2c21d0511478e06980a6a37718248dd4ae78c06182c57344e1888613828f0c35b0b05477e0e782e4a1f30afc87c8ff288170ed4317840aa3bb1b1c20086daa3b743e418c501b8dd21bac33b901aa3b31aac34051d78c2a47563438fa0a2e71a0c8b951d38baa137a8e8c6a10dd1473e046802ea33318ec8cc51cd8c161b1a8e5c33123821baa8e4c32f2361471e19791c585320d028e1c609224947062f68ff29f0f1a7434f8c9a8dfb3e1c37e51bf8276049a8dec1cf0b1146ee3058ac4a12f425c17651b98d3245d28dbc56b0d3a20128dac2bf0629318e3178c62a36708b418b51b1844e3fca8d7c0b50c32087414c8258a35b172436351ab8e12206a83ed07d031146a603e807909b13b960f28ee4984b0ed41d98c24a34f17d412c51a5828204aa8d1c20903e54686333866f20361b9a8cfc63b044e0c4a8cec0730879466e09e8126a3330ccc3765197839e465630b858ea3270cc48bc51918c2a0d9a8c7d10920121dc28c6c3bd22d5462e0b09184a313110422d518784423e228c2c3bd0a0613ea8c1c2bf0d0146063e586b6a2ff1a348af517d8dee1b1a8bdc6030d8d45e61108ff2a2ef071412a51758886457a864c3bd219145ce3519044a2e30d2c1b1516f8d4e18dc372516d865e44ba8b5c619016a0fc28afd11d1f0e137c416915ea2d31f3c3e686f71ef23e128afc5d10dad11de23b836d0b3d41162cf85a50bba18e4822915f03d9459e25186b2a2cb06ac0e8516382c23dda8b0c7ad1049457e0d38588a2bb0d1c1c050eda212103c876882486171b2484a830a8f571e443d5515b888a12a489451598c6e1a9c1d2859ea2af18dc353859ea2ab132c35f51538c0640fa8a8c333213d3ace75b8eb307f238828a7c8250d8d399e22c8e66a29b066c2b1514b90121acc8a4c7a1101939be75d8eb308da39ba8a3c19b0ac9451630a83611f41450e3e28664a2530d6c8945141812a030289fc6f7101d44f624d913b820a44e609f8126a26f16ac35a513584420c622a1d11d0a8544ce144828b044a07c27bec44509523df4898c4770f5e1f023b0c7610e0144be1138f88a25b025406342978e021d8414b512b8b563e6e3028f9aa25340543b85127905a40f43b85125a0121b3a891c60b0d9d44862828564a23f140c1f5511da07a1bdc853511b8de21c5288cc0952109445e04a80c2a22b18ec150c6a10dc90a76150829d00fd444e31d9072a2230ccc887c63b0dd5443622d910b8f5a1f72884c6090d8d441e3548fbca03f182480f90d4a20b039406250bd876a42f47be50ff89661502876c6fb0a81435622283b309bd432627f84f4a17b1f0c3cd8408a14b0ed426f503185520a9c03f501588b640463d487c0a01f00ac0934feb820a049a7eac4b30d65112e24c84970896049a7d6c523088e13d27cdc35b0afd3dce07180c498c7084c3f4482b868e0e123f6c7ed0fc1207e25486b28ee30ecc7be42718ee209c240cc0312191205e36190a4902718bc8084811809643fa405c6c31ee5161e2b8858690131a6c81843138d820c4a403c51b1f3520061948fac8fff011463147fd8ad642f23fac61321a91fce30990ec81d7083c07547f18c3240523f7c327201d1f7e23d8fea8faf0cec7ea457f8ad215fa08ac033022916562b58594838300d40e041bd806a06f20dfc035037d06ee01a81ba86bb00dc1ae40a38062028a052c0310149029e01880a6824701140914121808a0482092c0450249047e022811e8177010c05d40bd808602f205fc043017d079e02381e683d3011c0f441c3806a070a1bac04906e90dde024837686e701241b9437980920de22cbc56b0b2d1e9e40f87a68fa7207c3eb470990561c223d0c82b0fbd00463fa80108e9b1fd43a647118fea1c4238cc7f50e311e1e3fa87a08f0b1fd43c346f390161bca396c80b0e591c8e40587228efb202c3c247698efa1da23acc77d0eb1) (ReplayFast.packedGroup 6 0x4d6608d82db05c61a02049c091012617da9abc485269d4d561fe80bca5f7081497d535387f202f29a8c3450b260dd29a7c14123f909fe1a5836884ef09dc13f85f6a69b11b4090475381d20f7c04980b683d31d4c0f4534b805a07529a4c13101f235ec08f448d891a04240945347820a2a7a7dac387071201dc01380c0837f01dc7da41a183f206840df40038f0a1c140018372a68b03646365343887610d49a0c61107e545761d0915ca67f0e9c1f08362a67b022405d4d3388da34ca04ac095205d4cee06692328f7b110c3de53399a2204dc6a7532d879a035c0534db3825e03cc08f4c538ae6314c1ad8c5918ab16a462a4c538b6616ac1ad8c52973b15c42b98b9997322e742d68b9a9b6336c46d983951b95432e99690cb1ac94cde16892169a3704e409a8d1a9fc717c42b985771fc607c26bbc0df1aed4cd601e803904b54cce0699331810a028a997c5710aee48e25d3c14709b12e8e5d38ba2a65b08040fe8d5a9b630e741cc8db08e9306843a4532b826e35a2994c0d301b633a2004c7210011347e1f4836898f331e468f532785be4c6a992cdcb0a7e375a67cc047008633e26bbc08d018135ae6b58d8703f635da6b5c20303fa35aa991c14d074a1362990c72f024131e62b98d211a32345468986411a2e0fdc2c98c78974f16a45d3531f81a60214051931d8e1a062a98dc5710aee375298cd319196e16cc65e53198b5616b465c4d498afa352298bc13102414c56339867b0ae615d41c1849ca627371c29f8dd2a6231764272530f9b6a11646ed530d8ae215d41b347c78f8e1c02985cddb1b9e14fc6ac530987c20e9c1b2526381d2498a983c0e908694c161d286bea60714745254dd5841a075262ec6d30a163172698cdbd1baa11b4698530181de10ea8dec15f02b600ba7bdc61f0d1a1b62685c6872379001e02280071c3125f62ee85e5051109ce30b8fa080ab0e9426a4007800e012471e827300aa38ec7bd859d0d0e342a02ac97d1c26012471e8055091249c622c8e40a49303b421a497d800e0b8c800459d868e0d9a139c0491c7a01542448e410922391400380471c560df41d183a11f92391c71f8e3b1c4e14e42be84591c26390c80081750d0e158c4be405580aa01ec095405580aa39040248e3d04e604a409d8e1308b2457471d4273800e00ac07e8e130b3a342c343836704e5342e02392711c5516760248e3d1ef609ce22c8e3a80ab012471e800702820e9435e84d4800f011c71580491c7a342c6848007028212241d28129005649e42ce8384800f342468580491c7a001c710813d2492125493c8126800f011c71580491c7a342c6849249091e12543409279035e001c0f8805380f2049a003c0491c7a34246858495091e1a047208273008e38ac003805300aa0d3493882cb05b6384c97fc1910e7a4bf63908114a493011c71580491c7a49242ce834d1a12342c0238e2b027e49c409482c302121a02924c047249238aa973c34f0711492609f81290052166e10481f0869b167435f4273808e38ac0248e3d1a16342429b853f0a7638fc72283a3249212441a68387005600b42cd812900f201cc0f68fd9086a1844327827325cd400609d9000a5f7069c0e852f9858a08ac7c452f78832105458b52f58c2a0d7c2c752f38c32096a978c16523654bbe35092c4a5db03b40778340a5d7039c07783ee9eef05842818f76a5d303848a052e78c9619242fb52e593c214544f350378cfe40da971c5f5045608b440544e7888a139a970c3310fa14b7e2b192dd867e195294cc35b2531457e221851b22bd4b6e155864ea5b31a6436c52d7877a13d296ac20d03b14b4e35590f8a5a300a40ea52cf8b564a222a1c4b30a854b3634b844522bd470e8e190d48caf42b432ac6570bba1952965c61108521932404c56b10113dd609e812889d319fc27484f11eea0c6a964d00909c94b1e363900921494b1619886e68f7b1ef485252c38d8e44fc35952c1856a1a7c384514f8f8a17f48a741bd840206f295fc5290dd9452e310856b0b5a452a95ec13f02554aee3d0881aa573208c3ec8642a56f0cc48e8503789fa0f0c81b52b5888e125a86dc69721b531b63818c6ca567185c12c52b187621012957c5b30d653d362d986b49ccf3d347338f6aa55b148c7fa52ab8a4643223afc0d5052a028c2f9875ea5534a1435951498d6645242ca52a78586040417252a58db2174c18442d58eca1f2c40282d508aa1ada951c6ab0b3d4a86318864ca53f18cc839529d8fd21d128b8d17106c60d1c24b529b8fb61f0a94cc57f07a24a5e3c987dca52b14943725293856a1c22948c79b08094a3e10a8308a51b069c0f6528b839e185c12a47d38fa61fe2944d22b105d4a1e2d9857ea50b1f4c40752839ef21b62940c25d04b20714111802ea4ff0c7c3645025a04a1b5a93ec5931edd49ee2239184a37b185c8de50f98d8a43e293cc109020e1a0293bc3730e3b1e2c38e5275844a07ac31c8284a497050492543f58bba17ac1f743ed87ea178c1f6474381b61d0c20e5273858a08ac18c5271827e082417e526f8bca17d41f8526d85be046a935c5530ca51d46343858e8e8f1e2c39845af8c6e1bb20f3c53f1ed506f60238035034216bc0f387510e8e1bd42da81bca4d301e426b526781de10f2932c07309ad498e1f2843ca4c303a421d525f8a06))) (q (q (ReplayFast.packedGroup 6 0x20120e5c505016a51b40e554758c6e1a9c2d0547389521172a38c0ff023551be1d48362a8db065408c9456a8d70ed427241cb8c3217b492e92f3266a072c7e154698bc617d412d542ba856059aa33c03d0072094aa32c02b02cd477e34391de9fb718447ed51f18d2647c2a31d37f0b1551861d883d8a8bf039c05b545d82da096aa2dc60d0fd151660b682df04a5515e28280b5030941b6310906ca8ab089c18b5453a5c640dc18c545189ee13e433f85f506313e563438f94a89f15ac34e81e527d53b9e1ad8ee7289b110c1d984e4a89717ec2d992870fa61912a24c7090fa93b9e94d858285cf110c2b4835b05cd3a062ee83498bd60faa175c34906d10b9e1d98e811dce139417582e72285511e1d48366a88b1a8c2d05443830a039c8794f958c2a3e847ca858883930724017544186920d8aa1fc68322e616242c683a1068e18541b1543d8d2212a435b543b828e046aa1cc05106fe00ba3fbc0550b3d1e863d087f6a86f445c1415435828204a2a19c5ad199150c622184e4a0df41bc2fa84f8a85f0a14842828c9fdf3fbc54f84a0a85b07442c4542b804e1142a14c44310051ec69719037063511e634f856b06e2166433282e90f6211e27cac1c91f293b4615593dc8edf086415c81e50ebb0bb4137875d0edd3806768823f1c0145de10f9176a84f18e42d051138a4e444aa12c6350536508e309864ea843174c36c541f8c06160281dc67f058640ec27e541d8a02506e1e091bd09ee13e422783c3005d0f0622683c109e950661de80b50c320fcaa0bc34f22ad505615f91349f8710ac7e1411787820f0c8de802f022e05faa09c61304420952944c5b325123deaa08c6a10dcd19c62d58670a81f087430985f6a81b14048b1540b8b664ffa955c447255548e630c92f324720962a04c5dd0cce1b9aa03c5090dc94a1630385b327fe4a148f947598646084c1488f8f04821d6441354058d9a1b62492c42f1249425e34e81e5212e5002a01d27f212a47b2a00c5a90ce14a3e15b831d251d4ffe34986b48b3315ac2cc51db8d8a476a810c5fd20414d660a29358800701240014fe38bbe3f8a8a5c69b22953df63488f7ca01b0ecc806537181a64dc2919c0f924654dce07c9372a7fb1a3426953fb8262062a91ec5cf24793fe60198ff8a7a30ae49e852d98c3e4b629eac3a727a949961079264a6a703449a9535581a24d529a8c39926a14d36099934ca66f07e499b53f982624c7a921c0cb248545563519154a26f1a3c89b41a58ade06929f6c3a909a94d960a093eca6c3052c9b040af877e02ba9adc20d26b504ee09d9364a4931564924521783f2485a943c5fb250d49b60a2926c9013189c40452a18c1e4a8290ac20b2429488606892209c3b037470e51bb8bfa46ea573c5fd15cd1ffe09787fe8fbf0d2c3ef528d840a4a32003c043000d16761d0859ca7ef0ea498645af8d4e16ba8cbc687232d17a62f085e89fff069c7ff4ffd87423ff27f3c03d1fcd4f4610a83290611408681092d8a1470b0c9e850a1a06a42840ac8318902f02d42b883bd102e0fcc2fb815b02be0d7c85153f58536479a9f9c779104e1b2a97ac6a120e9088e34381cf0fe24bd4111821f005e0b0c08b82e4a7e34dfc2cf431386620c4a91dc5c70b9a48ea857c20f215d4fbe10581d0a7db122c09453eb90061dac17646f58736037437a53e9875613529f3c3a3070d4f9602281330e0547560e891d503a54f8e3418588850308a41408098a7c3039488b53df898612629eec6130ca14f6e07191408e1b1c3408153d984ce4cf29ebc5dd0bda09529eac03f01d20f8c03f802106c94f4e35284a0a73f03a49cf409d813a026c2fb53d1858200ba9e7c4810a594f3630885f69017202c9e5c163005d4f2630483b307a14f1e35490c6a3071b148c153c5a26a3f849e1c15d02b240ba408c27701c620429e0c3b107a14efe25986b70cb6116a9dec5750ae619ec339849727770e8c1c153b994c6295428b8a6ea76f1b0431d86e50ce617da932c20d04a53e7e90f80f91f3d0a2e03b926485070a2c2f68282a76b18ec31b8b2aa76715ac30e87eaa763292c2938a46a75f13e427d84470a654eb68c883f0a757208c3ed8582a3fb038488b448d891a47f427d53a9888e14a427a50a9854642a29d3c69b0952452a9d2c5fd24fd02be0578223013d4e8e3188650a7431c143dc84bea73f0f8c05b524f821a493a9cec08301960292124c2490bed4e6e1a29374a73300dc1ca8704a46702240668131246649142869372a63b4c740525397874a01fa9a9c08926a54d7601880db02624d729cac6bb0d7a04029c9c63d08654e2e015938aa7230394061538f878e0d8a9c6c08501ae35a49bc425d8aaa052c26c425384a6179412e538b89120e02091c12327131d1c1bb4f9f9f3e047a9c3c1f12006167a9c2c3a307014e0e0e8827303a94dae9b58114a7030384061537f868e0e841b1537d87c610d29bdc3a909a14de606b83cd01494dde04280a4a6eb0e3c1b95373826235ec090537187fa490a9b7c083019602f29b6c60f0c9d4dae390873d03114da61d28380a6cf1cf40c9536581fa04a29b1c88d111201fa9b0c3ab0ab2135a9afc015003a01fa164c1ab05910b86009801b00fd0b6617082d90d0100262f98008a6bb011483e5249875649222ccc8030fc216629adc2d903a9) (ReplayFast.packedGroup 6 0x203c5f1955f1e9a2f9a988d311062153e660782b917b953ae84e9571105e173c4024991aafa20144c8882122f6442465d82231891363ea758693181e329c9548add29f22e2c18f923d1b1e52aaa7cc613055653e4363882310361f6c3c88f790db217443168b39235e087461b928b22063282a7cc96912d6182430194f9186d53ae15c950a9b57110c7dc831f172a17f43638821103647a482e95851725260e2218c150bfa1b1c410881b100a47a482e85d5182653ac26f498188864aa4a8e85fd0d8e208440d880523d241742b48dab2b0a141c65b8ae11302260c111551d88862b8c4c38821103647a482e95851979261e4c2898722f6442465c822318893196ac48693181e328c2fe8c6517160c7c93f8d8f2a3931969548add194617f44b4896b0d8e208c41087db0f96562c4028c6508a632841118c370a0e10cc79944538b66114aac5cdab2b16141a954c2150642550484a8308a50f16cc9549286ab1725a44b585691b1e3284190822315b9562615c8a28ab0f2fac346915f178d561622185af0a1242945255583842a516e1d8945aab034d1c250557f83ca52a2abec803100a20b44109226aaf71f2ca1e55799f1e55de949881aaaeb1a3483c55738cca128c3d6845ca1b7187c86d55718dae545641795151059536622094d8a97f1c243d294bea0ef0a8c83b54cf8c0a533aa58cc8d296232daab7c8050f82137a808c45d2022137aab6c5b30ad21a34418882f0fb61f2c2298804aad718148f081b32ad34f5c327544b86b60a44a255567a02e51aaab2c62f07621faaab1c7c327670ed49d955618a5a1ba2aafc2ab068155761518282aab722b409255598866104479a55578bda096296bc50325ad55563078fa0aaa753444175227a44e1b1aaa8d1811041553e2548f38aa9b0d7c1a8554b89721ada1e1c15f078613f2aa4c61304b154e6155861321560874a9c55478bda417a414c321042a182c4145545a2ba455a23bc691095211043d78476aa5b29d42fe86c72a5a29d2aa1c5032831550619091229f1b0c7c7c64f7d86e23df2a9fc2b7235649faa9ed00909c154eea1e9497191d54b641087cb292e29ca81bc17f030a023c0b34b7f95ce1b1a5bbcb7f16ed238e4718b77172e40dc9d3c6092a5931060b09134984730b46228c23274e310a3d3cc2d1882311425487a6aa7348fc12c5537a75217aca7d55358bd654aa5bfcb9508222dfaa99c529253d54c63548680aa5f2b04572860923e90726a7481c8aa5b14248ee552b888e14a427e55298bea13eaa93c03d00760b92a92c6af099e3c5c78a84a91922104462f52bf8d524afaa91c62d2809548633b86ecaa3f2094884551da95620829f8c63127e1546e35591daa7e34fc47d05519a9fe1dc2732ce651ed211647a555178a364392a8ac805207a474aa89c51922e9544631686d8a6074c0c52c53f38c5a4fca941d28310354a9636186351fb910e621c90a4a47b1dd441792a48baf175c91e53f38c562ca27c6d3f31f19543e53c8a650a36292a833c63520cd542e6078c192a16146c600550d9e4a3c7c22c8e5aaa17303c8f78c18a81f18d4a07550987521362224c49b093211241c15507931a25a44a295058d1a457a04ec09d02cd540e0b091b4aa031aa429486e8a9ff14248b742d585aa2082a7ec4a915a953ee2949072a9f3088c65054f78536087482f53c5857e08849e287f1038a4282a7ac3a706d553ce0508252a9e31b1c8bd860918814166221903d0dee416427254efa872167a897d46907e50cd619a912ea5271a4c94947a78b6617ec35c8815101e1f6c3d3858108ba06cc08882e4a9db0ea41b554eb8a1216baa74c03f007a163a0e4c1c90b11539e28690e4a9cb1ea43e586b70cb652fa894c4432251113e2279184a8e71104a3954e3834e095aa70c4ff29bf0ef41f854dd828a046a121c243104548be1de922ea9b715ac31383b50fd147a62b591e8a9b312a4a5fd4bf08b551ee0e7875128f6477aa6bc7a90ad23e6c1ad88050d62116a3b4c769104d40ee81d94d58bde1a02a5ac2b92969534e1cf93a0a0770b0481d54d1888251daa5ac4412969533e0d991e0a99b130c352922ca99701ec21b54c98a2e4392a13c1eb284d531e2be835c82fb00e401d817ca98b0e7463654c3857e0c62a60c35b278152fe1a98fa0a97b2ba42d48aeaa977053ca3554b98d46167aa46c35b291952de1d887e8a76718bc3f44307a0ba17f4a3583b5060e4eca799c4111e6552d634f8fb888a71acc22992868b4f013c02885a6a96717d412b54b18b5a51e2912c693244952bea5588210d9551ae221946aa9571a4ca5554ad87660f5aa55c2b505a952a630e85ad0d1e165aa53cb671a16300aa52c6170b15528e28081612559528620d80d30c8e17441eb54518a020584a28549f921a062a98ec08501a64c72a4ec6151f41526e07a8114a5ff03d409a92fea93300cc01b8460a92f16b434786b4a92b18542c554938a421d543ce54918c421912a3bc56b28ed523e20893c0a217442c2c1548d88c247fc088948b814205eaa44c35b0ad20ecc2ff87db0f221fa47cd863f07a1521e3439144a52f4a5c8ff548588b61eb433254838ad6189c3f45481888e1a02a3fc35f1f4151f61ad9286a8f70d4c0888460a8f31a4440f42438eae090a3e9c6210b6617ec1ad8411250e1f4c32154778d36)) (q (ReplayFast.packedGroup 6 0x2d065a18b41190f188c56e8ca1052216cc8144c6f96822ce25a1cca3168354f45bf499180e60ac24c2c2ab20c125ee1918f8f1b3655da471c6ab1681014e0298a7891c315a48d5917a914b4424804944c80a7014c47184db114a141c5a18f3a914b238c6378053190e229418392f90d2632e4648866f058e3e9c18b822d181d22964718c6f00a61a4c1838c9113223e9c47088a5130a4a144bd4c878c22014c26d950711c61a4c18392f9132232e4648866f058e0c5ca3f822d10da00ba4c8d2f90886136c8ba851919720acc33b82c719220c5c2f6822d132215a42b58c8729de32da4c8d57d100a0cb4410899099730c54648c14f18bd238e63780530886136c349830725f241a48b6814f02ba056433782b311c632142838ddf100a1f04647d44d147532168d78c0e91c70c1c8b682b318de014c26d8c8f235e238c183916d0cfa4be411382a30c6a3e646424c8f888653c4411882114e228ec3ed94d6990b089c36286112a0e42848334c6f80a60c1c15f8315029e47243498c5fa0b2279c4168c6482c70b1c0b18314981f1854a74942d28fe019c0174b43865a279a471ca7514e2273494289fe80a72d0c532830725f2540c0b08317062a41a42f285ed0bea19bc33b867f1f42462c9bf859f05660c1c7d3869300a62e5c5728cc11f1e0c8c2b582d480a719fc27e8509060e0b1c33b866f1f4e1a4c471805318bd2d0e532830702c20c5433f8693181e29e25a0c6310c1e167c862928d28c52cd69058820914f229c7ca4991a2f62d02471c66f29d20acc1838fa70d26238c59a832d18ca26446374b35966a2d0c220856b17cd238e57b832d11c531bea97882f064652aa632c32d2a21317e9f986d680a73e849bf8447105e53942518589093a014c0e84c0f82c2462c18b90690bea4fcc27e85090dae20b437b94f098170aaca094c0182c254a418b4be7895252fa5f1cfa126fe411240fc69317c616cca3e881f18592f9622391d88baf0ca415c868d247a175ca554be3997231148958cbc97bb55b47bd4bd583ca1dd43b682ec978f0aacab54bbb8886110464249878c56292a482c5ad18c9127e3c19374860f127c5148987120a2eec5ee8bd517ce17f4363881b20ba56145f28307178d2f565ee87d1213e4f1c2848be517aa2f1c1da8f7c831f00440c74bbb893e28a45dd8905130e0ae45328a75088617f43638821103646dc82e958514e52eee48289870fa22d869e3852c9553208440d880520ba474a482c987120a561c5ee418f8e8206360c68057031d261e50a8aa9130e2d825cac8210f9654ec6484b6185722d8452c8ad514ea2e162fe86c696c31f4484f850914e62964525844108f3189c23c4aa9930e2d845ea8beb06562c14554881b1ef240b45e34aa9aa82442455491af17752d864c3832919260ca41938b4915aa2b86aa0910915ca46bc6244ad5aaf620824c3d501142a24161948a78900314a42d74665a2fa203a24fca290cca2b5460586c30d5e127c2678c0110023ce42548c911302324a400c9050c62260c40049059802200415586af099e36bc79c8ae109522cd48d18ee5191d200635784cf255253f479c449f95aa302c4828693093e200478e831f16c226045ca8c6f130e18ac9414b61998a31cc79d85032ab23122400c49f25522b8c4c08ae4893f1a4c6d7849f0c6220044c1c61325b520069548800893f4aa46d784470d86127c155955f1df22b840cb91a3018a23a44f3490595aa302c481890517d61a349548aa91e3a0c7c5b0898317ce4a247bd8be3105a088c37b91091775260e56a8beb18164aa45548f1d063e2d846d784470d86260caaf8f3b17ca05dc35582d90fe92b5660586af2a02133c84f8f3925522e14254863315aa0aac76895391df2441459a91a311d12b2e10c956490032b94400910910363de436c862b1595200622386c315ca2b0456591851fb618ac0a7821110012b8631a940f043a495c7e48284893f2b94570849f0d862b9445388a515c22b04312904b230a20b40a7815f02b63e4440087ef205e084454886351fb52e1695489cd2a5a16bc31b86a70a1214a46078503086629d42fe86c7104620843ed8477185a5494a3e831f191a342c5c24c0f8d5e16bc29484cf1e6e303c2548433192230b47998c5e98cb1f2c9ff4c13a2121104a3b8820981f5514a0c49838d1a260c8268b61063e48ea605c6630566197415c82b716c2302ca808beb1e3a0c845548c0f17ce4a247bd8be3105e185c3d4947a981f0ae478e83031d2e0c84554955f02d63cea605c2b918031abc267954f17a9260e82689830c122eea4c1c9051206412c418882d0fb61bdcaa08aa9016a088c3fa8be3036616aca0f4665a9f2542c3498665181e110c4c18c191b5a55f24c1c4430d26427c60991e90f82260c9e38c0b299230024c8c6af099e15ac6d484a9191d19966d6950b0d2653e4954866518ca110c7dc957d063e26345cb899115c93196332950b194e363c65189818c3e4082332d4f9255236b4a85869318ca110c33288050f8a208485385090fa226046d54c65aa162b7463295718c260aaca8ec6330c9d542ea7c8bb117ba110c48289031b5a3cec954850715523c7418f8b6104462f8c8bd8821100a47a43468be5213e2faaa7cd58929f22ec415b8b61120a240c32e8f3b1e3a141c190830315523a5c82c822302d6) (q (ReplayFast.packedGroup 6 0xdf6355863106fa167a61bc505185f10a42b04c2386523dec41686f722120ae49548bdd184630e46858abe985b0ca44c04c2390ce21a45338223139530562eb8a04981f15a41ad948497cb2af46858c2e972f187c3158a50822f178c2fa93350bd60a6492b8f99038a045a5c8c36d08092e2e2b782bb0e112dfe11092b296731aac24d4ac1a35e0cda181c6f720b20c0c3654a9180a62852471d53529f5072634381c8918f48eca0248c588862d822e9c81b0ba63ebc809486b84322d0a26ec57317c9113e31c92a285cf10048bd405385ce014c1988a79089e0b9c029832f0d260c94648844316c21374159913489bb110c62f917516c213744e6866120a6279a227c8c510d6014c173833114f20b9c029832f06621a4c1928981089d231602982e7065e0cc4349886b15220b9c029832f06621a4c1928ac1118a32ec6248b49221220843b687cb11c6183c02982e702c2530c19c834a918b0b9c029832f118a1a4c19288c695830b9c0b08053065e0cc45608c4922f6208c3ed912b240233040d9863116722e5c0dc8c0b15c92ce6a6185e50672193a560c69300a60c9446288c6952330dc6538a911671238e5cb82b505da50f40f28c9311c63302463cb610882231c632882f105a1db437b82ed29e244240f28c2d11c6310a463cb1b0c124b948ee48c582c21a4c02983250566310418c88c518ca20b437b91cd22122b02462c8c7118a2c6c9d392e28f4f00743d3486b85ce2994435886d1eed063e2b6856f031e35425a1cfc106110c1e318936c85cf2d0c5c5844316fe28a415c8053060e1a4c1929225063e0b9c5c8850714ea2eee2fe86c7172b20845c9cddf10092e4619988e114e20f1c05a8b91051e0cf415480c514ea17f4363882310422aa43ec88050b9e355c6838cf126e2191a5c8c0b504a6073c4ff4b8b860e29925bfc05316860c94319898305cd2d86abe85c90b9e4a0c3634b43860e29e43498a652a1e45d25a0c35b250d261e0ed82ec889f33145a28a9118890c1e1838053064a261c227833314520ae453a85fd1686342c5a04b438d26114c5384b4193ce500c4ff44538bfa1b1c470882310421f6c3e5845295c3442485c947c902f551c40b444f930e0c1c0298325066e08748d78299089e2d046628c4915c2208c3ed947d19764a2c5cb843318e60c7c2088f22968329d402983251301113e60c8981182904b60969057089d2a46884840118c90c1e18389870c260aac5a0951d00a60c945488c93172e306418f94b495232a445144b41aa66261c1558613060e014c19b821d04aa06cc51482b915222b845cb8821063e2b763b282d2952327fc2ebc31f0bad261e029832505cf28a417389cc92f71a1c5f343078d26014c1928a2905724aa44e688a71476442440d8f79060e296422088e11a1629c2183c325060e261c36c4307860e54cc155861318320cdc6248ae1043a342c411825519761f6ca6743078a060c1a453c2ab0c26417c1a5c5ed0c9d0c1e1de94f727520cda173c2b92551014e0298a1482331774453405380a60c1c08c91870cee431c17385af2a590b9e183811922f2014c8c3867705ce4be41638fa702ba0d2c18391870cee431ca9648a7a4ba0fcc1d3843a8f4f019408d434b8c6e14b435794ef04ff01bc03682fc82330c1c08c88a7062e17b402983150cee1bb428482b3069609fc34991bb0d8e1e9c40fc44315510466183805305ce0d2c283827f0232418c8348509029e46ec3638821103641742708b8b15ba25ec191865f29550d2e08c8307103e0d2c45392f9062e0c54116866f058e303a453c14f04fe046402987a7088641643f088a714ea17f436388211036417427094310a1217542d791f12afe2e4a453c44315ee2a447c795791036175482e94308f4f0b9c532434b903e0b9c13f8119060e014c349834b062e0c542f682b30cee31bc376850908862aa45bf434b829e014c3d385090b5e2dfc411882110361f943e5905d0696110ca1885d523e22bdc5c9867117210d2e1a58ca2903f0b9c13f8119060e4be4029833520c641a433782c70a12053c0ae8c850f4f2d0c5bf882110361f2c82e84e10697502c65042e784fe0c1c0298161062e0c542f285ed0cde19fc95f918b05ce3e848ae915718462e5488442e780a60c1c0b083150cee0c5c2f686ed0a1219fc8c592bf04fe53c453a882310421f6c3e582e7103e52c2173c7cb08ee502c646427f860e014c97093c7240a05842964119860e46d40a78b61023209fc8dd86c710364174647427f860e540c532411982320c1ca8191b5029e2d045b082bf2a4e05647f9822d00a609fc18382bf00a60b9c7e988a7172a4732173c45100423e5213fc2bf2a4e1aa443690f882330c1ca8191b5029e2d045b0815925f2321c0b7816d0232049c1a58307029e2d0415f91c91776110c82c89e70fc209fc45287a684ff0c1c15f95271fe608b42f885ed23924be402986a929de460c87c81f504fe0b9c4bf4bbb994632dc59c434b860e4be40a78b41190e04447f985f50be21794029926f07e60e9c1a983670696460c3548bba9973083c7f44bbb97762dfc8b08460990f3e9417881d2972b2084abd8b9498df328c6438b3896c30c1ca81805316c24b82173c2e70ce2310a5a0c3071fe617b48e480530cce1a1c86386ed0a122d046374cb78c462b74650944b186d) (ReplayFast.packedGroup 6 0x208c3c88fa106a6071c56947ef972a28222b7c0530d2636a40ef8a4500a612cc13c844703be140c7ce92d7029e14242b789d7042a0c84aa090951efd15be2818231231a10342a087cf1f221bdc3f7917b0add22360ef8b9516f5222603984348fa716ac8e941c7881e4f0208bc11700a612cc34991811975045e13c92ab0a46111c0ef83c30a023eb47fa83c10bea17ac65d8117064a0c9c444888d148a27c48de9109285e20840f58905150d045e13c92ab0a023eb42918ff5029e32ec0ad83c10336111c1e181df0572045c2fe92a906160c7c5c18b7b11e623c455087d3221246f45cf882318ce071a0e4c073086d071e0e39256822f178c13c81df05724aa40e481df0d260ae42298c5b022e206c7d787ee8393342c45a81c8822f2d4408b8ae89977077c5454c678fb232ea61dd09517752bee31084150c8515b630e864285df0c9c57d4279857215b435482ef214e18cc893805309662e54863832506664a7c954850923e2482c2838f690902455c61d81e523b23bc430782790c9d30ee61d90ed18cd482e8938053253e14243198611210645ec90589cb055602d412981cf13f9482eab88adea10712cc41286fb210615028f8d571151d476653386930b563f5440a87db0fca3e6c3388b18a14f1a4c8538053096647648c0c5fd230147a60449244a3b315b41778a6aa3a744fc7ea50d7a2f64aec33850a78ada0bbc293916f14d617f436388210f9629a4611c5ad27fd0bbe22182ef224e014c259929f0a12435c2ea84df0f821dd63e58f3a8ed7203c79d42ef88861a4c15c82ef00a612cc5ca91ab11c2201438488210f4a1b1c8e6845b0bfa0d4c53e8a05232e274a177c69308860ae447086a90a4e066c8b786e9064a4aa4912831f05de15ac53d89d11a16280a177c53708860ae4a1488050e121dac3ba87c110421e9417793110d8e4424a4c814f02a605442fe8c230a0a29025cac693063e486c35b456d972a4764349856d23a515be6288ae9235e2d422b6c5370886077c85385c90baa15b42b786c71042206c3d4905d293250c40a981510336355c0c6873b11161bba853c69308860ae447081df100a1f0441090a70d9644248e68509063e066c61b8b7b18a2342c56451dd87a210342b151d983be29ba5cac1df14de1a4c5ca91d380a612cc86b91ab8b924606aa886c6a1af0ae434984b321ad45f68d58ccaa1af50a440786b6972b110c0ef869305722e542828c5b1042206c3d4880520ba2e2ca4c85d52862054c0a890d71b451bc629b86f0a1af15b40ef850518b620843b685370d260ae418082ef0de61cfc0c6819b1aad2eee15c90d6861f3ebc1874b95972a0ae4221869323012e5622181df0d260ae45dd8b9518b52eee8be844303be1a4c15c831f06422eec8d54c5b8d8e44242fe8c5a831f0bbc0c751ab936a26c45d4822315d946066cd870910361b2a8bec2b90d26077c540844311c145e6ac18744a24f149c94f50f981e6483286cc219061141b62ff906ca18b158c354849907461122831c21f03d9414e1a383648df3105437c5013882a191a7f4d48b07ad3f76315945a9f2b1b0c2b986391fb93df620792b09e771a4c35b41df8d260ca474b8c8f03bd3cce8b485409d2f203c40686f71ef2489a6d6c31f13ed36ae20685409b5344246c7c8210f96323a683c515149933c636c8cc5a30220ba65ec31f14010bbe023804505dd1bc62b7856d0de21cf40c68d5699770a3c8364cb78c562c9a651c609296d077e0ef83290d260ae446241df85fe077a650c5eb07e5324e0508faa992318b410c87e8991f12cc35b4c8d8572143c22194ea990f14542a04c8588322dc2639c51520b531be06c907c98cb10642a04c5f89aa0d26308842907520d249654c49a24e1b7a611c17f031e157c08895728873226c28d8438982b48fc1438ffb060e3f225b9c2f312492b0610e825495330e7c38148c78852308a450c515082a150244dc62b0a361b7a2ebc62b0a3a1b7a2e9c2b9065248ec36485d3118d077e0ef8a9111420ae419492a90bae1b4c35785010336226c4c08c1518923114284909d105e20b43e586f72212066c1a0943d15322b045b9489b8336140434986af11360bcc1788c450a12436484e882f105a1f2c37b943d0d6e44242518565085224bc492489b8a020ca444d83391e75226e357819b0a020ae419492a90da61a4c1a082f305e2311419b850921b24274417882d0f961bdca1e86b72212128c2b28c5f235e226c7e14c5f85720ca49548c3317ba2f92450c19b0a460ca415c86930a024ab42af814f09461adc407880d1f223de44504c49855a0aac28082fd00da05340a285650852510a622cb8d029a157a621c5e30bd6193a616c07500e60bf2611c61120ed2e362af93e90ac10936123824d0bed2df616f818496eb0cdc1a048a1a8420c4237ac6450c861bd435941df944e1a4c54882b90652077c2eb92a9153622846168b8c914703fca1d48a185562df431586d9105a1bdc8848b75113b10a432a475d8c62168a0efcc2314d62a44622819b05720ca495486d30d260cdc17982f11d620d04aaf8c43051e228c44e889f11422a3c35b89250c5a086425b84b91e6a1d7406d81df18d9311615c8329255218d415182f305e2430432a85e50c2610bc2188f99113e01fa621c329101e203437b8f7922121b6c2848c371471))))) (q (q (q (ReplayFast.packedGroup 6 0x4a163438a80a50748341ff825f066d48960e5809ca3971a3c462904b06070c0c4164f71983e3044346922487ff1a1c33383ff0dce0cc490d461b97be014c60843ff8bda0ffc3718ff30d0e486a1ffc6870c66186c90691cb17de2fb42fe86c710461f942b5868f0b5a3dc48c6902903ca09845e487e907fe165292bc3311fe617b4376523d8cde19b40b083190bea13f23bac505016a1dd291dc6332529223633686670a4a223494a52278c761b9a912d1750a36300a906d20d0d0e472490dca2b00a6285a906c68713d1482e3088613158547ce1518650a3e31a1c28a91c91806077c5e451dd8d0e29ea5f6cbed23b3014c51651d3890a133a8d5c68f0bfa16b49614bef983a014c5f7518d8bfa52a495d86c6a3030384060517d866246828a3d0c9147d2fee5fd805317792fc65f88053183d431631086231661090eaa083210485429e1558654a0cf08dc1ec47c78c661a8483345c38f8e170a84dc7712536480284ac3a50709424e1559548a0e70a5c10186b4a0cf183c9b68ec90b0e426c3264ff987f23a1a7fad23f1c6d3f6e289869720f13dfe20a85fd0a8220743634ed18a2e407a6ecc68d0dad374628791749b530ad44014d9b8dba44744164d5789864312696c3bd2a5519962fe866528f11d260fc87489977020c05d4cad8256049c3529278993f1af423f8680993703349fd890d267932667868c8b9cb2116477f4c5f9f360d6c94b4c5b894611648ee4c51823605ea008c0110e72055256ecf8f064606e456e8820986b1f14a8f4c338a2e470a2b7c6110add2f9e1d987e897cb1b148334bd58732531a5cac6c31fb52e3e06793d89713143c9664b878c1e4e8a2ebc6970bad137636184dc96e7148ca6646078c0e47ca5a0c1ab26b52b0614c8ac095b718443274ad78b56332a569c60518cd2af615c8bd51775261e29285dd0bc625ee94a867509e9257e29390728e0f46dc383495b8ca60bc45b9488d8a021fbe2f584f48f570eac21a45c988862aa436785c90b9655ba04ec19b0a0a02d430c9457030203fc04e477588524974965456f8852194a08ec19b08520bcc62f8564822f149496b40538ade11043ba811713f615bc220811d022e1a4c35787ab0fde014c26784b31ed23c9428183212aa244248bd8be48fdf1494280819b1889072603d81c88f5715bc2208443022e295a3bac56f0cbe0c7ca57476baaa24422378c6c70eea20822eac6331da115be349856f23561dac2b7c6930572238408e8117096612a454885d50ade377c378860f0c66193c32683390a921f42378c11714b515be15c8693022e047425484b3152217542e486c710421ea4a4c881b20ba15ac25c84b70336377c6ab85050a021bc436388210f961db408e869305721ad42df856f0c6e1a9c84f85a1064a261a2b7c6c710461f643c881171862256c2b746f1993630cca8c8c888bab2384402882122121b2c8e686c7063e17e42fe85d50c664b2c32782ab1579175664b896112be30cc56b8223170d054e2d685ab173504760ef811702a60472096c7ab07b10476349812d23561a4c0ef8117023a175415c88e1025a2e543788805104244243638c51111a17e44bd46f1986a32645c491090c1e1a1ca728820825b12a409645d5823a184408b81df0d261abc15c8151025a1bc429b84cf0fde2e542ea85031ba22f9c3438a088bab2e540ef876b0b921754363882110361ea482e94d921262b4a3b5c6930572200c3b547ef83be1a4c15c88e115011bc608b86af152214147b48349031f053426a4151894612cc54884290a0a451a08ec1df022e05442208c9f0fa6047402984b30d5e133c349818f186a2d0464c8b9517123c94685832115b5063e2818f6882a31abc08b811d099e014c0ef869305720544402882111c21fbc62d41518966376208ec151022e077c08e8c5b1042054c280869305722e4a096c11703be298a08ec19b02a2140429b811703be04b408e81538882298a08ec11703be1a4c15c88e10fde20843d488051aa234b40988a63031a12a4a39811d0e7a2e5497e415183be045c3e9818f18b620843e58151287a322a0a8c2b90d26077c62d8821100a17543d49499103641740cd8537286205442549473172a3fe46ab415183be316c40d905d0baa50c40a881530336045c4b386f0831f1a4c15c81df022e1f4c47087ef10421ea40c78c8b195a12a430a8b9529b22b4e3438b8e831f0ae434981df11c21fbc41088050baa1ea4a4c881b20ba1db4282819b0a6e50c46cd815302a20c040c747ef8d8e1b2c8e685fd063e45f23e9c4430882322a2b7d07d268a528213cc5051bbd045e13c81172a6615ba3a9c7d322f515be2b7805309661a4c8c0856f00a6045c13c85290d5246643a9832713d91d4e2598b95140a0ae4954875314fa342c4e947538d26363c8bd456f822e09e4a7d85eb0a024ea2175c5b315f5045e08b82eb04f2148c0cd85010abe128c3f742eb80a612cc3f74117822e09e40ef86af05720bac307856f00a612cc68582f30ea62b4c9548327218227c23a9c503290e13647b4456f8c1e1a1c223852303361404685856109ea1d4c5be858885d7045c13c81df0ade111c29192ab033614042b0855f09ea10bc21884c505e20bac4d08f4b06b62912633c35b038d1fbe0ef87ee902f519c3618503102d2b4e08b860f0d0e077c56491090c12) (ReplayFast.packedGroup 6 0x2d1e4c583ff0d0a1424287923d14d92c764f7904f14392a4e15593dd0fea103405083da931731fc58e49898cda46121ffc68507fe31fc54647758642174a1ffca930d0a2fb41ff877518e21a145f68a9307fe1dd4315898917d21a6436f832d06522d1c8e48c1693131a145f68a9307fe1dd433685090a364b5c652477597f626242eb83c70d0a31ac27a88c70c56027430185690d0a066c61b85090dbe1a644c58aaf16121dd4872498b8d0a2f824c4ccb31312262a659c4f5023b13fc95586850239262e27a8685118e2cfc1968be09313454c04e47758426558a1ffca9307fe1dd427a43ff8d0a26244c58a93013a180c1ff8ca5207e31c2549c09d19662a4a815c66d0cd619a4333861305560b64ab44cb3996640ac04e860306b61f6c90085691ee22fea815c09d09ea1f6c5e3868513a93dc63c883b120ce3f725e3c613178d3cce2ec906698ff13d433390c7064a31fc31994fb1ee21a145308a1d296a0c84ab889d498ff3ccc63f4f7189ea199c6838caa9e672fec04e860309ea199c83a850917dd3b9610c93b29d2f45ec41087a910461e44221835b231e4f2429c845a92b7184c155895a9b1f44948724d078662431a664c4292241330e34c86de997f110c1ad8460995f0d6c94b920098b3140461ec19b0ac113d627a8c3c8f1b16a454244f597f61e3462c85150a121a143368caf09ea32fc2808cc2997f19b404e879525ae32ce3428a42995f1a141de8a43013a1a143ca8a8898b302748bd878d18b2187c40d8f790dae1a646544cab8d0a28c2654c6851439323633586690cca489261ecc3d18ff1a145364c6b94c24aac52147958bf60d6c3ca910897db20b437b8bec98b31a145444c478d323232620c6972a2530f63c6809d0c0640fc5fd4c398d3210e260dc61f0db91e363c68bfb8d0a294a3c6c78d163a1a145448bfb14da1a1c342866d022e29dc04e860322f6208c3ec8afb0b522a148ab859d0c6e105431086470cce306c4f782912a86275260dc33323324afc284881d14c12fee3428b1d0cce2fec7de89ee97f71a1404e8603158645ec109821910362754518905d297650525f7c443258d2f7e281852c903b1054363881d1f452e4607784368f2b40aca47478d97de2c7404e86870d0a1e348bd88230f221f6c29b86030866290c1ad84191f36319c7a385a90b3a455c63d478d97de02743018b1d0d0a2f7c623835b18e2523c310841107621e3c3c687810f2a3e6c2d48b91197d2f7e58e8bef17be0274301868517f631ac61e862108220ec41ad93c10f1e1e343c087951f3616a46578b91a2de455c2848b9097f7223458e4bef97be02743018b1d0d0a31646598bed10461e4463f8c67111a330a5f6d17b01392f7e3428a89088602743018685110621fc521835b114a45ec41188210fb61e44a4487a924023e6c9e491ff0116118422d85b70b6a106c11b932b01452c763428a8c87ff02d4336866b0cd2199caa1925f074e0b6417983fe95bf42ec7cd456d8b5215b2561c56927662a4e411917a92df03d409a936a9213110ca46409d813a1a1c3428a7e8c371a642e943ffa062094a181c333218d02763438ac3013a2a4425983030bfa1b1c41286fb11422932181c61b15861a3404e8a911ba212cc343896f221247341818b3b163a2a4c92f83ff081a3cca181cac3013a2a444b786c70bf20c0c343861b121218c48f8868d096645a42a0840d23e525be561868d013a25b66c78a9092132d348e48bee8d6f3a5c35b461b958618b404e8a9109661a3430d8cc50dad186e561809d15221a1c683409d95861a1c04e881b1ef248348278a16813b442418186870cce0274484861b0d0e28ac3439541139d242651e922f2a8610942ce83670042072c2cf409d8c362b0c3468687013a2f7c608954115bd027630d8ac322121a3434389090d0e25bc61c81cb0cd619a404e461b9586442434686870cde186c620890912da25bc61c86658c32199230dc687158644243468bdf239a186c56f4bdfa2be47345664bbd864a3fca5b0c14f11492b0e343921b22fa4a12188c4b31042206c3e58faf0622197435b4909a2be2932332c1cb2789186e337866d1585127e192950287ff19b428492d714790ee628492d683c318a4347856b088617f42d6918d23561b1c8148665008e078425c8823104209843f287d927661fa43d487cb0b2a190c1dc9499093e1bd2181d20d0d0e0c0c30d832507fe1a3431686d9105a1bdc4849059239a053ca0a89ce92130ffc906862d0d1a186c19286d9105a1bdc88483030d0e2d844838909177a3ddc5ef4b6187fe4834316868d0c360c9436c882d0dee442441887e506061a1c5f6957f16c231346558999132e3dda5f6c9951326312c7bb8ca896c30ffc906862d0d1a186c19286d9105a1bdc8e683ff241a18b4346861b064a1b6441686f722120c0c343866f0cda2d84561cc4123162b0a5b0cc39130a2b7a1ffc3ff2509186e1ff86871502483412f830325f207d48ee861b0d0e285a181c68717da0c0c3438a2a8c370cb477243038d0e0c0c1ff8bf086074834029868f06064a0c343832b209620bc41687cb0dee4424aa0861b1557323c548461b8336241c4848aab17f60d04153946d1f86497a181c6870c360ffc3438f710d0e48341ff830317e20cac8e543038886332460d868d0c5a0cac5b083030db1)) (q (ReplayFast.packedGroup 6 0x180c911917a8d0b180c5f7415182a217d430880fb075e0274301849722f610a441187db182e15fa0a8c2e314aa02741d782e302a219bc537917b076a206c82e9431029e0c642ddca3300a6287a0a8c66b01f60ebc04e8b950c62054424bcbfb092d054607d82e3075e027495585b906a6180c2bf87db102a51e464e868f02a21aca2dcc61108520ee61de84ff07d508de6478f9a823b208488440fb85c60b2c04e83af0772047435b821b0c0616ec2dc856908860d6c88488a51046208440d87db0f221ea482e920129ae4f248ff8cbf08b652643b880fb01ae021409b8685022a1c94388895501460fec11b945a8d6f16ec2d585b90596315c4d689a90d0b0d6c22186032212229441188210fb61e443d494d7279247fc65f845b01f6035c09b90fc8773047404e8603075e16ac17183b918ae1a1466086c710461e446338c7c8d0b02741d785ab05c60ee463e809d075e16ac171811d0772315c35b8cb087730ee434287c985c629ba342c685023a086c17183af0d6e301c0298bd08773047410d83af013a180c54886c710421f2c1ad87a9277d04761dc811d05c629bc04e860305c60ebc54886c710364174a738a5487730ee45f083af013a16cc17189b1136a1f245768bf500a6199461047c985c60ebc04e85b30f922d64109898893170ed4ab3498985c60ebc04e85b30f922d6408e8cb50c062b0c64047c9a3921f221dcc09d075e16ac1718a86823b0ebc04e85ab0b660b8c1dc8ccf023a19b496b809d0c060ebc2d582e30772330436388250df620843e587a917f616cc6678611077a14242a0840d131213b41f58353277d1f265fa805318410ee617183af013a16cc33383b90b3e18c454543b9875e02742d982e315161a1c2ce83bd0c22447c2068429013a180c1d7866d15222fec36388250df60ee42a046d58a023eb235bc09d0c0645ec4118791298202741ad83c70d0e14047a5859d06d20dac7aa802700ee0fe40618e428a3f44fc364421b84360ebc51080531419127e2598497a2f620843e586b888ef0cc484f43d98c6e4b12173c5b30c460a44814421b84360b8c522421b813a086c19885af0a1245ec40d905d05ce138210dc3310c6e086c1d7809d0cce16bc284917b104211dca818c2b0a4e2fec2838f370902455a173c14f2369086e192849f213e0b8c61f8bbd05c602743018211044e2c8c5618c28810f1e443ed86030ad20d6c1d88ca31f3648041ec81a31e6616ec04381bb0e96086a171c2e30a3e1b541d7849703be283c1d781df05ce0b8c284809d0ad219b428a8a91219228348848ae11046286c3ed9583178e270224bc09d0c060b8c28f849705ce14241d785690cda199c3e486b72392288c28a8a91219228841ad910915c2208c51787db24022f1c7b889c28f930c94284832d1096282c7d48ff302c64be42f694ef1422147450746b785c6125c1738509075e027433686b713be432497246b78c0615a41ad910915c2208c4f687db0f2218c490081b3152626f47b889e08a3f262c17382e3075e1a3404e8b0f168e147c5fd86b68a3f180c23184db0d1a14dc28f8a350f920d6c8848ae10f0e208c40d87db0f223de47cd86d90b7217441ec83d101ae10825a3c09d075e1a343158c70961f0b8c284866d25ae0b9a4c5c2e705c61424336898b161e4b5c51b4b0f93160ebc346910910363de436c862d1955262e17382e30a120ebc04e866d0a26147454890c9196628d224bc2e705c60ebc04e866d092e262c284868d161e16ac8258831105e1f6c3e5912b28f23f545a38a36961f1424654498b8cda02741d782e30a120b9c24b898b161d32a652e84a90a2632a48a38a90961f1a34815498b8a12077c1968b0f0952144c6548a912192277c8e48a20892f0b9c1718509075e1a3404e866d092e40ac0ef898aa05728648bd85ab104620843ed87cb22563f545068b47a1922a424c5c2e709b62d1c4c583af013a45ec41087cb226d125e17382e30a120ebc24b8a1903be48f4516449785c614241d7809d0b561a343368667092d32ce2548ca885cf0b8c1d7809d05ce146c8bd881b1ef2283c0ef904f0cd132ae50881df161d0b9e509809d19562794173904e9957472451383af03be284a654c35b221245848c44ca58b564522647d0b9221131fe3468c7185ce1b62635c32d13011ff67bc904e892f1ff4825836d105e125c3e59166986f3d8c2ac8ec0982f0d4c90c4bfb89662a425f6c3390ca91a16336868497d30b9c8444be18c624b2a171c09d05ce0b8a5a3c325065a282ca818a1285c70ebc34682e30dae18ac3168668961f28948e489e2931728b48e489ea8d0b140434247bf8c5618b4587468582c254a4a6142e3875e077c171809d0c064ff43158a0e87ff066c5ba42e3875e077c1ff8a91064227040cd902b013a0b8ca2b8a0f14361e54506466993c2472451143ff97da0ebc34686d70b8e1b1c1d788210f961a3464743af87fe262c04e83af21de206c7bc8b470cd21a1451891b1143a0c943df4b478d0a2d1a1ffc3ff13161a1427a809d13160ebc877881b1ef242746544b47968e28c21d7c3af0cd30274301898b0d8e206c7bc8685163913d628a8a52875f2f8465583210d0a275427a809d0c061b1c41187910fb61a1433586690c2653dca07821d075e440c5214be1813a180c4c586c710363de434291c91639) (ReplayFast.packedGroup 6 0xb4a5b6c3f106d102560828094968f0eac21d434b8bca0d2a59ec5270dd12cde0698b35826a06224c5c56b0c4e262a599c3ab124a1362596c5fd207d2c9e7508df504763aa2592ca9114ed2c5e75f8f610a7a3db2589cebf1ed214fc7b04b119da608ec7024b0f966a1b3a586c44524512bf630485ad25724422570ce3f08063d42561cf631eae0fe47224abd80ca01a42684aa78d52111c4d44a938c5637624dac5a9145926b6032806909a9262631b86a70b4d1da63b482d68f930e949c5924a8eef28bc3bb898929461f224d4c04d00a212823e4c7c914ea145452849898eee28bc3e48a5f0a3a29423e4c509136a26c43e4491b8cee3fba3bbca2f066228bc48d81610eed246e528891b0a1241c453a491b8a22297a480c46708da3a32446c0fd237d205602893969003039c077926e8ffb287419689ee8f930584a294777aa5617ac95f47539b6e086a3a7c65f276509be314826e8d73083c15846b7865252d2359c0c1228246ca2c0c3a30709086e34d821a8a831b0ca6a84fc8973027436184470a521aa481d952a893f1a5436f44978d3a2af21edcf930bad0f4e2218804876f197c32c86611f710ebe1ed85cb07a50d6630494ac86af1ff440d431ba21242e4900431386424f42188c32925b10bae2fe86c884df0c9c5dd81e50eee09ba173c5fd28050af69398315062e19bc33b82c70bca17b41168fa10b3e0d1c0174237858a08ac18d421b8c4e40620f0c633062506ee36194808347027415f952725a5045e2858b6c81f7283c0298a22813b02741d780fb15aa45ea07dc3af013a045c8bd88210f962fec0d18693255e014c0dd80fb0cce078429492572a6628ba0f0c1e1075e027408b917b10421f2c5fd81a30d264abc07d866714d6341c11941e1875e027408b8a9122f620840d180531036417407d82cb0cce539c24f850924ae288a0d1c09d075e045c548917b10461f6430181bb01f6068c0f0821b175e54cc5d682eb1435086e0f0809d075e045c548917b104a1bec5fd81bb01f6199c10d85090a5215045e284151a0e286a10dc0fb0cce495a0f0c1a3013a0ebc08b8a9122f6206c82e882101f60b2c33394e7093e142492b8a0a834702741d78117152245ec40d905d046e02741d7811715221adc0dd80fb03460c9450988011431068e04e83af022e2a4435b917b0376068c07d8311029e07845e295331a5a286c570821a83c30ebc08b8a91013a45ec0d18311029e0bfc41187910d6e06ec07d8ad3043634b4119411781f606ec293916f0cce495c89381a3075e027430182bd022e014c10c82e703c22b0c5e542e78d720ebc08b8053013a068c0dd80fb224e199c293925722de0af457088ff12022ee41738c8d154d045e04e83af034606ec07d91270cce149c92b916f057a2b843368a2d03c2435c5d7811717550af650d805321ae28b20ddc0fb0cce06ec6838701075d06ee1d781bb057a16045ec42bd875e02742d98497075e02745708359034603ec165866d022e0af41ab4359976e014c5fb43579812014c5e942bd8c4616cc221917b0d6640a4411882110360d641ab82930fb61f643e5941f097228442d990290c0615a4349805311c22e2c48d8bff057a0eda380ca2500a628420d1c0fb075e199c0d190c70e021d3c580805306622c423a7c0fb0cce41d41d7809d224e2fec548863329f614248bd86b7104a420c37d86110a82141c2068f690caa12047b991571eaa390c1fc8b2a8e0303ec3338fbc846f539c50741a3834603ec1d78667046e2cdc5ec90470b03014c606423781f60ebc04e8667046e2a447de8b2d0f921adc59e874f16a508de07d83af013a19b48898527165a45bc5a985ab046e1f2458f81171679086e10d8bbe8467289c0298a128347068c04e83af15c216cc2fd82330b022a44380917a8b0303ec1d7866d0cce3ef42c081170a4a2bf492b8053161916065998b030a4e014c92b8b128467068c04e83af15c203ec119866d0cce3ef43a94233875e02742d98496834702742fd83af0b6645ec41187db0b021f642b482cb102a18841da90290c861fa411981ff082e3f340d1481581f6199c1d78815152202748bd8821111a1b942938fbd164922363e591372769205604e917b10461f6441083af0b6617ec07d82cb0cce1adc57d93b5280e127a3e4c0fb013a199c342850920ea27b23a4c0470e911d4e5938117162d0c4610c83108e9f18dca7d45438c6641ea24fc4b308861ea422d835908ba44a48bd8543223a206c09a87cf20ba43fc27080db01ea04543928787083e16cc24f4701a04e2bea37ac619225d1ae644680fa8aff1a441b8862719490b8e0b09204837745f407d41518c264fd207dc09d22f605441718a8b102a0ebc41187d901f6027430186b915f62a44322864301ba1f6ca0f81ff0dea1a4c3a9857f06b200d441087cb28f2206c1718569059612e444587010e9e068c3f583b50f920b8c9558bda834707fc11981a303751ae61d780fb10421f2c41187d90fb60b8c04e84b912aa180c322864301ba507c0ff857f06b200d411b87030f3e107425986b8897312e435c46f581f60ebc9158820876f190c06e80350dea1c04377874f076e06ec11987ea902b18841718a548ea7027407d88210f9608dc17183af043644dc62b46b78d1e1d4a0a8c15101f60b8c04e917b10461f6c7cd8a448d67))) (q (q (ReplayFast.packedGroup 6 0x15d46668b671b6a32046468ccb1756000466783650272064c63e8bdb19e61bfc02f85f30f464ddc6688d1702de34e2668cc8119a205bc69e4cd19a32343c21183f90c8233d488c8d1498fb31f46da419396ce36d46408c8d1756333c1b2813900661c0c39f819306c900066678365027236d4640803f0ae215d4986836900d20fa49948bdb0dfe017c2f987a3083a36e467493771a7602949ce80011a0211b404a8d2897b700cc01a803117b63352667cc3f1739333668f9328999736d42b98ffd06ca36d45b38c811b96036c9928139191a36fc0248cc119de00c46364cc19b6a2d9c63ec5710aea347a5d5cbab1b6907fe10181ff264e35925edd32719b926562b885730b6616b44ca4b679b6a332c5b34bd381b2034c6704ba3827204c46954b6786ca061c2b283652626179c2ef8b66973b01240238d6e96cf438c53b864d17b637a2567c1f72086432a566cdd71a6636fa54bc573173a2d9c4d785b317410d961b28d591b6a4fdc6da8acd1a122b3c0cd8a9696cf15cc5d18b9c952f038406291170ce62a5c7de8530959f066c2ef85e70c9a438c6f48cc119392b366658db4952f31f4843436586ca36d498683a70ae63ff46e083f91b9d1c4e09790f8883f1454a8743659b6a15cc5b383651ffa352a1b2cdb50ae215d420f83a717a60d941e38bab2486339a20fcdb5199a17c433e85710ae62eac6df8a9718ba0f1c0b480b51a72364c18c8713083e28b41908ace8e272b341908c02883f0e7406885a90e26107a54bcbab1b7e3174666839d01a22a5a666c5731ffa36e25b3cdb516ce373c665c3a726192d9e6ac8b671b692db6220846096cf10341c780d10ae215d45b38369152f2db40b5817527ee0f1c986807d19962a5c9218cd4999717c419f905e952f00cc02185710aee074c54b8d3719c636646d08d5f0112029409b82011ad12a5e335867d05ca17c418c8a9705a2490c66e4b678bde17c433e85710aee19ac0b4817702e60c646ce8d1d18ba45ac91b85710aee075c6b082d1152f2d9c1908a9696db17bc2b885df0aea2db262ec5710aea0da25d5c5731ff91e766f48bab1b9d1c4e389879c97a715c42ba83a717a52ade55b8c5c996332c46e483f91b7933066e78de70a72376a65acd31196a119c2358d26996b36ec2388d2a99630ff42018db88e2b1c540514bd1874a2f42655c0d326e532a6339867b194b0134028849c993b2f6c53b4c8f8096473a3b3c7290ecd307e1d58ba6981b0eac26b4bf1950a29841b88a5297b715c42b993188b0315cc2ba858097b317cc9984bb997f612fa5dbc20704f6410a5cfc08301452d5e0658cba96a3011c0fe86fe8017002c0514ad7847e485a4ddc0cd01b233ea4dac5e70bbe2f6c32749af8b5616a4544492d8bce17c4025804f0519234e2b98577040e07c245ac2b9042a2d0a3b3c73b031109066f48c3f0bce17c42b885df0ae624b412088b50c9e2b5c6678bf505ea079498d8d5b04aa1d9a45ac241125a17c433e8573051e0ce47c488d3116a333c5fa8c2111e71a7431483270edd22d610789bb029a0bf433e85f106723e2414785df0bce15c432682ab055e01841d590ad134222d460688f291a7083c4dd814d0bce19f42b885df0ae619ac17a952715ae193415783ab215a26bc4d04241925a26ec0a685e70cfa177c33589b5041e090417a952715ae193486082af0756234c03f42418cfa17c419c8f89041e0a3c4dd814d0ae20bf45a88ccb16b230845d48299063e09045764b518bbe26ec2f3864d21820abc03083ab11a63eea4dac92d0bbe179c2f885710aee193c56b8b5905f20bd45f881d51752308412a831f0ece357a496c5df187e179c2f885710aee18f45db82f905ea07545cf89b516a22fc4496828504aa0c945ec8bb8925b0a6449649b5976e0bd45cf85770ae20be40ea85f10cfa15cc5ab83391f12369418f89b5183d2d5e2f885df04aa2ee45ab83231afd2bbe0f28aee96af0a445dc4b518ae215cc5ab8b590b522d424ddc6730cd61afc4dd8c8e97e319f48b649bb8aee15c42ef85e70c9e0ab415581d30cfa17c419c8f890cd6193433986bf1ace37a44dd8da5047e33cc5f88abb05e64f545e34c8f95ae37a2638cc711a952b5e5db85710ae62a2456b8cce991b32341cf839d1b89323690e8dd6990315c42ba930898fb15c42ba850306d131c66a085931aa930ae6158de898cf180c9d5917a987f15cc2bb859a97e32fc46664c2b9af2164c6e04bc79bd236d42be8d66978b2ef46aa4b6f978a360a3b3cccb0ece2ea2574c5f10cfa2f1a177c2ef16dd24b655d8da491e723cc120892c937715c42b989bb15d130a62b885771715305e6a182391a892aee55d8c0d86460c845b74c098bce177c3294c0799c636441e68d9495bf180c56f4bffa61e348a28fc51f0d692fde103904297b715cc2bb82ad054607ba5ecc5711f1e0c8c40d8d5f1f5e06e49478c1e97a70f8c1b24bd18ae615d4244838495df356c2be8d6c95d713b429849bb95de16ac57549af935e16ac4dd4bc7a7860c625decd491a7d2e7e2b88573173d2e962bb857517792e7e5cf85a917492f1668a84591b012efe6b38d8b047633ca5dbc573176d2ef68de9086977315c42b994bc976f2edc2d985a919a12ede2b88573286633325d5c6411b152e2e10581d28ecf06e45764241856e08540dc82410ece) (ReplayFast.packedGroup 6 0xd6c47e4941810e25044b1c997126e163e341858e9283021c01f910100c21844499491790a200543ba884a922b184403047758d321dd22c7c03d007e18542c742d78d320ad4384845705ad244e01e803f122522d61948321116923f67c790b91f1522ae19783408ba71a8c35f4453915e437c455408792c623f400a85d30d1a021c4a088f5042a5504411882110361f2c7bc891511ee114c7a6890e922b15a47ee88fa88a700fc47d9153110223fc2dc8a90810f258c2b488fd002a174c34682d5108a174c00a81df12c61a3404e91c92a4e0acc0438453124d021e2e9801503be245c00a85d30d1a23f44b1856905aa077c12f862b22a624744bc89152212021c4114979807200fc1de850326810b567c78323056a0b524b1c06d00de0bf42e9803d007e02748e4858d120e014c48f49238c1e162a47ec5811075174e2e985811161174e00a88fd12221a642e989291246423c4bb49239222005434c915f129d23f6191832111de472449448f1a1a22262440c5151525218e28a862b09a520762d689928a3f0b4428f46078ad2201200cc5470dc9005600a8fc500310c3e2fe8bee82fb17f440e4019910223c400a88fd1246267c00c89790c0e1404187819b02f90c3e191814f02c224ac15b8215061e3efa303c1b90c160c8c0358039007e01c436788230fb6478449e8503077a4d0c1f6401991fa06e430583230d9e208c40d87db20ba3e2c30391e1127a00644c694e712a5006601d8019007a01c428290e71caa218c22c86390d46167c76a84c30701248e01e803f0d061632489c683232923f62c088b291030bd400ac941002a244a1c2c6a9245900564a08881002a01b40388a91222613544288053007600fc47e869109523994282876b11ed0056036801900e214dc26c8015070a118c1c0892300a623ec4b191511215258e2598918924701c400c8463070212cc48b8333213e248c48cc3711ea50e161c2910712310e16029884a802b2444036806b002a0064037807106663ef484f86a91f8e269c1c2812912c612944a783711dd23a0c1748f2e903b144440e49698c06182c4544941a39209fa489c913136e014c49547158106032c38a8cba91a7234c4b48515128126ae1c184a0928b237428d88de91a7143c28d894490c726c42d489aa8f132fec8d5430b856e1824185472786b63e2a185c31f0615160614c94668743219428e885e852f217c28d886883d3219c28c886283430e84829412384ce0a52068c641073a0a5a02bc6052531003e04a800f00ae34940bb8d2e80af003c02b809502e6356202bc00f012a015c0b481711aa5015e007809500ae00041a9867b0cfa15c42bb810f03d203446888cf701e6033c6a1921511a634fc5e28d411a8a0b4408a87270341034633d867d021e048c00780570ae215dc0a581770b0203440678dc70ab20eac26884631b0a485468e8d9d17b635822c0c17703d2340a091c00f0b0205dc6e981231a39160604a8d4f024634420f4c0390aee15d4647412388b20002007c09500020d4c67980d51756003c6a18d8502ea2dba007cc31175631742c08cf301960254064800106a615c42b9800f11a60cfc6928cf71a9e35546a08c711a960ba42368d47192a09f45de9141264e05ea007ccf3019602540078bb7067e33da007cc31175631742c0809500ae016c02c800118fa0cfc6a78d4118e2352c1a2846d06ee048c3c4800f03d131f604a833f1a493176339867b18ba1272618cc3119e52eae67980d71b9e2eac06483ab18fa10ec2f385df0c9d31f619f80951ab12eae6798095175630c42ac85531aa530c606b8dce975733cc06b86730cf62eac24e8bd31b9d2eae6798095175631f46408cc1186234942ab8d2e9983353c2ab8dd2990300041a985ef0bbe0fcc2ab8d58986303540658095000215c42b98c8119ee350c6a58bb708da31c4618835b192932062ab8de098fb33cc06b809500020d4c2f785df07de35346948dc51b8e152c6e4846b000215c452d835b146d31761d19314975715cc2ba838893770e941c1409580b6000406980cd13762eac9948cd3176e33bc66f8bd319ce0d142c9809519ae4f8466c80f918ba31f41bb8747262d31f65e98ce708c611c42368ced19d615341d5814709a131765d580d3012a335c02d9329019a334c4dd8bb719be33bc5e98ce70b26317400083450096032466a8c7d08da33ac1d590ae98fb4e243ff409581a62eac4dd932919de03346698bb719be2f4c673859318ba012c04a8c7c98bb00042b88573007a31744c94c7d9756034c4dd80cd19a62edc66f932919de2f4c67385930be219f42b98cd919c60c64516830119ca09f48824c5d8afa33725d5c0cd175634225edc2d121f12f4e2b9857527752eae046908513752d9e1a2837293772f4c91f89ba8f470e3c382405d87261c12000cdb527ee000402e8dd703fa30fc6ba405d9b6a2d9c2b885751a3e01721b2c5710aee35ac90a90ca80bb00043d181fd175636d45b38c8106ca30fc6b9853f00ba01640fb85710aee344c66f90cb2636074c165823117b51e8e5d5800100ba01640fb8db516ce32041b285710aee4c9469087a32636074c1658231198233bc5edc00926cd2eae00093270f4730fc86540019bb636d45b38c8106ca061c9858db500020f1c62e41939aee0a6491840019b6a2d9c64083650ae2)) (q (ReplayFast.packedGroup 6 0x24d42d4893280270054009806b0182211401d803d1c4a38441688e348b1f114c198885109a617f43b2884b04e221122c0c06b007200fc03891d1282217742f583f507e6152421d440790ba005441f840709a7018443d44078bfe1b1c20885ff0c5e0ec4035807100c20f1c21b845300260054060801700de208c40d879b0fb2191c269840719fe0db4ab2915704c207bc71444d3882217fc00a801700de098c133956503da35c2229c06103d20054035807111a226c44a986230bfa114c4c6843b082a160449e910910461f6426986468b0307a42fe801511a2188c01c803d007e2e1441187d90c8e0a3c14888b30c3219e2229c1e900c226c44a9858110461f642298757136e163c3b7850512791dbe0f4801511a241b43ca8291133e244c459458f83d201844d8895300d601c42c7893d086e10447b0458f83d201844d889530b02208c3ec84530eae26dc036806b007a00fc03780710b1e26847a5857d1dad1d5e0f4801511a200f401f85b3133e1d5c2c5893d0c2e41b414888b288a707a400a88d10c46114c814458183d201845c289b089a707a400a88d108a70a3c1489467116509fe2fe8271864e500a122c69d0edd018613f884500c2177401c803d0fea09140f484d30646225497788b2848b0184308803f220200e401e87f5002a005c03781ed21be09c445c8893120e23dc48582130c520912138c2b500de005400b81ed21be01842ee803f220200e401e87f50c7a07a42c088b3111e114c45492ef03ca09c4762857d1dbd16060378015002e07b403085dd007e44040f4806d00d600e401e8071113226842c088c925de079448f8df91d8a08ec1374899807a437240ec48109a109be10c826e8b5716ac40e489795a6402ca73486783ca086a2d5c5b30b56268a41dcecb1bfa08fc77b47f3807a00fc2c64759813a3e923abc03d007e525233cd4b307dd07a63ab81e90cf220a43ac88f48cf307a43ab801511761dd445c41e98eae19e400a803f03d222ec45c888f05721a6419488c52a86230a0f4c7570cf207a42fe803d007e1d6447a88930656500c30c88d50ea20274a9382f5120e0acc5ee89108eb331ac0f44757802a20fc33c875705ae20ec01e803f0fe652543ac47f383d219e43ab82d71076187c19187f311a920ee0f4861f002a223c44987f3865a40823acc1e92246206c7bc904f11aa1d644834757807200f411092f28cf31d9433c832d109519e63f9886710761d5c33c81e9170a260440d89031ef2306c284945090cf07a4820898111f520ee0f4861f204223fa3f9c1e90c3e408447b4765802a20fa3abc015107e07a43ab8c6b11e91d5e0f485fd0656500c3ab88f711b2077c17a893a8eaf1d5c0f4861f2212206c8108f791ef60bd4488475783d2260446a467983d2235c00a883f03d2187c29b904f0bfa00e401e88f7122e442441187d90c8e0a3c1488253112509e634b8278848b0c8c3048569037219e47c58f8f10461d5c12287e88cf31e044108f8e848b0f2c12245b98c6252e213cc5130dad07a64258015007e09e40f488cd0b722a240ef904f124e20b416b86f711da44247c789372a8622ba2dcc01503d22334827882d0dee44248bd896289a70bd433c41e9802a07a426988cf03be22ec036806f05ae0bf2269c06f002a005c0f6803f2202437c46488cb0c0601842f286110c2622f4447835b0eea413447e88bb064a3fcc45b41e9a09e20b437b910909a607a4030861105ea23620f4c27909a6413c41686f7221220cc37d8039007e07a446c88ef077a18442dc83ef164a2fec46e840d190d07a68e681e889a701b403782cb05fa413c41686f722123e3c03086110c26225a13cc015007200f413c84d30eca20ec46188df12ee413c0ef882d123a1bdc3f98f8f113d20ee34c801522be22fc34c9175065a231415a894489a709e434c8015119a25d426988ec8ecb1abc13c806f002a005c0f690df00c217e441d84430d8e206c7bc904f116e0ad43b2483b802a230c4b8832d20991d960378015002e07b434c8821155246dc303851b129a253c2c0c03f2202437c4c944d3865a0ad446242d7813a434a13cc2f503d2182c45a809d0d32005401d803d2a4e3e9415988bb123a0cb446241e9813a00ec01c803d010e077c7d288950fea249a043c039007a2a243fa88b0802b021c17a883b002a07a42c08279113e457c44c42798b0207a400a8699112507a641d80150c1624c40f4869911fe005434c8f8f10364174a8b88fa83d3182c498832303d224541e3801504f225042b488fd03723e3c410881b0eca0b5c48742798c1624c441d8867002a187c305832309a620ec469801522be110c7c7882103d223ec15a8279100924c641d801511be40fc46e41e9802a07a449891b9126207a48c788f6929318248928770926320ec47f883b03d2005434c893112ea23c683c88d788022e120f4c1e91076234c00a41e9802a235c31e85091076021c035807103d210dc261914c91af20ec00a88d712ea146c4a648d7810e005401f90d1220225a449884430a3623c447d80150d3222d446b82b51f1e2084303894891af021c5b782f511ad2dbe41d801523922512498d0d1007e021c880896910760054036806b00de01c449888ff113e42d445a835b123a23f48e488de922b245404349179206106447b483b8b02423c48b883a92f3) (q (ReplayFast.packedGroup 6 0x2e9619489f096df0cac1938a1e96db07cc46686a3260a167a176c69905d92d9e10c94828f574c0c28a8513148d142e2a987aa822f142c08b441f883e143c5244ab780fa01e42684117956e045c65345c58afa0e642e24b4396d20ad45d74b3d864a0d02599c31f0c3506760ce8671085e4b72578c431085e19c2574c4470bad2a9e94887c2936f2fd45e1841917d526c622183b306b6480484d89a70fba14e43c983d0934f0d6c8869200934701ec8ce49a1aaaa3f9a303c2b70c0d267e0988188933703e4098830121020622177c2ef06520cb45784997843a418a4c9c3e306c5263601880d50e0925de099839108da2ee24bac133097e37ac043494f81ae4dda2e8c5d10b9e55ba3d8c1610f61240e02781a712051b762b886830d011b6e287894f0db61b743e291fa92e3185c9f140d1840603424b4c14726f5258e065949f16ad256e113832f0511254e6d4882c929f20cc412850f23f1127e312849e8b0715a416882cd2892160a4a6c3b325924422049c093016d2516a0a8221057e477c30b81cf28b925060779145087524ce05a946922d524c619890ea92570cc48e092ee8d9b17f43668fda91f303a421b48db9bde381c2368e0290eb0e9c21b486f83921572096c031006e0ecc2ff812d1255218635086be87ab00c401b83b10bfe10441ea445f90fe24c4499888710ea00dc00086c10d4221bc34186bf0946132c26182f5070e24ec430869b0ad600dc019844108be1e94384894111f20ad446d494180660dc4730493d856a166249dc101287524ce42d8931126621ba49bc44322864392499c87f126e40b441787a91265086e196821a926f218449ac4c30d4a3b2208ec7a9023924ce01b803316d924c601a803718cd24ae2219498925300c401b9460924f03e40aa4925a66e0b443a6872510b9004e0098ae8923f004c5d2491d80262cca15ec013057912e600984b8902b004c40a47b180261ec23e3c0130f8d195e00986568ccb004c332491b8026256a48bc01329dd245600994529227004ca8d491180265072487c0132871242e0099442920f004c7e149038026506a47fc013281923f6009892491f7004c85042238026088a47bc0132145202e009880a91eb004c8b148ef80263dda476c013237913a600984e891cf004c94048e58026476a46fc01321ed0a76009829c91bb004c87948d9802640c246bc01311c921de009887681d7004c07548d5802642b2469c013207123460099034919f004c81748cd80263f7a017c013005d01fe009807e8437079410d48cb9bfe08ec767480da7fe4a4c40645d78d8254c210dc21b2066175a464c01307564262461c6a5193d1e8e02487a2917f19fc48d4749806a1d2208bc537022d1d962938d568137026c3b244078822101a20fc6d3083d22f63028c5e917718146574497864e125a45cc6051dcd2176097885c916f0e345b343858a520e1245ac6a9167922ce30f90c49163183c90548af813a460a172c09d05c91a2604e8688915314a455348178c2a205a08cc5eb0231227e04e8fd09133183c9f846878d0e162244acc530001224e04e92a6868f0d1c9c2488f8bfe523a43dd3550a7a527a42ec0f302291e8e06d87a290a30f34269484b825e03cc23880bd264121161ab9108907f004c0b084e90f611d8635585a6824707ec3b081228fe7199c336849c8f330144026844727a50a5e14b8f6c8f2b27444e3837113911e163b8929b1f351dbe5c284011fb51d96009822b27951d5e24291a48d93239c5dc467997f629dc2528a60892704fc093812b092649e2338c0131f75025e87880c5018610ec21a80970c6a4f32322c41f2a1e143453745ab88e24dca05ec7190f0a02f400683728b2b083416f92d124d9163e348862106e216b42c0c5950f32101228fc51d14ad134e069937688a70e541ce8f42880f0ec4310840485af0a648f282831ffe4f5a161ca79142a0ca45144245806a481a0f4c09d05860b92043c133024101c6129825903520752037c0131f8645aa036c013215d01ae31c944525f650fa030c60f27c500fe009804d1fed005e8929430802b004ca2183408027004c04e80150566549a00ac84b002a014c00b403d8dce00e62ee85ed04b5005600b80610072180c0f48015136e233c4888219064e2d0c19088b1010e519c84b8339213e269a00bc01722f600e200bc2d711ea01844948015117607a4495806f002e07b401c88230fca19c4a3a8a2c80730b5c01c803f0026247c01e84d28073004c0f4801500da01ac01c8017007a00fc03780710eca101c8cb89a128ce07b448387f5051e0c9c4cb94750c4609144c944078eca004c01e803f080e114c3a888a906421604483445388a622a4009803d007e134e04e858c88a7101c00982f506421d9400a801700de07b422987f909a6147c2c0cfc11775147e483860f121d134e009809d03d201b4035806f00e218f431182910c8a1fcc4d0899b28ea16aa229c6f70d91101e009803d007e17e43a8896885af0b5c009406185ea004a01dc6791c8d004e2038453108a005401d803d09a6163c84f875700c2004c45e88cb0bfa1604467868f1cd2147c76c4757807a00fc2c694090b15004e00b806f002a114c2c7909f03de004c33ccf3f04da3bd2030c4530b1e427c269840700c216ac33c8581134e16a44cd45818b1e114c03085808cf3) (ReplayFast.packedGroup 6 0x326c7474ca18a8e15342a7863d282218ec92e80b510960d025f5cbdf0a8e153c0bf42c9a13e0b225efc63d037e2d1c26786a1037e2adc55e80910d8218f47e28beb016a0ac43ce86bd05ea19c449d83a919422f7c0bf4ca1867605dc74086e697d7024429685031f3a0fb4a6f844d075246425c7c61904b119067478e790c823a1a4cbc6411e7d1ce62ee8ca08de733d4681419f932e4a3412b40918c7a067c4d184cf00f235bc2a7854702fe06040a3923f09aa45641d48d911b321bcc1588db728be18ec012809117d51bce12594a4833f067c2a7854d0a8e05fc0c08d91041e3644073887705ea1e9a0decd29037a04c483e80cd1c1e32bc71441bd9cfa39cc7258e171ce209b409a80cd0379067e0df86f31f8a067c8d28739018a136c31e843d190a3adc74c8e871c7e342409880f90112362c0c447398d420ce4ab0419f8de618f40df843d156e3f1435086c10f3a0d04371814d0d7a0bd495e8b6d1b9251d440a893b02fe05ec2838d7709b6067a379c33f1f8a26448ac8ab7234a06fc0a58815160618f421e8dc509b603140cfc007177632147858e871ea238fc7a380f9011200dc1a281570e6e1ce43798719033e2e3c0f78eec882f3b5c01a8417073a3dba20bc4171dae3afc7458ef103f204c46364dc98752371e0a684d09b8b141c6c84dbd9b6a0d023cac2390f2936de19982b084fb09f47b94db581ce01b26cec20d22c936663c68f6e9b2b37f470686411c09364e6c98e5893470eac2a684d79346135a6c9ce690c82398a6c8cf611e1e19047b7443d875610f26c5d07f02ad361e071806c9b0b3f5c7544d83811e02da6c0d3f71a210efe1f68027077e4eb264fc91f09e6327a6bfc4ed0a0d0b7608082dd03a61a0401684509aeb34440bc8cd29ae701146364d71a12213f2688c5df0bde0faa1f9c5df0bde0fca087c67d0cf6043a642cd11190a10445254c9f82be13c464f868097eb01145fa4d4188a63504636407980fa01e26b7c07700e6135203cc07909a933861e08ce09adb45648ab9475070200b40f64d69968e0fba6b2c14d05f9357603e9268986330c47838e571c5a37ec78080591ced096e2ef85f104b5356e2ef85f104b1355e2f191a69aa71774aab4c4b8b6616b46254d4d874a0e1a170d35f05c2059a164c63b226509460eb82c90db9092612882489a970c7c4e14123826a048a6a4c13520f935061cc83931e81215e0128856835f08240d74d139a2635026a3cf4f071a3d125fac04917e932166888a3a96ef18f45bb84151909344e06c8d129a83344c06e80d51be53386013946490b700041298ce11afe361c60d8d5c8f1b1e3453f85ad14f51e362d9878c90af00a40b343d590ae0f5442d410f821e233a69ec0db008a04c49cc90be9a77036ca62445381b6062c39f87410e061e8c2294d31806e036c6984cf581b233d2681cd0319e934e63b393169a6f04c4aad81889a0703746814d339cd6393c7568e9f124a3a8a68cd383005a0e02618cd331a31075e61881d70aee1a02699c395073a3bf2698c39518d934be01b907c9a5b05740174207809e081c03f4baf88c645720f3cbaf03cd34ae2f28225043a4752694c20103fa3b1a065c0d7019638fa693c5e70dcd342606d8d08973f38145cf8e3e9a434cb405180831c75347e17080b69a333c241cc8efa9a2f2e945854d159a2a3d941c98f509a2b0e741c78f589a27344c06980db1bf5344e6f880d71d4d344620c84151469105e20d84171469258e098896281bf012c06f807e9a1f46646bb4d09819a38fa67ad2211c3a38b2674c3a701d233a2594c13519e902661148099050d2c6e31e92f716522c6a681c0cf1c3d34060d78fc905c92fd60218e14847708ec5fa4ceb81b233aa67dc23d173d33de1cf8f5299eb04dc0978e6c99df04c409c8e4c99d7033c7104ce985c24e7a02ec04900b9339e074843c99cb185c3f14cdf8e52134423187fe99b311b44ae4b0382964dea322c32906562c0a20fc537083e191452a4cd7872a4e3266ac6c10d8614ba669c5df0bde0fba668c3f926a61c7445b4ccd8496517a665c14110291d1e236934d0e8e0de213dc27b1983081c0f648bf858e22fa65dca0d065a277a176c1e505d9169e18a8317057a19dc2f685a6995f388c4928e3080b3100c02c4ca79ec2382c1e68f4a993f0d4447b4c9595860ff41fb8e3c907720ec465cdf71195323e2dc8a2c990f182c10983b50c5e321c3f488232399321e32f92c6880b105431083b5080a422c5c247fb8ff62bea368c5150c561824190821520a21b4432c8fdd104523460259231011a23441a8802e92f7111489894c89097039c35c474d91a2408a0e1c4e12012448a0e0c5f50bda14944bd40598196212a005c85d0e4a1c443a681c3038201640054c8181f20e6c4bacbfb12e931f601180c098e303a41d3937c98bf03cc98b4991829613420f8c079132106be0d781f097af1a6434a869717ad317629f8e9898a70c9c1958bc283b30be40ec4c318356075a20fc537083d2d1631186210c3a2caa0f3c1e71ec52ca65a284111651306e11f8bf58afa273a5f5c1f105192f7603b807d05612f6e19689ec977b11ac4ba4bbb9d263a643208e9c97631a9435f4baf8a7a14ec7ae4b4993e60cb44ec4b15962a30645f5832716912c565d78b15065a2ec25d7c32b06522c125d5cb6f1415)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2da25ddc949146a28f43018d8e974b180c4e74b8d9bbe0f4a5a3d09104ed2c460258d86935716844d54b038bfa419257ec6a90dd1187630f861d150d24264848ae1865a2772474c8e904ca09a4715487b811221ea561c345071a0dda456c8ad18bd1ef629e818a8b6f14343de435d8b6e0d724d1c3e926fd265e0c4873b0e7a1ca42f992470241264e09880f91a7125c607c931692df283c28a8a1e922f03340c5487b81b621ea484c327174923ee2fe8afa8a3f146c28f48af826a33ba3fbc3a713250eee1dd954c897322a425c47df8c0a24223cac68f259d1606313858081a30374068471b8c3a2bf226bc6ab122d13562fa88fa883f107ca87445f932e3cd216ece471c1a00ec38a429581b2036c782428b87fa3d8205fc0cf017e1c6c14a42859ebe38241e68f48811f312c047427d8bba1794142425193ba2e944ed41cd839a25c2124d0250c8d07c650489bf13ea20a44ec408f98aa313a02cc08f00b209240a393e922de07c413e8d4d094609420f8c249099e01640a3808f03e205cc0bc8b8c83e3092402c8147099e14dc9f4808f00f236541458b8d1b0a344c0b78bbb031a359416f81f08517092426a427587c621d2124c08f0542179c35080590d820bd435e893a83e31cf42f9883b26610166145863d00b207c422f87de83e30a2c02c824909ae023c31e82dd0f2a15841ef83e7016a09d40f847958516133a13ad10f04ea4eda0f8c1f117190b7604782490516135c31e82f70f290a2e047824906724742124c63d05ba0a2c20b82490fbf0164047916f0946353491f82508517023c02c82dd09ae0a2c31e87df188a2d1a3efc08f0f2b1584267425189e6094216ec795011e016407483ab23a2445419882f505ba19c23cac0590f2a05c46c8479589ae023c02c86a11a1e1bcc8e89115066236146c98bbb12de1e544f08a2304fe283a3cac08f00b245bc6a686a11a1e13ca22fc3e508bd135e04784d7067a474426a44d789aa0164047863d0542135c2ee85eb0f2a05dc0cd8b0307d51e5602c808f054218f426b819b02d217ac0bb84f91b8913ce64a8ae11585135e1d5855924c10a2e14580e90ac10246198901a80b3024402c841709ad059e06980a480b34694047809122de35340b3863d05ee09f48b784a300b1135e0c2809109ab066c2674167811e45bc6a691110122128c31e84cf1ade03140b384d50492016226acb8d299615820b3c091099e4d840b342f787562e4213ec27d221e3dca02cc059192a094652991ab149d09261d5855309ad024617a809080b334547438e051cc63d447b180591c7d024631e808f0542024412883a904920534268850503090b7642a884d108209fc42442518bd6177439c83ef0aa60bda124c5eb0bba09240df8b031ad109262aa855924b9024604791d106720242091c3b3002d02460488123011e44548e8912d0c7a0b7422f80f10662053417c82490996140417042498d42048c04782a10bce1b0416e916f222a47446a6934f066244b435e924f0bda177412c863d08be141c6e48c8509de1f8c61882511622092222fc55308650b76048818482cf15546c8412382f60246047833b23a1023e048808f02da048c048808f02de051c0b384d527d20b720b3c1230122023c0b780ff028e046c0b3896909a206f61d583ec82cf1a84292854d09960fb41df8d810fbe22bc0b34123811e02440a3812309aa45640b78d6f222e015431e89a308bd048e048808f01fe051c17a811a811f06f491f8091037a05c4091854d1b220ce4091854d011e427c6a6845f9c863dbc7b08f5507f22fc42d68a4e882f141426742dd87520fb20dec4f30247133c047c0910d821a8409185250a9a132c3ca808f037a059c00e86bd05b906f63ca81230a9e18f487481bd28ae212c1988340837b43a40918795247e024404784cb0a8e15342a785370d5e4d5c17c83311b7a0d046b681f3002a01040288ccd08be08c420b81bc8f2b048c279c54f0a8e0612278c00118da34c41c68db88247048c31e82f7837e2d1a127c0cd01a637b2124c9cf137a26fc4e189c10bf609c210fc4f12855075ea0b84508247024417b817102461e540df8ab70c7a14b492f8db71b21048e3ca86e3037e2adc55e8fc505ee35dc048808f03ae4d5c3608d7f1b92360c118852d09e213cc0ad891f1ada353412481f317ea0d44729802f043e17dc1278d850de619c41c58c851c7e364c78581231dd91e5655b8abd1f8a0bdc6bb81d70d4202449ab909f2ac21b9c0f984ed1a9a1e5474083a91b791e560df808f1b92360c1a08231199a394c64281bc85ef14b404881d709da061216ed24f1b6a1e720decd3317ea34540de8f6483af02440b481d702d62c0c1f641d78676024435095610dce17b42ee84ed09e2052c36084d11606161c0b4833f04b21af417a81d7194e20ec4e2409181222f7c292854f0a9a151c5f58c9b0dc21b8c17b81470d8218f403c8d6f00aa1fdc26a8d8107520fb405a8db7195e1a243c6893b05ba1e52657c6150b16475c0e8802928751e567898f2d1db21e547ac4ca188a631b46a08d4685ef1b046c0818101661af49ca93591276114417b802110ed326e5ef8beb028e151c2a6854f0122328464d923f27da0fb264dc63d213e04ec0a38537068201e46b784d507520fb474086e70cce45143c680b50562097c7238e9d1d86) (ReplayFast.packedGroup 6 0x41a9867d1aea0b92056c01900020d4c6ba931b21c61e74604801909f615c428280ad016605c44e782f91be62edc4cc49cf957a469408749398a0e0e0c608817a8033378400c932702f2095a00cc93921c6177c2f3864f00320eac47c81849273438c00c83ab0bbe179c32785f10aa6339c0544567847208f466e43838aee15d428388ed02f500666f085df0be20064054c25912b2095a00cc01921c619cc335814d0f3a179c2ef86530cf619f42b985770aea159c26389390a0e23b42a08383090a2a0c0878c2b015223322b3d0e300322af4009856705ea4c6a2b3c79d0bce177c32985f10cfa159c2b8857304aa0b945db8c75192e331c6268c1d1736273c22086270d360adc8bc40198f3a19cc2f385df0ca6438c2bb84c30a8e006449c89111a4a090269fc00f000200dc6368d2f826a04c46864d1d800200dc6b08d1d1b32377260bc001006e02545dfc13518d924e6000857112720d6c4cc42578be2177c12b800106a615c45df4bb7800243346b34b9d9a5e0002021c043176e2e725e2cd3f178a305c4e74a9d85ea2a72671c25b000215c46a2423b800215c46718d5f047636826a1c06900c610d266dc0951a86035466d4cfd812a41f25d1d3bd022d04ae248812a92b300041a985df0aee08348ea492f800215c4497835b12b10e5e1cb800082672e8c09940438092010c67e4d1b9a364ce25ffc00106a62ffa6a2cd3f1a8a336c60d8d549a0b18247c14cb19962147c6824d2598c2379a099cd4f02663492564ca531c2a283a558c4cf0f552a965588aa515912efe5e38bbf139d25f64be90c09c3b3cd429f8f389c2f0ab46774e159446077c52a4e118bda179446a864d074e5552707cd5304a6355c3ad81d49c17382c34986991519382e50e868d143d317662e8e9a9c1301ec03e82fc9c070f942194dbb87ca4c1a1cbc38d072e36ea6fdcd5d1ac9125e4f68a83092e28ba693c9c313ae27040ef89d48baf1aa469385d69a2f2e2c2dd832d0656282a4dbc2c31a2e26da678c68d19e137e60fe805c853f18d414f926a9bef00cc01b8e5e9beb23a477c8edb04da38ba6a5c5391e19308680381f4835b06b4a714b298e5a021a472c49b17e619fc47244878d1a1a64243470380661c0a457c8af16512fce333866d09352d661fe921e890f1a545f9447d890e11f2594cb291a9604cc72449b797fa2c544db841918420c9c5ac441d8736107485887fa9be71324263807e9be32d0418c44058a1a10125a5c5ad0b662d2a6f7cee11e3209b471947fb873612fa038c61900e1172e80e85cb0ff523ee2d68b85204e23ea0d2c7c5034937ae77693e71dd53766110955f1f4e05a484946f98c421be2644c68d11e131a6307864c817f099c05f4c6198d2146c28c8c6098d331a428e8c889137084c1da8dd90cb6197c7c0889a9bb30ed485284390f86196463143f1885218441f84801900249bc21482b0844b18b41124ac78c3e0892552cac703be2a92613cc2703be2ed2112c6970a3231220f5c22503d5375e43b86be881709b4205440188021b2a598c68d2a212cbe5988b2f03be2bfa3a9c1e50ea5374e220953e88f3110415a84788c0f11043034dcb8f42190a6e4c3b5202e53226e2d5150dbd36fe7928e7b08d63caa2c0c3710b011fb61d887ec9b7b18d4151936c9b73364c1f54db78d3e0ae44024db58c6a0a6c9ee4d99826a17126c9c5e30bd6193222fc45f1df1352e4578b291ca1334e513831f13f913ee000835319a5087e27484fa821b043410f4c85841a0742039c07b00e52e2e64289ee83cf079c5c54c5d98ba3a420f3c1e71a952e2e0f38eba835306a45c54d8b874e5102408d0f10c9619244084d878036007c05a822f24a935be15193da9a973b0429c8eb6822b04dc08a4d138c9235ba52cc3231a951eae3d588f51a2629626c1c22121252dae15188aa94b329e452c8c4114c92d7e2338391097d1eae6898b2505ea344c3d58d130a66360c7934b43aabe509419b47ab8f5629e255acb5f16852436486921e953b2a741918ab4953b2dac1908a9c9b0b0bd4592436986d60da403e934a9b0728a418f89fe80e701cc21d4d819ed23a2c2368f549adf192c1558c9a9adb03e49a6470d8e1a478a6a3cd41151525064a0843297af2f5c36b4c95992a2a2a6a0ca1b065228ba69cc3211465345e20c8cba97572eac5b789091465325664a8a8896cb345c4ee42ef96920bbc5b247018e022982113c227065e42a2699c3a707460d425d2c60b174907ae0f582869a6302c40784d298dae4224315862d1655344e2998c9c9a1f343c4fa83231385343e18f8321137d340e37b954099eb19b433a86be995f33d4657853b0a7a3d6a67aceb91d7a14e475a4cef885a109c03f488980f622222e2c2010b8932be7af853f1ecd327675f8f690a763db2382c2030e09326e0748092992b28bc0ef8a1a8b7716ec5464c8593b6014c4ee4c53993a37a25fecb2318a62ff262fc5e70bbe193204bc0e5012d315670c82671ce9313e0a3950898970eac32a41bd875206f2618c00107320e346df4c1189da1e6248fc503123d2fe6221901097eb299c4fe897913950c267aa927d1de10a9686c8309042a26f214fc29f054a01fa5f8ca2f065627b25f5ca6b0a1a29425efc443202a539a5b4c6cb103641747bc880696bf0ae415b8b5e95672fe45598c1112f2)) (q (ReplayFast.packedGroup 6 0xbb4529454194d229ac1768a6c8a570ed42c743f387e6277a27dca2503be2842278c32d142107fe0ff8a8a887b086410989c287e7279480f89e287bb0c7c56f43ad8952298a1cbcc0b044237c21c1ca13065a27921b2ca11065a278a176cb8510420a363e5949684b729b46448a6e83c7078c2cb40e39ee600040718b4684af1aaca13890f089d091e3348a0f03be294a120c6971ba508ee30f92d90db21a5c508421f94620ca450e41ff948a104452a41eb998230820d4c21f20dd01be15a806e8013131c00441538c7207aa099c3dd1b15039e12381a8815b41ac83c83b30cb630d426f40a98d86327a04ac20916d9023e09c86c880df0cb417640438066335a01fc0350b890066282806e80270e443a3400f8a2e25ea004cbf3176100066f080010012003c032806909b200046548051009e01342b98ddb1a6a30ac66c8dc080130004028804d001e19cc33d8505001226a44d684f080131414007800100a201342b885470a92317c6548009125e2b344ca889513390026654800f00a201342b8857312c226644d289af1599000633e866b0cf6010c339800102de15040bc803f001e002460f86730bce1b94993825b174602a2004c00102f219f4335867b008619cc000816f0a8200fc27d85068003002419f8000801317c433e85710bbe002412c895910b60b9411d80131a1d00260bb8001815a023c00080371ab2348c6f48cf3012a04d41cc8019265e30a4165823100122d4461f8d78815b010c01f86730cf619f433581710a8202b41f28506815b023c62f85710aee4854056408f808600fc2f385df011e193c05689591ab603a41f2843d17fd023e2f385df0ca6003c6298de71b9e14f46ac404381ce0cfc146867301ce179c19c86e70266043c5e98c31008600fc0478aeb02f5023e2b88577242a02b44da90cb011e3562099c0e7067e039c01f828d067236bc6e786730bce1b9c12085df0c9a004c2b88577015a485461484fb238a26dc5f840ad9bd2003c00083530cfa15c42b98bc705ca02b45cc410f81de0eac03640e781ce05d4073803f001e00041a985f10bbe15dc0bc8259021e2e9c03e91d504ad043e01f80e702f2054c66d8571264e043c42d81ff17a6333c1cb8b9d111a04ca0a9c5df0bce19442f882590ae24c9c42d852b0ace177c2f3865126161e74571410f8be2177c12a800106a615c45e240e797fe00fc00780e712b2356c055817123a6043a073c5df0be209541c185df0bce193c073879d0756498a073c00f151219f417285710ae62a0c05681531bd1023e68d8001006e33f201fc28d007e154c5ff403f807e13ec2f3800f000215c42ef85730c9a37a46e78cf3112a0f34047403f82f200fc1b285710aee485433e82e51b4a039c00083531b62155429b85f1041e0ce40a688151f12010c1d691c51a1d0eb66b385e70bbe19340078acf1a460b4460b8a971aa90d9601f85df0bce151c2aa85370cfa49ac3ce817100260d944ac82e512b20eb21b2c00106a636c4055810f1fc62f441b28ccf18f2305c6ac403f833600fc5ff9327003100fe0bc8171002614dc01f83f30ae215dc90a867d05ca343c6d243f38ae215dc90a80e7191a02ac14c88cf159e2fdc68d8c7d19f235640008037012a31b201fc563002600fc33e85e70bbe194c4ac82e50f3a0eb62b88d0f07e629f201fc00106a617c42ef80ab01620954087820d007e0eb424892bc8a5713ec007800106a615c42b98c0707e63684047c08f189913c665a892e815313c46cf400f9bc202a419f800e8153003c0bb85f10bbe02a2278c0010ae237946768c1b1ac50fce0008d5f0afa3682007cde1001e0a3699381790033096c1c1400f85ea177c8718019041e0534000803706a617bc997828d001e4bac6888815075630fc6678c31007e432c2958d58801f0a3400c890b051a006499790e3041e0534357825b01ce20546678c3107e60eac61f803f2196356400784f124ce18f468e44f18a6e34fa1f9d0e30032083c997825b01ce177c2f3864d187e0a648658d59139e02540a68815199e000401b8537099613c401f8d2e851b0064997820f21c60534000803706a617bc2ef828d25d620546678c310aea0fcc1d583e5187e00fc67190cb0a57003c697907c87e7438c00c820f00020d4c2f785df25d619cc2f384fb0c9a05c41588fbd0672090449683f3123e37cc08b852b1bcd15d600c828d265e02d412d4383800215c46d28de919e6306c6b3428d95de438c00c820f029a0a341d580ef0aa6371c68f8938851b2bbc00c932f0bbe438c2f3864d187e0ce4865828d19c615d449c8abd070515d604a90e300020d4c6d880370ae615d429b84c3212a333c2788c1702624694686428d8bce17c4918828d10952bbe00c90e30bce260c57783ab0aa6499a577c6730bce006419c86e704820a644c18c3f265e096c073817107e6273e6f48dcf015a2ddc4e743f3a1c60064107814d102a17bc33d84c30996151c43b8b1109fa32c442f40ad9b4a348c1688d6680330bd4871801900020d4c0568d1107560fcc0748aef0f4e19c2577d0e3015a177c2f3864f003200041a98d1107e60eac93090e3187e35ac2b985750a6e130c84a8ccf1862356460b8d22815b17c42ef8019015a0f9405449cf80020d4c2b8857317362e845b18aef15f102b6056801909f6273c05a8958939f) (ReplayFast.packedGroup 6 0x1efc32e868d18fe10e44628bad056a529a32ec65d1809112e2808576843f0bb428085770896087ca828ac88897110c3b5844b15911dae221876b0d1a10e4564476b919e197661c8bb28897146c21c917f0cba1a649548aae85db04b428085050ed60bb422545b58b6a36d2225c2f50896557c19b8af11b69112e22582a30c8b2bc432a444b94de239455a8af125be112c55988b30c8a500c9548a9a889724d429a42ed825a0bb422545b58cd643c485542ed825a0bb42a4849f85461952176c76b025a0bb4225caf10ac50bb628085050a920cdc2f4955f05ea112c2e990df0d4619b417c865503da0094014885728be0bb2225c5090896110c8c78cbb093d112e55d844312922ff42da8b2288931a94224813f089523963058609157d1dae096850115e24b7c29a86a517da1daa459cb1916762a3c4bc8af4893f28fc34a849f087220bc5da920916e116d65e18c570b6a2dea3b5c341055a0abc6eb866f0ace3e223b2cd8302e20e5a383c56b0e0d11e6341861717c511de3048c9085db19440bd412d85da04b42808a6a825b0bb409685010a0a17f43b58a57142611e42bb84770a8111e622082f51f8a29244fe89e504e2289c198909f203629a428484790b690bb6096876505da1f8e50d8a890fc6223e0298a2e8fc71414198901b0a12463c52042ed825a1414176876b8a4e1aa48b785630392112e22583a32776403c22442ed8eca04b4282876b12b21c043f18ed105d91f8ea7f918e8f0b014c4f9476b8662481480d814f0a12453c2704765825a141417a87650ed6309450d84430f0a29045288a5f145e281428b831f23851e161989205213e053c2728a05150648243e047658d42149c8b785630eca0724093844b00564eea3b5c5fd025a3f1417a85050ed61e145108a0d13ee09c44ef47858d420cc48d086be8ed704b417a86a10a0a1dcc2b182a123a210342ee833106721e143c787910f02208c8248d0f1aa64f5c47c81b30b0e48043b547858bba0d649e480a106a60d6c6a987e31a1e296c6198a4c8ee714248c7476b997a28aa12dc1591a5904b6096850114d61dac09685010a0a096c51c8a272212206c7bc871b8622284a12dc76b0bfa04b42808773170a096c53685090d1a158c206871a8ee7284c4c0899507051dae096850114dd16d615a944e875b310482088a52212053c410881b20d21f2c7bc8e0b075a106e50d904f13d90eb69398773064a1ff418b8315292e17b411682c706ca278426b832d179504b6282812d075a106c5208b2d1469106e221841b0b6a325450d8d410d320ae47dc831f0bff0bd450245b5965a442440d8f790622283a20dca2f165a288a1d6c505148a04b43048a33143e16ec15c8443075a14248a6840d05ea2824138831f13e2412441188210f2246dc9e48a8706a60d6c5408ce500d50eb64a4831f05ea2822123d1bb0d8d04b6282812d075a091c20d8a410b6a14248a68e0b081a17f438d8b848b6b16d4834814f1605106e2ff8a1b151247bc284851914be106c42289ec8bff17fc0568509229a382c20691090e37187c411881b0fb23de43238773051e2cf2123d1c9111e110c12380ad22fe2a22123c51b048e211450743ad8a0a29140968505075a2a2c1d985ff231e14248a6840d0e36442445286ab1046053c4728791111a3fa220dd06922da19dc33f913c875b2a341d68e0b0ed504b628282f5025a106c3c2899d111f32ec520898114191e1620d89950b6a146451b45b59976110c2da8a1b163e2de434c82b50c5a37122daccbb0c3e366a20dc41b133a16d428d8a510b6a146c507851b18d627822dac443015a286c2da8a0489e30cb4624441b932a106c3c285191422278c52f84f113011e1622180ad143616d634c82b50ba22f6c624441b9692281456389fa825b1414522850505ea26644598a8b14121a942318537025a14248a681c908960e8c5c888f9086e01d47078b6124e504b609685ff07661abc3b887c30f821e443d4896106b6426c3c29129197e0f4444781b70b6a04dc20d8955274125863b887c30f2225844478a8106a633924b0cec918ed22ce28282f5133226743528961141226948a682fb08960e8c5c889f115160ecc45989d70522084c7c78323104635f43f449a58a121dc43e288251f1e275a4cec6a522da19bc35f49998a0a291428093b9231d26568b6866f0cee1afa4bdccab1bf925862ff860d15d925665108a0d00a6290a49dc51b146924e628d89c68bb715ac31485da925f2c2434c87fd1642312459f492d94a6145c530491f8f22316a2c0c69b0b01233e5e78c050eea2b42461c51f14911c6e5228a8d0e362a1a44dc3391f1111f6318891a8003000423e48958002361a408c0011021224e0008d1290b7000464d474d80021d3204cc00101311e760008ae8812700040494747800224ea249c00109250936000824c812f000404b41bb800206ea372c00119591a0600088c28cfb00045f2467b80024a92339c001172919ae000940e850300041404277800209da32dc001249d0b6600082d88ca300049ac463980024e522fbc0011125040600081008be300047f645ef80023f822f3c0010bed177e00086808b8b0bc417988fc8b2f182c44d4577846629b22baca0f056a27e2176c2ed14a10dde1a283768ae72a245868a5e8ae3524c21045678bca17b432642ed949e))) (q (q (ReplayFast.packedGroup 6 0x66ca6e94568033006483082210fe206ac110889a8033418405a8619032a088491c84d5003202bc4c282a902ba00bc1af83ef04b619b47ec83ba84b70d7c30c894107dd02be83081950532261405a8221247200643a68fa7067a05ec08d807307ea0d7c0178f73015d065616381592269006626a875b04421fc4830820b016a006428281950e7206041af825a87e3188c2d68dcb2afd0fae2a381d68293130c35290c30cda329432281490986083c35290c30cda329417d81d711fa16620a4c33f0986052432a842f0862154446690df0891086e10d884080c3018419f889c80c322742148d930a0a0fc430883eb0aca16cc0338021003e511c030824b05ea07422d9c89d085214142b284cd099623522ccc33f0ac9016e02d818a834f3f240d390032971163618089268ae702240aa411f81f20ba408f454180a6294a28fcf231e5614f47574225806600d41128842893f0c844e0447d8986016223bc1d70abd105e0f38b248817075c2ae43f38dba1a0c2c6827305b236721d6c3b517f10d962c38670848f1a6c12341bb8d4a06ea15ec80f27fd0956113907721e219f2123c3710ad611141da88030b324a743cb840b1f6d08ee4748ef8844b0c7c9d282b70ed1087e6308a8a83ab18843f540fb81f626bc5a985b316a903ee5a78b4b1699039e26084c511a901e603581d7098a130423e406b83ae151c00b80e701f601e404884170a0201ac0ea821f0bb608944c083ad197507560ea8a6e844b0e0c4c0421f8ae629aa07dc0e703ae005c280870101f616ec620857681f714042a3916f00b21f8c2a040e783ae154c00b80fb00f219546b282bf01ce05bc19c831481cf05349f680e683ab0acc12a40e7813a0afc3ac955501ce226a07dc01703ae151c2a9850103aa087c2dd85770c6645bc2ea80fb082e31a41f9421fa22216ea0eac6d3002e075468b81d70a02105c3808b8b0aee08944ac41d583ae154c24f406ba392359200bc51f025a130c280821f0bfa016403584cd0996128c11d82470a0a07545378a4514c627c422183b30d3e188c17a8a09056a303c540836511b2275c1918213002e1c1c0a78a8706720af21b2c68314120ad41a083250d760be423b8be3208a50fc2c28d18848f08ec10f851f025a130c02c8a1e8477147c09684c30a02087c26684cb0bb61a645c2898110360c941968f79068241e414e89e50a320d9210fc5010a3e04b42a3806b256e133426584c3143607542828a8b14be08ec5358a41043e27b211dc51914d5075614e88aa80d7140428f812d0986151c251806b22de016450d8f8714d6297c528800f150501ae28085050a3e04b426684cb0986154c25181d52376174c11d8a4513ae287c5198a6306421f4c15c869f0d9e52d460788210b2e2a048db82f500d62a1a11dc24710363de411d85db065228946208a268bb7284c6208a108ba7147c545851f143604b42a984cb099a14040ea8a2f0eea274a0eac1d511b22dd20eac29d043a19c4698829d05ea1aec35e82f901be094c12c85e10c2e1d1c0ea885702f5165e5b28b6f1465003e1b8800e85674ee415988c28a3f075c26684cb08fb154c32b42b3a772147c28c8a4684ab463c52241d7889604b40a88255213e45bc2a485090d4e141404e88990ba6449c36085010baa0cc45d2847d03ae3f4c15985770e02165c348869f231e2f022cbc44315521b1a23ec029246a17da12ac44b025a171412a42ed8c2617ba12ac25502a204b42b185090896449c28085050baa11f42cb8d071f7a0bb41f945978baa142431991270a02141433b86e106820a8c63485db07e72e942cb83f28bb748147f9816f01ce0b922cbc9590e0210f41d987710f8a176c542915b14f511f60a8812d04aa158c280847d1a0e15da23ec5d50a12449c28085050dc20d0415188e507e629a45248a3914ae284c4e5862f0426219c2b587ec889704b40a88255224e1414225847d081a1524970916f2222165c07dc92d0e02145c07d4597888625645c583b30c121dc44a4900d0f8a343c05090930422176c278ca19090f4764542447da29a175428482ed08fa343c5dd444b8a021414225854925c215da225c5d505da112a23ec63303c21794326444b97ea28e2176c63318d10956096815125ea15245f690ea843f1a6431684f082a3054450f850502a2291410f812d05da05442dd8a8d0896171412a444b96d6110c22582ab2abe360c3b28307064a05c489a82b308ef27c4a278a868897295434989d70c120ecc22189f1141218bc10982b506463e3c587929d1b1e208c6cb8509123d09563b9914c843f1404537815185da1404096850502a22dac10f8dd90556360c3b2832502e20c1c89a84870566231451c8a13108a279210fc505025a2dac3628501043e110c12a83250ffa32ec1a0917f114a0abc284814f0ac610bc4498cb902f509565b5844304aa1a348bf8439118a24ec49c89e10cc20ecc68242558886294c315851b087224bc34c8597155d087e28083830a0a14044728a6d0d1a1b1c40d8f79166232dc36c4151825a0bb410f81512abe0c9428284770895054630982ab0c6a08740a8891b182a095223bc4430556197423b868d03be10e446282b70caa17145ae4477888611dc5978c27179e182415c8271289e2e0423e8c7a88ef110c1da951708721f0c32c8699161211dc5e0465d8886) (ReplayFast.packedGroup 6 0x49042c640df811e3aa478781771bfa05ac74980851dee042473c81751cb204bc0a581971f9e0be42c688150e6e1c8c396949b023e0b442248eda811f0aec78581031bfa034c06f8e9306be020c787816f1cb20d7473c808f09da3c4429e818b031a0584281873d064a28a451d872106162172047cf0f06ba39e40478f0d01be3a4c0b78e59029a0aec78581031bfa034c1af8083059a14f40c58b250b32312c2638a7500b2045a166cf0f06ba39e40478f0d01be3a4c0b78e59029a040c6fe80d306be020c7888395059a0c7402c818b164a131c2cc439586ba39e406f8e9302de39640818dfd01a60d7c041852f08c6108a18ec35d1cf2023c78682bb1e16040c6fe80d306be0b3420c805908c6265a166c2bb1e1e023c7868f110caa3c4c1ae8e7901be3a4c0b78e591dee3624535844309c21f0418e846309021c4c7819157059a2a0c2c88804863b020c29642bb81be3a4c0478f0d05764d1c73c42bb811e3c3406f8e931e1e05bc72c83ab020637f4069808303132cd40a6859882073c3c2f080df86ba39e407c8045011e3c340a6810307de0d7c0418f13063a0aec6e3846326e604843978719048a3b2c10680df1c5e47a499d923309b616dc0c48f1085773bdc081808f1e1a3c4c78783a91dfe05e472c84570776023c78683a91dfe00dc1d28f0307563c2c1ae8e7901f201141f7835f1b1202241e48cd126a60fe44cd84750e2e3e7c3be82bb26a24faa1aec08f1e1a36341ca83ce8207023c786846f111a39e407c8dfd06be020c1ae807d07160eac1d281031e163c4c98b935d040207f42318ecb1db6069c267435d811e3c34041835d1b8d11be0a7818702f50f3e0478f0d0282020c59284d923a60eac92c439582821af4372435d81f20d7c231812102071ca4081425b8756025a0d5c3e50356498a0c4c08f1e1a020c9a993cf1e05023e78781891cb2096c7498395011e0fbc77b8187010636341e78a7725fe11640bd82cb05a23bfc765835d07d20da478586830b66124c73c43cf84b606240c3853f1e160f3c1ae817a879f0624645425b84b606240c3818508de0f3c785446f83123964041853f08b23bfc89d85d31cf10f3e04784ed0312128c0418c9907c2141a0c4c189079e3a4a0c4cf0f072a0fbc77b835f010611bc53b81791bfa0bd40c4446f82f211bc6fe888d05be39e441d80f926661c3c2528b2888df05e46fe83ef1dee0d7c0c4c14f03121cf42f99333046220ec64292731a1d0f3e0b78f0e82071cec081439581062fea051d277243d023e04784631e2211ac73c813b08ce3c0c29d84a3014637f41e790571d25028e788808f08c6119c781846b1cf204ec2518c9913463c3a047cf110a76020c0518f0307220fbc04740a39e2214ec0418f0f06be016c0518e79072a44ec74943958946020c1af805b014639e444683cf1bfa32641ca937e879f0d7c98e83c726fe3262051c0a3079d016e39887290f761cec02d8bb888471d9c3ff43cf8ffe39621e4c3c9074a3c0a1e4c08907560ea47858eff26a60d1488d439587d205e464c435d810631c218ecf1301060e741cc8f0b18e23bfa093c1391531042618e81f702123c2c1ae8e931dee3f3c180833b02123c2c07681f71cb204f4026807f05e208340938ecb020e0b4418a89f486bb0eac1d38c98821304240c387d682133be477b831d1d2604f40418d8d024e48440838109062a0d742ef85d70926122c1618d4b1e210d7609e812700523be418081f71cb2027419e8ecb05a227d219ec09d041a375434182fc863b05ac78741f782ea3c3a09fc47f0ca10296066890d122d020e78785d5014a3a4c0c380831cf23fac026814103ad02961af853703ee4c7c6fe83bb06be14dc0fb931f1bfa141428081791cb202940588ef7030e020c73c804d019a4bfc1688ecb027e083403f92bd0982075a052cdfd139627149189109231e38bc41180a50f220d620fbc0831cf20cf42828231063a0d7c29b81f725fd0c7606980cd1bfa48c471741f781ea08c40c5873b0e6607dc6fe92311dee38bc18e857283ef04440a78187291506360c38340814b04d443d408383363c3c0418f0b0aa63c342a48f1108d63aa429b818d014705bc0bc897b1d25020e0418f0f02f237f4041819b1d52036c0988f0f0a6e062c39d873d0e5217cc0fb9379014a3bfc1e3937f1e060d7478885ab01450d76787816f0a8e3a4c6b68f0c83ef3c3c04280a382de3a4a041c19b1d52036c78781310a6e362472c80f303ee37f40c5873b0e7a1d0447587290be61c843bf8787262e36cc42e84410d3e0ad46d487090e8a1fe43d280831c5e012c0eb84a308b60e541e68d3d26f24cb43a18423001a18041ae949081074e745ab936f01060f241e78c63014507de72c819b1d52036c78785371b1217bc78685471e2217dc9fd92ff0e764dcc2d5934911d611bc2398f03056a0e9438487a508b634f40fb814d01be176a2fbc5e11e1d17be0cd8ea91e1e14dc2d985e182e23a4a2d9c4a301b64dcc231846d0b6632622edcb591c5d06360c688ad1cb117560cd8ea88ba704e46fe80d303161cfc3db89771e062ebc6fe80d3011e0e7c78945b3a2ba3c0a2ccccdf0e7511260d38eca87df034c0668dfd077748fc717435f826204d473c833d911a396212dc1711e1d06ae6bb90f10cd648c2065c0cb173e032c69040af832a)) (q (ReplayFast.packedGroup 6 0x194033801d016a094c0c282df05f9007603480df00c610dc282819b00ca0c742af801d11524fa200ec5050336157c0318067012244444c480df081a019400e802100d235941709037030249b443c8885109a210443e87f707ce1d4457383f0863b01a406f8063086e14140cd85250d82037c032806300ce01a41a086e306620ccc170889503010a8606f806300d20aec1c684350a060f8418e886900c601a421d91010c660a8428483bb10be018c034843b2202539c3e2882522f621ca1ddc94712d61a144bf431d80c6037c034843508760e342818dbb131210340328b2509b20c741dd806301be01a421a83c70096002c206827f0b6e490c70343bb80a225cc4ab8943094a246218ec06500d21364028804d0d524a7c24e8509087e21a41dd831d12a21f3c87f43bba14a41743e690ff11090e5e19c93c6871b2624028804f061221e21aecd4301bf217c025800b00a20d741c6839701be0d921cbc835071a0d74025805100820cec19c8eb301061bcc09881fb1a2a41f21cac051009a149c9ef438d8096002c028804d1ff23a121bbc30b10810d9679a83f91e61086e43c821b10990d7e19c865286bb012c0058051009e3bac1fc8eec863b44744a1430b809e012caae42cd8f32136215dc06500c6019c034936284ff2fec252896484d718cc4c4804b00ce0a8c199913284bb1884809424f8a1a4292125c18111460612123cc3b0d9508fe04e88f70bbd08f629284f909ee17ac33a929483f318cc33941f78c420ec4208840883a3182431585152212208c40d87910f363de47d58dc320b61b5c38a826b0cb255920e1cd4d0d7d063610c8246827f0c8454a4071a4be550c1d380b524b64c0440b8070824704b42ae411f83be213407384c50982195c62185531f59042670e8eb082071a940e690a71d92132467740cb819628a459281031f8a29e450a81090eea2732084cb2502063f1406582c3142a29e44c0942514e9040e084810313ce2c940658a2910da28546c289ff04fe500c53a86030f8e29c2084c9e7019628a41938a148207032c51489e714f20cac6c28f8d13fd032e0848a790196040c53a40cb94f221b4065811f1476048c824881b1ef241a450a89e70d320cb431686df0a122454a87412381962c944368123139a360c89a8613016219dc1b2839682472c9419182f513fd047e53c80cb0c2249cc43684d50cfa279c4778a650886047c50a40cb82c229940a780cb024628ec4c289cd2a1e070a091c6090245032e53c816114ca110c09f8a3b01961f046c289ff064627341558613142a401c9048a72827f05845328985139a0c8c4ff91c9142a279c08fc699065a10e45254109964a0cc449591d1213e480c4ff850914e605845258a15056a15ac34e893714c9040e3698a1514f21a644c08b85065a206c4f38f79211e543c83c40cb829e0584a268a64814f04148cd408f874a151c40e405f81fa04a49b2813e801738dc02f8e21001605dc721400b80be388400581751c85002e6f6805f1c42013c715804d1c32007c0338e13025e023c713800b014e0744118810301aa032a053ce13009a3864165885d0e4a013c715812f00be38840288e3d000e391c0fe8393131a032a005cded00be388400582cb014e08f4065c33f0105002e0268e19009e38ac0478e27001621c2053ce3b009a38646f6885d0e3e1c943c18711019649c42ac80511c7a0e340278e2b157a391c231859306ed023e11f8924801738ec0268e1900be388400f806700d215e40058e2703a211647218e4119ca097202fc04f1c56013470c801f00ce061c09880a700be389c0e888710462023c6f6824f0f4e384c0c28103021207f4723410980a238f471d838d0462013470c813100ca01a40038819079a116471f8e410aa6339426c410380a238f40278e2b000e391c0fe839310320f1c081408f814e017c7138067003e07440278e2b016a092c04181fb01b2023c0268e190262014471e80070066040c71d838d20f9040e010806906c5017e053804d1c3204c40288e3d009e38ac0328067006a07e40818e3b02121e9c709892500be08c43928ce90f4638fa084c04f1c56029c0268e191bda08fc492808e8207013c71581f9006a013470c813100a238f4003838d020637b4127823f0dfe24942f98e131c864ccc0b78e1a8207040c70980a70f4d040e0278e2b03f200d40268e190262014471e806500c6019c034892500be08c43928d1f0f46042471f40a7809e38ac0268e1900ca018c0338069014e384c081824f01b23424041811f1c4e249411881091a3d047e00d8ccd02130f9472141038596013470c80a71c26217439280330262014471e804f1c5637e472340a78596013470c813100a238f40278e2b004201a416f8e27020604246f6823f15ae1d243a5838d0e1e38ec9c780a6821305e4721410381b2020c026804f1c56386419c8e3901bf0ba4426408f8f4e384a02fc2d110b9002e11f82d1001500fe29b8345006e0124100805f0f161dec5ea8419081e00fc9ba86af08c6133a041c08f1d52042473c80831e1a040c2368f0308c6037c8ae8c988207037c72c808f1d52042473c87ff0e563c3c39a816b02ee3a4c77b8dfd010a16347e740df811e07dc75440839e1e023c754814b021239e4041816b02ee3a4c77b8dfd010a037ca8484d91dfe0eac7858fcf26f2) (q (ReplayFast.packedGroup 6 0x15c1cf8a09011606dc01a80f707d6085e3d4882107e103de29c84bf0f661d54290841308224e844d9898f12ce05244dc408b948a0fbc1ee85d90b9a282415b81130462022c02b40f581ee03d4272408b8ad2110c1ad89b11172480445d909b0e12085c3ee84690d621e4c3d683d107d6035c04587fa87bb110c50482b70ad20fbc1ee870887df0fbc50443f1863e41221f7c31f1f7d0f7652280570ad20ecc30287eb06b626c490088bb2136269c3ee839f08d21e4c1e880d70c7e0fec2b841139412291408989791d2e2b92089c9d7148a066c50481b90e4e22e43ee814f0f261eb43ef4057948a28247cd878110423e3c7cd87dd0f5a32fc08988bd0faa4174a2680850766015c06b93310e161ccc1ee815487d7110c1ad8cbf026e116a1f2c22d02ba0c5a1edc50f01950e562a58394879f40dc32d817e84ff12b428890ec8167141411183b929be0d840598020839f144c34b882110361ebc7bc8fb321120db46474165898e132400f92ed04fd02ae0b281ce80d3045c26786791ed5009e0138023015601a210bd10b08b5022e5ec87b480e318f403840118116086410b80108203040408d43cd8d4611e21e4c06b0ac90f163419155218650fc8b982f926fe3462135c19d0caa159415782ad009d02be13580ae8037149c354801a824b04c46bd812487774d1469d86468743152c00b423f82025372005c00b047d01c600580708247002c09141038016040a1cac00b07d50e36005840a86ef002c23b40198016006203cc00b00f105460058150853f002c14f40e78016039a1b7c00b0895075e00581d6825b002c096436780161712035c00b00d5005e0058016821f002c087435d8016384218ec00b1c2d0c4e0058ab0861b002c6f9430b8016375a0d4c00b03510b860058cb8859b002c3d542bb801633ba054c00b01510676005819c8543002c3d8409b8016026a14ec00b107d0a6e00588c8852f002c48e41a38016068a13fc00b0cad09ae005866484cf002c48d42498016205a11ec00b122908be0058912844f002c48842238016241a0e5c00b0395087600588fe8437002c47e42118016088a0e7c00b101501b6005806c823f002c47a40eb801623ba06fc00b11d901fe00584e880d3002c47340678016237a032c00b0539018e00588d880a3002c46b404f801621da026c00b01d5012e00588d48083002c469402f801600ba010c00b00fd007e005867080370cc4374400b80360084005804b003d006e005811f00360134185832500820f6c42f404d804221f2020c0210016006c43e8855109a019c02840218016006c08f86970042037c206804f0096187c36b882d1f2217f4020828f05060cbc0268855109a0146189883c809b037c31e800b00c601a403240418c3e092200fc22710f9002e42f801f01be002c21488590c1201040268021003647d4442404d80362104196884c8083002c00d811f00a216e410d400b90fa006c08f86970042007c06f840d00a2012c026861f0bfa41e441887d90c8e190c101800b019e073c46088370082153461b8e8d1eae267c098805d0e81010608f801f033614dc0288041009a39bc1088c6d06de33da108c13102723a220e7c04b0016047c010801f01be0144027804d18aa099c7798eeb0a9a11b47774065a35e10da010c021045d007e010801b039e032c108811f043a006c06581cf00ca037c00f840d12e6422441986fb1f45087608f801b0d2e374406541cf839e032a0f1c5fb0ad9073e010801b0da62af40e785130a6608f20e7c06501be007c010801b081a018c028804f0082012c0268069107225743128695086a24fc2818515001642248b4821d0a8a3bc47458f55106212d425880cd0b261f9469b81e320f90196032801b0da600842994065964a006c08f851300c9047e010886480cb0084592827f00ca037c6068f6a8043047c06f81cf009a008402884990aa60a5c00d411f839e013401080df00a212649ef801b00c601a4a5192ab10aa221408f8436839f014402680210932019403482cd0196037c03180690876006c0e7826b0f9e1f3481e8f7921120a6c3188760853725cc403894a84d7037c00d81cf00a201340108499094636aa0e7c50f10d1008606f806300d209ac21d826b05420a6c00d86d30a62053c284801b004201a40b0885505763f94186883d063e0aac05a954304a621240e783668577006c192832b06ed0a86135835c853709ac00d86d306ba49ec298426b8a46217c434801b01be410442c8429165a21f211ec051009a3dac4808f56845f0e8400d421d9f2e1b5a108c5130a1e255a00fc06300a201a400f4067843a0a6c31a8f98803f16e421d401b8542006c15d401d8a0208f200dc01b1f8a26241ca8051009e217c43c884d108221940f290e0803700743198983003a18cc135912701be10a400d801f0a02261c327401f9312217c43c8869108220f442c88650c4e15ac109860d1b91006e00e863304d6037c214819b13121b0403280630036007c010806700d2192c19c87d10a9214941e285e7042208bc902814f11ba0bf416f8687174a217c43c898b10d100764c480df081a018c0338069086e007419c88b505c20ac488885090a4a217c43c8869110a21f4295886485c314140cd80650042019c03480b5030a0bf468582df06ce1bd200ec06901be018c21b85050336) (ReplayFast.packedGroup 6 0x5bc74a813108c625c439581790be637fc04284d3248a0f1c26d850680b73abc0018e7b1e56016c29b853d0a763c8c7948f25075605bc0a384d11d2a118c919897102f238dc3958dff01ca17cc26983c70a15016e02d805f08c63cac0018e7b08e23c847578131019a062c3a08089028e000c73d80451b4e0154796824501473b3c31c926c81133cb41cc839d1e3e0d1c791405f800639ec75780cd26e6017a02dc377000636fc7928eaf000639ec098805b12e2017e74a803782de3ca2006c0cd1d5d000e00681071d5e022479580030a7a14ec7918f291e4a05040a84003801a060c0838eaf00063c940a080a3037e2adc2688ccb07520eac7908f1f1e463cb40248037269e04a402f8e950052114c052820303fa38dc77b827b1dc5028e0018f250f92041c75780cd00063c940a0800d03063c8402480a31e460e3c09d812900be396c015818b0e8600cc39d8741078e31b43c1878728de108478f834501820dd2051c0031e4a154c0018f25001a04ec9a782ca8007041c04484a306ee041c7578139094600340c180891e562a4409d950d1e524574790839108ce2d7c3d987b90f061e1c1bc837306864cfc0018f22801b369c051800d1e42125424780bd2a1a03f432840bd801a3c84247849501123cac0838eaf01463c9429d80bd08c6060c6d38167078e06ac79183e307c206040c281050ca106ae09c80db152210720b3c00d26fe3c82006c1071d5e028c792813901123cac29d80bd08c6060c1c88bb90f661ed43c185f3116e0dcc78f8343001a06ac79183a706c63abc1e383e302ce37fa0d5c4630306028c7928391020e3abc09c80bd01123cac29d8bb90f661e0c1bc87b90f0e000e06d8003084203062d88f2c814702f40838eaf01123cac0db853d1e460eac79484891e42118c0c18da7111a4d1c54f8e9500564cfc7968f1f072605ec1a281ab0182028c71b41b7819602f60838eaf111a396c09a8089017a158c2448f211e4614dc231838f0306041c75780891e5606dc3a1873b078e1e0c9cd93751e3e0d0ca3740bd820e02241bb84630912154c790888d0596041c757888d1cb604d406685370306062c9f087411c6e0b4405e405f8282041c7578da7026a017c72d41838306041c12d808906ed060e44683e706d2096c0448f2b0912154c79084031c6e48fc9f0818287cf0da412d810701123cac791856307ee1224790436984b6041c0448f2b06ee50d41b4802b1e464da41fb8f2086d32234083825b269e154c0bf42cb820e05fa12dc25b111a041c75780891e56032c29e853b1e463ca479283ab1b764d3c0bd425b820e3abc0448f2b04b63c9429d80ca84b702247958da709123c841fb84031e46096c71b413781b604e41cd86c8820f0b3c0cd810707d60224908813707ce3a5209bcf251cb604dc2318f2307363cac29c8bb90f6a1c842f9949b1e520b2c0bb950d164a37fc35280d7129e0cfc99883c7107645c41b485850b0d0fae794810702ea466c015933f2a190f7e1d3950c827b5434095c3a724a1041e0cd8da7027a46948cd810702560eac34084d8825702248d28489014e2a7c083833b1e563c8479183f71e3a2bf418a812b05850f460bb8dfe825725bc52a8329144502ee8ae950c81130f4409e8da701763b8c19d80891e3902ee2498667041244e40958029270d02261ef8e3707d63a5404483d107f6001c13683f101761c5c3ab888d1e4a396c7968137073e1c0a1fdc0cf07dd0fc61e881fb07df0cfc77b43eb87a20f9e0b58f2887bf0f449c0802322710f461e892bc87bb05c479443d187ba369c249809d07a222342428f2509223c841c880491d5e04e423180cd1e5254341f4836f013a2ee459287b90d063cb41b482451d9d0f761e8888d090a43d489c950d00561fda1e8c88d227605ea066c0d3019a3fd46ff4193825a157a060c0d9019a3bdc71b8193019a38dc04680d91dee036c79180c91b4e0f7c1f380c0878b457479043b3873a3cb2168c3931e590b3e0ba8f2884ef05ac74a4217a3fa38da0eac5f30fcd030613b80c0837318f409641b781b61ef20a8c3ab2499044617a83c48007036c1fb800281ef03e45de405780ae044407b84db023b227428284290336159461780e70a69044652a84db083e1a1207bc0f713ae282419181b90af24b5476740f781ee015c00c8a3281ef03dc0888ba9154208542fd82ff0ad22aec367881b1706044e1da81d4822303dc04589d681ef015c2b48a09151617ec18f86cf235e208c4f88ee514a9022e15b8adc80af28242218a4506b60474230845b0222128c02b8897036e51340a7808b164a066c0a8817e80af2824522844306b6015c08e845b08c2181408986b10b0603dc3ed9201059e2382089cc830117044c0458a451412110c0db944d029e44d433b866f06b604748fb845a81ef208c824408b948a04745228a090886022c0db944d029e1dc41ad846108b6085c3c787910f02208c07b9200842f0d6c30283b307a21f7c29c819b183106de1ad87c30f821f143ed87a9104a480423080f785a24122045c0571412022c2bd80f7103649fa07bca0900ae022c522905d0afa0adc2b484430ee21c2407b8469036d03de504805701162914221857d01ee06de10b845a81ef282402b82b7011615ec2be8a4520ba1dc42b484430e120ecc35880f707a21e4441183f081ef))))) (q (q (q (ReplayFast.packedGroup 6 0x288a090c121020a2b22095c33f0301048629a81a91a2d045619c87d0821704b42b2410785f20bec10d826a820b0d9471c40fd83ae159206ec0dd01aa381207cc9d7139614644e440f789fe0702079c5530aae04b206bc6a11d91034e58985650195033618f800281930d4401740c1974a548a05ec44d06a1004e06080bd21d60c944988fc50026276c5068a0b076e0864304904910365594507401381820bd400982b905ea004c87583251f8a18cc0029423054a1de4413864f0bf21b3a060c6331262001417a94231a1d02f6002863315b5004e4988012800b001419c90ea808f01240238eea81670584299823c815718540594041808202aa05dc205034d02a614e8c00814b027405440a38886545204bc69305a901461d48db8800b0ab4157833f05ea025c002804f06de0142002c2af003e025c2b38d930672001497c8f89062e19bc33b867f02161afc448808d82ba00ba002c09705ea0014155833f0a66023204bc2fb05ea0ce400285e9055a0aac19f821b0536192c32482bb059a216c015850702c6058462840058bd20ab415582af067e052417a86a5061a007c17d86bf19ea0014325864905760e8c42d8fb10fe6400401ac17b1afe0612002c6a5055e0ab418686bf0cde0a8c00f837d000a33d419c8ec905560bd40ec814908c60cfc2b38f890362025c01a8c5d021243d455d808506022b8201ac6af162a2a7478a8eab1e2e3b3476e8f1b0272036c01a8201008e534a04bd13b093a126c1bd80df0a61023e0b08530811b343c28f80ca80af015c5404085810a0c8c18f8aa28113127c50540878b2e282c19589da80bf017c4f94085827e2d6a02fc31f14150176504805b863e28ca026c9090b2d010e4fa8329141100fe05a825312661bd41d38062802700acab88013144a0524514802b046228cc45380339442074451140138056000c0099571019606745a1402b9a1e000a009cd0f2ae228cc45381cf22122882006c08d077d000e001800d0006032401f802b1e5254340bb8dff01ae3c8c2ab812a800700fc79280031cf600ac72d80f3002600cc71b80431e4643d479484a502d605dc74a8dff010e1cac39785f30e32253c207936e8087004c29b803f1e4a00ac02180130a6e00fc015950d074e31c479483e1086a03b46bf817a80873cac29d8eaf1e5203b409e4033802600fc0218f2321ea483c12f80031cf600ac72d812f0066011479680d107dd010e01f85370056369c1ef8096802700fc79280031cf600ac72d80f3025e00cc6d1804308aa0134790839100261c8c39687b727ca045492984bf056a20349498201219d004e0158e5b000639ec097873f0f3e004c0c58eae802700fc792804d1e420e440158e5b00863ca40018e7b01e6004c791855712e9004e7948277007e3c940218f29000639ec009854b1901004e01f8f25009a3c841c8802b000639ec72d80f31e560fdc07b8421002616b4796404d807e3c940158e5b00863ca4a8680031cf64dfc1e383e107d23c8c6ff839b00b6017474a804d0e1e4e7410b404d807e3c940018e7b0056396c019804d27c901760799377216e021a02dc02b007e54347928f2926fe0f847918eaf0a0a04da026c33f0106080c7964043807e3c940018e7b08da3c84231802b017500fe0018e7b0056396c0978da3006214dc01f8eaf019a010c0c5873b0e7a1ca439087ff1b66217422082b525821d8c16982011e59010e018804307663c8c2a98f28808700c401f8eaf019a14dc0018e7b0056396c09780331ae500fe0cd803180623c8c0018e7b0056396c0978045009a01f41c583a9074a3c7c7908f2d1e5201743ff8463099e016c01f816b1d2a05dc6ff8043040207f476781a71dc500fe0188eaf1e5a3c8478f8f23000639ec0158e5b025e00cc022805f1dc6069c7678201007e328202fc033008a07f46a4405d9e5a3c8c0018e7b0056396c09780330e5e1ca439d805b00ba080c77b833f166a3aba02dc0db01ae0f44757404d80623c8c0018e7b0056396c079812f00b6264423181210e5e000c73d802b1cb604bc0198045009a020c79680dd073a1c1202dceaf0056396c0188f2301b6000c0c48e7a806300ac1d580311e52016c0c38dbb02f5016e1d58eaf029600de26c80ed003d00c601881691bfe00dc23180031cf600ac72d80f3025e49241e381210e5617cc9ce93e11c6d00c601b84631d5e00c41ee8dfe806f0eac6e34031800639ec0158e5b01e64c5c394873b166d00ae1678eaf006e3a5479480031cf605e46ff80d313260214757805b0a12017c01b8e951e5205e46ff80311e4a43d40018e7b08c611b479083a3070200ac04480ef05c10226936883b04a62b62042ceaf00b6142402f80371d2a3ca40bc8dff00623c9487a80031cf6369c042846308da3c849f383a30d460e04015834f0ca102160698003132639ea018c08501a600c40018e7b01f23c940988045263a4fe465593490316119425380890e7631b478f873307960d540ab81550dde137c10a82b903ba06d40d240899e4a000c73d846308da0f1202fc05b00be151c794405f828e000c73d8eaf0262017c794816f02f23a546ff80d31956062c231873d12d205442f98f1f10a23c8a02fcf291d5e03340a3805b000639ec0988da7011e3c8402f84d112d2133c0a8838b1e3e3c8c796803f0145017e75780031cf6) (ReplayFast.packedGroup 6 0x5be12f82ff1436281418f849682d71e1450341319446150450740999022441404c939080fb01f403a8436818f152c0b5400f8d36003a053c0a714de031c52280690b7617f436388250df6047c0b08501047a032c5fd850918c9031e07585ba814f01a42fe86c710363de40638131159255d4816851509f6029c06541318e36289a063c81b1ef23dec19295750a122084150838314265154482815d02b229a412b82b280d317f40348a8d0d8e206c7bc80c7146204c4536908f163904c60348a8d007e29dc2878e0b11e1031e0348a8d0bfa05bc3634069826228c431e85fd007e29dc363882310361e443ec905d02ee1aa4529841504ba2beca73820314da14a4223919907864b5c4f780c7148610cc56581c71f5633fc2b4856b1b460e6403481d50b8105de01f8a7710fe220c5308a5302b717f436388250df6208c3ec84150a22097457d8f7f0a8a080c1cf84af18dd04c62fe86c7066200fc53b882310361f6482e8a5302620584a738a6c826300fc53b8fa720d204c44ea415794864104529403f807e056c5038157151a47243fe8981143900fe0ab8a8d0bfa00fc536903f14a500fe5188157151a056c50380030642275401f8a43221205be40d8f79062228720adc15b019a28c20adc157151a000c19189d5015e066c8e38a43143a21144f7415782ae294c284815b061e29b20abca5302b629b431e83b50336064c02c895f2226110c2f689ef0bfa055c363814f2591055e221916f150a15ac2fe86c7104620847728a31143a530c0ab415b8c7a14948b78a850a020074a9b83c102b601645308a530712064c1b88f531eae3dd42358e84807f140408f86c3077a46bc0e5946d07fe093401f416b8a8e04b20b3c32f05ad02961bb833f0149058e0cd834082bf066c0c94157a412281a0a9c5230a024ab40ab85010a46089ca5180a716e63164a9b8c95085e10c47d685230782111c0b184c5043617ac2fa8c43040e082c4d58677036104ce07091fd1ae1029e2918501187a029c31e8523255604cc0cc85591fe21262099c6d521e2148c0538501026617ac2fa85e30782089ca518b730c7a4aac29b815f09820bdc47c843729f6020c03a81531716345c19b82910476067c693415384be0a1c0a98903035a162c693878d164e383472389631d1d058e29183c1088e2ce424c93bb0ab5057e2918447167212649dd838c814f18f4280852325564ab4053934710de3faa0abc0a7268e0dda0aac3b506e2145c55384e682a32a2455c80531559051e0798e0282831a8c2d2404f809e157a09fc16b19c104f609a87671b65034609780d0826f223c50d41318c0227bc37c8a52813318d404c40098012007a095c8fb160d03fe1b38c5881db130c1bb40cf811e019c32a408f80ce0afc2b3889a80d3033c67d406786ce01a4033808f0165026e17982f1004101a61b38067011e14d417a8068811f019c1988d0703c24b848da82f125da19d42fa82f306ce0084699809b0a59019e03386a91a0d019e09582f500ce023c0768431085a0afc18c8b2502c214c42838c9c811f0bc417982bf00ce0c647f5812b043600841d1808f0931019e17982bf013a17d411682210456019c1a580ef041e0d7401081d31a660b94017833901fe46d2095c2f5057e04ac0a682e5041a0a5a095c14705ea0bc414b4123a86e5152090c20303f63bd2086c821105e3e1204cc22901320a0414440bda47e0a0a05bc1ed2006256a052c051067605a47d3405180a202f40528121021a08845c78b7f04a61aec35e8b4104421b1418c85df0cb602dc2618451005a3752086c0a5017a092c110825316fe0432090c161047903262aa8016817b08845bf8253168203241108b7f04a62d0418c80bd2a922e3c09181610b2a248205ec25316fe088405e810d9682032619d8f88817b0884aa48b8f06ee10ca05bc4ef0a0d029617a805080ab1ddc10f405184422e3c5bf82530d8a49945a08f8906320cec052805102c205740c280551aca071416c806700d6141a02ac161016d01461298b7f1aa608845c7805116823e2418c805522761ab405e81a129da126205ec05104a62dfc6a98d5704422e3c9328b411f120c6405280550d5a19d4333833b0d8a05840ca815d030a02dc6b28001038a032205bc3770a0d01565a0916d251a0cec02a85a0814b51640a282fc80ab1aac052814d00aa168a052c377013e0b32028cd530662014204fc1610a0d0146a90918680471844028400b828e0ab414d809f00460014267804b067e364c1cb84cf164a2c5c0a3848308f614c444886c3275e057c0059470813f027c0a3817900960ea4156829b0c220fd4326409f828e012c0028023099e0ea4156829b055e205415581790a0e111c361816f028e159c6c9809f017a13f4241800b02361d1c014868927de248a011c33f01ce01ac07382ad028e0a6c15788150096364c2b383a909460a8c1558005067e0a3c2b0802301fe51c419c8ff324da0b6c0868891014a1494863909f10ae1a2c0f780b71bde2e2a05bd09f17161c0404481310aed02967f985090a6a037c05281b10d16076c68b8b8b0b7610f48024023828e012c1a480e7055a0a6c15788151b26159c25182a3055604ac05b80250046046ca618cc10eba0cfc2b082a305560014147833917161c040908525218e15dc3458def011204c624388f3001e)) (q (ReplayFast.packedGroup 6 0x2e4a0b6c2ff0d8a02bc52a904f13c219a419788c704aa16d44fc8a350c1e271c3938a4c80c3442451a8b8514a201840988985019e271c7c789f882cb05dc8bd8b850d8e171c0b2851b02d9059636991751b361a5434c8e0b064a286450d8a170b72437c3418165069905de40d905d2a2e05b62218a0f0d3245d4284816922122e148e68a3514a226140b1416985fe208440d8f79209e2784334832f20d245b44fc92f902b2057445f9209121e293a0b1c9c713821a648af415590363de4411879b0f221b4c4b78a0f141a422431588811efa2b4c50c8a1d06da45cc50b413b93fa463c4fb4137875235a2096c52d072e14c2089c17118b9042e4e992a9145d03f62b4817681df130c0cd85270325036682e83b5049e1434271865f060a044a063c00f015f04d468340998106024619c801480fb0d6c18d83af036653ca03aca0501b643b479d8a41101e006437b8f8f13a5006e00a909f0dce1aa43508091003619e401e84f10e0204c48a580688037005437380910d421aa484f80cb0cf213c43808131099e0dc47a993e71eba150c2078958802b006c00a909f0d820a8c4be865501324e4413e80250b35006e00a92270216443c1ca85250a1218eca08909f116a15dc0d384f102620ed401f833f003600f609b8a88803701640348565081a163a00ac19b116a427c00d90eb0fa21494863810b0aee1a2c284803f09e21c040988b8b051e18a42228015055605ac687807500fa282a00dc03d015e29ac280801a815f00f484f88b513da2a0c5288a5f015e1f844338a1a815f145c88e407d8c5e09bc0f28371127a27d200ac7d1072a3dcc15582af06ce026c07e80230016005203ac31f056e063201ec19b116a01640c988b500b203642a8803d116a427c9f38551018e01640bf813b018e36040d3403d916a01640968565081a064c0cc8525213e2d140a7803d001e215c03e8075030a09d4732407580ea03bc0f78df480fb278c4f589e502aa278201ec00f116a01640968565007a109421582e1068100f645a80590326149442b816d213e22d402c812d0aca01f40f781c903324bb41a088750d7208c416e801d04e621843c6401d8cce0cf401e401b8a4a1ba437586750fdd003e09a83d9003604d40078059003a02bc198819b02c60f248c982a9054e46840e4830b05f9007600d8059026a411c0d2400f803604d4823801d14be2a0c5358a51001e128c0b481a58662066c0b183c925da1ae20b4c13514a20074535801b14be145c82389ed015e290486a8753143504d6198810b826a19dc19a8091033619dc7c486770216024435386a10d5219d433385e50bda17d4116822b0dd60d041ca820f02b200bc0b480cf17ba212c1c38b7d100216241b5835082d3083c6b28c2d1c1203f41588429036d04d633b831482674af473f40918d5219dc198831502c214b4048412586824ba46fa410b8662461a07ac1e52319036e0348a8881b3066c0854011833601e2006c00d14de14040068a6f25562914291844714aa036426092ad1f5a51042b0813302d20694142400d801a155452a83b50886036429b84a30a0a2914304894d2212208c410881b0f221f643d4905d08ba116c07a835506b62a040088a8b03fe18848368dcd1d6e0d645f38135046a4c7a008c505148a4424411860901b2221c44584c50982183c950829f150e27c40089482801b03642618a8d08c614dc251800d0a12153c242911d1d7e3a2c7b0880f01b63cec092400d94aa036426081cf0ac23d847b683fd1c8600349c041cf94aa110c2518a45231e442441087a908b60d4c7b08ca707fa48fc72140d98a9a073c06c8a54839f054c53740d98ab2154c20684c3151a221c4458537094603645458c2f148a15642a9840d22122294411814f03021e44050835881b3110c2fe8b850c423afc41188210fb21ea4323864308ba03642df85bd177d071e11b8317062a17b411682c709ad07165f580ca8287072c0a184c7003d050e0ba8173189e0fb40a18c4b1b22071a0a1c17502e60fb40a18021041a19546c881c48397066c26781cb0d821a8417a86bd047d072e267817502860bd435d86bd02021b0c66a81171ed9071e6538a40838b094c653883b158907060cd80fc836f0b8415588dc836b18cc1af41b1a09e282a0d6c2c7005d016e4e089f3141a25e450b404380be010c02d83290ede28920d5c04d00bd06a610185c2834b0a2c72141a18556099c31a83fe82d705ac4fa40f781ee07e201fc1a1034a00fc54441a5810606840d281a70352024438041a98352069c889916f003613c40a98131171617f41198b85231a208c13094da8353297c00d8136834f14dc28485250a4e4ec452b830f14bd069623181a1034a058c09b805902bd06960d080c70952118c0b1813700b23da20d0c1a1034e4b840d241a78c6615bc89385090a4a0e540d38a37231e295a0d3c4a91ed2153432a41a5834218cc2b7912722de13c4380895919664424411864f0fca44443078b8b0262219c50b41a18c6615bc8938a611486442441081a122de4b845428a3129a20ae450e41a18a12149480f8a6c82c70cc40b1419f94120c8c4eb4199a20a483c2b2418ba2f6299a0c4c9d7128a2a0200ec1610039061e5c288230fb21e6c2fe850d082a4b1c409874e830729bc513861b142505e679c8f3d0a763ac20bbc4411b6d) (ReplayFast.packedGroup 6 0x1afc016909f008e013401786e7244e474487582fb05f2468c00e80831bea00a401080e101ca04241328eef1dda14fc752402980ee031200ec09d0cde17b484f8015067e226c0018a2d005201dc5ee801d162610cc05a811880530cfc0319301010a0c9c084401d802a000c19f8bdd046201cc01c801d0b2a00a409488af1cde236c01a83c70e1901ce0a38073021100b6023804d005e1a8437385ed244e43ac84f93e71f6a0e241c381c3005a01ec33781f51bea2f7419f889b02122c4c001801d145a01ce1808112809b0054065804d02fa01ca03fc4150b02172c40440738d42489c03989dd009a427c595807f05ea2bca03fc69b0ad617f46e94073805e1a8400a956123a201fc02686a1244e0054039918b163501ce02686a123a200bc02c86e70bd617b4875909f002a01cc276831680e73d8403993e7091a3602026c6a1244e43ac4f6402fa1d64744a80802f009a28bc28485fd00822fbc513404d8d42489c875909f009a27b417a816e809b0134a8086a1244e27942fe82f513fa09c4509404da3a214241878040808f005406540458bfa277418f8b8515ee2bcc57a80d9103500be97c86c10d42480c8d0865b02ba00bc37385ed1f1219fc8e895010bd6142487580150d7e128c240835106a6032c0208f7f17be29aa021c04d010d00de319801a8063287c3668a10804b0a6c40a8f7301f500060cd814b00020eac01b40018002133c0188081004a052c19f80830002072c19d86af0d7a0bd417c8197004220541c583a91bee02540a08043008e35dc35980dd035604cc79f845f1cba3f2c798812f0b2606a2021d211010619546fa80450086190487d82e916162c143b78b00812b4a340f6809527ae4be468740818002016419d909f004a0cfc32a920f0087468c6fa89ec804b00040e5833f0676009484f92270cee1a848598d5d1bf60ea41648d010101009600084cf05ea00c40a5833f0676010c141827d01c20be40108123075200940614043800200c412f814b067e020c0e586550676082405b81970042205405d83a91ca6010c6a38044816f082497c906923fa02da022c1331e6a3cfc72e804501a1010e22f80430585020601282e4800302f417a8081067e0cec0188001020e02fc84f91a301fd02fe5d580be820f068c8da91a3024902fe19f86550946117c5448a8b0c5a33c2000c0830caa02fc000845f13d9000604e82510d8a46d415f85f100024ba407dc4f3008102fe04e86c1213e2bf435486e7234611ec240920f0bba048416c8589017d02f60cb80bd05f246a205fc0fb1eca3d6476c8ef51c8e0fe411c80be81ff483c6fa4081832e020419f833b017a0834104827d0246000c061cac11a1d02f61868d648103441c12f814b067e195419d82f505e2472404180ff01c2008440a83a9089e041c090827d023a009456082e503d219fc16088d1018620ec04081510ebe3652012c27d1a5602f412c91d5004a4e0208ec3a902ea05cc16f81bd194e479c41d8aa4820f0ea40d78d011f92227c0ba82531076329c0de8aa481ff0bc40a5833f06760a0c0cb8815089e050c68040118022041a069ca8d01a6298462080f681a70524546811d01fe00440cd856101a61424251848501ce01048ba83ad0d323afc7458295027903fe214815681ef010408e80f701fe442440d8f7902be295c0b6817714c618ac54986d90a120c94150870082ef48ec09a870082db1a2c346923b14c5057e56a9108823b03dc07f81532212206c7bc88230f2201041d891270c1229bc346862b15261b6428483250022066c6ef85610abe557c651840d01ce272c1eb8235010503de07f80f71472047451c84290c22057a07bc16d02ee184421494e1014203dc46389f1113a0a3c15589d70c16084c0758243146505de0b68a45247604d44ac416d8da605b40018177138a08740d08dad144105de190821d144105b602084290c22538491f92ab077245740b6862b0d1a10a427985090dae20bc3e58be1287a29745f48a5a82db184421483b906c24aac96e818f079103fe53680ff000605b410e8a3082db0bfc18f8321140e06844ea40ffa476149409a8a3102da0c7c07f8a0682db287491d813514620054192863312be52d453041699992075c4854131a276238a032c4110762208c40d87910f361f647bc93c107ae07dc203906d20b642241348b570e3a2b0a020c041026205a452a8b8510363de40328a0f25b2415419285090542107a0b4c131170a20840328331141e006c84f85ed149e3fcc2b5869d0aea53441e98a472a022922098ca5100ca010406580af14aa283c34c8dd1149205a440d8f79209e04c20b4c065221203ac51a4131a11e2782032ca23141e04c40328a551f8a2784123831f05ea27e2032ca0f14462ccc03289f882bf06d400a40c9866618ec00d40658da6019417f82f5159101965078a230cd2413c41686f7239a45ec4e389451499018617a80a68083283c030882110363de40b68a5102ee0bfc0638a550d324b648279079064a278428486690082029c26d844302d20aca020c509018e15d40af84c3019213342658a4705660194a6894550782293c93a804082ef05b4528806110363ebc7bc8a0f144604c41888a55002a3f1417a832513c247b44fc416d80c2206c7bc88230fb62084507816d144604c415c8149033a291c00b84410d3e))) (q (q (ReplayFast.packedGroup 6 0x2a060d3c700150016002800a817f03dc005403d807a002a05ec63d0325019e033800a8027004c00540bb8c7a03ca05cc2ed001502de081800a815f36f400540ad8c7a0722054c1eb0015028e6c1800a813f2684005409b9816002a04acadb0015024ea12800a811f0c0c005408d9162002a043c75d001502165c3800a8103229c005407faae2002a03dc985001501e633d800a80ef0c1c0054075a53e002a039d101001501b63fa800a80d718cc00540638c62002a02ac61300150136307800a8097193c005403b8caa002a007c1610c7a003c53785fd029e1b1c40d905d28d60102011c0af001d000600091870076000a000c66f0cee00041a0800300460aa401dc9d9064626f2011c2f9009600ec00580230562423400c804d13e1000600086be80970f940028341032e00041a5801f0caa310c67a8f891a66012a026c9e5015a277a01dc03b009a4b9402a94a313c9015628d8040809b003c4f8403b801e27c44f1851d0081003e171800b001e467c026805500460cc4063852d13de00ec2fe8063165616b436386f7057a2bfa02ac023018e2c92026c3310046031c09a86ed0b5e013406585af13de2e1441087cb00aa018e47d89ea80ab308c9da404d960a2bfc0958b0880970b140d6400f80460b8c007813506621ba42968331213e5404063800b01b60104065818714d203d4509404781a6036a01ec005200d00ee97c9157038e0dfc0ac808c80732da402040378dee46b4401402f8a2a0102005c00b151600bc17f8a1b1a821a6401b881b1ef22e5c36c4037805e002c5458a1b1666281417f8d410572042c884917b1482084453e402f801600bc5458a2f14361a646e88a6b006e20b437b910901d6290201bc00b151600bc50d86991ba229ac517908f0835002600e83311f8a0ce435081312a6e111c29488e3070a45bc250912d137604fc2818171086603c4004400b808203244f6800b151200741928331145e3e342ff400b943600bc29b86af17f6014c447800b0662006c2f68ff300e900d68168040805f032c017800f15160874535803515122c340b28a5e806b00bc10e8a6b0886003c54582ff03360bd450d8a050d320ad401a80550ba2172405183231986274c192832d238a27b201ac02f14360bd450282b5001e2a2c34c821d14d6110c0cd84c301da07040208b970a12103421c85c9217a0cb419180b913da059c4e9402f945e00f417a8a05063e0adc50d802f14be054c0778a6b1516351c22186991f7100be35b94b515160c9400a40258d2e181a011c3310039008607e882e80171ddc0e2400580160aac00282af067e00dc59280250042008c64e809b025a047c0154021804a0cfc01b8005005e002c2818021063a0f84096841f006900862818020804b0cfc01b8005164a002c15182ad055e01b40a680230a0604b40124037809a002c157833f006e10a42828565069201b201bc02f0016001419f8b25099e0c4c281852f022e079c18e83e1006b0514733402f867200da011c42700462c4a005c339007200d4002802f164a00ec36982ab05460abc19f86b3008e242c054800b0a6232ba023c03906721b1401782ab067e141c04f950325e20c54a2f866f0cee08fc0bd4039806a00140178b2500760a8c19c833f008e04249918f73020a010201ac005005e00ec36982ab05460ab41578339067e192c324810f0072012c1d383a300c614cc09684470d86024c01a888d0fe61274aaa868b0b2a0bf404780471716349c70080c080c7043c002802f164a00ec1518339067e32740bc85070542011e3698d1680732224017c2ad005e043c01c402f867e070403c82ab067e242c017800a8077001419c803b0a12045402382a10b75011e01d8509022a001419f8063008e141c189406380d60ab419f80e70ac600e601c821a807700ec0318005164a0ce49e38041148a2a345fd90ec80d70ce49e38005164a0cfc283806b021e14c464e402f85560cfc017406b867e0aac4858b13001600be918802e80c700ec026c2ad067e039c01c821b00f2159201dc339006e00ec0018005067e0c4c28382ab067214cc15080288077001419c833f002a00ec29a804780d6311201dc2ab05460abc19f8501018a06dc485842f0016070201cc2ab067e05140b4402f9ade0602016c847063e214a014cd3913ad00862988416803b43ac010802f003a297a010c6a1244e427c01091a3003a00bc00a80cb008229744f18a11082a07946fa91051dd9008635082f5005e0054001802100525582010c01505f61a84913909f003a00bc37385dd00c6161c065804114ba278c5088a5b082a078c3d09400803b007401083710081008601086a1244e427c8d1802d003a011c026802f0dce17748e886c1007200ec7988eeb04ca09b404180e31c7900ee01086a1244e427c8d1802d003a011c026802f0dce17b436093e71f6a4b9c41581c31bea0fcc01d866f067e226c2d4810917920c9c60140398a12105403f85a901ae285c0f28dea805b008400e8047009a00bc350922721d6427c8d184a51e723bbc0f2826d179a39041b88fb51ea500860008341005e1a8491382f90dce007402685eb0bba43ac010402985c6343a010c015051e427c0f9814d1a9a01640df84d10562008450d88f305c628ba010c3090a0e02d409b401d805e007484f90eb00b22a0a00ec0d70d42) (ReplayFast.packedGroup 6 0x3ac52240018022009c0008a8d1c16000c0cf805d003229144b69108800300440138001005f067c001400181960044013802f146600e42fe8b8510461f6400c8a45083200ec14783390532191c31180008077004453780cb170a208c3c885fd0032291420c94ad014214c402840398022009c0178a33000a00ec05180e90072007c1d3807280730044018c05714dd00be00880cd141100a68e6917b0311009e0088031005e009c0618a32804f0bfc018802f000a0044001802900aa45dc0138093000600a402a8005010627c419b80a911d246041a040318072008c0178031000a01dc04e8a2b00fe270c0018083047201ac633835328ea455c04a803b013e0e8c98388ca807300e4011802f00fe000c02980888073008c017801300621a9c047909f064a001403b8a31143a29fc4f782b90c0621ac1908038806300bc0358013007a01d488394fb0082142401889ef14da321c01c4031805e00f406083250062008c0248a2d05724aa403f89d0809300bc018803d220e01aca7d804101820c940658005010601d428486930092013401190d70096289c643807f1385012e192800500d60ae4954808d0095013601189dd05724aa403f89bc8093189c2b5860922120ec4876882310421fa425d84bd0f221e6c3e589291f563df46e180d50092098c839403d806200bc01180cb0082032401e804d0c1244241d8827f1046289452e8b6713c5013602080c900d600f4002804d012a28da026c06b000a12b40308a3f0afe28f4026804a80c301ac0028094807b004c0118a3114c22a144f788670fc2340c01cc07f13a900c601780cb007228440188040807300bc0358075220e53ec020850913b6284c643807f138100c60098a1d00d6001413f803c805f0104018802f00460bd4065817d0e0100c6017802305ea032c01880390aee1aa404e84b90f3a14a406982c106fe037a01cc02300d2010447d84f0806300bc35480cb006218dc2cf804106da1012018c02f05ea01a40658041019223ec0c389ea805f0bd40538e0b170a00bc40f82f5014e136c20f402f85ea029c0658b8510364174331824f0081004636980310072136c03080cb006200e4008802f05fe019450b917b00c6206c7bc86d30082055463980790085018e8bd881b1ef21b4c020896f2112018c50c40659a16270441480af13b500be017801105720ca417f80310da60bd49548d0b1a4d00be06580310022077c19482f514fe180c27a9212802300bc50580390062027406586d3057e0bd450e8bfb00ca137450c896f21121e544168a170dee25140084065a392276c17a8a1d0da6382c3168a11198a09e2017c02f00ca00e436980b280cb032c01c803123920afc34c809d037613740208515021a34a43e5882d0dee45ec8e68065128a2aac4ea40658d3204343e58aab14fd00be01880cb005e1a64020862b0dae20b437b917b239a28ac68589c2807300c403280670072289c50991c90d960d5c4f2403980ca00e2033c2ff00ca1b4c01c818280cb00c403282ff00ce0bd42bb406785fe032c36983db231e44746238a0d105a02248d780430db5019601882f500621b4c0328a271426029c53691c900ce00144f2904f105a1bdc0378a69010a062a037d1c913ca413c41686f70f2a299c4a291cd1395019606586d31c16374202dcb2d008100c6369805b00de00c4019ccd3030500c6065805b010e00cc01889c30c16282c34c80d08063032c040805b016e021c019803116660104031c063000a2704368803d812a2832018c6d30d9a00f45128b33006100f636588250df6206c7bc86ab00821454450905500f6128c35f8683141627040458a168067020406580870d9600cc599803d0d9a01c42fe80410a2a0194506403d816e015401e40338462032c02d803300b6021c365881b1ef202dc7ca81b113b9021e05b805b0102032c52c8323063e03645108071016a550c002806d04923fec2ce8086816f016c05c8d0f016e032c365881b1ef200bc84440d3888e560495a40b9816e01bc02d86d30172334c365881b1ef2107c84440b9816e1a5402d808101724224478882d000a1bdc88486cb22f60c7c5158249144102e601780ca816f016c0408a2d16662862037c05b0102032c037804080f73224034406f97122da481f9041165a296418f86031442289451580b72a0a28c202dc0810196016c037804100f62da4191816280f7272c305832310c61a64509406f80de016c509804120822cb403d8a0c80df016c04086d3056a1a64020841f0c561b5c417882d0dee442400c8a39235a0f4a02dc081211e0584075823d0a1201bc02d8a0d19762714305921280b71824884881b1ef2422402d904f242626f44f5832512f2169c4f4405ba112276c02d8a1923d60c942d3406f819608c406c908d064a047c0b0823d09d603ac8478a0d13be413c4c0882f01721db4031806f147d020606b89d9010227cc827882d0dee034c00c884513ed034e8e689be8103034c06b86d305de07c44ec805f108a260404089f681af034c06580d713ea343c19091af13ee03660e8804081af41a44f9814f211e1a644fe83db0df9034e06989f50c3627ca069c0d30072423c4fe40d393b227cc200904e81a3218c02040cf9422436c50940c7950e534453140c5833602f2008d1cd1381002631e80088017004400540c3819e)) (q (ReplayFast.packedGroup 5 0x2fc005d505008100260008003008e16ec15f802910421f2ca1e8a63013a030c007828d045e2a1a001c2f50002002c00480030022016c4fe40118006002400c801b0d06000400e8cd31882066c00880171bc61a9417d8101079d007600180090032000400582eb1042008400b801d0d32186c15a8b8d144d00860cd8000803b000c00480190002002c2fe802109860072010c00100160bac40d8f79019d000e00c805d0005002600c801b0002002c0a980211412017451982eb056e208400480c6804300040a9800b0042008c175881b1ef200d45128b331421008e00081531a1e004418f81cd05f6282c00480ab056a28b46098a208043000400589f513f627cc00483110572554c50140198032087400040198002006c17a80210016008c0cd8019032a005c1e682fb0c3a2e1408d881b02fe3de400782b317ad008e01080230006067c19180248043000449a801b8036008417a8031004e00ac00084c30016066c0e080ed0006010428482f905f6088c09d8323165a272a015c00109860bd400580a50742070400c819529ea02b408d8e64804f006c000802105ea00c4011819b002e000c19182f905f600940ca811b030a02c429a804e804b270407c91b91395008617a80210036000400585fd004600c40128a67144e295c2b48240804b31040088002804728244fd8c4113f9008600d8001001617f417a84c30336007605e80410a122fbc019401b8002002c00d84c30a46031200dc0010a02047c17a800b0bfa006c010801d008100864f989f5140227ec0108310803b007402f8a171422282c1758025104100765998699145628942b4844112a640b200dca8114c628245198a1f0ad21a7c6e940098d06054c088917322ba5272000c02700020024011802a8023289418f89fa8013009c00480010046032c0b5801d0bfa01a400882eb10421f2c3c48bfb09e23cec31b8a0b0192006c15b8b8b064a21aa008c4b30021007603f800080231bc402f40098002008c01380cb00263f14004800319a601040c380448013032c00080131f8a008c02084150012016400e8339010617f4013807100064e4c0168dcd1eba004418f822513b227ec4fb8acb0526144425584af0f9a31bc2a2401181960004011884f02b62892000c027002200bc0008011019600e401d809b01d642342fe8b85148a0ce4411804104a61e44649403b804e00445048a1f007228cc01d8a45235e02d44f8804305ce01b201dc011019618248848271104627c43c882991582015430b841900fa2a0201cc1b30002009c00880cb0082000c02e80eb211a00e452283390d8e0c6c4118a810f22324c5bf40398c12) (q (ReplayFast.packedGroup 3 0x40018091007e001c2158425003d001e0028003000202ec048803f08fa026400a8333220a33ac00380410c4210342fe85371d7e2e147b481390322208c39f87910fb20f543218203024d001600180010122004c01f40038002000c023800f017e002c0008003008e003c0028009017e015c03b8a870d1e15ac0208a0909b616ec50f82b5012e24dc4eb850905660034052400f8012000400180470a6e17f4007888b110e282450f8e0b014e0ad42218b85006e20843fc880f100a3cecaa586b50b9e128c25b85bf03360eec0dc8d50801f000c05380010006002c02340098002000c0238009001e002c053400f8002) (ReplayFast.packedGroup 0 0x1c00081c1000a0004001809108fa00fa003c0010336)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31698 : (runProg 6 (evenMask 217) (s31698,get4 s31698 0) p31698).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h42 h46 h62 h64 h78 h79 h91 h92 h94 h96 h103 h106 h116 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u28 := (R u92 Z1394 92)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u57 (R u42 Z2952 42) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s31698 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3833,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z986 4),(R (R Z4946 u15 15) u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1990,(R Z5535 u103 103),Z1990,Z1990⟩,⟨(R u53 Z2757 53),(R (R Z6855 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z175,(R (R Z4110 u15 15) u79 79),Z175,Z175⟩,⟨Z1174,(R (R Z5046 u15 15) u79 79),Z1174,Z1174⟩,⟨Z2220,(R Z5749 u103 103),Z2220,Z2220⟩,⟨(R u121 Z2945 121),(R Z7268 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4340 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1450,(R Z5213 u91 91),Z1450,Z1450⟩,⟨(R u78 Z2378 78),Z6078,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3352,Z7667,Z3352,Z3352⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4654,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R Z1813 u103 103),(R Z5370 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2582 u58 58),Z6462,(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3876,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1058 117),(R (R Z4967 u15 15) u79 79),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2055,Z5583,Z2055,Z2055⟩,⟨(R u53 Z2809 53),(R (R Z6945 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z228,Z4159,Z228,Z228⟩,⟨(R u96 Z1216 96),Z5087,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2241,Z5817,Z2241,Z2241⟩,⟨(R u121 Z3026 121),(R (R Z7410 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R Z515 u15 15),Z4400,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u62 Z1509 62),Z5255,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2426 u15 15),(R Z6162 u116 116),(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3413,(R (R (R Z7753 u64 64) u94 94) u128 128),Z3413,Z3413⟩⟩,⟨⟨(R u1 Z814 1),Z4692,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1848 68),Z5408,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2661 u116 116),(R (R Z6562 u94 94) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3692⟩⟩,⟨⟨⟨Z88,(R (R Z4056 u15 15) u79 79),Z88,Z88⟩,⟨Z1098,(R (R Z4998 u15 15) u79 79),Z1098,Z1098⟩,⟨(R u57 (R u42 Z2086 42) 57),Z5687,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨Z2878,(R (R Z7030 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R Z328 u79 79),(R Z4212 u103 103),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u121 Z1270 121),Z5131,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2273,Z5846,Z2273,Z2273⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7487 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4522 u103 103),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z5292,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6298,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3472,Z7797,Z3472,Z3472⟩⟩,⟨⟨Z889,(R (R (R Z4906 u15 15) u79 79) u91 91),Z889,Z889⟩,⟨(R u117 Z1914 117),(R Z5451 u91 91),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2690,(R (R Z6650 u64 64) u128 128),Z2690,Z2690⟩,Z3737⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z4085 u15 15) u79 79),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1130,(R (R Z5026 u15 15) u79 79),Z1130,Z1130⟩,⟨(R (R (R u42 Z2161 42) u46 46) u58 58),(R Z5721 u103 103),(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R (R u42 Z2161 42) u46 46) u58 58)⟩,⟨(R u57 Z2927 57),(R (R Z7157 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4286,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u92 Z1329 92),Z5173,(R u92 Z1329 92),(R u92 Z1329 92)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5982,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3256,(R (R Z7593 u46 46) u94 94),Z3256,Z3256⟩⟩,⟨⟨(R u78 Z635 78),Z4608,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1750,(R Z5320 u91 91),Z1750,Z1750⟩,⟨(R Z2504 u128 128),(R Z6386 u46 46),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3550,(R (R (R Z7839 u46 46) u64 64) u128 128),Z3550,Z3550⟩⟩,⟨⟨Z924,(R (R (R Z4926 u15 15) u79 79) u103 103),Z924,Z924⟩,⟨Z1961,(R Z5485 u91 91),Z1961,Z1961⟩,⟨(R u117 Z2739 117),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3840,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u92 (R u68 Z1004 68) 92),(R (R Z4951 u15 15) u79 79),(R u92 (R u68 Z1004 68) 92),(R u92 (R u68 Z1004 68) 92)⟩,⟨Z2001,Z5551,Z2001,Z2001⟩,⟨(R u62 (R u53 Z2761 53) 62),(R Z6878 u46 46),(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4118 u15 15) u79 79),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1179,(R (R Z5051 u15 15) u79 79),Z1179,Z1179⟩,⟨Z2224,Z5792,Z2224,Z2224⟩,⟨(R (R Z2998 u106 106) u126 126),(R (R Z7286 u64 64) u128 128),(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4348 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1469 u61 61),(R Z5219 u91 91),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2401,(R (R Z6098 u64 64) u128 128),Z2401,Z2401⟩,⟨Z3359,(R Z7676 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4662,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R Z1817 u103 103),Z5389,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2608 u116 116),(R (R Z6489 u64 64) u128 128),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3880,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1065 117),(R (R Z4972 u15 15) u79 79),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2070,(R Z5662 u103 103),Z2070,Z2070⟩,⟨(R u53 Z2819 53),Z6965,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u78 Z256 78),Z4166,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R u96 Z1222 96),(R Z5095 u91 91),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u42 Z2245 42),Z5823,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u121 Z3037 121),(R (R Z7433 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4410,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1566,(R Z5261 u103 103),Z1566,Z1566⟩,⟨Z2439,Z6210,Z2439,Z2439⟩,⟨Z3422,(R (R (R (R Z7765 u46 46) u64 64) u94 94) u128 128),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z843 65),Z4705,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1859 68),Z5414,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2667,Z6581,Z2667,Z2667⟩,Z3710⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4060 u15 15) u79 79),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1108,(R (R (R Z5004 u15 15) u79 79) u103 103),Z1108,Z1108⟩,⟨(R u121 Z2123 121),Z5692,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2895,Z7038,Z2895,Z2895⟩⟩,⟨⟨Z334,Z4230,Z334,Z334⟩,⟨(R Z1282 u91 91),Z5137,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2278,Z5856,Z2278,Z2278⟩,⟨(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R Z7500 u64 64) u128 128),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u92 (R u68 Z589 68) 92),(R Z4530 u103 103),(R u92 (R u68 Z589 68) 92),(R u92 (R u68 Z589 68) 92)⟩,⟨(R u65 Z1692 65),Z5297,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2482,Z6318,Z2482,Z2482⟩,⟨Z3489,(R Z7812 u46 46),Z3489,Z3489⟩⟩,⟨⟨Z899,(R (R Z4912 u15 15) u79 79),Z899,Z899⟩,⟨Z1928,(R (R Z5458 u91 91) u103 103),Z1928,Z1928⟩,⟨(R u53 Z2722 53),Z6662,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3754⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4092 u15 15) u79 79),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1137,(R (R Z5031 u15 15) u79 79),Z1137,Z1137⟩,⟨Z2195,(R Z5728 u103 103),Z2195,Z2195⟩,⟨(R u121 Z2931 121),(R (R (R Z7172 u64 64) u116 116) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4294,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1358,Z5182,Z1358,Z1358⟩,⟨Z2322,Z6006,Z2322,Z2322⟩,⟨(R Z3260 u128 128),Z7613,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u78 Z680 78),Z4622,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1763 u106 106),Z5332,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6400 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3570,(R (R (R Z7845 u46 46) u64 64) u128 128),Z3570,Z3570⟩⟩,⟨⟨Z941,(R (R Z4931 u15 15) u79 79),Z941,Z941⟩,⟨Z1968,(R Z5491 u91 91),Z1968,Z1968⟩,⟨(R u117 Z2743 117),(R (R (R Z6710 u64 64) u116 116) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3860,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,(R (R (R Z4957 u15 15) u79 79) u91 91),Z1023,Z1023⟩,⟨Z2033,Z5560,Z2033,Z2033⟩,⟨(R u117 Z2782 117),(R Z6899 u116 116),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z207 65),Z4126,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1186,Z5066,Z1186,Z1186⟩,⟨Z2233,Z5798,Z2233,Z2233⟩,⟨(R u57 Z3002 57),(R (R Z7306 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z440,(R Z4358 u91 91),Z440,Z440⟩,⟨(R Z1473 u61 61),Z5226,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2406,Z6110,Z2406,Z2406⟩,⟨Z3376,(R (R Z7686 u64 64) u128 128),Z3376,Z3376⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4672,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u4 Z1827 4),Z5397,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2621,(R Z6538 u94 94),Z2621,Z2621⟩,Z3675⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3884,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1076,(R (R Z4976 u15 15) u79 79),Z1076,Z1076⟩,⟨Z2076,Z5675,Z2076,Z2076⟩,⟨(R u117 Z2833 117),(R Z6995 u94 94),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u78 Z268 78),Z4178,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1231,Z5103,Z1231,Z1231⟩,⟨(R u42 Z2253 42),Z5831,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z3060,(R (R Z7460 u64 64) u128 128),Z3060,Z3060⟩⟩,⟨⟨(R u4 Z551 4),Z4482,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1583 96),(R Z5267 u103 103),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R (R Z2451 u79 79) u103 103),Z6222,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3430,(R (R Z7781 u64 64) u128 128),Z3430,Z3430⟩⟩,⟨⟨Z859,Z4718,Z859,Z859⟩,⟨(R u53 Z1874 53),(R Z5424 u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2673,Z6606,Z2673,Z2673⟩,Z3722⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4066 u15 15) u79 79),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1121,(R (R (R Z5008 u15 15) u79 79) u103 103),Z1121,Z1121⟩,⟨(R Z2131 u106 106),Z5697,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2908 u116 116),Z7077,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R u4 Z341 4),Z4250,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1305,(R Z5145 u103 103),Z1305,Z1305⟩,⟨(R Z2290 u106 106),Z5867,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64),(R (R Z7538 u64 64) u128 128),(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64),(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨Z618,(R Z4544 u103 103),Z618,Z618⟩,⟨Z1706,Z5302,Z1706,Z1706⟩,⟨Z2489,(R Z6333 u46 46),Z2489,Z2489⟩,⟨Z3498,(R (R Z7822 u64 64) u128 128),Z3498,Z3498⟩⟩,⟨⟨Z911,(R (R Z4916 u15 15) u79 79),Z911,Z911⟩,⟨(R Z1945 u46 46),(R (R Z5463 u91 91) u103 103),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2728 53),(R Z6673 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4098 u15 15) u79 79),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1155,(R (R Z5036 u15 15) u79 79),Z1155,Z1155⟩,⟨Z2207,(R Z5735 u103 103),Z2207,Z2207⟩,⟨(R u121 Z2935 121),Z7209,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z384,Z4310,Z384,Z384⟩,⟨(R u96 (R u92 Z1431 92) 96),Z5194,(R u96 (R u92 Z1431 92) 96),(R u96 (R u92 Z1431 92) 96)⟩,⟨Z2334,(R (R Z6025 u64 64) u128 128),Z2334,Z2334⟩,⟨Z3319,(R (R (R Z7629 u46 46) u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z687 78),Z4630,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1782,(R Z5352 u103 103),Z1782,Z1782⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6425,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3589,(R (R (R Z7852 u64 64) u116 116) u128 128),Z3589,Z3589⟩⟩,⟨⟨(R Z967 u91 91),(R (R Z4936 u15 15) u79 79),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1974,(R Z5498 u91 91),Z1974,Z1974⟩,⟨(R u117 Z2748 117),Z6781,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u53 Z1038 53),(R (R (R Z4961 u15 15) u79 79) u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2044,Z5571,Z2044,Z2044⟩,⟨(R u117 Z2789 117),(R (R Z6916 u64 64) u128 128),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4146 u103 103),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u96 Z1210 96),Z5079,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2237,Z5806,Z2237,Z2237⟩,⟨(R u57 Z3012 57),(R (R Z7387 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z478 78),Z4386,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1498 u94 94),Z5250,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2413,Z6146,Z2413,Z2413⟩,⟨Z3386,(R (R Z7737 u46 46) u94 94),Z3386,Z3386⟩⟩,⟨⟨(R u78 Z799 78),Z4680,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u4 Z1834 4),Z5403,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2639,(R Z6550 u94 94),Z2639,Z2639⟩,Z3683⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3938,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1087,(R (R Z4994 u15 15) u79 79),Z1087,Z1087⟩,⟨(R Z2080 u103 103),Z5681,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u117 Z2845 117),(R (R Z7008 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z281,(R Z4194 u91 91),Z281,Z281⟩,⟨(R u57 Z1248 57),Z5111,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u42 Z2258 42),Z5839,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R (R (R Z3078 u28 28) u58 58) u64 64),(R Z7479 u46 46),(R (R (R Z3078 u28 28) u58 58) u64 64),(R (R (R Z3078 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u4 Z564 4),Z4500,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 (R u92 Z1637 92) 96),Z5285,(R u96 (R u92 Z1637 92) 96),(R u96 (R u92 Z1637 92) 96)⟩,⟨Z2459,Z6266,Z2459,Z2459⟩,⟨Z3446,(R (R Z7790 u64 64) u128 128),Z3446,Z3446⟩⟩,⟨⟨Z882,Z4727,Z882,Z882⟩,⟨(R u53 Z1888 53),(R Z5446 u91 91),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2680,Z6630,Z2680,Z2680⟩,Z3729⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4076 u15 15) u79 79),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1126 u94 94),(R (R Z5022 u15 15) u79 79),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u42 Z2151 42),Z5702,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u57 Z2920 57),(R (R Z7117 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4266,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u92 Z1316 92),Z5162,(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨(R Z2294 u106 106),Z5966,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R (R Z7566 u64 64) u116 116) u128 128),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z631 78),Z4600,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u42 Z1726 42),Z5309,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2498,(R (R Z6346 u64 64) u128 128),Z2498,Z2498⟩,⟨Z3534,(R (R (R Z7832 u64 64) u116 116) u128 128),Z3534,Z3534⟩⟩,⟨⟨Z916,(R (R Z4921 u15 15) u79 79),Z916,Z916⟩,⟨(R Z1949 u46 46),(R Z5477 u91 91),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2735 53),(R (R Z6685 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4104 u15 15) u79 79),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1160,(R (R Z5041 u15 15) u79 79),Z1160,Z1160⟩,⟨Z2215,(R Z5743 u103 103),Z2215,Z2215⟩,⟨(R u121 Z2939 121),(R (R Z7237 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4325 u91 91) u103 103),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 (R u92 Z1438 92) 96),Z5204,(R u96 (R u92 Z1438 92) 96),(R u96 (R u92 Z1438 92) 96)⟩,⟨Z2345,Z6050,Z2345,Z2345⟩,⟨Z3335,(R (R Z7659 u64 64) u128 128),Z3335,Z3335⟩⟩,⟨⟨(R u78 Z696 78),Z4646,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1790,Z5359,Z1790,Z1790⟩,⟨Z2560,(R (R Z6446 u64 64) u128 128),Z2560,Z2560⟩,Z3596⟩,⟨⟨(R u4 Z973 4),(R (R (R Z4941 u15 15) u79 79) u103 103),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1984,Z5524,Z1984,Z1984⟩,⟨Z2753,(R Z6808 u94 94),Z2753,Z2753⟩,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3835,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z989 4),(R (R Z4947 u15 15) u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1995,(R Z5536 u103 103),Z1995,Z1995⟩,⟨(R u62 (R u53 Z2758 53) 62),(R (R Z6868 u64 64) u128 128),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4111 u15 15) u79 79),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1176,(R (R Z5047 u15 15) u79 79),Z1176,Z1176⟩,⟨Z2221,(R Z5751 u103 103),Z2221,Z2221⟩,⟨(R u121 Z2974 121),Z7273,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4342 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1453,(R Z5214 u91 91),Z1453,Z1453⟩,⟨(R u78 Z2383 78),(R Z6086 u46 46),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3353,(R (R Z7672 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4656,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R Z1814 u103 103),(R Z5372 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2585 u58 58),Z6474,(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3877,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1059 117),(R (R (R Z4968 u15 15) u79 79) u103 103),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2056,(R Z5656 u103 103),Z2056,Z2056⟩,⟨(R u53 Z2810 53),Z6953,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z249 u14 14),Z4160,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u96 Z1217 96),(R Z5088 u91 91),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2242,Z5819,Z2242,Z2242⟩,⟨(R u121 Z3027 121),Z7417,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z517,Z4402,Z517,Z517⟩,⟨(R u62 Z1518 62),Z5257,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2428,(R (R Z6166 u64 64) u128 128),Z2428,Z2428⟩,⟨Z3415,(R (R (R Z7758 u64 64) u94 94) u128 128),Z3415,Z3415⟩⟩,⟨⟨(R u1 Z817 1),Z4694,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u68 Z1851 68),Z5409,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2662 u116 116),(R (R (R Z6565 u64 64) u94 94) u128 128),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3696⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4057 u15 15) u79 79),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1100,(R (R Z4999 u15 15) u79 79),Z1100,Z1100⟩,⟨(R u57 (R u42 Z2089 42) 57),Z5688,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R Z2880 u64 64),(R (R (R Z7033 u46 46) u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4222,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u121 Z1271 121),Z5132,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2274,Z5847,Z2274,Z2274⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R (R Z7488 u64 64) u116 116) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4524 u103 103),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1659,Z5293,Z1659,Z1659⟩,⟨(R (R Z2477 u46 46) u64 64),Z6302,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3475,(R Z7801 u116 116),Z3475,Z3475⟩⟩,⟨⟨Z890,(R (R Z4907 u15 15) u79 79),Z890,Z890⟩,⟨(R u117 Z1917 117),(R Z5453 u91 91),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2691,(R (R Z6652 u64 64) u128 128),Z2691,Z2691⟩,Z3738⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4086 u15 15) u79 79),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1132,(R (R Z5028 u15 15) u79 79),Z1132,Z1132⟩,⟨Z2189,(R Z5724 u103 103),Z2189,Z2189⟩,⟨(R u57 Z2928 57),(R (R Z7162 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4288,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u92 Z1330 92),Z5174,(R u92 Z1330 92),(R u92 Z1330 92)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5990 u94 94),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3257,(R (R (R Z7596 u64 64) u94 94) u128 128),Z3257,Z3257⟩⟩,⟨⟨Z644,Z4610,Z644,Z644⟩,⟨(R Z1760 u106 106),(R Z5323 u91 91),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2505 u128 128),Z6390,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3563,(R (R Z7841 u64 64) u128 128),Z3563,Z3563⟩⟩,⟨⟨Z926,(R (R Z4928 u15 15) u79 79),Z926,Z926⟩,⟨Z1963,(R Z5488 u91 91),Z1963,Z1963⟩,⟨(R u117 Z2740 117),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3854,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1008 68),(R (R (R Z4952 u15 15) u79 79) u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2003,Z5552,Z2003,Z2003⟩,⟨(R u62 (R u53 Z2762 53) 62),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R u1 Z192 1),(R (R Z4119 u15 15) u79 79),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1180,(R (R Z5053 u15 15) u79 79),Z1180,Z1180⟩,⟨Z2225,Z5795,Z2225,Z2225⟩,⟨Z2999,(R (R (R Z7289 u46 46) u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z430 65),(R Z4350 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1470 u61 61),(R Z5221 u91 91),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2402,(R (R Z6100 u64 64) u128 128),Z2402,Z2402⟩,⟨Z3372,(R (R Z7677 u64 64) u128 128),Z3372,Z3372⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4664,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1818,Z5390,Z1818,Z1818⟩,⟨(R Z2609 u116 116),(R (R Z6490 u64 64) u128 128),(R Z2609 u116 116),(R Z2609 u116 116)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1067 117),(R (R Z4973 u15 15) u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2071,Z5672,Z2071,Z2071⟩,⟨(R u53 Z2820 53),(R (R Z6970 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u78 Z262 78),Z4170,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u96 Z1223 96),(R Z5096 u91 91),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2247,Z5824,Z2247,Z2247⟩,⟨(R u121 Z3039 121),(R Z7444 u94 94),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4418,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1568,(R Z5263 u103 103),Z1568,Z1568⟩,⟨(R Z2448 u103 103),Z6214,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3424,(R (R (R Z7767 u64 64) u94 94) u128 128),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z845 65),Z4706,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1862 68),(R Z5419 u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2668,(R Z6585 u46 46),Z2668,Z2668⟩,Z3712⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z4062 u15 15) u79 79) u91 91),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1114,(R (R (R Z5005 u15 15) u79 79) u103 103),Z1114,Z1114⟩,⟨(R u121 Z2125 121),Z5693,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2901,Z7047,Z2901,Z2901⟩⟩,⟨⟨(R u4 Z335 4),Z4234,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1288,(R Z5141 u103 103),Z1288,Z1288⟩,⟨Z2285,Z5859,Z2285,Z2285⟩,⟨(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R Z7511 u64 64) u128 128),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4536 u103 103),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u65 Z1694 65),Z5298,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2484,Z6322,Z2484,Z2484⟩,⟨Z3491,(R (R (R Z7814 u46 46) u64 64) u128 128),Z3491,Z3491⟩⟩,⟨⟨Z901,(R (R Z4913 u15 15) u79 79),Z901,Z901⟩,⟨Z1931,(R (R Z5459 u91 91) u103 103),Z1931,Z1931⟩,⟨(R u53 Z2724 53),(R Z6666 u116 116),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4094 u15 15) u79 79),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1143,(R (R Z5032 u15 15) u79 79),Z1143,Z1143⟩,⟨Z2196,(R Z5729 u103 103),Z2196,Z2196⟩,⟨(R u121 Z2932 121),Z7196,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4296,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1361,Z5186,Z1361,Z1361⟩,⟨Z2323,Z6010,Z2323,Z2323⟩,⟨(R Z3261 u128 128),(R (R Z7617 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u78 Z682 78),Z4624,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R Z1764 u106 106),Z5333,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6402,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3574,(R (R Z7847 u64 64) u128 128),Z3574,Z3574⟩⟩,⟨⟨Z956,(R (R Z4932 u15 15) u79 79),Z956,Z956⟩,⟨Z1971,(R Z5493 u91 91),Z1971,Z1971⟩,⟨(R u117 Z2744 117),(R (R (R Z6712 u64 64) u116 116) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1027 53),(R (R (R Z4958 u15 15) u79 79) u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2034,Z5567,Z2034,Z2034⟩,⟨(R u117 Z2783 117),(R (R Z6900 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4130 u91 91),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1189,Z5067,Z1189,Z1189⟩,⟨Z2234,Z5801,Z2234,Z2234⟩,⟨(R u57 Z3003 57),(R (R Z7342 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u42 Z450 42),(R Z4366 u91 91),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R Z1495 u94 94),Z5227,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2407,Z6118,Z2407,Z2407⟩,⟨Z3382,(R (R (R Z7687 u64 64) u116 116) u128 128),Z3382,Z3382⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4674,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u4 Z1828 4),Z5398,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2623,(R Z6542 u94 94),Z2623,Z2623⟩,Z3677⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3885,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1077,(R (R Z4978 u15 15) u79 79),Z1077,Z1077⟩,⟨(R Z2077 u103 103),Z5676,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u117 Z2834 117),(R (R Z6997 u46 46) u94 94),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u78 Z269 78),Z4186,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1235,Z5107,Z1235,Z1235⟩,⟨(R u42 Z2254 42),Z5832,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R (R Z3073 u58 58) u64 64),(R (R Z7473 u64 64) u128 128),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨(R u4 Z555 4),Z4490,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1588 96),Z5277,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R (R Z2452 u79 79) u103 103),(R Z6226 u116 116),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3441,(R Z7783 u46 46),Z3441,Z3441⟩⟩,⟨⟨Z864,Z4719,Z864,Z864⟩,⟨(R u53 Z1879 53),(R Z5428 u91 91),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2677,(R Z6622 u116 116),Z2677,Z2677⟩,Z3725⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4067 u15 15) u79 79),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R Z1123 u94 94),(R (R (R Z5009 u15 15) u79 79) u103 103),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u42 Z2138 42),Z5698,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R Z2909 u128 128),Z7087,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z345 4),Z4252,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R Z1310 u28 28) u58 58),(R Z5147 u103 103),(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩,⟨(R Z2291 u106 106),Z5954,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3211,(R (R Z7556 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z619,(R Z4550 u103 103),Z619,Z619⟩,⟨Z1712,Z5303,Z1712,Z1712⟩,⟨Z2491,(R Z6334 u46 46),Z2491,Z2491⟩,⟨Z3505,(R (R Z7826 u64 64) u128 128),Z3505,Z3505⟩⟩,⟨⟨Z913,(R (R Z4917 u15 15) u79 79),Z913,Z913⟩,⟨(R Z1946 u46 46),(R Z5473 u91 91),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2729 53),(R Z6674 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4100 u15 15) u79 79),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1156,(R (R Z5037 u15 15) u79 79),Z1156,Z1156⟩,⟨Z2208,(R Z5737 u103 103),Z2208,Z2208⟩,⟨(R u121 Z2936 121),Z7221,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4312,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 (R u92 Z1432 92) 96),(R Z5197 u103 103),(R u96 (R u92 Z1432 92) 96),(R u96 (R u92 Z1432 92) 96)⟩,⟨Z2336,(R (R Z6026 u64 64) u128 128),Z2336,Z2336⟩,⟨Z3321,(R (R Z7631 u64 64) u128 128),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z689 78),Z4632,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1787,Z5354,Z1787,Z1787⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6426,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3591⟩,⟨⟨(R Z968 u91 91),(R (R (R Z4937 u15 15) u79 79) u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1975,(R Z5500 u91 91),Z1975,Z1975⟩,⟨(R u117 Z2750 117),Z6787,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3873,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1044,(R (R (R Z4962 u15 15) u79 79) u91 91),Z1044,Z1044⟩,⟨Z2046,Z5572,Z2046,Z2046⟩,⟨Z2806,(R (R Z6931 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z218 65),Z4156,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1212,Z5080,Z1212,Z1212⟩,⟨Z2238,Z5807,Z2238,Z2238⟩,⟨(R u57 Z3013 57),(R (R Z7391 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z490 u106 106),Z4387,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1499,Z5251,Z1499,Z1499⟩,⟨Z2415,Z6150,Z2415,Z2415⟩,⟨Z3388,(R (R Z7739 u94 94) u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4682,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u4 Z1836 4),Z5404,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2658,(R (R Z6553 u46 46) u94 94),Z2658,Z2658⟩,Z3684⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4050 u15 15) u79 79),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1088,(R (R Z4995 u15 15) u79 79),Z1088,Z1088⟩,⟨(R Z2081 u103 103),Z5682,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u117 Z2847 117),(R (R Z7015 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z302 u15 15),Z4198,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u57 Z1250 57),Z5114,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2259,Z5842,Z2259,Z2259⟩,⟨(R u92 Z3088 92),(R (R Z7482 u64 64) u128 128),(R u92 Z3088 92),(R u92 Z3088 92)⟩⟩,⟨⟨(R u68 Z574 68),Z4502,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 (R u92 Z1638 92) 96),Z5286,(R u96 (R u92 Z1638 92) 96),(R u96 (R u92 Z1638 92) 96)⟩,⟨Z2461,Z6270,Z2461,Z2461⟩,⟨Z3469,(R (R (R Z7793 u46 46) u64 64) u128 128),Z3469,Z3469⟩⟩,⟨⟨Z885,Z4728,Z885,Z885⟩,⟨(R u117 Z1903 117),(R Z5447 u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2681,Z6634,Z2681,Z2681⟩,Z3732⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z4077 u15 15) u79 79) u103 103),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1127 u94 94),(R (R Z5023 u15 15) u79 79),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R (R u42 Z2157 42) u46 46) u58 58),Z5704,(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R (R u42 Z2157 42) u46 46) u58 58)⟩,⟨(R u57 Z2921 57),(R (R (R Z7136 u64 64) u94 94) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4269 u103 103),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u92 Z1317 92),Z5164,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2295,Z5970,Z2295,Z2295⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7577 u64 64) u128 128),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z632 78),Z4603,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u42 Z1729 42),(R Z5313 u91 91),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R Z2501 u128 128),Z6350,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3538,(R Z7833 u46 46),Z3538,Z3538⟩⟩,⟨⟨Z917,(R (R (R Z4922 u15 15) u79 79) u91 91),Z917,Z917⟩,⟨(R Z1950 u46 46),(R Z5480 u91 91),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R Z6686 u64 64) u128 128),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4106 u15 15) u79 79),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1161,(R (R Z5042 u15 15) u79 79),Z1161,Z1161⟩,⟨Z2216,(R Z5744 u103 103),Z2216,Z2216⟩,⟨(R u121 Z2942 121),(R (R (R Z7256 u64 64) u94 94) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4326 u91 91) u103 103),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u96 (R u92 Z1439 92) 96),Z5207,(R u96 (R u92 Z1439 92) 96),(R u96 (R u92 Z1439 92) 96)⟩,⟨Z2346,Z6054,Z2346,Z2346⟩,⟨Z3337,Z7661,Z3337,Z3337⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4650,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1793,Z5362,Z1793,Z1793⟩,⟨Z2573,(R (R Z6448 u64 64) u128 128),Z2573,Z2573⟩,Z3613⟩,⟨⟨(R u4 Z976 4),(R (R Z4943 u15 15) u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1985,Z5526,Z1985,Z1985⟩,⟨(R u53 Z2754 53),Z6823,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3837,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z999 68),(R (R Z4948 u15 15) u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1998,(R Z5539 u103 103),Z1998,Z1998⟩,⟨(R u53 Z2759 53),(R (R Z6873 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4112 u15 15) u79 79),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1177,(R (R Z5048 u15 15) u79 79),Z1177,Z1177⟩,⟨Z2222,Z5789,Z2222,Z2222⟩,⟨(R u121 Z2976 121),(R (R Z7277 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4344 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1455,(R Z5215 u91 91),Z1455,Z1455⟩,⟨(R u78 Z2389 78),Z6090,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3355,(R Z7674 u46 46),Z3355,Z3355⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4658,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1815,Z5383,Z1815,Z1815⟩,⟨Z2605,(R Z6478 u46 46),Z2605,Z2605⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3878,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1062 117),(R (R Z4970 u15 15) u79 79),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2067,(R Z5659 u103 103),Z2067,Z2067⟩,⟨(R u53 Z2817 53),(R Z6957 u116 116),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z250 u14 14),Z4162,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1218,(R Z5090 u91 91),Z1218,Z1218⟩,⟨(R u42 Z2243 42),Z5820,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u121 Z3028 121),(R (R Z7422 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R Z518 u15 15),Z4404,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1553,(R Z5259 u103 103),Z1553,Z1553⟩,⟨Z2430,Z6174,Z2430,Z2430⟩,⟨Z3417,(R (R (R Z7762 u64 64) u94 94) u128 128),Z3417,Z3417⟩⟩,⟨⟨Z833,Z4696,Z833,Z833⟩,⟨(R u68 Z1853 68),Z5411,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2663 u116 116),(R (R (R Z6566 u64 64) u94 94) u128 128),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3707⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4058 u15 15) u79 79),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1101,(R (R Z5001 u15 15) u79 79),Z1101,Z1101⟩,⟨(R u57 Z2095 57),Z5689,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2881 u64 64),(R (R Z7035 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z4226,(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨(R u121 Z1279 121),Z5134,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2275,Z5849,Z2275,Z2275⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7491 u94 94),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u92 (R u68 Z586 68) 92),(R Z4526 u103 103),(R u92 (R u68 Z586 68) 92),(R u92 (R u68 Z586 68) 92)⟩,⟨(R u1 Z1663 1),Z5294,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6310 u94 94),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3485,(R Z7806 u116 116),Z3485,Z3485⟩⟩,⟨⟨Z895,(R (R Z4909 u15 15) u79 79),Z895,Z895⟩,⟨(R Z1919 u103 103),(R (R Z5456 u91 91) u103 103),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2692,Z6654,Z2692,Z2692⟩,Z3739⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4088 u15 15) u79 79),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1134,(R (R Z5029 u15 15) u79 79),Z1134,Z1134⟩,⟨Z2193,(R Z5725 u103 103),Z2193,Z2193⟩,⟨(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R Z7169 u46 46) u64 64) u128 128),(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩,⟨⟨(R u68 Z367 68),Z4290,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1339 u94 94),Z5177,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5994,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R Z3258 u128 128),(R (R Z7604 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z645,Z4612,Z645,Z645⟩,⟨Z1761,(R Z5326 u91 91),Z1761,Z1761⟩,⟨(R Z2506 u128 128),(R Z6394 u116 116),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3566,(R (R (R Z7842 u64 64) u116 116) u128 128),Z3566,Z3566⟩⟩,⟨⟨Z935,(R (R Z4929 u15 15) u79 79),Z935,Z935⟩,⟨Z1965,(R Z5489 u91 91),Z1965,Z1965⟩,⟨(R u117 Z2741 117),(R Z6702 u116 116),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3858,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u92 (R u68 Z1010 68) 92),(R (R (R Z4954 u15 15) u79 79) u91 91),(R u92 (R u68 Z1010 68) 92),(R u92 (R u68 Z1010 68) 92)⟩,⟨Z2030,Z5555,Z2030,Z2030⟩,⟨(R u53 Z2763 53),(R (R (R Z6883 u64 64) u116 116) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4120 u15 15) u79 79),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1181,(R (R Z5055 u15 15) u79 79),Z1181,Z1181⟩,⟨Z2228,Z5796,Z2228,Z2228⟩,⟨(R u57 Z3000 57),(R (R Z7291 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4352 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1471 u61 61),Z5223,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2403,Z6102,Z2403,Z2403⟩,⟨Z3373,(R (R Z7681 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z4670,(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u4 Z1822 4),Z5393,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2610 u116 116),(R (R Z6492 u64 64) u128 128),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3882,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1069 117),(R (R Z4974 u15 15) u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2072,Z5673,Z2072,Z2072⟩,⟨(R u53 Z2821 53),Z6976,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u78 Z263 78),Z4172,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u96 Z1226 96),(R Z5098 u91 91),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2248,Z5827,Z2248,Z2248⟩,⟨(R Z3050 u91 91),(R Z7447 u94 94),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4420,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1571,(R Z5264 u103 103),Z1571,Z1571⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z6217 u46 46),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3425,(R (R (R (R Z7768 u64 64) u94 94) u116 116) u128 128),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z849 65),Z4707,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1865 u116 116),(R (R Z5420 u91 91) u103 103),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2671,(R (R Z6597 u64 64) u128 128),Z2671,Z2671⟩,Z3713⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z4064 u15 15) u79 79) u91 91),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1115,(R (R (R Z5006 u15 15) u79 79) u103 103),Z1115,Z1115⟩,⟨(R u121 Z2126 121),Z5694,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z2906 u116 116) u128 128),Z7048,(R (R Z2906 u116 116) u128 128),(R (R Z2906 u116 116) u128 128)⟩⟩,⟨⟨(R u4 Z339 4),Z4238,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1294,(R Z5142 u103 103),Z1294,Z1294⟩,⟨Z2287,Z5861,Z2287,Z2287⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R Z7522 u94 94),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u92 (R u68 Z592 68) 92),(R Z4538 u103 103),(R u92 (R u68 Z592 68) 92),(R u92 (R u68 Z592 68) 92)⟩,⟨(R u65 Z1698 65),Z5299,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2485,Z6326,Z2485,Z2485⟩,⟨Z3493,(R (R Z7816 u64 64) u128 128),Z3493,Z3493⟩⟩,⟨⟨Z903,(R (R Z4914 u15 15) u79 79),Z903,Z903⟩,⟨Z1937,(R (R Z5460 u91 91) u103 103),Z1937,Z1937⟩,⟨(R u53 Z2725 53),(R (R Z6669 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3758⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4096 u15 15) u79 79),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1146,(R (R Z5033 u15 15) u79 79),Z1146,Z1146⟩,⟨Z2198,(R Z5731 u103 103),Z2198,Z2198⟩,⟨(R u121 Z2933 121),Z7197,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4298,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1363 u28 28),Z5189,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2325,Z6018,Z2325,Z2325⟩,⟨Z3263,(R (R Z7622 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨(R u78 Z683 78),Z4626,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1765,Z5334,Z1765,Z1765⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6418,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3575,(R (R (R Z7850 u46 46) u64 64) u128 128),Z3575,Z3575⟩⟩,⟨⟨(R Z964 u91 91),(R (R Z4933 u15 15) u79 79),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1972,(R Z5494 u91 91),Z1972,Z1972⟩,⟨(R u117 Z2745 117),(R (R Z6730 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3862,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1032 53),(R (R (R Z4959 u15 15) u79 79) u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2038,Z5568,Z2038,Z2038⟩,⟨(R u117 Z2785 117),Z6910,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4134,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1203 u32 32),(R Z5073 u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2235,Z5802,Z2235,Z2235⟩,⟨(R u57 Z3010 57),(R (R (R Z7361 u64 64) u94 94) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z461 u14 14),Z4374,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1496 u94 94),Z5228,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2409,Z6122,Z2409,Z2409⟩,⟨Z3384,(R Z7735 u94 94),Z3384,Z3384⟩⟩,⟨⟨(R u78 Z797 78),Z4676,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u4 Z1831 4),Z5399,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2634,(R Z6546 u94 94),Z2634,Z2634⟩,Z3680⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z3898 u15 15) u79 79),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1079,(R (R (R Z4991 u15 15) u79 79) u103 103),Z1079,Z1079⟩,⟨(R Z2078 u103 103),Z5679,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u117 Z2836 117),(R (R Z6999 u94 94) u116 116),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u78 Z274 78),Z4188,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u57 Z1239 57),Z5108,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u42 Z2255 42),Z5834,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R (R (R Z3074 u28 28) u58 58) u64 64),(R Z7475 u46 46),(R (R (R Z3074 u28 28) u58 58) u64 64),(R (R (R Z3074 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u4 Z557 4),Z4494,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1594,Z5278,Z1594,Z1594⟩,⟨(R (R Z2453 u79 79) u103 103),(R (R Z6230 u64 64) u128 128),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3443,(R (R Z7786 u64 64) u128 128),Z3443,Z3443⟩⟩,⟨⟨Z865,Z4720,Z865,Z865⟩,⟨(R u53 Z1885 53),(R (R Z5443 u91 91) u103 103),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2678,(R (R Z6626 u64 64) u128 128),Z2678,Z2678⟩,Z3726⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4068 u15 15) u79 79),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R Z1124 u94 94),(R (R (R Z5011 u15 15) u79 79) u103 103),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u42 Z2140 42),Z5699,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R (R Z2910 u116 116) u128 128),(R Z7091 u46 46),(R (R Z2910 u116 116) u128 128),(R (R Z2910 u116 116) u128 128)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4254 u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1311 u28 28) u58 58),Z5158,(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩,⟨(R Z2292 u106 106),Z5958,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3231,(R Z7557 u46 46),Z3231,Z3231⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4551 u103 103),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u42 Z1717 42),Z5304,(R u42 Z1717 42),(R u42 Z1717 42)⟩,⟨Z2493,(R Z6342 u116 116),Z2493,Z2493⟩,⟨Z3521,(R (R (R Z7829 u46 46) u64 64) u128 128),Z3521,Z3521⟩⟩,⟨⟨Z914,(R (R Z4918 u15 15) u79 79),Z914,Z914⟩,⟨Z1947,(R Z5474 u91 91),Z1947,Z1947⟩,⟨(R u53 Z2731 53),Z6678,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3775⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4101 u15 15) u79 79),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1157,(R (R Z5038 u15 15) u79 79),Z1157,Z1157⟩,⟨Z2209,(R Z5739 u103 103),Z2209,Z2209⟩,⟨(R u121 Z2937 121),(R (R Z7226 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4314 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 (R u92 Z1433 92) 96),Z5200,(R u96 (R u92 Z1433 92) 96),(R u96 (R u92 Z1433 92) 96)⟩,⟨Z2342,Z6030,Z2342,Z2342⟩,⟨Z3323,(R (R (R Z7632 u64 64) u116 116) u128 128),Z3323,Z3323⟩⟩,⟨⟨(R u78 Z691 78),Z4634,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1788,Z5355,Z1788,Z1788⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6430,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3593⟩,⟨⟨(R Z969 u91 91),(R (R Z4938 u15 15) u79 79),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1976,(R Z5505 u91 91),Z1976,Z1976⟩,⟨(R u117 Z2751 117),(R (R Z6792 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3874,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1053 117),(R (R (R Z4963 u15 15) u79 79) u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2052,Z5573,Z2052,Z2052⟩,⟨(R u53 Z2807 53),Z6934,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4157,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u96 Z1213 96),Z5081,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2239,Z5810,Z2239,Z2239⟩,⟨(R u57 Z3014 57),(R (R (R Z7397 u64 64) u116 116) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z509,Z4390,Z509,Z509⟩,⟨Z1505,Z5252,Z1505,Z1505⟩,⟨Z2418,(R Z6154 u46 46),Z2418,Z2418⟩,⟨Z3390,(R (R (R Z7740 u64 64) u94 94) u128 128),Z3390,Z3390⟩⟩,⟨⟨(R u96 Z804 96),Z4684,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u4 Z1837 4),Z5405,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2659,(R (R Z6554 u46 46) u94 94),Z2659,Z2659⟩,Z3689⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4052 u15 15) u79 79),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1090,(R (R Z4996 u15 15) u79 79),Z1090,Z1090⟩,⟨Z2082,Z5684,Z2082,Z2082⟩,⟨Z2859,(R (R Z7021 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R Z303 u15 15),Z4206,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u57 Z1251 57),Z5129,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2261,Z5843,Z2261,Z2261⟩,⟨(R u92 Z3094 92),(R Z7483 u46 46),(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩,⟨⟨(R u68 Z577 68),Z4510,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1640 96),Z5288,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2463,(R (R Z6290 u64 64) u128 128),Z2463,Z2463⟩,⟨Z3470,(R (R Z7795 u64 64) u128 128),Z3470,Z3470⟩⟩,⟨⟨Z887,(R (R Z4904 u15 15) u79 79),Z887,Z887⟩,⟨(R u117 Z1905 117),(R Z5448 u91 91),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2683,Z6642,Z2683,Z2683⟩,Z3733⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R (R Z4078 u15 15) u79 79) u103 103),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z1128 u94 94),(R (R Z5024 u15 15) u79 79),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R (R u42 Z2159 42) u46 46) u58 58),(R Z5717 u103 103),(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R (R u42 Z2159 42) u46 46) u58 58)⟩,⟨(R u57 Z2922 57),(R (R Z7144 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4270 u103 103),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1322,Z5165,Z1322,Z1322⟩,⟨Z2310,Z5974,Z2310,Z2310⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7588 u94 94),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z633 78),Z4604,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1735,(R (R Z5316 u91 91) u103 103),Z1735,Z1735⟩,⟨Z2502,Z6354,Z2502,Z2502⟩,⟨Z3540,(R (R Z7836 u64 64) u128 128),Z3540,Z3540⟩⟩,⟨⟨Z919,(R (R Z4923 u15 15) u79 79),Z919,Z919⟩,⟨Z1951,(R Z5481 u91 91),Z1951,Z1951⟩,⟨(R u117 Z2737 117),(R (R Z6694 u46 46) u116 116),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3782⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4108 u15 15) u79 79),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1163,(R (R Z5043 u15 15) u79 79),Z1163,Z1163⟩,⟨Z2217,(R Z5746 u103 103),Z2217,Z2217⟩,⟨(R u121 Z2943 121),Z7259,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4334 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u92 (R Z1444 u91 91) 92),(R Z5210 u91 91),(R u92 (R Z1444 u91 91) 92),(R u92 (R Z1444 u91 91) 92)⟩,⟨Z2347,Z6074,Z2347,Z2347⟩,⟨Z3341,(R Z7665 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u78 Z700 78),Z4651,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1799,(R Z5365 u103 103),Z1799,Z1799⟩,⟨Z2576,(R Z6453 u94 94),Z2576,Z2576⟩,Z3620⟩,⟨⟨(R u4 Z980 4),(R (R Z4944 u15 15) u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1986,Z5531,Z1986,Z1986⟩,⟨(R u62 (R u53 Z2755 53) 62),(R (R Z6828 u64 64) u128 128),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3839,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1002 68),(R (R Z4949 u15 15) u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2000,(R Z5541 u103 103),Z2000,Z2000⟩,⟨(R u53 Z2760 53),(R (R Z6877 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z181 1),(R (R Z4117 u15 15) u79 79),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1178,(R (R Z5050 u15 15) u79 79),Z1178,Z1178⟩,⟨Z2223,Z5790,Z2223,Z2223⟩,⟨(R u121 Z2981 121),(R (R Z7282 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4346 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1461,(R Z5217 u91 91),Z1461,Z1461⟩,⟨(R (R Z2395 u106 106) u126 126),(R (R Z6097 u64 64) u128 128),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨Z3357,Z7675,Z3357,Z3357⟩⟩,⟨⟨Z758,Z4660,Z758,Z758⟩,⟨(R Z1816 u103 103),Z5386,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R Z2607 u116 116),(R Z6486 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3879,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1064 117),(R (R Z4971 u15 15) u79 79),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2068,(R Z5660 u103 103),Z2068,Z2068⟩,⟨(R u53 Z2818 53),(R (R Z6958 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z254 u14 14),Z4164,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u96 Z1219 96),(R Z5094 u91 91),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u42 Z2244 42),Z5822,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R u121 Z3036 121),Z7428,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4406,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1564,(R Z5260 u103 103),Z1564,Z1564⟩,⟨Z2433,Z6206,Z2433,Z2433⟩,⟨Z3418,(R (R Z7763 u46 46) u94 94),Z3418,Z3418⟩⟩,⟨⟨(R u65 Z840 65),Z4698,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1857 68),Z5412,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2665,(R (R (R Z6568 u64 64) u94 94) u128 128),Z2665,Z2665⟩,Z3708⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4059 u15 15) u79 79),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1103,(R (R (R Z5003 u15 15) u79 79) u103 103),Z1103,Z1103⟩,⟨(R u121 Z2121 121),Z5690,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2883 u64 64),(R (R (R Z7036 u64 64) u116 116) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z4228,(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨(R u121 Z1280 121),Z5135,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2276,Z5853,Z2276,Z2276⟩,⟨(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),Z7495,(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4528 u103 103),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u65 Z1689 65),Z5295,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2481,Z6314,Z2481,Z2481⟩,⟨Z3488,(R (R Z7807 u64 64) u128 128),Z3488,Z3488⟩⟩,⟨⟨Z897,(R (R (R Z4910 u15 15) u79 79) u103 103),Z897,Z897⟩,⟨Z1924,(R (R Z5457 u91 91) u103 103),Z1924,Z1924⟩,⟨(R u53 Z2721 53),(R Z6658 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3750⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4090 u15 15) u79 79),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1135,(R (R Z5030 u15 15) u79 79),Z1135,Z1135⟩,⟨Z2194,(R Z5727 u103 103),Z2194,Z2194⟩,⟨(R u121 Z2930 121),(R (R Z7171 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4292,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1355,Z5179,Z1355,Z1355⟩,⟨(R Z2321 u61 61),Z6002,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R Z3259 u128 128),(R Z7608 u46 46),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z651 u79 79),Z4619,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1762 u106 106),(R Z5329 u103 103),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2507,(R (R Z6398 u64 64) u128 128),Z2507,Z2507⟩,⟨Z3568,(R Z7843 u46 46),Z3568,Z3568⟩⟩,⟨⟨Z940,(R (R Z4930 u15 15) u79 79),Z940,Z940⟩,⟨Z1966,(R Z5490 u91 91),Z1966,Z1966⟩,⟨(R u117 Z2742 117),(R (R Z6706 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3859,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u92 (R u68 Z1013 68) 92),(R (R (R (R Z4955 u15 15) u79 79) u91 91) u103 103),(R u92 (R u68 Z1013 68) 92),(R u92 (R u68 Z1013 68) 92)⟩,⟨Z2032,Z5559,Z2032,Z2032⟩,⟨(R u117 Z2780 117),Z6895,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z206 65),Z4122,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1182,Z5065,Z1182,Z1182⟩,⟨Z2230,Z5797,Z2230,Z2230⟩,⟨(R u57 Z3001 57),(R (R (R Z7292 u64 64) u116 116) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z436,(R Z4354 u91 91),Z436,Z436⟩,⟨(R Z1472 u61 61),(R Z5224 u103 103),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2404,Z6106,Z2404,Z2404⟩,⟨Z3375,(R (R (R Z7684 u46 46) u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),Z4671,(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R u4 Z1825 4),Z5396,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2611,(R Z6533 u94 94),Z2611,Z2611⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3883,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1070,(R (R Z4975 u15 15) u79 79),Z1070,Z1070⟩,⟨Z2073,Z5674,Z2073,Z2073⟩,⟨(R u53 Z2822 53),(R (R Z6981 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z264,Z4174,Z264,Z264⟩,⟨(R u96 Z1228 96),(R Z5099 u91 91),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2249,Z5829,Z2249,Z2249⟩,⟨Z3052,(R (R (R Z7452 u64 64) u94 94) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u4 Z548 4),Z4480,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1581 96),(R Z5265 u103 103),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2450 u79 79),(R Z6218 u46 46),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3427,Z7777,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z851 65),Z4708,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,(R Z5423 u91 91),Z1871,Z1871⟩,⟨Z2672,(R (R Z6598 u64 64) u128 128),Z2672,Z2672⟩,Z3719⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4065 u15 15) u79 79),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1118,(R (R (R Z5007 u15 15) u79 79) u103 103),Z1118,Z1118⟩,⟨(R u121 Z2128 121),Z5695,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z2907 u116 116) u128 128),Z7076,(R (R Z2907 u116 116) u128 128),(R (R Z2907 u116 116) u128 128)⟩⟩,⟨⟨(R u4 Z340 4),Z4242,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1296,(R Z5143 u103 103),Z1296,Z1296⟩,⟨(R Z2289 u106 106),Z5865,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R (R (R Z7530 u64 64) u94 94) u128 128),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62)⟩⟩,⟨⟨Z599,(R Z4542 u103 103),Z599,Z599⟩,⟨(R u65 Z1700 65),Z5300,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2487,Z6330,Z2487,Z2487⟩,⟨Z3495,(R Z7821 u116 116),Z3495,Z3495⟩⟩,⟨⟨Z908,(R (R Z4915 u15 15) u79 79),Z908,Z908⟩,⟨Z1940,(R (R Z5461 u91 91) u103 103),Z1940,Z1940⟩,⟨(R u53 Z2726 53),(R (R Z6670 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4097 u15 15) u79 79),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1151,(R (R Z5035 u15 15) u79 79),Z1151,Z1151⟩,⟨Z2202,(R Z5734 u103 103),Z2202,Z2202⟩,⟨(R u121 Z2934 121),(R (R Z7201 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4302,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1367,Z5191,Z1367,Z1367⟩,⟨Z2328,(R Z6022 u116 116),Z2328,Z2328⟩,⟨Z3317,(R (R Z7626 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u78 Z685 78),Z4628,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1770,Z5339,Z1770,Z1770⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6422,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3577,(R (R (R (R Z7851 u46 46) u64 64) u116 116) u128 128),Z3577,Z3577⟩⟩,⟨⟨Z966,(R (R Z4934 u15 15) u79 79),Z966,Z966⟩,⟨Z1973,(R Z5495 u91 91),Z1973,Z1973⟩,⟨(R u117 Z2747 117),(R (R Z6763 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u53 Z1036 53),(R (R (R Z4960 u15 15) u79 79) u91 91),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2040,Z5569,Z2040,Z2040⟩,⟨(R u117 Z2786 117),Z6911,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4142,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1207 u32 32),(R Z5077 u103 103),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2236,Z5803,Z2236,Z2236⟩,⟨(R u57 Z3011 57),(R (R Z7369 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4378 u103 103),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1497 u94 94),(R Z5247 u103 103),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2412,Z6142,Z2412,Z2412⟩,⟨Z3385,(R Z7736 u94 94),Z3385,Z3385⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4678,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u4 Z1833 4),Z5402,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2635,(R Z6549 u94 94),Z2635,Z2635⟩,Z3682⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3906,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1082,(R (R Z4993 u15 15) u79 79),Z1082,Z1082⟩,⟨(R Z2079 u103 103),Z5680,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u117 Z2843 117),(R (R (R Z7000 u64 64) u94 94) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z277,Z4190,Z277,Z277⟩,⟨(R u57 Z1242 57),Z5109,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u42 Z2256 42),Z5838,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R (R (R Z3075 u28 28) u58 58) u64 64),(R (R Z7478 u64 64) u128 128),(R (R (R Z3075 u28 28) u58 58) u64 64),(R (R (R Z3075 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u4 Z561 4),Z4498,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1605 u79 79) u91 91),Z5281,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2454,(R Z6254 u94 94),Z2454,Z2454⟩,⟨Z3445,(R Z7787 u46 46),Z3445,Z3445⟩⟩,⟨⟨Z879,Z4726,Z879,Z879⟩,⟨(R u53 Z1887 53),(R Z5445 u91 91),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2679,(R (R Z6628 u64 64) u128 128),Z2679,Z2679⟩,Z3727⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4073 u15 15) u79 79),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1125,(R (R Z5021 u15 15) u79 79),Z1125,Z1125⟩,⟨(R u42 Z2145 42),Z5701,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R (R Z2911 u116 116) u128 128),Z7112,(R (R Z2911 u116 116) u128 128),(R (R Z2911 u116 116) u128 128)⟩⟩,⟨⟨(R u4 Z347 4),Z4258,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1313 u58 58),Z5161,(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2293,Z5962,Z2293,Z2293⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R (R Z7563 u46 46) u64 64) u128 128),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4592,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u42 Z1720 42),Z5306,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2495,(R (R Z6345 u64 64) u128 128),Z2495,Z2495⟩,⟨Z3531,(R (R Z7831 u64 64) u128 128),Z3531,Z3531⟩⟩,⟨⟨Z915,(R (R Z4920 u15 15) u79 79),Z915,Z915⟩,⟨(R Z1948 u46 46),(R Z5476 u91 91),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2732 53),(R Z6682 u116 116),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4102 u15 15) u79 79),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1158,(R (R Z5039 u15 15) u79 79),Z1158,Z1158⟩,⟨Z2210,(R Z5742 u103 103),Z2210,Z2210⟩,⟨(R u121 Z2938 121),Z7232,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4322 u91 91),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u92 Z1435 92),Z5201,(R u92 Z1435 92),(R u92 Z1435 92)⟩,⟨Z2344,Z6042,Z2344,Z2344⟩,⟨Z3331,(R (R (R Z7651 u64 64) u94 94) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R u78 Z693 78),Z4638,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1789,Z5356,Z1789,Z1789⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6442 u116 116),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3594⟩,⟨⟨Z970,(R (R Z4940 u15 15) u79 79),Z970,Z970⟩,⟨Z1982,Z5523,Z1982,Z1982⟩,⟨(R u117 Z2752 117),(R (R Z6805 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3875,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1056 117),(R (R (R Z4965 u15 15) u79 79) u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2053,Z5576,Z2053,Z2053⟩,⟨(R u53 Z2808 53),Z6940,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z225,Z4158,Z225,Z225⟩,⟨Z1215,Z5082,Z1215,Z1215⟩,⟨Z2240,Z5813,Z2240,Z2240⟩,⟨(R u57 Z3015 57),Z7405,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z514 u15 15),Z4398,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u62 Z1507 62),Z5254,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2423 u15 15),Z6158,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3412,(R (R (R Z7747 u64 64) u94 94) u128 128),Z3412,Z3412⟩⟩,⟨⟨Z811,Z4690,Z811,Z811⟩,⟨(R u4 Z1838 4),Z5407,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2660 u116 116),(R Z6558 u94 94),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3691⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4054 u15 15) u79 79),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1093,(R (R Z4997 u15 15) u79 79),Z1093,Z1093⟩,⟨Z2083,Z5686,Z2083,Z2083⟩,⟨Z2865,(R (R Z7026 u64 64) u128 128),Z2865,Z2865⟩⟩,⟨⟨(R Z306 u15 15),(R Z4210 u103 103),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u121 Z1268 121),Z5130,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2267,Z5844,Z2267,Z2267⟩,⟨(R (R Z3099 u116 116) u128 128),(R (R (R Z7485 u46 46) u64 64) u128 128),(R (R Z3099 u116 116) u128 128),(R (R Z3099 u116 116) u128 128)⟩⟩,⟨⟨(R u92 (R u68 Z580 68) 92),(R Z4520 u103 103),(R u92 (R u68 Z580 68) 92),(R u92 (R u68 Z580 68) 92)⟩,⟨(R u96 (R u92 Z1649 92) 96),Z5289,(R u96 (R u92 Z1649 92) 96),(R u96 (R u92 Z1649 92) 96)⟩,⟨Z2472,Z6294,Z2472,Z2472⟩,⟨Z3471,(R (R (R Z7796 u64 64) u116 116) u128 128),Z3471,Z3471⟩⟩,⟨⟨Z888,(R (R Z4905 u15 15) u79 79),Z888,Z888⟩,⟨(R u117 Z1907 117),(R Z5449 u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2684,(R Z6646 u116 116),Z2684,Z2684⟩,Z3735⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z4080 u15 15) u79 79) u103 103),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1129,(R (R Z5025 u15 15) u79 79),Z1129,Z1129⟩,⟨(R (R u42 Z2160 42) u58 58),(R Z5718 u103 103),(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨(R u57 Z2926 57),(R (R Z7151 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4282,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u92 Z1328 92),Z5166,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5978,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R Z3237 u61 61),(R Z7589 u94 94),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u78 Z634 78),Z4606,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1744,(R Z5319 u91 91),Z1744,Z1744⟩,⟨(R Z2503 u128 128),(R Z6362 u94 94),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3546,(R Z7837 u46 46),Z3546,Z3546⟩⟩,⟨⟨Z922,(R (R Z4925 u15 15) u79 79),Z922,Z922⟩,⟨Z1954,(R Z5482 u91 91),Z1954,Z1954⟩,⟨(R u117 Z2738 117),(R (R (R Z6697 u46 46) u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4109 u15 15) u79 79),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1165,(R (R Z5044 u15 15) u79 79),Z1165,Z1165⟩,⟨Z2219,(R Z5747 u103 103),Z2219,Z2219⟩,⟨(R u121 Z2944 121),(R (R Z7264 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4338 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1447,(R (R Z5211 u91 91) u103 103),Z1447,Z1447⟩,⟨Z2376,Z6077,Z2376,Z2376⟩,⟨Z3351,(R (R Z7666 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4652,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1805,(R Z5366 u103 103),Z1805,Z1805⟩,⟨(R Z2581 u58 58),(R Z6454 u94 94),(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3633⟩,⟨⟨(R u4 Z982 4),(R (R Z4945 u15 15) u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1988,(R Z5533 u103 103),Z1988,Z1988⟩,⟨(R u53 Z2756 53),(R (R (R Z6847 u64 64) u94 94) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3830⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31698 ok31698)
