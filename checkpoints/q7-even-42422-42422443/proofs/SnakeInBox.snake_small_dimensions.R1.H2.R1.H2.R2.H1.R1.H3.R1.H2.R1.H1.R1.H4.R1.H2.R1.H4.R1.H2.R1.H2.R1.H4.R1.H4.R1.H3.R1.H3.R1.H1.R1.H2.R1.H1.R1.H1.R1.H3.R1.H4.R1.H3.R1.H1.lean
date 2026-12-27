import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s26615 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244369) (lf 90117) (lf 90117)) (node (lf 8486285992611741450374) (lf 8412526041208705155118) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973286983) (lf 124809335062566) (lf 5973286983) (lf 5973286983)) (node (lf 62129454243881) (lf 91269800181786) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1384601) (lf 3416479) (lf 1384601) (lf 1384601)) (node (lf 91277957943850287122169894) (lf 8855446063959214129210) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122609439695047) (lf 15235481688) (lf 122609439695047) (lf 122609439695047)) (node (lf 7449927727) (lf 103365233573926) (lf 7449927727) (lf 7449927727))) (node (node (lf 12013707411) (lf 13691314252) (lf 12013707411) (lf 12013707411)) (node (lf 134702322458773) (lf 126458870415456) (lf 134702322458773) (lf 134702322458773)) (node (lf 122610110881991) (lf 82472901722126) (lf 122610110881991) (lf 122610110881991)) (node (lf 991351) (lf 108864805060676) (lf 991351) (lf 991351))) (node (node (lf 33537050976269) (lf 1144050653720461432) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564847) (lf 15234924564) (lf 1564847) (lf 1564847)) (node (lf 17114587351) (lf 990888684977258516) (lf 17114587351) (lf 17114587351)) (lf 3260687))) (node (node (node (lf 1335431) (lf 3277145) (lf 1335431) (lf 1335431)) (node (lf 11879653543) (lf 117659421818926) (lf 11879653543) (lf 11879653543)) (node (lf 15638077641) (lf 1022421581366280248) (lf 15638077641) (lf 15638077641)) (node (lf 136905372803241) (lf 14765211674) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 13624369291) (lf 117656804573212) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959783715618958) (lf 126457528238156) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62128917192781) (lf 5534689831825006821388) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129722695761) (lf 999902483180912688) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 98966046916740) (lf 1089620) (lf 98966046916740) (lf 98966046916740)) (node (lf 11437512784544167936022) (lf 9372063008604333998182) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 1777753) (lf 8560036925811680657422) (lf 1777753) (lf 1777753)) (node (lf 1693419988264484952) (lf 15571075176) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 14966546575) (lf 102260219002908) (lf 14966546575) (lf 14966546575)) (node (lf 12416589985) (lf 15234940950) (lf 12416589985) (lf 12416589985)) (node (lf 123709890896033) (lf 108861583835156) (lf 123709890896033) (lf 123709890896033)) (lf 3440925))) (node (node (node (lf 1613957) (lf 3359079) (lf 1613957) (lf 1613957)) (node (lf 11745452195) (lf 7896044232040197341236) (lf 11745452195) (lf 11745452195)) (node (lf 12249124497688531386436) (lf 124809469460540) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 13355938164704931299370) (lf 990896382364074016) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 13892706443) (lf 11678031918) (lf 13892706443) (lf 13892706443)) (node (lf 1450129) (lf 9371981930616901648462) (lf 1450129) (lf 1450129)) (node (lf 132506252353741) (lf 6936696424625011425292) (lf 132506252353741) (lf 132506252353741)) (node (lf 1085498367650955440) (lf 990906279579484216) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 5972893717) (lf 1144031962157006934) (lf 5972893717) (lf 5972893717)) (node (lf 34638710399019) (lf 1022435872064864268) (lf 34638710399019) (lf 34638710399019)) (node (lf 103972048137830297449857048) (lf 8560145012202737745934) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 2089211)) (node (node (lf 1297089471455625232) (lf 117653516222492) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 55531042021443) (lf 1022418281220735008) (lf 55531042021443) (lf 55531042021443)) (node (lf 13134568226422340206660) (lf 87970996813846) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3260721))) (node (node (node (lf 335889) (lf 3482023) (lf 335889) (lf 335889)) (node (lf 15906152589) (lf 136351522422836) (lf 15906152589) (lf 15906152589)) (node (lf 8707854107422429315212) (lf 1022435875957178438) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194661) (lf 96768029491236) (lf 7584194661) (lf 7584194661))) (node (node (lf 11879456911) (lf 12080685108) (lf 11879456911) (lf 11879456911)) (node (lf 33538930286629) (lf 16107044948) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430134419) (lf 103363488743436) (lf 14430134419) (lf 14430134419)) (node (lf 2023603) (lf 999917877149237308) (lf 2023603) (lf 2023603))) (node (node (lf 32437539397651) (lf 1117019160351539302) (lf 32437539397651) (lf 32437539397651)) (node (lf 9224218816401005428890) (lf 1044959917650018318) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 23220273178) (lf 6936669407425293664276) (lf 23220273178) (lf 23220273178)) (lf 3416479)) (node (node (lf 8338730055520019054755) (lf 1035953265466703900) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98530627489893313900199942) (lf 1022424878559035428) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563297027211302) (lf 114359276273686) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3350935)))) (node (node (node (node (lf 155659) (lf 3375445) (lf 155659) (lf 155659)) (node (lf 1384489) (lf 7600896323561772761134) (lf 1384489) (lf 1384489)) (node (lf 7047028805) (lf 15235072038) (lf 7047028805) (lf 7047028805)) (node (lf 108807751488355205487591464) (lf 990893083426488346) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1138699) (lf 3441023) (lf 1138699) (lf 1138699)) (node (lf 97318524510351) (lf 125356808634426) (lf 97318524510351) (lf 97318524510351)) (node (lf 8781650092566125297862) (lf 1802339) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194343) (lf 104464745218086) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161207443) (lf 13825515598) (lf 14161207443) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 136354475212896) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415255) (lf 84671925010446) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986798679) (lf 114362497499206) (lf 7986798679) (lf 7986798679))) (node (node (lf 12819112091) (lf 17046757502) (lf 12819112091) (lf 12819112091)) (node (lf 140200551866543) (lf 1022407285433204758) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332287299617) (lf 990893083023835156) (lf 53332287299617) (lf 53332287299617)) (lf 3195157))) (node (node (node (lf 1597579) (lf 3473755) (lf 1597579) (lf 1597579)) (node (lf 12416524453) (lf 8855446057362144362542) (lf 12416524453) (lf 12416524453)) (node (lf 5302231115) (lf 1022435875017654328) (lf 5302231115) (lf 5302231115)) (node (lf 9150634525732254580904) (lf 990883188224344096) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 81000833945388945089052676) (lf 229381) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 62125695688721) (lf 1080977167783460942) (lf 62125695688721) (lf 62125695688721)) (node (lf 101553901350691461164236816) (lf 6789068428839538032652) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13577312605488510992432) (lf 7674728336952530599984) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10256777027746147745798) (lf 1008923970718318599) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 8120639541) (lf 139654620758136) (lf 8120639541) (lf 8120639541)) (node (lf 53332287348809) (lf 999895883829346318) (lf 53332287348809) (lf 53332287348809)) (lf 136905775456473)) (node (node (lf 14966841495) (lf 1144016568389681180) (lf 14966841495) (lf 14966841495)) (node (lf 104466222547104) (lf 1022420479841370138) (lf 104466222547104) (lf 104466222547104)) (node (lf 1013431976714698912) (lf 999917874464882708) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3277089))) (node (node (node (lf 319495) (lf 3506535) (lf 319495) (lf 319495)) (node (lf 11879669925) (lf 113261777895476) (lf 11879669925) (lf 11879669925)) (node (lf 121509793849485) (lf 16845865020) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941707) (lf 7674737335355692335136) (lf 1941707) (lf 1941707))) (node (node (lf 1140973581) (lf 837768495663366196) (lf 1140973581) (lf 1140973581)) (node (lf 16174686353) (lf 1026938369496236116) (lf 16174686353) (lf 16174686353)) (node (lf 132506252353681) (lf 87970325725196) (lf 132506252353681) (lf 132506252353681)) (node (lf 974899) (lf 122060556140600) (lf 974899) (lf 974899))) (node (node (lf 10268893333) (lf 15033171973) (lf 10268893333) (lf 10268893333)) (node (lf 34638576050203) (lf 15234859020) (lf 34638576050203) (lf 34638576050203)) (node (lf 136903762043081) (lf 108861181181966) (lf 136903762043081) (lf 136903762043081)) (lf 1720444884563640382)) (node (node (lf 1319057) (lf 131948912214044) (lf 1319057) (lf 1319057)) (node (lf 97926681079912863791333380) (lf 1022425977802244128) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 134705812644005) (lf 96767089967126) (lf 134705812644005) (lf 134705812644005)) (lf 3424565))) (node (node (node (lf 1106053) (lf 3424627) (lf 1106053) (lf 1106053)) (node (lf 1062946280492531852) (lf 8855355991966666555450) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 12322920481182758551622) (lf 15235334214) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16175177933) (lf 103365099356196) (lf 16175177933) (lf 16175177933))) (node (node (lf 14026940557) (lf 102263507550266) (lf 14026940557) (lf 14026940557)) (node (lf 11363464596172608782372) (lf 8855446079352376918102) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1531272257522516036) (lf 990906276626694156) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1859795) (lf 127555966140476) (lf 1859795) (lf 1859795))) (node (node (lf 12550627475) (lf 15436144742) (lf 12550627475) (lf 12550627475)) (node (lf 12685107381) (lf 1022401787740766228) (lf 12685107381) (lf 12685107381)) (node (lf 1835229) (lf 6789122476433113088020) (lf 1835229) (lf 1835229)) (lf 3178761)) (node (node (lf 10773348921001831055364) (lf 1144039658134208540) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 118211393151171) (lf 1022435873675477028) (lf 118211393151171) (lf 118211393151171)) (node (lf 131407143297191) (lf 14899396630) (lf 131407143297191) (lf 131407143297191)) (lf 3342661)))) (node (node (node (node (lf 548899) (lf 3359063) (lf 548899) (lf 548899)) (node (lf 7046766631) (lf 7600977388355065577518) (lf 7046766631) (lf 7046766631)) (node (lf 13490512069) (lf 1022431476434206768) (lf 13490512069) (lf 13490512069)) (node (lf 136905372803303) (lf 999902481704517658) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 2885804043) (lf 8925708295) (lf 2885804043) (lf 2885804043)) (node (lf 105015240155279) (lf 136351925076026) (lf 105015240155279) (lf 105015240155279)) (node (lf 8781650092566125265038) (lf 1859806) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114718439) (lf 118758396592166) (lf 17114718439) (lf 17114718439))) (node (node (lf 46732801187861) (lf 117653516222471) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228325415) (lf 131956697071716) (lf 4228325415) (lf 4228325415)) (node (lf 135804653068439) (lf 87970459942926) (lf 135804653068439) (lf 135804653068439)) (node (lf 16712130791) (lf 14765654096) (lf 16712130791) (lf 16712130791))) (node (node (lf 14966595735) (lf 11677319196) (lf 14966595735) (lf 14966595735)) (node (lf 12819341489) (lf 1022425977131155478) (lf 12819341489) (lf 12819341489)) (node (lf 123710025212121) (lf 7674692292762348781588) (lf 123710025212121) (lf 123710025212121)) (lf 3162391))) (node (node (node (lf 7158066364012550996100) (lf 3375457) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637881001) (lf 9371972905825460846638) (lf 15637881001) (lf 15637881001)) (node (lf 614411) (lf 1044959920468590648) (lf 614411) (lf 614411)) (node (lf 893003) (lf 96767761055776) (lf 893003) (lf 893003))) (node (node (lf 918813498284261508) (lf 139647037456412) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1450159) (lf 8486466157483194499150) (lf 1450159) (lf 1450159)) (node (lf 114912858316945) (lf 990873291277369356) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507192074449) (lf 118759067680816) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 963853893275631750) (lf 1035945571099918422) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12416622761) (lf 1022401787203895308) (lf 12416622761) (lf 12416622761)) (node (lf 66526963769429) (lf 999900281875922958) (lf 66526963769429) (lf 66526963769429)) (lf 136905641107641)) (node (node (lf 999903581619568790) (lf 13690830876) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 4765294659) (lf 124809334964250) (lf 4765294659) (lf 4765294659)) (node (lf 843875) (lf 14899380244) (lf 843875) (lf 843875)) (lf 3309861))) (node (node (node (lf 1368199) (lf 3359083) (lf 1368199) (lf 1368199)) (node (lf 12684976269) (lf 8855446060660679245876) (lf 12684976269) (lf 12684976269)) (node (lf 121510062301325) (lf 138003609010238) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958091) (lf 118757993938976) (lf 1958091) (lf 1958091))) (node (node (lf 2214731789) (lf 1008905281503756340) (lf 2214731789) (lf 2214731789)) (node (lf 417827) (lf 1080987063388209236) (lf 417827) (lf 417827)) (node (lf 8855446076609906966672) (lf 7674638245168773726220) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2023669) (lf 999903583497863228) (lf 2023669) (lf 2023669))) (node (node (lf 10805780629) (lf 1080989262411497479) (lf 10805780629) (lf 10805780629)) (node (lf 11584825526706189451290) (lf 1022408384407977998) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1117015867454570696) (lf 14765113358) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 1148555360443678942)) (node (node (lf 15100813457) (lf 1117010363385823260) (lf 15100813457) (lf 15100813457)) (node (lf 125907840344261) (lf 124809469231136) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074085041039229092) (lf 103364159832086) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3277113))) (node (node (node (lf 1646727) (lf 3252619) (lf 1646727) (lf 1646727)) (node (lf 1433647) (lf 8412643141396086767674) (lf 1433647) (lf 1433647)) (node (lf 122609573945547) (lf 124809469624400) (lf 122609573945547) (lf 122609573945547)) (node (lf 1941709) (lf 990906278237306916) (lf 1941709) (lf 1941709))) (node (node (lf 7674638256168252850316) (lf 12482723845) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 101716973740181) (lf 9150621006130030886998) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106488855) (lf 14765096972) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712114405) (lf 114361960628286) (lf 16712114405) (lf 16712114405))) (node (node (lf 18143888236557) (lf 16107217008) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564735) (lf 1022418280415428628) (lf 1564735) (lf 1564735)) (node (lf 123710025162959) (lf 990879888884105236) (lf 123710025162959) (lf 123710025162959)) (lf 3293449)) (node (node (lf 125906229469349) (lf 1117024657037197340) (lf 125906229469349) (lf 125906229469349)) (node (lf 7896134315035445444742) (lf 1022413883576811558) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9076843046387410583718) (lf 990879889286758426) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3342663)))) (node (node (node (node (lf 1335429) (lf 3490135) (lf 1335429) (lf 1335429)) (node (lf 3825606697) (lf 9150512897748741242926) (lf 3825606697) (lf 3825606697)) (node (lf 14027399365) (lf 1044959919931719728) (lf 14027399365) (lf 14027399365)) (node (lf 136905372803301) (lf 990906277566218266) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11476770955) (lf 112159246352412) (lf 11476770955) (lf 11476770955)) (node (lf 7010555477762724118670) (lf 8486466156383682871372) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62127843434573) (lf 6493893502061884063756) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114718383) (lf 127554489745446) (lf 17114718383) (lf 17114718383))) (node (node (lf 83418980840616371656237060) (lf 126452763508820) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 4228276263) (lf 139653278580836) (lf 4228276263) (lf 4228276263)) (node (lf 9076798002144061571222) (lf 90169483231246) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781975) (lf 14765719640) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403111055) (lf 1035926877187244060) (lf 10403111055) (lf 10403111055)) (node (lf 12819243169) (lf 138003474464790) (lf 12819243169) (lf 12819243169)) (node (lf 123710025179297) (lf 990896381558767636) (lf 123710025179297) (lf 123710025179297)) (lf 3293463))) (node (node (node (lf 565253) (lf 3375461) (lf 565253) (lf 565253)) (node (lf 1433771) (lf 131953073193006) (lf 1433771) (lf 1433771)) (node (lf 13893198019) (lf 1022425979681292348) (lf 13893198019) (lf 13893198019)) (node (lf 909355) (lf 7674692299359418548256) (lf 909355) (lf 909355))) (node (node (lf 9961593105863934074886) (lf 963865986829303854) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 11879702673) (lf 9150611994532729618510) (lf 11879702673) (lf 11879702673)) (node (lf 123709085573265) (lf 6936669403027247153164) (lf 123709085573265) (lf 123709085573265)) (node (lf 1085498367919587536) (lf 103366441533496) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3825410071) (lf 1117010364392734806) (lf 3825410071) (lf 3825410071)) (node (lf 16711622825) (lf 1022418279878557708) (lf 16711622825) (lf 16711622825)) (node (lf 66526963769369) (lf 999902480899211278) (lf 66526963769369) (lf 66526963769369)) (lf 1121531563521802424)) (node (node (lf 1318945) (lf 1035941170838618140) (lf 1318945) (lf 1318945)) (node (lf 13624729795) (lf 16845586458) (lf 13624729795) (lf 13624729795)) (node (lf 1859779) (lf 84672461881366) (lf 1859779) (lf 1859779)) (lf 3457327))) (node (node (node (lf 204807) (lf 3285391) (lf 204807) (lf 204807)) (node (lf 12685025421) (lf 9371972909123995729972) (lf 12685025421) (lf 12685025421)) (node (lf 8707854109071898132676) (lf 1022425980218163268) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056395) (lf 91270471270436) (lf 2056395) (lf 2056395))) (node (node (lf 5436088337) (lf 1080962875541815348) (lf 5436088337) (lf 5436088337)) (node (lf 12550824099) (lf 15301640276) (lf 12550824099) (lf 12550824099)) (node (lf 696403) (lf 990893082486964236) (lf 696403) (lf 696403)) (node (lf 2007219) (lf 990906279847919676) (lf 2007219) (lf 2007219))) (node (node (lf 14563942553) (lf 15301910628) (lf 14563942553) (lf 14563942553)) (node (lf 105015911276699) (lf 1022425976594284558) (lf 105015911276699) (lf 105015911276699)) (node (lf 9150593986187843141784) (lf 6789077440436839301140) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 9408965512754617893054)) (node (node (lf 11208532131) (lf 1035951066443415580) (lf 11208532131) (lf 11208532131)) (node (lf 1026932878448541828) (lf 1022408385884373028) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892455) (lf 107762206408726) (lf 1892455) (lf 1892455)) (lf 3440955))) (node (node (node (lf 1646725) (lf 3449251) (lf 1646725) (lf 1646725)) (node (lf 34637904994319) (lf 1080966172667183162) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912858267791) (lf 124809335472216) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584211023) (lf 999895885439959078) (lf 7584211023) (lf 7584211023))) (node (node (lf 1812127763) (lf 1026932874152804428) (lf 1812127763) (lf 1812127763)) (node (lf 134702859493557) (lf 139652339056726) (lf 134702859493557) (lf 134702859493557)) (node (lf 12618104419007622332438) (lf 999880490666328078) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023543) (lf 14899724350) (lf 2023543) (lf 2023543))) (node (node (lf 33537051025421) (lf 16643981317) (lf 33537051025421) (lf 33537051025421)) (node (lf 8523341871) (lf 1022435872601735188) (lf 8523341871) (lf 8523341871)) (node (lf 15101321423) (lf 990882087907393556) (lf 15101321423) (lf 15101321423)) (lf 3326221)) (node (node (lf 6912598055) (lf 17046683676) (lf 6912598055) (lf 6912598055)) (node (lf 8486466157489704943750) (lf 1022424878693253158) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500755045) (lf 6494001596149522546714) (lf 66527500755045) (lf 66527500755045)) (lf 3408207))))) (node (node (node (node (node (lf 155653) (lf 3260753) (lf 155653) (lf 155653)) (node (lf 1035920284480454790) (lf 8486313017503677579310) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7047028807) (lf 124809469280294) (lf 7047028807) (lf 7047028807)) (node (lf 66528037642341) (lf 990888685379911706) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1646745) (lf 3359103) (lf 1646745) (lf 1646745)) (node (lf 91277957943850287122169870) (lf 123157785346106) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131406606491847) (lf 16846094424) (lf 131406606491847) (lf 131406606491847)) (node (lf 8523735119) (lf 7305766428382346068006) (lf 8523735119) (lf 8523735119))) (node (node (lf 14161191059) (lf 1144026464464650316) (lf 14161191059) (lf 14161191059)) (node (lf 6936804533563976614036) (lf 9371981940512506298464) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804653084887) (lf 6125012664882062114830) (lf 135804653084887) (lf 135804653084887)) (node (lf 8523800679) (lf 990906280384790596) (lf 8523800679) (lf 8523800679))) (node (node (lf 10478020865789331144716) (lf 17046683653) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 17114325167) (lf 16845537300) (lf 17114325167) (lf 17114325167)) (node (lf 17114587343) (lf 999895884231999508) (lf 17114587343) (lf 17114587343)) (lf 3293455))) (node (node (node (lf 1597575) (lf 3359067) (lf 1597575) (lf 1597575)) (node (lf 12416524455) (lf 9371909855430677545006) (lf 12416524455) (lf 12416524455)) (node (lf 15638143177) (lf 1022424879901212728) (lf 15638143177) (lf 15638143177)) (node (lf 9150666052579048063176) (lf 14899429402) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7453250302387237781643) (lf 125353386082332) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 131955086458956) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192777) (lf 5682263784414951669772) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722499121) (lf 103365904662576) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 98966248267908) (lf 688135) (lf 98966248267908) (lf 98966248267908)) (node (lf 1515577) (lf 139653412798566) (lf 1515577) (lf 1515577)) (node (lf 53332287348821) (lf 91268994875406) (lf 53332287348821) (lf 53332287348821)) (lf 1693419988264484920)) (node (node (lf 14966841499) (lf 1008908577555300380) (lf 14966841499) (lf 14966841499)) (node (lf 855787295642878112) (lf 16845553686) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 123709622460577) (lf 990906277163565076) (lf 123709622460577) (lf 123709622460577)) (lf 3178785))) (node (node (node (lf 1105927) (lf 3408231) (lf 1105927) (lf 1105927)) (node (lf 12550791339) (lf 102266661453876) (lf 12550791339) (lf 12550791339)) (node (lf 12249124497688531386380) (lf 1044959920737026108) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1958125) (lf 104464342564896) (lf 1958125) (lf 1958125))) (node (node (lf 13892968591) (lf 11678048302) (lf 13892968591) (lf 13892968591)) (node (lf 1974449) (lf 131955220676686) (lf 1974449) (lf 1974449)) (node (lf 123709085556881) (lf 7010483400919983849484) (lf 123709085556881) (lf 123709085556881)) (node (lf 1085497268139327664) (lf 114361557975096) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 3825475609) (lf 1026943869403299936) (lf 3825475609) (lf 3825475609)) (node (lf 34638710399003) (lf 124809334849548) (lf 34638710399003) (lf 34638710399003)) (node (lf 123709622509769) (lf 104463134605326) (lf 123709622509769) (lf 123709622509769)) (lf 2056379)) (node (node (lf 10625756950164750401552) (lf 123151745450012) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 55531042054213) (lf 1022420480244023328) (lf 55531042054213) (lf 55531042054213)) (node (lf 13134568226422340206628) (lf 90170020102166) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3309873))) (node (node (node (lf 598033) (lf 3506545) (lf 598033) (lf 598033)) (node (lf 15906349197) (lf 139650057355316) (lf 15906349197) (lf 15906349197)) (node (lf 8707854109071898083468) (lf 124809335324742) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584194637) (lf 990893084097576996) (lf 7584194637) (lf 7584194637))) (node (node (lf 14026940559) (lf 12080701492) (lf 14026940559) (lf 14026940559)) (node (lf 33538930286613) (lf 16643981396) (lf 33538930286613) (lf 33538930286613)) (node (lf 117661905731730) (lf 990896381021896716) (lf 117661905731730) (lf 117661905731730)) (node (lf 2056419) (lf 118759872987196) (lf 2056419) (lf 2056419))) (node (node (lf 3959660571) (lf 15435874309) (lf 3959660571) (lf 3959660571)) (node (lf 9224227823600260169882) (lf 15234875406) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 190221015138330) (lf 7674539170375017906196) (lf 190221015138330) (lf 190221015138330)) (lf 3514795)) (node (node (lf 1351717) (lf 1080989262411497500) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 1022425978070679588) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777095) (lf 118757322850326) (lf 131407277777095) (lf 131407277777095)) (lf 3547567)))) (node (node (node (node (lf 548875) (lf 3391829) (lf 548875) (lf 548875)) (node (lf 2751782949) (lf 8264979110216524578862) (lf 2751782949) (lf 2751782949)) (node (lf 5973352521) (lf 16845684774) (lf 5973352521) (lf 5973352521)) (node (lf 108807751488355205353373736) (lf 101165404979226) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1006739467) (lf 3473791) (lf 1006739467) (lf 1006739467)) (node (lf 105015240155303) (lf 126456320278586) (lf 105015240155303) (lf 105015240155303)) (node (lf 8191291231262545068174) (lf 1859804) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114734831) (lf 108862791794726) (lf 17114734831) (lf 17114734831))) (node (node (lf 12013756563) (lf 13825064967) (lf 12013756563) (lf 12013756563)) (node (lf 9002857884217955877012) (lf 139653010145376) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122609976631447) (lf 6493974567954688507918) (lf 122609976631447) (lf 122609976631447)) (node (lf 974951) (lf 14765572166) (lf 974951) (lf 974951))) (node (node (lf 14966595739) (lf 810743593928343580) (lf 14966595739) (lf 14966595739)) (node (lf 17114325179) (lf 1022408384944848918) (lf 17114325179) (lf 17114325179)) (node (lf 193520556769360) (lf 999900282278576148) (lf 193520556769360) (lf 193520556769360)) (lf 3277077))) (node (node (node (lf 1335443) (lf 3490139) (lf 1335443) (lf 1335443)) (node (lf 15637749925) (lf 123156980039726) (lf 15637749925) (lf 15637749925)) (node (lf 630859) (lf 138003474743352) (lf 630859) (lf 630859)) (node (lf 9150666052579047833768) (lf 91270202834976) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 9887797112474236461060) (lf 1089564) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1369121227842846736) (lf 13825114190) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 114912858317001) (lf 6936642381429482881036) (lf 114912858317001) (lf 114912858317001)) (node (lf 13577312605488510795824) (lf 107763951239216) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 118207768879251) (lf 1008923973335646294) (lf 118207768879251) (lf 118207768879251)) (node (lf 8120639529) (lf 1022395190134030348) (lf 8120639529) (lf 8120639529)) (node (lf 66526963769431) (lf 8560081961807954444302) (lf 66526963769431) (lf 66526963769431)) (lf 136905775325369)) (node (node (lf 14966841487) (lf 927853678659469340) (lf 14966841487) (lf 14966841487)) (node (lf 104465954111648) (lf 1022425977399590938) (lf 104465954111648) (lf 104465954111648)) (node (lf 1013431976446263456) (lf 118757188632596) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3178789))) (node (node (node (lf 581639) (lf 3539303) (lf 581639) (lf 581639)) (node (lf 12685025451) (lf 12080283700) (lf 12685025451) (lf 12685025451)) (node (lf 121510062301381) (lf 1022431477373730878) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941675) (lf 108862389141536) (lf 1941675) (lf 1941675))) (node (node (lf 2214731791) (lf 927840488210939956) (lf 2214731791) (lf 2214731791)) (node (lf 434227) (lf 1035945568885194836) (lf 434227) (lf 434227)) (node (lf 8855446076609906966728) (lf 6936714439023520940044) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 811059) (lf 14765457464) (lf 811059) (lf 811059))) (node (node (lf 10805780631) (lf 1144037459715145824) (lf 10805780631) (lf 10805780631)) (node (lf 11584834534455804051498) (lf 1022398488803180558) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 136903762043033) (lf 114358739402766) (lf 136903762043033) (lf 136903762043033)) (lf 210015244697662)) (node (node (lf 15100813457) (lf 136347495596060) (lf 15100813457) (lf 15100813457)) (node (lf 97926681115941660810297348) (lf 1022431475360464928) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108474179749) (lf 7674674279463350894614) (lf 128108474179749) (lf 128108474179749)) (lf 3408183))) (node (node (node (lf 1187975) (lf 3473779) (lf 1187975) (lf 1187975)) (node (lf 1062952877965000844) (lf 112162668904506) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 12322920481182758551566) (lf 16845946950) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1974509) (lf 7674701308757696561188) (lf 1974509) (lf 1974509))) (node (node (lf 11879587985) (lf 1026922978548154426) (lf 11879587985) (lf 11879587985)) (node (lf 11363464596172608782356) (lf 123159664394326) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1531272257522515988) (lf 114358605185036) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1859763) (lf 990900782423916606) (lf 1859763) (lf 1859763))) (node (node (lf 12550627467) (lf 1144040758115811430) (lf 12550627467) (lf 12550627467)) (node (lf 1548475) (lf 1022405086275698708) (lf 1548475) (lf 1548475)) (node (lf 15034196172) (lf 6936696429023057936404) (lf 15034196172) (lf 15034196172)) (lf 3211529)) (node (node (lf 88255274414891845003001860) (lf 1080990361923141660) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127007486173379) (lf 124809469263908) (lf 127007486173379) (lf 127007486173379)) (node (lf 135805189808295) (lf 127553416003606) (lf 135805189808295) (lf 135805189808295)) (lf 3162439)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408215) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670245) (lf 8265060175009817395246) (lf 3288670245) (lf 3288670245)) (node (lf 14027399367) (lf 124809335144496) (lf 14027399367) (lf 14027399367)) (node (lf 132506789404841) (lf 103364428267546) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5033385995) (lf 136348368306183) (lf 5033385995) (lf 5033385995)) (node (lf 131403519221903) (lf 139650460008506) (lf 131403519221903) (lf 131403519221903)) (node (lf 8781650092016033906830) (lf 2056414) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911055) (lf 122060555993126) (lf 16040911055) (lf 16040911055))) (node (node (lf 83417800140907063963435012) (lf 123151745449991) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228325399) (lf 9372026978707803340900) (lf 4228325399) (lf 4228325399)) (node (lf 135804116066455) (lf 7674584203072756809742) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130775) (lf 14899871824) (lf 16712130775) (lf 16712130775))) (node (node (lf 12819112079) (lf 1144009971319816220) (lf 12819112079) (lf 12819112079)) (node (lf 12819341473) (lf 1022431474689376278) (lf 12819341473) (lf 12819341473)) (node (lf 123710025212113) (lf 990895282047123476) (lf 123710025212113) (lf 123710025212113)) (lf 3211543))) (node (node (node (lf 106501) (lf 3473761) (lf 106501) (lf 106501)) (node (lf 1400875) (lf 8855473078959908634670) (lf 1400875) (lf 1400875)) (node (lf 13893214411) (lf 15235219512) (lf 13893214411) (lf 13893214411)) (node (lf 892971) (lf 990893083829141536) (lf 892971) (lf 892971))) (node (node (lf 1171471) (lf 810743599364210734) (lf 1171471) (lf 1171471)) (node (lf 11879702673) (lf 117661569302606) (lf 11879702673) (lf 11879702673)) (node (lf 123709085573321) (lf 81373255860236) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507191877809) (lf 14765391920) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1253401) (lf 1080981567373705302) (lf 1253401) (lf 1253401)) (node (lf 12416622745) (lf 1022405085738827788) (lf 12416622745) (lf 12416622745)) (node (lf 53332287332377) (lf 8560117990604973473806) (lf 53332287332377) (lf 53332287332377)) (lf 136904835801273)) (node (node (lf 999903581619568782) (lf 1144026463994478620) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 13356277955) (lf 124809469181978) (lf 13356277955) (lf 13356277955)) (node (lf 811043) (lf 127553281785876) (lf 811043) (lf 811043)) (lf 3162407))) (node (node (node (lf 1630343) (lf 3391851) (lf 1630343) (lf 1630343)) (node (lf 12685025445) (lf 123157382692916) (lf 12685025445) (lf 12685025445)) (node (lf 130306155323533) (lf 1044959920871243838) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958059) (lf 14765260832) (lf 1958059) (lf 1958059))) (node (node (lf 3288473613) (lf 1026919680013271092) (lf 3288473613) (lf 3288473613)) (node (lf 12550840499) (lf 15033172052) (lf 12550840499) (lf 12550840499)) (node (lf 8855446076609906933904) (lf 990888684440387596) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2056437) (lf 104466221613116) (lf 2056437) (lf 2056437))) (node (node (lf 12416393365) (lf 1080989263955099748) (lf 12416393365) (lf 12416393365)) (node (lf 11584834533905444192282) (lf 1022413881966198798) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1008925627905540248) (lf 14899331086) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 1148555360443678910)) (node (node (lf 1335331) (lf 14362001436) (lf 1335331) (lf 1335331)) (node (lf 918844288368394372) (lf 1044959918857977888) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8707908163813707907236) (lf 7674701301061115166742) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3309881))) (node (node (node (lf 1187973) (lf 3375481) (lf 1187973) (lf 1187973)) (node (lf 26941189349391) (lf 8855364999165921312826) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912858300559) (lf 1044959922079203408) (lf 114912858300559) (lf 114912858300559)) (node (lf 1957999) (lf 14765293604) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 12483338298) (lf 1204243) (lf 1204243)) (node (lf 99517816152213) (lf 126458199326806) (lf 99517816152213) (lf 99517816152213)) (node (lf 12618104419557713788998) (lf 14899314700) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16712114357) (lf 990910678028714046) (lf 16712114357) (lf 16712114357))) (node (node (lf 33537319477275) (lf 16107044871) (lf 33537319477275) (lf 33537319477275)) (node (lf 4228341807) (lf 1022420479438716948) (lf 4228341807) (lf 4228341807)) (node (lf 140202833862871) (lf 999887088138846228) (lf 140202833862871) (lf 140202833862871)) (lf 3326217)) (node (node (lf 15369412773) (lf 16107044892) (lf 15369412773) (lf 15369412773)) (node (lf 8486430125394151096454) (lf 1022418281623388198) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870067985174806694) (lf 999887088541499418) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375437)))) (node (node (node (node (lf 1597573) (lf 3178841) (lf 1597573) (lf 1597573)) (node (lf 7046832169) (lf 113261375242286) (lf 7046832169) (lf 7046832169)) (node (lf 14564270277) (lf 15235153968) (lf 14564270277) (lf 14564270277)) (node (lf 136904835899593) (lf 114359544709146) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13624254603) (lf 113258757996572) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959783715651750) (lf 117661435084876) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62127843434569) (lf 990869992742436876) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040714415) (lf 990893084902883376) (lf 16040714415) (lf 16040714415))) (node (node (lf 810731505810817156) (lf 131950455947348) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3422871575) (lf 131956831289446) (lf 3422871575) (lf 3422871575)) (node (lf 9076770979996205891734) (lf 7305658328797149446158) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2039929) (lf 14899937368) (lf 2039929) (lf 2039929))) (node (node (lf 12819062935) (lf 1116991671687872540) (lf 12819062935) (lf 12819062935)) (node (lf 12685090993) (lf 124809469149206) (lf 12685090993) (lf 12685090993)) (node (lf 123710025113761) (lf 104463537258516) (lf 123710025113761) (lf 123710025113761)) (lf 3326231))) (node (node (node (lf 1155205) (lf 3391845) (lf 1155205) (lf 1155205)) (node (lf 1400995) (lf 9372026949020989390894) (lf 1400995) (lf 1400995)) (node (lf 13893197963) (lf 1022431477239513148) (lf 13893197963) (lf 13893197963)) (node (lf 811083) (lf 990895282852429856) (lf 811083) (lf 811083))) (node (node (lf 9961593105863866925062) (lf 1008901983103090734) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 16174686383) (lf 125358150811726) (lf 16174686383) (lf 16174686383)) (node (lf 132505178595473) (lf 990876589812301836) (lf 132505178595473) (lf 132505178595473)) (node (lf 1085498367919587504) (lf 7674701319752812838968) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5972893719) (lf 14362001413) (lf 5972893719) (lf 5972893719)) (node (lf 16711622809) (lf 1022420478901846028) (lf 16711622809) (lf 16711622809)) (node (lf 103971162662587912732344344) (lf 8560136005003482988558) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 9187586568371679461560)) (node (node (lf 1297054836503805968) (lf 1080977167783411740) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 14161600707) (lf 1022407286104293408) (lf 14161600707) (lf 14161600707)) (node (lf 1859747) (lf 6789122477532624715798) (lf 1859747) (lf 1859747)) (lf 3522863))) (node (node (node (lf 335879) (lf 3375473) (lf 335879) (lf 335879)) (node (lf 15906349233) (lf 126455917625396) (lf 15906349233) (lf 15906349233)) (node (lf 8117504253868195217548) (lf 1022431477776384068) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056363) (lf 7674638258362913259556) (lf 2056363) (lf 2056363))) (node (node (lf 5436219409) (lf 1116991672560844852) (lf 5436219409) (lf 5436219409)) (node (lf 12550824083) (lf 1080990361923141716) (lf 12550824083) (lf 12550824083)) (node (lf 712787) (lf 101164465455116) (lf 712787) (lf 712787)) (node (lf 2056439) (lf 999913479102660668) (lf 2056439) (lf 2056439))) (node (node (lf 14564139161) (lf 1144039658604183652) (lf 14564139161) (lf 14564139161)) (node (lf 9224227824150620029098) (lf 1022431474152505358) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1117015867454455960) (lf 990874391325884436) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3162371)) (node (node (lf 12013838499) (lf 1080987063388209180) (lf 12013838499) (lf 12013838499)) (node (lf 1026932878649892996) (lf 1022413883442593828) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 57731273252903) (lf 990900779739562006) (lf 57731273252903) (lf 57731273252903)) (lf 3473723))) (node (node (node (lf 1253521) (lf 3506553) (lf 1253521) (lf 1253521)) (node (lf 25841409253391) (lf 12482936890) (lf 25841409253391) (lf 25841409253391)) (node (lf 131406606508239) (lf 124809469689944) (lf 131406606508239) (lf 131406606508239)) (node (lf 7584210991) (lf 96768163708966) (lf 7584210991) (lf 7584210991))) (node (node (lf 3422773267) (lf 1035940073407561804) (lf 3422773267) (lf 3422773267)) (node (lf 101716973625493) (lf 8855464099248444571744) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610110882003) (lf 8559955861018387841038) (lf 122610110882003) (lf 122610110882003)) (node (lf 8523817079) (lf 127556100358206) (lf 8523817079) (lf 8523817079))) (node (node (lf 18143888187405) (lf 16644087928) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819325103) (lf 124809334915092) (lf 12819325103) (lf 12819325103)) (node (lf 17114603743) (lf 90169885884436) (lf 17114603743) (lf 17114603743)) (lf 3162383)) (node (node (lf 88859811084653856798556166) (lf 6862999539014284247086) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1646665) (lf 1022425978204897318) (lf 1646665) (lf 1646665)) (node (lf 57731273498697) (lf 6789149501329412243482) (lf 57731273498697) (lf 57731273498697)) (lf 3440975))))) (node (node (node (node (node (lf 548869) (lf 3293521) (lf 548869) (lf 548869)) (node (lf 1035923583082487942) (lf 98967723868206) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5436416069) (lf 138003608813606) (lf 5436416069) (lf 5436416069)) (node (lf 66527500738601) (lf 999895884634652698) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1646761) (lf 3383707) (lf 1646761) (lf 1646761)) (node (lf 91277957943849737030778894) (lf 9371954898024021098554) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 122609439662223) (lf 15235530972) (lf 122609439662223) (lf 122609439662223)) (node (lf 8523735087) (lf 7674701309857208188966) (lf 8523735087) (lf 8523735087))) (node (node (lf 10403111059) (lf 1008919575289135182) (lf 10403111059) (lf 10403111059)) (node (lf 9002857885867424759972) (lf 131956428636256) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610110881943) (lf 990876589946519566) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523800663) (lf 990910678431367236) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805797015) (lf 17046741118) (lf 10805797015) (lf 10805797015)) (node (lf 2089151) (lf 1022401787874983958) (lf 2089151) (lf 2089151)) (node (lf 1144037465621446862) (lf 96766955749396) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3326223))) (node (node (node (lf 1204363) (lf 3391835) (lf 1204363) (lf 1204363)) (node (lf 15637749927) (lf 8412724199592309817390) (lf 15637749927) (lf 15637749927)) (node (lf 8560262142083443769540) (lf 1022425979412856888) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9150666052579048063144) (lf 127553684439066) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1155085) (lf 126452897726492) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 136353133035596) (lf 1450033) (lf 1450033)) (node (lf 101553310987325458780586000) (lf 5903624713299868942348) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 62129454063665) (lf 990896383437815856) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1237015) (lf 1106004) (lf 1237015) (lf 1237015)) (node (lf 3825639465) (lf 136355548954736) (lf 3825639465) (lf 3825639465)) (node (lf 48934106603593) (lf 7674638246268285353998) (lf 48934106603593) (lf 48934106603593)) (lf 1693419988264353848)) (node (node (lf 12819030159) (lf 1080966172666970140) (lf 12819030159) (lf 12819030159)) (node (lf 104466222612656) (lf 1022405086678351898) (lf 104466222612656) (lf 104466222612656)) (node (lf 1013431976714764496) (lf 999913476418306068) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3211553))) (node (node (node (lf 122887) (lf 3424615) (lf 122887) (lf 122887)) (node (lf 12550758563) (lf 9371783757939645825076) (lf 12550758563) (lf 12550758563)) (node (lf 12249124496039062568972) (lf 12617277500) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1941731) (lf 990899680899006496) (lf 1941731) (lf 1941731))) (node (node (lf 7600842263877932630150) (lf 1144009971790233646) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16174686353) (lf 136353267253326) (lf 16174686353) (lf 16174686353)) (node (lf 132505178579089) (lf 7674566187574735667212) (lf 132505178579089) (lf 132505178579089)) (node (lf 974947) (lf 990910677626060856) (lf 974947) (lf 974947))) (node (node (lf 5972959257) (lf 1035951068658057312) (lf 5972959257) (lf 5972959257)) (node (lf 33539064422427) (lf 124809469067276) (lf 33539064422427) (lf 33539064422427)) (node (lf 136904298930391) (lf 107761669537806) (lf 136904298930391) (lf 136904298930391)) (lf 2089087)) (node (node (lf 1319065) (lf 125351037141020) (lf 1319065) (lf 1319065)) (node (lf 55531042086981) (lf 1022421579755667488) (lf 55531042086981) (lf 55531042086981)) (node (lf 13134568224772871192612) (lf 7674593214670058078230) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3375413))) (node (node (node (lf 335897) (lf 3359091) (lf 335897) (lf 335897)) (node (lf 846773498378748044) (lf 7600977394952135344186) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 1695823) (lf 124809469542470) (lf 1695823) (lf 1695823)) (node (lf 7315693645) (lf 101166076067876) (lf 7315693645) (lf 7315693645))) (node (node (lf 10805715085) (lf 1144013269854748677) (lf 10805715085) (lf 10805715085)) (node (lf 31339638464533) (lf 17046683732) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972369477) (lf 104463000387596) (lf 48933972369477) (lf 48933972369477)) (node (lf 2056403) (lf 14765490236) (lf 2056403) (lf 2056403))) (node (node (lf 3959644171) (lf 15436128358) (lf 3959644171) (lf 3959644171)) (node (lf 1548349) (lf 16845488142) (lf 1548349) (lf 1548349)) (node (lf 15034196172) (lf 990876590349172756) (lf 15034196172) (lf 15034196172)) (lf 3547567)) (node (node (lf 55528894308389) (lf 1117018059967332380) (lf 55528894308389) (lf 55528894308389)) (node (lf 98531217821732469624815622) (lf 936838889090973732) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407277777063) (lf 122060555862038) (lf 131407277777063) (lf 131407277777063)) (lf 3195205)))) (node (node (node (node (lf 286739) (lf 3424597) (lf 286739) (lf 286739)) (node (lf 3288670247) (lf 102266258800686) (lf 3288670247) (lf 3288670247)) (node (lf 7047094345) (lf 1022418282294476848) (lf 7047094345) (lf 7047094345)) (node (lf 132506789404901) (lf 7674692296060883664922) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1812045835) (lf 3506559) (lf 1812045835) (lf 1812045835)) (node (lf 97318524477583) (lf 131953878499386) (lf 97318524477583) (lf 97318524477583)) (node (lf 8781587041621250719886) (lf 2056412) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16175194319) (lf 990906278371524646) (lf 16175194319) (lf 16175194319))) (node (node (lf 14161240211) (lf 13825531982) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424645268) (lf 126459138850916) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 118211661586583) (lf 7674566188674247294990) (lf 118211661586583) (lf 118211661586583)) (node (lf 974935) (lf 14899789894) (lf 974935) (lf 974935))) (node (node (lf 10805764239) (lf 95663149137948) (lf 10805764239) (lf 10805764239)) (node (lf 17114325167) (lf 1022418280549646358) (lf 17114325167) (lf 17114325167)) (node (lf 193520556769312) (lf 101165002326036) (lf 193520556769312) (lf 193520556769312)) (lf 3293461))) (node (node (node (lf 1597587) (lf 3539291) (lf 1597587) (lf 1597587)) (node (lf 12416589993) (lf 9371954891426951331886) (lf 12416589993) (lf 12416589993)) (node (lf 647243) (lf 124809469427768) (lf 647243) (lf 647243)) (node (lf 9150666052578913616040) (lf 7674638256163890004000) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 13758472331) (lf 1105948) (lf 13758472331) (lf 13758472331)) (node (lf 11216124826914795094032) (lf 8265105228598277226574) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 123709085573325) (lf 7010429357724455305228) (lf 123709085573325) (lf 123709085573325)) (node (lf 13577312605488242360368) (lf 990906279042613296) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14429659287) (lf 1026938369496236039) (lf 14429659287) (lf 14429659287)) (node (lf 8120639513) (lf 1022398488668962828) (lf 8120639513) (lf 8120639513)) (node (lf 53332287348761) (lf 96766553096206) (lf 53332287348761) (lf 53332287348761)) (lf 136905641238745)) (node (node (lf 855771900466610318) (lf 1008918473160097820) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 103366442483872) (lf 1022431474957811738) (lf 103366442483872) (lf 103366442483872)) (node (lf 1013430876934635680) (lf 122060555845652) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3195173))) (node (node (node (lf 1171591) (lf 3228009) (lf 1171591) (lf 1171591)) (node (lf 11879669901) (lf 117659824472116) (lf 11879669901) (lf 11879669901)) (node (lf 130306155323589) (lf 124809335259198) (lf 130306155323589) (lf 130306155323589)) (node (lf 1958115) (lf 114359947362336) (lf 1958115) (lf 1958115))) (node (node (lf 3288473615) (lf 98964972666932) (lf 3288473615) (lf 3288473615)) (node (lf 3959857203) (lf 1117010363385823316) (lf 3959857203) (lf 3959857203)) (node (lf 8265082710607389065360) (lf 990883186882166796) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 679987) (lf 14899675192) (lf 679987) (lf 679987))) (node (node (lf 12416393367) (lf 1035953267547095140) (lf 12416393367) (lf 12416393367)) (node (lf 11584834534455804051482) (lf 1022399588314824718) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 136904298930377) (lf 990910674807488526) (lf 136904298930377) (lf 136904298930377)) (lf 210015244632126)) (node (node (lf 1843361) (lf 688156) (lf 1843361) (lf 1843361)) (node (lf 112713432342723) (lf 1022435873407041568) (lf 112713432342723) (lf 112713432342723)) (node (lf 134705543946405) (lf 990893083158052886) (lf 134705543946405) (lf 134705543946405)) (lf 3473719))) (node (node (node (lf 1253511) (lf 3506547) (lf 1253511) (lf 1253511)) (node (lf 1062952877562298508) (lf 927843783457488954) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 12322920480632667160590) (lf 1022435876628267088) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 15906676941) (lf 104464611000356) (lf 15906676941) (lf 15906676941))) (node (node (lf 14027071633) (lf 1080966174210916410) (lf 14027071633) (lf 14027071633)) (node (lf 11363464594523139899412) (lf 8486529212276024311894) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1531270608053633044) (lf 118756651761676) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1728691) (lf 108864402407486) (lf 1728691) (lf 1728691))) (node (node (lf 102264984453258) (lf 1144040758250029158) (lf 102264984453258) (lf 102264984453258)) (node (lf 12685107381) (lf 1022407285298987028) (lf 12685107381) (lf 12685107381)) (node (lf 1810636) (lf 7010483405318030360596) (lf 1810636) (lf 1810636)) (lf 3227913)) (node (node (lf 12148056227) (lf 1117019159478976540) (lf 12148056227) (lf 12148056227)) (node (lf 127008023044291) (lf 1044959919126413348) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076870068535266394310) (lf 6936696432321592819738) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3211591)))) (node (node (node (node (lf 1138821) (lf 3424599) (lf 1138821) (lf 1138821)) (node (lf 3825541157) (lf 112161863598126) (lf 3825541157) (lf 3825541157)) (node (lf 14564270279) (lf 138003474677808) (lf 14564270279) (lf 14564270279)) (node (lf 136904835915977) (lf 990896381961420826) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9597722763) (lf 1105925) (lf 9597722763) (lf 9597722763)) (node (lf 96218744414351) (lf 113263388508236) (lf 96218744414351) (lf 96218744414351)) (node (lf 1712209) (lf 15571116136) (lf 1712209) (lf 1712209)) (node (lf 16040911023) (lf 14765309990) (lf 16040911023) (lf 16040911023))) (node (node (lf 83418980732527781374738436) (lf 125353251864660) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3825524759) (lf 136354743648356) (lf 3825524759) (lf 3825524759)) (node (lf 9076798002144061571270) (lf 999889286759481358) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114783975) (lf 127557308317776) (lf 17114783975) (lf 17114783975))) (node (node (lf 14966595727) (lf 837768490630152220) (lf 14966595727) (lf 14966595727)) (node (lf 12819308721) (lf 1022435872735952918) (lf 12819308721) (lf 12819308721)) (node (lf 123710025212065) (lf 103364025614356) (lf 123710025212065) (lf 123710025212065)) (lf 3227927))) (node (node (node (lf 172037) (lf 3490145) (lf 172037) (lf 172037)) (node (lf 3959808043) (lf 126455514972206) (lf 3959808043) (lf 3959808043)) (node (lf 13758980291) (lf 16845832248) (lf 13758980291) (lf 13758980291)) (node (lf 909411) (lf 101165807632416) (lf 909411) (lf 909411))) (node (node (lf 9961448974183116652550) (lf 837765197128482862) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 16174686383) (lf 8855446074954330406990) (lf 16174686383) (lf 16174686383)) (node (lf 132505178595529) (lf 82472767504396) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507057660081) (lf 14899609648) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1677910037) (lf 1117010363385823237) (lf 1677910037) (lf 1677910037)) (node (lf 16711622837) (lf 1022407284762116108) (lf 16711622837) (lf 16711622837)) (node (lf 66526426865737) (lf 101164599672846) (lf 66526426865737) (lf 66526426865737)) (lf 1121531563521933528)) (node (node (lf 999903581619536014) (lf 1008919572671741980) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 13624713411) (lf 1044959918455324698) (lf 13624713411) (lf 13624713411)) (node (lf 1876195) (lf 6125012669280108625942) (lf 1876195) (lf 1876195)) (lf 3211559))) (node (node (node (lf 57349) (lf 3457387) (lf 57349) (lf 57349)) (node (lf 11879620749) (lf 8486529193584326639668) (lf 11879620749) (lf 11879620749)) (node (lf 121509793800333) (lf 12751495230) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859787) (lf 14899478560) (lf 1859787) (lf 1859787))) (node (node (lf 5435957261) (lf 1026919677798285319) (lf 5435957261) (lf 5435957261)) (node (lf 12148170915) (lf 1144037459110920276) (lf 12148170915) (lf 12148170915)) (node (lf 8855446076609772716176) (lf 999895883695128588) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2007267) (lf 107764756545596) (lf 2007267) (lf 2007267))) (node (node (lf 14563877013) (lf 1117018060839911524) (lf 14563877013) (lf 14563877013)) (node (lf 103916399648923) (lf 1022418280012775438) (lf 103916399648923) (lf 103916399648923)) (node (lf 1117015867454570648) (lf 127552879132686) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 1148555360443547838)) (node (node (lf 2617548835) (lf 1144031961552699420) (lf 2617548835) (lf 2617548835)) (node (lf 8412634141899923931268) (lf 15235022880) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003056068993060733092) (lf 990896381692985366) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3359035))) (node (node (node (lf 1253509) (lf 3408249) (lf 1253509) (lf 1253509)) (node (lf 34637904994343) (lf 113262180548666) (lf 34637904994343) (lf 34637904994343)) (node (lf 122609573945543) (lf 15235416144) (lf 122609573945543) (lf 122609573945543)) (node (lf 7584211047) (lf 14899511332) (lf 7584211047) (lf 7584211047))) (node (node (lf 1543675923) (lf 12483354682) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447589) (lf 131955757547606) (lf 103916265447589) (lf 103916265447589)) (node (lf 12618104419557713788950) (lf 127552744914956) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16443547829) (lf 118760007204926) (lf 16443547829) (lf 16443547829))) (node (node (lf 15944730714125) (lf 16107233392) (lf 15944730714125) (lf 15944730714125)) (node (lf 8523341883) (lf 1022425976996937748) (lf 8523341883) (lf 8523341883)) (node (lf 15101321431) (lf 87970862596116) (lf 15101321431) (lf 15101321431)) (lf 3195149)) (node (node (lf 8412526037914533249156) (lf 1144046255204073500) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486466154191170060422) (lf 1022420480646676518) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908841) (lf 87971265249306) (lf 1908841) (lf 1908841)) (lf 3457357)))) (node (node (node (node (lf 1138823) (lf 3211609) (lf 1138823) (lf 1138823)) (node (lf 7046897705) (lf 9371873826633658515502) (lf 7046897705) (lf 7046897705)) (node (lf 15638012101) (lf 16845766704) (lf 15638012101) (lf 15638012101)) (node (lf 136904835899561) (lf 118757591285786) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10403045515) (lf 5637373959) (lf 10403045515) (lf 10403045515)) (node (lf 8781442908838841073806) (lf 123158993305676) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62128917192783) (lf 999877191997177868) (lf 62128917192783) (lf 62128917192783)) (node (lf 9372026984762097385646) (lf 999900284157624368) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 83572884127876) (lf 136347495596039) (lf 83572884127876) (lf 83572884127876)) (node (lf 4228177943) (lf 9372026979807314968678) (lf 4228177943) (lf 4228177943)) (node (lf 9076798002144061472918) (lf 990883187016384526) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528440164409) (lf 1818844) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 14966546583) (lf 12080021532) (lf 14966546583) (lf 14966546583)) (node (lf 12685090977) (lf 138003608682518) (lf 12685090977) (lf 12685090977)) (node (lf 123709890961617) (lf 990899680093700116) (lf 123709890961617) (lf 123709890961617)) (lf 3162395))) (node (node (node (lf 1220741) (lf 3457381) (lf 1220741) (lf 1220741)) (node (lf 1532075) (lf 136351119769646) (lf 1532075) (lf 1532075)) (node (lf 1679437) (lf 1022435875286089788) (lf 1679437) (lf 1679437)) (node (lf 811051) (lf 999902482107170848) (lf 811051) (lf 811051))) (node (node (lf 11745239183) (lf 1116988374025961518) (lf 11745239183) (lf 11745239183)) (node (lf 1450153) (lf 9150621001731984375886) (lf 1450153) (lf 1450153)) (node (lf 123709085556937) (lf 84671790792716) (lf 123709085556937) (lf 123709085556937)) (node (lf 8892402629997261095088) (lf 104465953177656) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 2214797333) (lf 14362001415) (lf 2214797333) (lf 2214797333)) (node (lf 1116994424494424216) (lf 1022425976460066828) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 103972048106303450790821912) (lf 103363622961166) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 1121531562716496056)) (node (node (lf 10625756950164750401552) (lf 13825064988) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 8338874188302428700867) (lf 1022408385615937568) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876069) (lf 7305631311597431685142) (lf 1876069) (lf 1876069)) (lf 3178801))) (node (node (node (lf 598023) (lf 3441009) (lf 598023) (lf 598023)) (node (lf 15906250893) (lf 9371981916323250487348) (lf 15906250893) (lf 15906250893)) (node (lf 8707800064226900869260) (lf 15235317828) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1663147) (lf 990888686051000356) (lf 1663147) (lf 1663147))) (node (node (lf 9731956877) (lf 1116991671687872519) (lf 9731956877) (lf 9731956877)) (node (lf 837768498751226002) (lf 15435874388) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 680003) (lf 7010609501709550452748) (lf 680003) (lf 680003)) (node (lf 2023651) (lf 114361826410556) (lf 2023651) (lf 2023651))) (node (node (lf 7969822190145161576596) (lf 1080990363332509798) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9224227824150620029082) (lf 1022435872199081998) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 23220338762) (lf 82473304375316) (lf 23220338762) (lf 23220338762)) (lf 3195139)) (node (node (lf 11476983971) (lf 15033171996) (lf 11476983971) (lf 11476983971)) (node (lf 1630279) (lf 1022418281489170468) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798918) (lf 108861718052886) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3506491))) (node (node (node (lf 1384593) (lf 3187075) (lf 1384593) (lf 1384593)) (node (lf 34637770743823) (lf 8265105217603160948794) (lf 34637770743823) (lf 34637770743823)) (node (lf 122609573945487) (lf 1044959922616074328) (lf 122609573945487) (lf 122609573945487)) (node (lf 8523735143) (lf 7674674288259443916838) (lf 8523735143) (lf 8523735143))) (node (node (lf 10134659219) (lf 13691297868) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025317) (lf 125359358771296) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441748167) (lf 81373390077966) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147495) (lf 990900782826569796) (lf 8121147495) (lf 8121147495))) (node (node (lf 33537319477269) (lf 16643981319) (lf 33537319477269) (lf 33537319477269)) (node (lf 1564859) (lf 124809469132820) (lf 1564859) (lf 1564859)) (node (lf 140202699579599) (lf 990883187419037716) (lf 140202699579599) (lf 140202699579599)) (lf 3211535)) (node (node (lf 127004935774371) (lf 7600869301964008489006) (lf 127004935774371) (lf 127004935774371)) (node (lf 4899528773) (lf 1022431475763118118) (lf 4899528773) (lf 4899528773)) (node (lf 57731273498665) (lf 7305658335394219212826) (lf 57731273498665) (lf 57731273498665)) (lf 3457359))))) (node (node (node (node (node (lf 90119) (lf 3342673) (lf 90119) (lf 90119)) (node (lf 1035923583015338118) (lf 9371756733043346669614) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5973286981) (lf 1044959919260631078) (lf 5973286981) (lf 5973286981)) (node (lf 108807751456828358694338600) (lf 96767358402586) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7379454317793767374980) (lf 3408255) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318524510375) (lf 8486529196882861523002) (lf 97318524510375) (lf 97318524510375)) (node (lf 131405532684431) (lf 127558584336488) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449731119) (lf 990896382766727206) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013723795) (lf 13825064965) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759956) (lf 9372026976508780085344) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441649815) (lf 999883789201260558) (lf 119311441649815) (lf 119311441649815)) (node (lf 1040503) (lf 14765555780) (lf 1040503) (lf 1040503))) (node (node (lf 10805797007) (lf 17046683655) (lf 10805797007) (lf 10805797007)) (node (lf 12819325103) (lf 1022405086409916438) (lf 12819325103) (lf 12819325103)) (node (lf 1843297) (lf 6936804515414115024916) (lf 1843297) (lf 1843297)) (lf 3178773))) (node (node (node (lf 1335435) (lf 3440987) (lf 1335435) (lf 1335435)) (node (lf 11879653541) (lf 8486511175887282241582) (lf 11879653541) (lf 11879653541)) (node (lf 1663051) (lf 1022431476971077688) (lf 1663051) (lf 1663051)) (node (lf 8855486620552901755048) (lf 90170691190816) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9887580933094851559428) (lf 136347495137287) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 62125695688745) (lf 139651667968076) (lf 62125695688745) (lf 62125695688745)) (node (lf 101553901283135817486237712) (lf 6051198665889813790732) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13577312605488510992464) (lf 104465416306736) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5838659603) (lf 139646903238740) (lf 5838659603) (lf 5838659603)) (node (lf 3825639449) (lf 139654083887216) (lf 3825639449) (lf 3825639449)) (node (lf 66526426882133) (lf 990888684574605326) (lf 66526426882133) (lf 66526426882133)) (lf 13872496543862660726840)) (node (node (lf 14966513807) (lf 12482723868) (lf 14966513807) (lf 14966513807)) (node (lf 104466222612640) (lf 1022418280818081818) (lf 104466222612640) (lf 104466222612640)) (node (lf 1013431976714764448) (lf 114359142055956) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3244321))) (node (node (node (lf 188423) (lf 3457383) (lf 188423) (lf 188423)) (node (lf 12550758539) (lf 112162266251316) (lf 12550758539) (lf 12550758539)) (node (lf 114912724082829) (lf 15235252284) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056429) (lf 107762877497376) (lf 2056429) (lf 2056429))) (node (node (lf 1187857) (lf 1144009971924451374) (lf 1187857) (lf 1187857)) (node (lf 16174686377) (lf 139651802185806) (lf 16174686377) (lf 16174686377)) (node (lf 132506252353737) (lf 990879888347234316) (lf 132506252353737) (lf 132506252353737)) (node (lf 974931) (lf 118759604551736) (lf 974931) (lf 974931))) (node (node (lf 5973155865) (lf 1117015860944044039) (lf 5973155865) (lf 5973155865)) (node (lf 34638576115739) (lf 1044959917515800588) (lf 34638576115739) (lf 34638576115739)) (node (lf 123709622509721) (lf 990900779202691086) (lf 123709622509721) (lf 123709622509721)) (lf 210015244697710)) (node (node (lf 15100813465) (lf 126450682986524) (lf 15100813465) (lf 15100813465)) (node (lf 97926090784102505085681668) (lf 1022424878290599968) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 130307766132933) (lf 91269531746326) (lf 130307766132933) (lf 130307766132933)) (lf 3391797))) (node (node (node (lf 79791760605869320014184452) (lf 3391859) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1062952877965000868) (lf 8265060181606887161914) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 44535523106831) (lf 1044959921408114758) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175177957) (lf 990895283120865316) (lf 16175177957) (lf 16175177957))) (node (node (lf 11879456909) (lf 1144013270325116980) (lf 11879456909) (lf 11879456909)) (node (lf 33538661720085) (lf 8486511197877514797142) (lf 33538661720085) (lf 33538661720085)) (node (lf 48933972254741) (lf 108861046964236) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056371) (lf 14899707964) (lf 2056371) (lf 2056371))) (node (node (lf 10404224881745549475850) (lf 15435874311) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 33539064504349) (lf 1022399588717477908) (lf 33539064504349) (lf 33539064504349)) (node (lf 15034196172) (lf 84672327663636) (lf 15034196172) (lf 15034196172)) (lf 3383707)) (node (node (lf 10773132748219717271556) (lf 15301640220) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 127008023060679) (lf 1022431475628900388) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108608413863) (lf 14765178902) (lf 128108608413863) (lf 128108608413863)) (lf 3260741)))) (node (node (node (node (lf 548883) (lf 3490133) (lf 548883) (lf 548883)) (node (lf 3825541159) (lf 9371783754641110941742) (lf 3825541159) (lf 3825541159)) (node (lf 7047159881) (lf 1022420481317765168) (lf 7047159881) (lf 7047159881)) (node (lf 136904835916005) (lf 990895282449776666) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1812062219) (lf 3539327) (lf 1812062219) (lf 1812062219)) (node (lf 131403519221927) (lf 9372026955618059157562) (lf 131403519221927) (lf 131403519221927)) (node (lf 8781650092566125297806) (lf 127558584352872) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194287) (lf 114360350015526) (lf 16175194287) (lf 16175194287))) (node (node (lf 7748434236364146507923) (lf 1144027564110495822) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825623063) (lf 9371981942711529554020) (lf 3825623063) (lf 3825623063)) (node (lf 122609976533143) (lf 990879888481452046) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114800375) (lf 127556637229126) (lf 17114800375) (lf 17114800375))) (node (node (lf 12819112087) (lf 1008901980485435420) (lf 12819112087) (lf 12819112087)) (node (lf 12819341497) (lf 1022420479572934678) (lf 12819341497) (lf 12819341497)) (node (lf 193520556703776) (lf 7010609506107596963860) (lf 193520556703776) (lf 193520556703776)) (lf 3326229))) (node (node (node (lf 1597603) (lf 3318163) (lf 1597603) (lf 1597603)) (node (lf 15637815465) (lf 125356003328046) (lf 15637815465) (lf 15637815465)) (node (lf 614467) (lf 138003608961080) (lf 614467) (lf 614467)) (node (lf 909421) (lf 990888685782564896) (lf 909421) (lf 909421))) (node (node (lf 13758505101) (lf 139646903238684) (lf 13758505101) (lf 13758505101)) (node (lf 1369155862660448272) (lf 8412679181188222074958) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 132505178595533) (lf 7231790286609372577804) (lf 132505178595533) (lf 132505178595533)) (node (lf 13577312604388730732592) (lf 8560226095687728234544) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14429642899) (lf 1026938371845161046) (lf 14429642899) (lf 14429642899)) (node (lf 11511308765289616048152) (lf 1022399588180606988) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 53332287332425) (lf 7674674275065304383502) (lf 53332287332425) (lf 53332287332425)) (lf 136905641238713)) (node (node (lf 999887088542466190) (lf 1080976068271767580) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1597507) (lf 1022435873004388378) (lf 1597507) (lf 1597507)) (node (lf 827491) (lf 14765162516) (lf 827491) (lf 827491)) (lf 3260709))) (node (node (node (lf 1237127) (lf 3309929) (lf 1237127) (lf 1237127)) (node (lf 11476967565) (lf 9371909858729212428340) (lf 11476967565) (lf 11476967565)) (node (lf 114912724033677) (lf 138003474792510) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056431) (lf 990910676015448096) (lf 2056431) (lf 2056431))) (node (node (lf 5435957263) (lf 963869285229969460) (lf 5435957263) (lf 5435957263)) (node (lf 483379) (lf 14362001492) (lf 483379) (lf 483379)) (node (lf 8855378520966094717072) (lf 91268860657676) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1666396739890462770) (lf 990896384243122236) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14563877015) (lf 1035953267681312868) (lf 14563877015) (lf 14563877015)) (node (lf 11584834534455803985946) (lf 1022405085873045518) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 136904298930329) (lf 118756785979406) (lf 136904298930329) (lf 136904298930329)) (lf 1720444884563640382)) (node (node (lf 15100813465) (lf 1035945568885194780) (lf 15100813465) (lf 15100813465)) (node (lf 125907840311491) (lf 124809335013408) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074085041039229124) (lf 101165136543766) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3522871))) (node (node (node (lf 1384583) (lf 3539315) (lf 1384583) (lf 1384583)) (node (lf 1062952877964951692) (lf 8265069188806141919290) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 114912858300615) (lf 124809335406672) (lf 114912858300615) (lf 114912858300615)) (node (lf 1941733) (lf 990899681167441956) (lf 1941733) (lf 1941733))) (node (node (lf 14027202705) (lf 1116994971095728186) (lf 14027202705) (lf 14027202705)) (node (lf 101716973740197) (lf 9150611998930776129622) (lf 101716973740197) (lf 101716973740197)) (node (lf 1761367) (lf 122060555780108) (lf 1761367) (lf 1761367)) (node (lf 9224480056518695862450) (lf 990906279982137406) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 18143888236565) (lf 16107044869) (lf 18143888236565) (lf 18143888236565)) (node (lf 1548469) (lf 1022408384810631188) (lf 1548469) (lf 1548469)) (node (lf 15034196172) (lf 7674566191972782178324) (lf 15034196172) (lf 15034196172)) (lf 3260681)) (node (node (lf 12148088997) (lf 15435874332) (lf 12148088997) (lf 12148088997)) (node (lf 127008023109831) (lf 15235055652) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076870068535266394278) (lf 7674566195271317061658) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3260743)))) (node (node (node (node (lf 1204357) (lf 3473751) (lf 1204357) (lf 1204357)) (node (lf 7046766629) (lf 8265069182209072152622) (lf 7046766629) (lf 7046766629)) (node (lf 15638012103) (lf 124809469362224) (lf 15638012103) (lf 15638012103)) (node (lf 136904835915945) (lf 104463939911706) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10403029131) (lf 98965106622492) (lf 10403029131) (lf 10403029131)) (node (lf 105015105872015) (lf 13690896460) (lf 105015105872015) (lf 105015105872015)) (node (lf 53331750412365) (lf 5903597691702104670220) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114718415) (lf 14899527718) (lf 17114718415) (lf 17114718415))) (node (node (lf 83418980840614172431630340) (lf 125351037140999) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 7986421783) (lf 9372063007504822370404) (lf 7986421783) (lf 7986421783)) (node (lf 8191327264458147414166) (lf 8560027918612425900046) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114783959) (lf 122060556402776) (lf 17114783959) (lf 17114783959))) (node (node (lf 14966841505) (lf 98961684070428) (lf 14966841505) (lf 14966841505)) (node (lf 12819308705) (lf 124809334931478) (lf 12819308705) (lf 12819308705)) (node (lf 123710025179345) (lf 7231979442191768993812) (lf 123710025179345) (lf 123710025179345)) (lf 3277079))) (node (node (node (lf 303109) (lf 3514795) (lf 303109) (lf 303109)) (node (lf 3959775243) (lf 9371981913024715604014) (lf 3959775243) (lf 3959775243)) (node (lf 13758980235) (lf 1022421581634715708) (lf 13758980235) (lf 13758980235)) (node (lf 909387) (lf 7010609512704666730528) (lf 909387) (lf 909387))) (node (node (lf 9961593089371192508422) (lf 95666437783598) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11879702697) (lf 123159127523406) (lf 11879702697) (lf 11879702697)) (node (lf 132506252353743) (lf 5903651734897633214476) (lf 132506252353743) (lf 132506252353743)) (node (lf 132506789224625) (lf 990895284463042616) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2214797335) (lf 1117010363385823239) (lf 2214797335) (lf 2214797335)) (node (lf 136901614280873) (lf 1022408384273760268) (lf 136901614280873) (lf 136901614280873)) (node (lf 66526426865689) (lf 990895281644470286) (lf 66526426865689) (lf 66526426865689)) (lf 1121531563521933496)) (node (node (lf 999903581216882830) (lf 1026933971449659420) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 14161584323) (lf 15234973722) (lf 14161584323) (lf 14161584323)) (node (lf 1892579) (lf 990876590483390486) (lf 1892579) (lf 1892579)) (lf 3440943))) (node (node (node (lf 139271) (lf 3506539) (lf 139271) (lf 139271)) (node (lf 15906250917) (lf 125356405981236) (lf 15906250917) (lf 15906250917)) (node (lf 130306960629901) (lf 15235268670) (lf 130306960629901) (lf 130306960629901)) (node (lf 1859755) (lf 127554087092256) (lf 1859755) (lf 1859755))) (node (node (lf 3288604689) (lf 1035926879268028468) (lf 3288604689) (lf 3288604689)) (node (lf 12148170899) (lf 1080989262411497556) (lf 12148170899) (lf 12148170899)) (node (lf 5839167571) (lf 96766418878476) (lf 5839167571) (lf 5839167571)) (node (lf 2007251) (lf 108864268189756) (lf 2007251) (lf 2007251))) (node (node (lf 12416458905) (lf 1117018059967332359) (lf 12416458905) (lf 12416458905)) (node (lf 103916399583387) (lf 1022420479036063758) (lf 103916399583387) (lf 103916399583387)) (node (lf 1117012018962432152) (lf 5903633724897170210836) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 1148555359906676926)) (node (node (lf 3422855203) (lf 1026943867054456860) (lf 3422855203) (lf 3422855203)) (node (lf 1026930679425286276) (lf 16845635616) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9003074083391570215076) (lf 104463671476246) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3391803))) (node (node (node (lf 1384581) (lf 3424633) (lf 1384581) (lf 1384581)) (node (lf 26941189316623) (lf 1008908577555513402) (lf 26941189316623) (lf 26941189316623)) (node (lf 131405666967751) (lf 120960775381080) (lf 131405666967751) (lf 131405666967751)) (node (lf 8523751535) (lf 990888686185218086) (lf 8523751535) (lf 8523751535))) (node (node (lf 1812111379) (lf 1144016568860000314) (lf 1812111379) (lf 1812111379)) (node (lf 103916265447573) (lf 136353804124246) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511405016791359471638) (lf 990873291411587086) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 136355885383860) (lf 14765506622) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 33537051025429) (lf 1144046255808168048) (lf 33537051025429) (lf 33537051025429)) (node (lf 69823216705583) (lf 1022431474555158548) (lf 69823216705583) (lf 69823216705583)) (node (lf 140202833862863) (lf 7231862348601457147924) (lf 140202833862863) (lf 140202833862863)) (lf 3244301)) (node (node (lf 1368103) (lf 16643981340) (lf 1368103) (lf 1368103)) (node (lf 8486466157489772093574) (lf 1022421580158320678) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129454243941) (lf 90170288537626) (lf 62129454243941) (lf 62129454243941)) (lf 3490125)))) (node (node (node (node (lf 1204359) (lf 3227993) (lf 1204359) (lf 1204359)) (node (lf 11342766245) (lf 11677630510) (lf 11342766245) (lf 11342766245)) (node (lf 14564335817) (lf 1022420481854636088) (lf 14564335817) (lf 14564335817)) (node (lf 136905372803273) (lf 122060555894810) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 11476885643) (lf 9060384796) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959783715651726) (lf 125358016593996) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62127843434513) (lf 78074720927756) (lf 62127843434513) (lf 62127843434513)) (node (lf 1974385) (lf 101166881374256) (lf 1974385) (lf 1974385))) (node (node (lf 810731505810817156) (lf 688133) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11437512784544570687526) (lf 136354877866086) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 9076798001593970114710) (lf 999890386271125518) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66527500640313) (lf 15571058792) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12819062927) (lf 1144013269854748700) (lf 12819062927) (lf 12819062927)) (node (lf 12685025441) (lf 1044959918186889238) (lf 12685025441) (lf 12685025441)) (node (lf 123709890961569) (lf 107762072190996) (lf 123709890961569) (lf 123709890961569)) (lf 3277083))) (node (node (node (lf 1351813) (lf 3506533) (lf 1351813) (lf 1351813)) (node (lf 1400971) (lf 139649654702126) (lf 1400971) (lf 1400971)) (node (lf 44535388872717) (lf 124809335242812) (lf 44535388872717) (lf 44535388872717)) (node (lf 614443) (lf 103364830920736) (lf 614443) (lf 614443))) (node (node (lf 13892722831) (lf 11677319173) (lf 13892722831) (lf 13892722831)) (node (lf 16174686377) (lf 126457662455886) (lf 16174686377) (lf 16174686377)) (node (lf 132505178579145) (lf 6493974566855176880140) (lf 132505178579145) (lf 132505178579145)) (node (lf 1085498367919390896) (lf 107764488110136) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 3825410069) (lf 14362402902) (lf 3825410069) (lf 3825410069)) (node (lf 1531963) (lf 1022431474018287628) (lf 1531963) (lf 1531963)) (node (lf 103972048137830297584074776) (lf 990896381156114446) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 1121530463204868280)) (node (node (lf 1297089471455658008) (lf 1144027563506122780) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 1613893) (lf 1022413883174158368) (lf 1613893) (lf 1613893)) (node (lf 57731139018789) (lf 990879889018322966) (lf 57731139018789) (lf 57731139018789)) (lf 3244337))) (node (node (node (lf 204817) (lf 3457393) (lf 204817) (lf 204817)) (node (lf 12684927117) (lf 131953475846196) (lf 12684927117) (lf 12684927117)) (node (lf 8707854109071898132620) (lf 1022431477910601798) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9224444023323630321834) (lf 999895885305741348) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10805715087) (lf 12080021509) (lf 10805715087) (lf 10805715087)) (node (lf 1482805) (lf 1117024657037197396) (lf 1482805) (lf 1482805)) (node (lf 14430134467) (lf 990895281510252556) (lf 14430134467) (lf 14430134467)) (node (lf 2023635) (lf 990910677894496316) (lf 2023635) (lf 2023635))) (node (node (lf 1269787) (lf 1080990363466727526) (lf 1269787) (lf 1269787)) (node (lf 9224227824150619963546) (lf 124809334865934) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 23220338714) (lf 5903651739295679725588) (lf 23220338714) (lf 23220338714)) (lf 3260675)) (node (node (lf 12013854883) (lf 1144037459110920220) (lf 12013854883) (lf 12013854883)) (node (lf 56630687948871) (lf 1022420480512458788) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214782563847118798886) (lf 990906277297782806) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3522875))) (node (node (node (lf 1646737) (lf 3219847) (lf 1646737) (lf 1646737)) (node (lf 34637770711055) (lf 117660227125306) (lf 34637770711055) (lf 34637770711055)) (node (lf 131405666967695) (lf 14496325720) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449927759) (lf 101166210285606) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403094675) (lf 13690830855) (lf 10403094675) (lf 10403094675)) (node (lf 134702591025301) (lf 8855473106447699329120) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441748119) (lf 5903633721598635327502) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147479) (lf 8560181070686570725444) (lf 8121147479) (lf 8121147479))) (node (node (lf 33537319477261) (lf 16644104312) (lf 33537319477261) (lf 33537319477261)) (node (lf 17114325179) (lf 1044959918052671508) (lf 17114325179) (lf 17114325179)) (node (lf 14967038159) (lf 91269397528596) (lf 14967038159) (lf 14967038159)) (lf 3244303)) (node (node (lf 783718705347707014) (lf 7896017207143898185774) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5436416071) (lf 1022435873809694758) (lf 5436416071) (lf 5436416071)) (node (lf 66528037642343) (lf 990883187821690906) (lf 66528037642343) (lf 66528037642343)) (lf 3490127))))))
set_option maxRecDepth 524288 in
private def p26615 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x413e47e866512420f142158f290fe71fcc220504d8e26151439a5041a082412e34782bb0d75410634188c10e0e40de16190368b9f16d42e75037807600fc137836506de23841348233047a23cc1bb874f059a40ae4438f310695211642288790ff5173e37886190b9d22e645c803b007e40dc32d902b0d6e09a241ec861107940ae327902aa07f15e42d550338cfa1772401c1c1100621643d4502f90e21db40335027a04e019a45cc64f117240ae16186be9f13019c81581e6990705340434c6b8a02141c0da4c1d8382410429f4c0b90361e4643e8790980b153c0434b9d908e20a2433c88110ce1b3a45cd0372066301436d86d3173a1ce435b88b91ead2e8e81f87949173320c60e86e50db6196c327804f009a01440298ba316ca302c14e8c6b0a3609dc27888b88a83150408a881d903a1e2643f87888a83101c2a04c35a0761daa617c7a703852e765ce8c058992131481747838f8620bc3c14b9d8e66188461a85972096013c5ce8c05062a30ba602c051180930d681784af1f1201440278c3517460c54605502d81ea04a27c4c741010e152c81647759f121dd2825c54f20931324043504786f22832434c87910d21b3a3e3c8810f8d207e438881ea08b1e8c3bdc87d0ef5410e0de9041903e40fe43887a6a07b211c3ed48178e1213cc40b85dca07721fc3ba503982b203ac04350378c9e40d616186baa0671b6c32786d30c3e1ae4818c41f0e6940be2b28c8ca05b1614649502b8f5a1daa3e5cf310f9540a62a0876f80ce1dbc41050278eda21c4400502587361aea811c04d0545408607180869057056c043434f8e0a136c2af882b106e1f74446834f203f18e43a7501d85920b1c043501b856a1a3c14f501985b60b6421b4fc58e821a647e250178fbe1f8c41650158e821c543488752a0270dd43a550118b1e1d863b088229fd33fa43a9481590f22052807c8370ffd40360778086a0171f8c3ef500985620a6a803c2b1053d40163e6884790c2211a796c57b1e593e661ba8f988d931d24364834aa0070f7c6344fa18b623e82800c7030cfa1d1a7ffc3df0bb93ff6257848c9ff710cc22c4ff9883a021a7fbc42d1feb136c2ae479d90fa1e727f9c7a91fe31dbc03347d3905e1f4a7f7c4db09e93fb63a183890ead3fae33486b89fd31b841ad4fe78cee1d1a42ac68f0d7d190642a86409fcb1a2c3a84fe389321aaa7f0c42b1e513f7e121865e9fbb030c2474fcf9f9e20527edc88510453f66341874c906b1a2c3ab474b8e0e1d2a3b1c76310691f4603387d1065d3eae33b8faa8aab15ac78e45518aa2020c2aa4fd78e860e2c3ac4faf8e863eba28ec7430e2e0dfc3aa45178a3a1b7c28b4fd58d0a1c1c1bc87489fa707e47434fd18d1a197a7e7c87911113f3621d843900613f2e381867d0e9117862d885e09f9316dc34983ef0e3217ca7e3c4331f4d3f161c487529f87089410f85d090a316dc2dd82008ecf1d9c42886409f830aec1d44fbf8cd63df413382b504013ef63b1882a9f7713442ae48259102209221bc437086a00c27dcc74709a313444124fb7847a1d0c1c3835a9f6b17dc2ef4fb39f4622227d8c5b90b7600c27d7c37d06c53eb638287468feb21843fa4fab8e0e1d1a7d4c88310b53e9e3388f7699cb390c6cd817b19c93e960ef82068f77194c327836b06b51d963b287ba8f6f1edc7d1c8791089214e42986409f430f7c2f04817908e218440b4f918e9e3e441404f9f8ac23e76320882910c221527a0cf410e9d3e6e0b18f429f330b3c1a54f978c6618fc355827308d53e5611a8f93859e0d4a221c55d08861fce41188850fe51ee643087b89f231ee4430888a9f1f07fc34a82029f1b01440ff86951ec51f463e8876f90b21dba2f2c3b307e50a3e02885e5051e0802186c03f043e07640fa430386061b64186428b80a2088414581fe837f04f407b8113037e3e2e3c48f8990fe1e927c3c0d10375040e08181010ddd3e16169835a9f0700f437981229c9310042058e489f0300f40a980869edb179c20b8f6c9eff16dc2f4865e9efb088410f82669ef719b43348626890312041dc83f09ef33c8c7bc83f707ea11d41d984589ef3104420984589e4712047914f778e8608f432f4f758d263dce219865e9edb01447b64f7180a2088c043411b81fe046a7b7c0ff02a6046a7b6c203005e0fd27b5c41308ea134a7b4c053082e021a7b3ce570d4a39327b2c0b10ce2099a3d6c87f0f593d7e0288f5e9ec7087c02881d904053d8614580069ebf080c00c8086800f014411082048003002c003800100ce0f843b487eb90fa1faa7aec7410e1e3d627adc4bd010d3d6634c83830ea53d5e19c833b010d3d5621080869ea721a443c87d89ea303f40904f4f80f6154a42bc7f70c821d8c42b4f4d8d36124a3eac8850fa93d2e167870706a63d2679987488ec3221441844d18ec2221a265c4cb00fe13427a3c37d1e8b1d0c11e836b06bd1f5e3eb87dd0ec21d8c443882b0e8e18dc2b04f4386ee1a1411a874d1e833ccc1a74f3f85a60c2a79ec5b50b9d3cee3ca88710efd3ce619a83069e6f106c39a4f35910620c2799c8871e6322043eb4f2f859a0d2a429c88110a53cb63a083850ead3cae16783509e5313642ae4f278766104437883d6910722144414f258ec62232791c3b907f1189621483df08d1188e31180850c49) (q (ReplayFast.packedGroup 6 0x1e443af42b9895a10cc24442b785720adc04350bd87061a643ab50bb8e2e3d42312c4970c4942e63fe8828a14b14c42c5509b89b610ac2ae5077845e189a83ac42d0ab93e561608f94a0e713a4829c7e9104d40ce2988720855f1f0c157502d878a17027ffc52b0e413fa611a83529f7f1c3c7cbc6970ea11fee3fd881509e5122e328848a9f2b0af40434f799d9a1c7c78d4f6587660fd27a5c5270e4130d60198c3499731a1c7cb42b385664292442c5b521351cfe036873e902f16c440b488180a23efa0dfc16f037d21fe01d8f6490fb1c247ff48798e823fa243bc0531ef121c61ba8f4a8c4b19fc31247ff8b621ffa437c6df20e921b63a1905290d705f465c4861808e40b242fc5b1206521663359076909b19ac839484186e63e522e0c5af0b81044e01a81128bbb16c42ee41e9806e07a20f5c03703d5079e01b81e6879300e41e443c780720f1a1e5c0390795029e01980a6815300cc05440ab806602aa094c0470251045e01a8116816b011405a40b7808a02da05dc045017502e602280b883f701240fd4119806a046208ac03502290f8e02583e287cb012c1f243e180960f822efc5b10bbd202e440880a9077220441d4771910a1dc241bc8851081204644288108027216400947e790b21f9a3d7c8590f5d1f0642c87c08f0321643c047ef90b21fba3f1c87110991e5643887948f9f1f8c3e74819906e2062407c837101d1fde41b87f68c832184320484f90c2217a406c87910ed1f2643c87c88fd321e440647e18fc21fa2403c7e1100d1fc63f087f0905f20bc42747c3905e1f0a3d8c82f0f611d7643f875c8fcb21fc3f2475b90fa1d6a3d9c87d0f651b3e43786ce90cb21b4367477390d61b3a3b8c8650d9d019e3b980668ed71dc403347698ed6019a3afc76900cd004e3af80128ebb1d7400950b7878a199422280a504da078c2e24f4186ee1a140b182351e813ed633a85b11f69170e2d785c28b8b16bc2e2446f80a611ba162c66b058942362dc908ca0e31d0483850418e824102827c5b7209d421e2579086a0ff19a483f50b58472406a41ac74110693f963a08fe49fdb1a647f64fa580a23e92147c221051d3e3610f8f8c9f1f01447c74fc38b6a3f0a2f2c0530bc93e163418fac9edf1d0c7c24f2380a63c8a240c05309013db601e8f6e9eb308947b6411b807a046a7a8c7411eb107fe02881fe84030144100420380a2080a103c051040d0fd602983f487f3014c1fc43f380a60fca1f8c05307e10fde02983f68eab1d043aa47538e821d4a3abc7410ead1d463a087508eb31d043ac420580a208121b1c74306c502c601d80b083c316ec0f043bd8b720ef2090c03d0241047601e811c818b013406245f38b6e17ca793c03d1ea104c60278130823f00f408f4123807a048a2e8c5b50ba117562da85d48be316dc2f845ef8b6e17ba2f6c5b70bd907d601f81f487ab01041ea43d380820f4a1ecc04107b10f5e02083d687b701041ed435b8e860d6a1aec74306b90d7e3a1835e86c31d0c1b045d38b6a174a2ebc5b50bad008601f80208b9f199c2e7485180a221423dfc0411e4d1d6e3ad80128edb019c3b688710f7e0aba859c36f075942c674c86a51d1d42be0fc85ff1d3142b61fa85b907761bba855c6ef021e028a854c657048e091437790a789be13840184f259c7e3b742c48ee28147195c0514541828200e42a040a38caa028c7d847ff8cfa177a3a7c68308d61d3c79287fea14b08e407180e9053a3d8c134446f88de0ee41f950a38daa1b7439a50a1809a014414e509f8de2186439a509d80a6145a84dc5bb0cae07d413444bb8b5e16c458642c5858a12ea84cc7030e0a2bca84bce9704ee354a84acd4304ee3a22849c7130a321b5c39c473f825a152c39f50918d0a19f451a473f8e26145c28c841307760fca39ec73d0da21cfa847cce31b3205ec720508d882a106c1de4c058a9a3012845c16f02f632ea844c54f0b55421e3468433091d42162a58516a10715b42d6402180de00840fa50818b5a062c2d24c9d9a0e33e40ba8c9ca0ff1a3425786be89771a3425d86bea0fb1a3430f84b50d71416619a83028fbf1f7c3f19058a0f316c4340870b20f141ee0e683aaa0f307e42ef5077858609ba83ac6d709fe1ce23dbc7b7050141ce161823d04d141c63879040a0df39a46ca82e51d7141b62168f28a0d705d45d25069807a00fc5b98bdf05ca307a833c79d02cd3cbe11a8f2e8497092c32f50659aea33240ba8df4a0c71a3425b86bea0c3184482fc6890d7537b626d855e8ffb21843fe4cc1997233040ba8dec997305bc0bd8cb88a83139c2a0505d85ba1bba82dc23506e60d2a82cc88f1f9501a6034803b007e0ad411c826880d3230401e803f00d2238482bc33506de0c0a034c0690c22259434085f50082173c4ac85af007600fc161826904de08cc11e836511e60b3438581f906e6177c81e834a9ea73d4c367406980d200fc5f780690082173c4ac8c5d0b7e325282ac20b180d414e144829106c530d60338c350155414608888aaa0831a2c3a95037807600fc35d865304d101a682086d100d2006403b904b118207fc82789650e161a048289037130941463459034a09f1a242f75041917241044c2870f0d161cdc35d83950ea5410602085cf12b24104484868d0d721254257904e9047208c44288310b15) (ReplayFast.packedGroup 6 0x3b407783a8a487039c077845c8d6b1ad4359865ea483013c02681b6a47f0dfc41a523d8b56073c0e892390c3e48ee36083a10e7948e67ab80870c421cf291bc7070e91441e21984af220d48d638c8f6ea46700ac0fa46c3a03a1b0636186430d8121f62d8887ca4631b848b5522f904641d23b0c761214948b6165870d0ee148ae4139074985f40bc61752298bea1a9a913c6030e41489630187229eeb16dc7ba52238d2e48861bf8752a43f22244068720a43b0dbc182483b90761c823e3c7c710e9486e3a4863906954866406885ca42f1c642f652158d121ae2909c1c70a8e16aa86bc1cb21ad484641e88288b831704220883f8fee20fa79bc3db083a3cda907c6770cc612843534ffb895a3fea906c6e106094816902888aa4170b4c79f830502a60472904c1f30cde099a8ced19d1111481e30185c0907720ec43a5205909e1aa27d4cfa90e8d480e21992018ce211628ffc5db1e3d44e633791389edf1d0c7b747cfa0f207e442587cf064147f63108069010d47ee26584d501c6124a083c1070212463639687290ddd04ae0158025025646328fcc2e503cd47de09891f58212041c37747858fe21e12231c4e701ea045a22dc6430ca2117222bc4630c92116a224c4570892197a8f9c3fd076204548eb83c6a3e3054408e41fb8bb607ea8f7c14d1ee7088c19e45c787ae0f4c3368f72889b171c22683d4a3db192c32e845ea3d700ac013816ca3d30bec08f51d18e66108c31485d70e66474433386289ef7105c2f38f7b1ee60fca3cdc7f10f35124627383b1078d122e2458490a3cf1a443ac51e58b123c6a3bcc3c70fc21de28f1c0ef09a9478603d8558a3bf114426a51dd81d2134a8edc41707ed4766321865108bd475e3f0878ea3ab05642ac4f218d4a3c828e9c08500fa134a8e8c7330c55473e201902ea39b192432e8266a397111c229865ea393085401b804702723fc28e3c4790189471622780e9005202c28e1c10b012e0d540b64773908e1dca8e0c5cb07ad46fe08586eea37b03d408a51bb83b607d28dcc59d0aa50c06115802b02060c042e481f4a36f087c0ff51b58226002405351b38a0e04c28d8c4ef0aa546be07f811ca35b1ccc19e51ab88ea143c1f847b3812e02c23d5c7b30f551e363d8878ca3530ecc7b2860f07ad469e04580b701521df681d877ca34b044c8be81288d93220c3ea86c8a34719043ed888b0d911b2e36286cb205740ac3a451a1813203a4058519f844e07d28bdcfcd22f51e5609b919301f21dfc3ca81289ff301047fc519d901a1c8a8cdc6ff0a5613ca8ccc77110e5465e106820b1cb5465606680cb1c59464e04780b6a32303640678d0aa31f102c639460b8ed620bc305518da14e146242fc7031f963ecc42f518b8dc21bb428c4283846a0a0a7b2c4111ec9462640688889e6b07540f3474d8e9a3cd42c7518782aa048a8c2c23d06bd436e2d790daa307148c8c0c11122ff135c275517d8f121e4a8bdc6930cbd45e63428748a2ef0b2c08882ea9f8b0e241218fc50dc20d8a8bac35d06be1b843298752a2e719948b15171885611128b7c685145129ce295852315bd29a6539849714d13e463428f90a2db1a4c38c83ef0bd945ae1b5910ca2d308e4135516784720a7a8b2c4d90abd458e1e285c4a15307cc1854f6f85a642a47b7516186aa1bba8afcac307de2c6a8aec4d10ac1456e7e6865ea18b1bd486251599016221a8abc5452285447e3aa87570dc2447a8aac4ad22a710cc883c693220d454637a8f3c8be31bc42f8514f8c7615723ddc37f0eaa1d5c37087baa29b1c3c3aa514b812a00c288cc699223143d637890f494671a14519434f82c60d3a8a4c711227944b61bd912ca28f0dec8a2c2b10751450e389913ca28308f41d383a906b60cec7ca86d921dd44fe387913d8de60cd439c513b8ca6441289cc1f30ba144de7d99078a26b1c642f7500583f241e4802831ea26716c43858868a2630b4c1ae512f848e0d7a896c24322093fce7f981baa2570214040855aa25307e474451278b621c2c86c4f398de63ce2892ca5f06ce2a32891c2230409448636886d90ea6447e329835aa23b01ec26a511b85a60c1a88cc3830eb143a626b90e8a22f07cc88ac66f0bad444e1bf910aa2230b341a8510f8d36197a886c23d06b5409e16986ee894f409c253510b847a4412884c1ed04cd17c638885f0a20f0fbc244510586d23dba881c3b707a5440638a86910ea143fe19a8736a1fb220c2ae86370e8d43ee01382dca1f317d41ee85ec8be3183c2f850e19f7a157a2f8c5ed0be2190c34a8fc321c207fa87bc6950bd943d6388860f0e6a1cdc290833909e60f742f685f10c863e3c870c1d90ba143361d983f09e531bfc86685271e520f7441390e10bd943ce26d852720e543c643488270ab943be2a686150e6943b611281fea1d70f1c3f08066a1d3149c27950e7882a105c39a50e58e42438e41b8872a1c320342fa8720a1bf394472584f11b810f4633683d11e7943763a490db90ce221a86ccfbd10c941ce1e29072a1af12e42d550d582b6156a869c2310c4d4346118862a84830a7c15082410405433e412855ca19b136c2938f29219713cc864c815104d431e0a9811e8f871dac3e182aca05b19948165073a0e63f82862c1f30609430e44388251fc13de67bc8f20a183375c2788ef4a17f))) (q (q (ReplayFast.packedGroup 6 0x11fc32f42938d2e1d62144c2890526197a95dc4f102514ae607b82e502254ade04080830bce18aa2e4c5c906194ad603f807d07ae00bc0fa52b387ee0fe403f92b180520312957c15502393d3e03f8f4e83d7082c0ea81ea800b1fbc7f8800507c1244606b8910a55b06f47c58114a557104424290cc9eab03bc7aa52a98072101c7f852a7811e02d2651c2ff12ad21ae4358ca302e632aa59dcb3b02fe05cc59852a58cae16d42dd9297016201f407392a383ea099a950c4f1173d275e04e8fb0922f245c4eb479581961e5294fcbaf0b122eb294bc657252d48be26c922ea53b1624614529b97be2f7460f82e716e14a660658b5aa52f09b48cf826a928f139c4a3529596d605045e6527f887e0354055505585c604fc0894beda4fe41545f64f3585ce3cd2949c145027a2de2948cff10f16045259dcba902e22cea947c03f007609b2946c0d1011a029a8cfc5b50b76467a945c1550ab54a2606d80cd16b54a1e0a480fd02392f7e5ef8b7305c22db25efc2e305ca2f7a942c08103de048a941c0e3012a4a0622880b0a4ff085c1088bd897c300e401b8be09f1307547c4527da4fa05f40b98b68a4fb2dcc0b78ba8823304643b4527b81a2036459f51b58f1246d208cc78902312b3622a83d895932b245664c1998322cec0bd8b72983305f460c5279803a01ac058527784ce49d617d9260a4e731cc2c48c7ca4e302540624f7d9efa080a60cc17f16592fc65f88c19041a301a5f8c21b04222fc2818c415206131ee638858918f549be5bc858916ed49b635b90d296cf2dd42788b66a4d705bc07b8540a4d332544f2c5b50b6e2792933c151024549960948c0b0a75495607f812093cb279492a85ff0c062782931c77b016949862da85bb1121497e01280b0978f16fc5e3525d826e04a292dc04b008e2e42565c0d70ed92b262da85b7159617e456452598dba1ba42db85b90a36146423a83f2a4af3254640871f186549562da85b713d617e44f15253817e123a928c5b70b76080a8f7c63f0ac5477e2da85bb045607d28d9d05309d544e662e84e71901439e2da85b907ad20be039807d01d203bc442476b905e1daa818c5b70b7214041fa4d4f84ee1f0a6a4d03b014d34266408c750b122f52611c44b08320f525b2c2bf04621aea4f8c315170d1dbe01e876e93db2fb45bf82e5186127962da85b713ca27c42fb89ec92af054c09149478b6a16dc4e489c70bee271249bc41901d2113c26a492d8b6a16dc038806f0c4d1f7e1bb87df1e5d24a65a1817b16f524765ee85bf1845245e4ec85f713b5244e07491de922340bc02d48dd81d2133246ac6dd0daa108481848938dba1b548734891845207d23f1cc6518f613c45cd476f81fe025c7d846b58b6a16dc04180810c4d0d36416900b0699181e21685608bd7108435b85e981de134a2ecc6770df61d222e6c6f52271015602380551a01144e3b7853a85bb077c16e450d8cde3cf2084c14f236501661d983d680ab012c6a4810900b20124691804b1a9201547ac8d550a1a353c2e68083010a10440988d450056041407e82031a1233f428984e7123a244438f852b1a6a244c8f781cd05be06fc68845cd8a1a353c0258d490092348c7ac8d550b9a04c40a58149029a33f469a873d0e3e247449b84e70a4635146a88947076643341e98579089616aa2e6c05900963524016802b01fa0fd467e85130b9a1bd41eb8d4509ce247448b871f0b7e34d417e8d188b9b01640248d2323de34d438f891d11ba139c1728d451a3217341eb4513809635240248d230bd21b4437987bf0de249346a28d1909ce16fc48b450d809635240248d231eb2355402c814f082a04c42ab80fd0de61efc39886f119fa351469a830d1a320b942df88d480b30124691804b1a922d945b18059029e141c20a8131005a47d42f583f480b3012c6a481090092348c2868223044a1cf469a8d4f1aaa1c7c48e80591a2224dc0e68523125114365b18b65009635240248d2300b234440a585131a6a1434098802b23ea17ac101450d8092348c0a5804b1a922d945b1850d03be080c0c28d4b07ce34248f781c9073a0bc47b88d3d19fa05dc448451380b234440e480591a22052c0248d23009635245b28b630a26080c01581df0a1a04c2289cd4f0092348c0258d49009e2d945b185e70bd6352c6aa91f50e3e04c444983e7010d143628685130ddd016602c804b1a9204262878d5280bb1e943c4811280b3353c0248d230096352449685d90bce17ac6a580591aa9016e3d381c080b32d8c5b291f50d6a0124691804b1a92015c02c805d00b6042469a871f123a04c4041814919fa070427387a71a8a1f8c1d986070b7a0f5a084c14d23de04c416b81090ddd24b66a780491a46012c6a48f651a8a49447b18f591a3217546aa85bf122e24b42938956a4a33d64928814d0e7949460988f5900561cf4927c223040524a66a780491a46012c6a489291226149c4a38d4b1eca35142738cfd235703f40a481309a97179c2f587348d6b0124691804b1a922d945b185870b12352c6a9841308ea46ac287848107ee00b401785e70bd204c4040807b03fe3dac26686690d760a1c35a519b89b6466a926c1f5061a08ac2f7424585b209141ad524b8be643b42f645d78bae08ac79e4a118942127450852498ce209b2923c155023548863879220a48b) (ReplayFast.packedGroup 6 0x4ede07b813d00b94ed601a803909d94e862d893a08207040c090505d805a00bc82e53b3908e21f29d8c689265945c641f9170a6cf16bc9b353af89d2203e4078864a75b19fc3b353ab878a481a9d4c09702d94e0e0b193829e971bfc7a553a7821a05b29d2c083010218b29d1c7d90ac618ec434536f84724dbc9b68f8d04cd4e863848868a73f16c437e936483db0b540f6539d8d221c542f7539b8a4e13aa9ccc2330c814e5e413882d10d2402c31e8352a72b106c1e9539188564e420f6c23b03d94e4e01f803b04c92a7e3318661153d117e219845ea1531bd485453919f3a4e0a9c7cd9319be05ec71d538d830238ea9c5c153235d4e2611e82d306da0d829c3c4d9270b10b42b14fe38cf23f8a391c1f90e45380e5928b11962217e458d4d818c062c7a669cd811c0605d4669538389b210ac2b15381813202c29bfc77110714df62198fdca6f7190c3288458a6f30efc22c45d18e2217ba208c6f10c1e17c42e885d508220ecc33683d2a6ef1bfc293872499b33624704817519b14dd60aa811e87db014c1f68030a6e7088c10053718bee2c8a41bc83710b52c3e2ff8b0ea6df09ac96b8298a6db09ac96b9166a6d7013c02681b4a6d33f0c10047238dfa19d42ff85df21c61c8a9b3c87526cb136443352cd8e1a16c41ef92cd10ca0c7440c84f89fbb1a6c7ee536384860e1c1b14fbb9f5a136c7dd47cd85860c7e33586be850308d416781f9063e0a043dc87cca41b1b4490651098476442299ec0bf09153d6e09281ae877700bc1dd933c83db07b40f044c389863d6a9b0c66b047a099a9afc603233a17623dbc1f90f6e4d4a902c6770cc217643019204a6bb1c3c3a9535b8bf241e29acc2390cd6197a9abc6430da21d4a9aac60326870de49a191890bb141262639048a6a717dc83c534d839a0e041d4534386521c0439152a988024aa2966c5b1259947f630f91fc9ef708947bd517b8b6e45ea956c13d255914f60a0853ca58f0ff496342ff82a60bfa002c04b000942b602990ac888710ac2214f998e0e3e62952c645254904ae03a812aa3a308c48e847cf8e161f3a365c6350d9522163228884837f00d40df533d8d224d3291bc677246d4ae609f92b8a57f033c95f43e388120f8a79ac20b1e692d963358b64a34f03248d3449188021242231c13b08c507ee10881faa3f308548fc52138aea484a86bc57921ad46a620e91a8a1df1c44877514786d6451a98fc71526854bde0a7933c889b108422652c9882e4c7a962c22925894b062cb92c0a35b08c48d65297844a4bda946c41b25910f562d183d4905f191441752078cc2481a931c645252d47a60b8928ca32b054c8f4487d8cfe21f28c8c0cf2329218606d91908fff1c0c3ff47bd826a2182156c0cd055a498c3de535182a246ba02ac04500a901662088058a4e30374938534f8836439a8f3c71523cd445e37a9116a19b1044866446f882611ba45cc64711713e360ec8f8c8bcb10442f24f9986ea3d247cc534d8e2a492a98ec2d7263945a615a9168a697058c2b05349870a41029a3c561268b13443a453438b02479a9a0c4230ab54cfe5468373147120ae116882aa67b14240984ca382a6328a99dc40b01b61d7a95dc41308ea0fda651cca305f94aa601c804b02764cdc954877f0f2e02d400492baa673021404181ff005604c299bc047027640ba99ac2110b7e07540f453338de21742998c57f0a2d4cbe34d848ca65b19ac35e532b823a048c0f78016a653194c32e8492a64f03a422887b2a64b190c32982668f831f043d4532381c603127aac22f1ea9027e050809f0cbd4c8607684d4a63f178c23b83f2a5ff03a497f531d85aa00c28dbc1d9236d4c6e23e80e309991f2e34684330cd2197a190c2cf06421f2c1a553198e2e4102813c743204d4c5e16a82d71f994c56214844090df145c389886f0a29478620983f2854301fc8f042998542194c14c4aad8af61604556531385a60da479c53118c221cf2987c23510e14c3634485eca37b04d48de48219fe2208429f51bf87e2026c1fa410d821a46fa985c08b019202a2984c24f0cbd004600881e8a60f105404352bf811e4afa982c17100660364967c137259d4c0e395873102054c060258c2e903b104c23c83f08a7b045440e853ca5ff113c058528181d24a02137c1590ab50996132864b04dd4bf63cd83e4a5f70b7c08b52f982f646d60e191b50f4946b60ad91aca5ef179c101405d80ba06f25d1cba303814bd60ba92e2a5e710741eb52f1882e0fd2286c50d03e94bbe22a80b0a5db056c39984230aad4bae07280b09f17044c7c581baa5d3113c26652e78836154a972c0d5087e02a2971c08d015115f638b857d05254b861ff83e0a5bf08c404347d38fa61e6296ec64909254b6e04580c9016d4b660828130a5af025406e80b08eaf1a5c3ab52d5812e21fa969c0ff255d473e02591ce802f005c00f8086a5a3005400e80869f073e0c08e42fd82060472177c2fd05de1bba8dad03b23694b3e0238ff287ab107c07684cc876b0ed41ea52cd90ce210c2f052cb823e3e0e7c18102a59311541e952c780960ec487552c585de07d217fc11f05e20bfc37752c38972301204dc6930bdd026604c809b0cbd4b0620f814f0a0a154a8e0c41d23814afe23380b6a52300d494843e38762176c1f152bd80760394043447388e6)) (q (ReplayFast.packedGroup 6 0x4e1c4148827105a20f44349127201618f458c835127ef0d949f553dd8fae1c04167939713f14c7e1c2931ea1c7438c81953678e2e0e149ee432b8fae4d9c2d785b116322c8c9fb832b286a2b1a9b3c70109b21f5c16787710655261e392832914c50cae4c189870a6220c4439832aa2a31f5c38082cf26ce19b48a8505b859e416a8a8c4d90fae1c0416793650ee221d440487210e4a13a42fa8329077e45445315367964e2c649b39226a33316bc8cc9226a34b03d48d25471846a0d2a7f1c6631fc5514e38c9452a8df08ec0ff51ef9e6220948f7546d8a562b3aa35c5f52065483e54b920f15c151a60688ff28faf0b3c38083750fae48ac4e65467a4ca4cb2195c7010e421c9438f858d0b160364206832aa4cb12542c5515b8d1a456a24fc13b24c90cb624f846886570cb41958ff2a68f0b3c3ebc1630fae4d1a861d0c30e911b3e367944ea8cb0c34a1b8f62a68f0d4c31c863f268d518e216934aa8c30ccc82451a18cd60b0c132932504ce46843e6469b81860e04158869b22cd517e295858aa8bb08e434782b50535516e805888f0fba3ef426d87490c6e158aa22c4c1288951661c0829aa8af17fc43e4ae787022b9aa2ac79124b9514e1f7851ea85f1a34a1754518cd6412aa27c6830e91413e167904ea87f1a14a1f544d870206c2a25cd951aea05cc0bf8d670f6632ca324c6490ca21aeaa24c3671409511e03e807b067951163348854a887092412b865ea88305e4664543f8d06286a9a6c2b1269950f61d6828b074d1dce2d8877320f10b1e2ba9421058e13042a3856d0b4d0b1e1639049284315d490985ab0a8640729e0c2bb26994ebe2d783c5275d4c3e0d781b1070249c28aac685261d16ce2b8915485a316cc1688770a747196c14f43cf8cda10dc01883cf08b14dfe2d7937ea24f20342d793c0955b2ab41be91270e022ab41b88385150a277c167939789b2058c9cb93a328414f069e08868a42f1a5490b543b82c62102893caad06fa136438091271505413e194811106ce0baa3b3c6890ece183438c828b209d50e633586baa86f1a243b354359fb641b2803c699200d50ce1168f80a8633bdc6f3831d1d2950b6169830b01fe482a9f7c82509b2158c31d9364a7c316bc9f74aad8ad22ab477b942d27c236bc18992871bcd50b6529811113b92ab68858aaca8470fa41de541f809e01340d653c78a4e4f1a9f5c2b128454eae38b93dca6ff4dfc9d5536f9f7a22347f3522b89b2449e167941e98ef0ac49b74b6584524c945b24ae78afe030ca16424180fa02f41204aada7d62a0ca1982cf06e62ab45158b0521762baca18943321762bac34c84d923ce1c542c190f924562ada556c2cf0e0250cc38d8835202a4c6426c8551155a149c2c184d90ad231dc434882720da157c0b189b4955b2b9c8938aaca8670dd45855431960250ae2d8942aa59b19fc966542f895e3faaa16c69b22da0fbc7a69329091610cc14f84210576478aa15c5ff27ad50a62ff9427908240f483c47678cce1d9aa12c4210999508e11c9208a843058c8f7d1ef06a5507e80993e9111218d443453c18c064f0241dc6031076481aa0ed25502420b6c1ae45df83f2177a7f3c6fb1fcd506e6f6941989a23eb2a0bc6771f5950560b19164a8270b0c83f409f813e05b29f4c74711124fa444353d789ae4f5aa08cd9524aa384a975c09725d54f1e3b8880910e64f1a42ac2bb10a940ae1bb8685046a40aaa07c68527f1414e27590530ab9503630185af0df6222c444883d101a4f0443451638cca458c81681e30bea4c9435d4ba381ae2e8a3b3c60d0d751a1e34384290ecd4f0e21693c29ea70b0c1d4471d89b20444166816306ce1c742b1863f0c763d4c1a8540b85760a62a04c0c30369501e10e8ff2a80b194c1355403879e0ef2a00c6830e8d45e6335826a8bc319f42f0486586ee45e238ec2cd104e20b47de87e90f92402c27582eb06a21c7431e8864a1f31bfc29384d7102a203427990f91e953ca62168f28a7ff3b8c774871f1d714ff63c080b4a7f700fc01e830aa7330fbc38c8693249542de3fa883d0b5e19949cc90b6a7f33ee47f053f78c1a45b29facfbd1fc14fce6d78f1909ce3c1a9b6c2390cd60ad49b653e990d2453e412914e8d7b1a3425786bca4371a149f446cf89a241d2365c6cb0d9e21a4805888924351b2e31e86ca850b02cc14253f189a245929f7d365110d4fb60da81b1013a03129f5c5691ded4fa63418a16a7cf3b8c76a84e71b294d663479358a7cb105c28b53e38dae147a9d6c5b1085a4eb29f0cecb12ae36ba9efce531b5e05ec67853dd8b021d527ebc7170b023f5a556d06d1559117e33484af08bd2ab62c18aaca7b710cc22e43db88320f6a9ecd0bf02510a4e2c18292a74f027c9d34cb7830232da1f6c3ed24951d8624e876120d917b634885eca7af1bfc8cc8f4aa7ab106c1ed485790ae4c52419c84f10654f4e24b88231fc141ce26c9072a737135c9cd53b782de4eda9e8c1d904d14f3e2d8867f085a19029e3cf4b278e13a29e6c25506054f2e20788209f6b1c247da537d8af24df29d0c4d727410f262df83c8a793044447353c78bea0efc79e537d895a4df29e2c7110bd94f0e3438640a70f058c9c353c18e42139490353bf82de13aa9dec05100a617ca2efc6750bfe1bf42ef53bb8cde174a9dcd0450379) (ReplayFast.packedGroup 6 0x3f1c55241e389b210b49c4815f03c512be31486c088831bcc1a38a3d15c62b7c7ea82cf0e0e4f821a3c0a50de62b8c8968a91068e2b14836882d201627dc0b183751f250d1e12384410de644b45488ae315be16bc25784d908664df40618fdd16124cbc2bf83dd15ee1c1429184f3102620544129365111245947fa83470c6e1d22220c6f315be2b8c0528aa5048e25f44bc869f0881190634184292345182624b885689db3f3c3a44445a7222a92220c42b09b219941e285af286a3f848398829104e20f43fa86410fd240b422284410cfa13b410b840d01aa050430441e38ac61c1c9a240a586de091c37987f3147a0ad436986d526b21a3c3358ae309b218fc319823315be099c13581e3014a32e45528447265a17d42ae92110b8532e61e2917122e51fce3798707046a2a449c4815f22160dc41b682470cd62b8c26c863f0c7208cc56f86d50da6158c3678829216e2b143e58aa487d3148c57b42f985f20ea2123c247200e2b7c2d786f315c62c9458486610cee1fcc55283e9158a10b424e906d1f7620a47de8af70ffa213c320888d08d22b9c65c900107ba17d451e9217163d1fce33083c508563f8425087f287d31bcc1238b2515be1bd41f48623163e17dc2b48f1e87d3401c37986d50d260fa47e38a9087d32b8c383922a848f1bcc56f90072026437436c8b25152219dc383912d147a0de4a078aa5086612b41b4897b12fe15e41be910528f60914329824702be05a4018848928ea0fa457b540fa25a28f4a078ae2a1bb16bc5718b2509b219dc3838375059e4372809c6f315c6401c56f85af0de62c9456286610cf210b48098a9106fa441411993b39f3a41b2809c6f327663ef44469012a7674e1c4fb500795be16bc37986d116522b8c5928385052646743308ac5161219e424e842d20da20a43fe864108d608cc0599105152208d48038a3c9f174ecc4144c7f81ee04f47c547ff87021ffc63f519d870a46722f0c04b00921782894c37922511d661bf91050ca61d62a3dc36906b9419e8338786a2430dfc1b49120a1cb1a643a947ff85f20aec83d42c786d20b1c1d446fd8dfa43943ff547986562a2a56fc6f50de62c5456c8adf28ef0df48855475a68a37b28cec57b0ea92b7e1958a8895b71bec8ce8fe695af2b5c56f85f915b551ce5708ae30c062b62a35c5ff0bee2c52a30ca7b289f2a248398a6a8ed7020c04086270e7918263b58608a86b3f849089172a8571224a0ac41507e94fde1619178a7df119c6f052df88424b7a9f5c42b1f753cb634b8f2c9f7f160c7df488391061d1c31b8ff4a7bb0e1483853d7870a45329e9c42d0d063eea9e3c6fb0e8d46ce836811109b246ca433c2cb10cd4ebe20f848aa737220c7ea4f898442077414381fe8417082c7c45397811602d286cc151023521ee3c581169017149c43a887b104a202c3b19165273605bc2c6479fa136136c86c401380261e7c0b3510f8486443a4eac66913a94e36215864096cb0afc5b243c988120f2297fc17b271904ae036812aa58b0dbc9f551998e0a513a2f0c7030bc1076e0ed92c4a2833da4043804d0915449e1b59140930f0cc44c34b138bf22c4a827d3ed01c206d27e0c3ad0d7e0cc4a304f2b8262009408280c5036532263688fe498ff0e047e04c55883e13322f6c7150bd9275626086be8c7b209c4168869201618f41a84427884e0f742c184af0911261e11583028f8f020c827471d8d323cb2195c4d90655183634587cc86571c74195871b0c1a2ab42a8853118fd183638e85b10c1a0cac38082cf19121f1c2938c7f0b2242f48808a3506e60e1462a47c78b62274c579901506e24e5a38ec32b0e3a2ab4298871b0aa215a478c471d859e1c0443388750c1a27549eb937706521f1c38e8a5b0bfe288c52f47c78c1a288c16787010c1a27549eb87c70dea261c9e347c78a4e1c04167871d0f8d2a9e11383ac93ab183419589d494471a2c79649d58e020b3c4338843070a3cb42bd90bd202a1a2c5108af30bbe2bd24c3c6431e591f1e588942b23322c3238ec6911e59183626c8a2313aa1c743eb8701059e3cac4fc8aa7130e1f1c9d785b114c62c64591860d0b993cae19587d715f1288e19587d70a4e2be24c3c71d0fae1c0429382cf13aa2a9c9d78b190cce219c9e388750dea261a4eac9d506561f5c380871b059e288c2a88c7f13f221a441394149447449c38e49d58e3a0cac3eb8701059e14c42938aad13aa51147958a2289ef012c02384f6a4130b0c1b7911703e648249928859047e4bfc3e65151878a45429c1c60d0ba5215e2148856a2a3125c98a51338c06489c90c8ae6a09f01ec267432ba6ce0caa3e3c7010652413c3e3872495cf19e424e86a686571c7426c87d70e020b3c8a88aad0a624f741958aa7272e4e0c9e98373104e2b1c51f913315ce2c8a9eec7d70e020b3c334832b272e058c1b993ef147e21d4a35904aa2a31c0426c871d0fae0b3c89389f90ada45429bfc373140d449e3eb8701059e51144fc8f2b147d1c7626c87d70e020b3c38e91270ace27e48a8caa72706322486c51278e3a2ab4298856919124542795c373272d1c7626c87d70e020b3c9ee8373224e28fc59389f9154e058c38e938326fe298c413882d163221a4805863d27ee3caa893d3dd06e61c043eb82cf164e27e451f871d14c6058c26c937d158e)))) (q (q (ReplayFast.packedGroup 6 0xf144084099816219ac04c490780a64c1a47fc0e701de47b242fd4470745215e169947a907f10b47fa8b9d0de920ee2dd82071805204e0af941a902304446ce480b885a3fdc85c846c90132094303480382f63372400c4db28b647bc1a98887203d1ffe26d93848feb104c1fa46f58e121bd22f9c4d910d10b762db871907de1a4ca2986ef0be647d416e479f82c644423acc5b70b6a18a2393c375246d178611c85e08deb19fc7d045e18d32402227bc23d09eb0df41ad436d86da4e2416990a92716431226ec09700610f0636686c706ee3d247f4430f836202740da42d1802600fc01e8308824f12c492940fb80260b4c9fd9234814b0c3c7f74093a02a410458d401381f60e143689349014a17848ce8aad09ba0a4c26b86ff0a4e2b7c37a872710ea21cc412881109ee13d43ac8661226620ec48383c10aba4594405832b05a2049c04980128eb341b456147278dfe149c7a5922716222b0c3488f2889bb02942f0832b09b9078e2d781e289bb137407d86d10b021d6426e80fb15be02942f0879f0e4e2ab43fa931f15151fd638085f921c64d6a26ec0a50bc213743ad47f386562a323cfc5e101f602943688f5106564484506475b865629fa105c04904151d163458fea8bc31784393c0fb0da24672379c57b2231178607d85e10da21bcc7cb8aaa8de7178456984dd14f603ec56f86f50de61b4488c8a1f046a0e149a491e715c251cc56e866115ce4eb442d45e195a603ec0528adf0dea1bcc36893490b061604570947315562b3c3308ae72432170a26ed12101f703ec26e8ae48b871bfc7ff45b3882e0fca29bc6650f3e40b229ac66b22d1144e2b48f1c89d301146a644e58b5613042b644dd81f6029419594771525134675585bf1cc1111637f90e8888339440bf8cec885f0cac549442b8bea0f742f644278fae29fa1e1c3791fa50c6e3eb8a7685f3200c25440fb85f203ec555842d014a1beca008887104a51dc53d934b139903ee17c891f124603ec21e80a515be1bd4379831b28e62b847f386610cee1fd456d888b110e051c41e884f104a481c2e186a70d52101c10a80db0ed21f941e384dd085e157218dc0fb05f2029436a86d30f9608f43ff42f985f22b7c05280fb087a0c6c1e1858709b21bec37a86d1084e20e4404885b10e64ed42158f4b0e42148429a853708823f9c33086770d4e1aa444585c30426036c42384a5100240bc2f0890b12ce16cc49e444181f61b5c3688ac315ea4df42bc85b30a2a28e458d83dd06f2217a215c60316222b0c34985b326fa2bd451c90f90d0a22247d643c389b21bec55681d70fea109c4b9896f101220c443984eb09d242942c690330786036409e87f285f30c6c26c80fb087a029437d8adf0d3e19a421582f9155a075c2138809106221cc9da84eb09d242942c6926520660f0c06c813d0bea17e4302921512ce129a17cc0fb014a0734a0984c1121a2424a1087d705f20df453a442b81f60c6c05286fb0de61b642158aad2826511450d8ab3137a50fc220837928e911060af816314ea0df4a3d442b8cd2136437d87450b0e14c42a88569084e3c5c40488310b0a13a4932843326f1109e7ed90fc86371a0c05286fb1f7241b217cc1cd05f241ea163d06d09a2500207dc0fb088a109c05282c70fae51dc50642c7814a1f5c21582c709ae0294293868501f6111421381cd0df62b7c2d786d106f21d24445888909ca2054406886909ea43a4187831b07ba1c9c2fa8441261a2a2a220c6d106fa0da48828245074e15b4329924b22463a1a163c379014a10ac3eb86850df60b1c8618a9a858f2b7c05286fb0d0a1d2444584e5088a03ec22082c689cb211c9ad42c7839a2a2c4b28969058d1106222842b01f607343688689277a110447e82c714d5110605286fb0d0a1d24445883d088110ae0528adf0db210aa163c37d058d11160528adf0db21394215c5af152e19943eb8a7b06fa44b450f868508561112272c0a503ae2b7c83980a503ae1bd436c84e50fae5182272c37d225a51ec50a815f27e23f52218c7d714e903ee0528adf01f610c427281d720e62a8a272cae1086303ec0528adf1fce198430187f515b6222c0a3883d0b8608540eb884f0c06483c28941d78a622ab207dc0a515be161c4098fe70cc219dc30187f515b6222c4438147107a213c41292070b861a9c3548039042a144ca06902d078213940eb88ff0aba157c99d843101f61d6a289c6770cc2180c42786a70d52036c41e9207080e00e454b892327d6144a409c0a50df62b7c36b86d115c22a8c83990f327f2148457a867d0d0615d48af85148fff1f5c53d47f58df63f9c8c492268fe71814253479f907e4542304c52322fd1116882947b0466057c7cf444195be19ac161836f22c5109e0e687fe868f08d49e142478cd60b0c1b78fc083c70f143328608814b078c12386f3014a2ca43458ae30da2109c584834715220e2c7eb856915ee15442918ef2868f0b3c37986d1048e0294594842716122b8c56f85af068e2bdc2c086f3048e02946448b28868f13643868869104e0d1a213c57b1fc90d1e9b2881309b21a2c291879f20da3fd42798aa5084e2b120f1c2470de6029459486d106e24102052c6f3068e28f41bc86f315be2b8c0528347147a1a142208a9103c61b5456282470d1a1fcc2d793891f8e057c22247f38cca) (q (ReplayFast.packedGroup 6 0x99a14bc2c311c9022604482970722315a472c6dd0b6a16dc36a8f930e6d0e1e2db85bb0442080a193c32700a20e1a463c9f117810e1e3268657070e408c193c6eb18b50a5e14b8381053a0c9a340c03d0b7616e404e80ff00610c9e32686570536028c629429d85021b7432286d50bea412c39b8b0e852f1a0451f40a38b6e16ec112820281131a044b5890f186e0224375865706c20a0460f88c7014641a441740a38502028c3758fb7140d028e375865706c2307c46382d1105d02261408c1f118e193432b86eb0b6e1b5414b8b8f064e0b4418283071ec603f40cd818f034a3ec45d48bc316ae028c044814301960a7405a8a0f0ef6058c2fdc7a303750c9e1938381140d028e37586d505a20c14183825501450a5e1938281183e1bac2da85b70b761b54023831502722fd41018207052e3d847b18209044a2d5c6078305188603344728a5914ba17ec3e143278b6e16ec1938bf50702081a193c281183e0c9c16f85b50b760c545c78b9f163a02040a481f517bd2e7e16f8281183e16d42db85bb0b7203f45ef91df03ea310c04285db187204bc1fa4b1d8336063c0d28ba917862d5c06592a70ef61e8c0dd811f24f9231e0278051118d243e48786810dd628fc7db8a8f94c628ee4fc83671525243e340890e946f2e2c5cf85db172128c6326865728b1243e2db86d505021bac1828f630c9a195c4879459147d27c64f88bbc918f2e3c18a8bf48d0316dc34081f916451a062db85bb04e216ce1038c08885f10bc57242818b66325451885b30c9a195c3228281146d0b2619a926104cd0a061648be114620c8c32b86eb0b6e0a941ca835b05862c74547870b0d020dcc14042c997c228c47f2815b0b66193437586450daa3f5c1168a3b066a4fec58786b920960b2420f88c7010d28ee1168fe502b60cf47fa82b114753fd63228fe50b66193435c904b059201a420f88c71ead3f5e3228a310b66193432b8a378b6a16ec35d8b0f06720cd49514a318b66325462c8ffd071e0e6c2d98fd7146230247fd8c56946316d42db8a37147617dc5184fe58b661b7436a87351fea3f927fec64d0cae0e6c1c7829a9feb16cc322864d20693f965878c949f3f3f9462f4b139f3e2f22587cb0f0b6a16dc5928b1316393f9e7f3840f081a31b27f3d18f18f9308e2da85b918453f9663985db17f93e7e5de85db17a53e067c08c9498b316dc2dd924e97c731642df8be296db2fa42738b6c9f0330242ed8c6898b720bc9b14be18b6a16dc7cf494185ee255a442cc9518ba16fc5f7482f82d205ac7d845b39fca0cd48ef8bef128216dc2dd823104063e041c78fe50e6616d42d990d3084220bc1ce833523be224c03c892d162e1ad47fc8885024616ac5f085870e3616ec2dc9083087a02b40188ff5020a06845d08fe717fa30448cb8c5a9fcf218460d82131fcd3fd66408c5d17aa3fae5c0926b176d316e6368bcb18be316c5bb80d7028a139c9634fe79902302462b8c6918ba2d8c13a92a89f0325047f2833523be2fde32b864504cd250611885b70b76080c32b86eb072a0e6c1ad894117ee0ac4581ca3f06e62a4a4b6d37f148925064a0896b8b6e2c8a4a0c1f9121f0ac451f45b39fca1ccc32285b31606243c19d82c923f9243e36e864d0caa1ba42db804f009a014c4b6848d0a36243c8018940918b068c1b045b39fca187c41787330b6e16ec11882030c9a191435f90630b663f9c46285b7009e25b4463925903f225045ff8b8b09e22fea462cfe5066a3f9c30f882f0c9a191435f84c90b6e16ec11882031f023d5c4b588c5124e07e47948b6e9fcf20bc32686451fca1afc264865721420cec8fe482f9fd6193441786570b6e16ec118820320112c0e2da85b7084249b2417cfe50e6616dc2dd8231040616d47f5833506762c0c7f3842121a63fd44178ffd18ad20be462882e9ffb16d42db842121a61adc7fdc27518353fd62db85bb0462080c6044b038dd616dc5818a2d03f22fdc1b9916b15093fae7f286570c8a0cd41ca838f23be099a7f3cfe5066a477c39986570c8a34241ce83a104cd20be463882f24713f962db85b50c4608c4786864d0f993eee7dd8fe182f605c45b44fdd845e1d627ebc64d0c8a40927e9c6570c8a0b0c1334fcfa2722e027e0c22504013eee8358b6a9f7308844284bdb842a08645ed4fad8dba1b5439c4fa197e6176c6124bf997b216fc5fc4bc7978e2eea15fc2b5057e21427cfd371163129762da85b714b217dc52e4ac18cea19e45604b21844a214258bc5b50b6e01fc03e86268b6716dc2dc85b2961f16dc58786030bee2c82587c5b50b6e2c3c58b4f978d4a306a051c0fd01453e4e39c842320ed275e08289d69edf1b742da85b70daa188c11287391e97108c3134e6785c60b947334f49883e134a56acad516113ca69e488ae9e1b10843ac4eab94c627e40888ae49b3b192c32986ba9aa7004c9fd8f6e9a9b15cc3aa4ba397461ef256acaad15a9337620f9020901320244434cb9955a2c22644ce531e3216247884b9d8c3e18840434b119ca605ec0b88daf235e388256fc64325b92b6e256848a954b3c4c78684671aa52a8e389855a953701c4036855294ef1a34029804d08663ff24b9c6910e2a4ef24b7c42d1f75259e30893c4927b10540848507005a0fc2491c22303fd247e02780530a3d242e3388ffa9023) (ReplayFast.packedGroup 6 0x2eda558cb7716d2119c5a581a116f9275e5588c5c894b322c62e8c231fce1a047ee8aaf028e05142da85b9006a40bc3d381c3159a2d220e1c14702f6070a054caaf028e05141918c5d184601042da85b921ce0f64038808308aa49ec578876900ce40ec40384a518be2cfc5ab8c29175a05ec054930b00022d6c27889d717252d5e0b892e295e300d401b80331f6e2cb2557cc5917f524d60b78aae914f031c629927b012a4bba3bbcc5d0b6a01640a38c5d1916308c63980d924e605147f38c670096229c5a380330eee30ba453cc5d1562322a340cc5d191616d42dc88a70d0224d45668b46955f03dc948493598ba322c45386810dba1b5439d81471c92308c7f385b50b720f6402c843d08aa2cf45a08b3f1672012c38f858901b224d49438b2d006a30d249acb3d00962d0436e86e90a362cbc27889351041229e32b86450b6e16ec453821b043a085c1088c0d17ba2fcc1298f7c914f08242db85bb1862083c1018c068d032bc40a38e4918ba322c6118fe70d021ddc0a380d1006631742da80592602319a3bbc14718ba05ec0b88b7f16ae2ed2340c14718ba1a043bb817b02e22dc45ab8ba68eef31746458c230d022bc40a380d1006639247f38aaf26023092340caf1028e034401986dd0daa1cec7248c5d1916308c7f385b50b722f044538b7921ce0f6402c8083087a31848d791cf175e1ddc0b88680914f051c068803318ba16d438f88a702e2016461185b50b72439c1ec8083087a30a461a804b24b64a1c5ba4c358b6a16dc0338807095251ac58f4c2996ee46bc5d648a78e3e229c0a34bc195e2051c06880330dba1b5439d8e4918ba322c6118fe702f62abc5e0871f114f229c6174bc197823182578c1471c9231746458c231fce16d49398f9724de2bc46148bc100b231825e0c21d028e05ec0688c5d009616d42dc83d9087a30d2578c14718ba322c61192731f2e49bc0bd8c7b01a200cc36e86d50e7639247f380410dd216dc2c48c270e3e08747eb8fdd18be012c8e787690eee1e247f285231782439c5ad8071010a275c928851b1f3e2bc27f2d1bd033a2e4a7eecaaf18b93f5e0a3817b18ba322c61180d1253e3f5c5578c5e9faf023401985b50b72473c3bb8ab901513e5e0a380d10066392462e8c8b184616d42dc90e707b20164041843d235e4a7c046817101521ddc7cb91cf18c2162462f4f979f2e087494e40ab8eea02aa5aec2311ff11a06054930b011a2d743408bae9f6f2cd493a8b389f2f087410b8c2724ea2f9a7c9cbb102de2dea7b0cbb102e630fa52cc04f14b11f063e082aa9e1b051409b8b9497f7012c0248bfa9c9305140a18c2890a308244288bec98b74ee49534c5381b24a6261cc64d0caa49c40d58488984331f49508c6692d72fcc4b58c20986f195c3228b8d04d530ce07c849e957310f41ec4147828e2f5455c8b62983f16546484bf59f2e32525c6c5bb0b72013404a80310dd21bac0c68187021d2ae60ca8c908bfb013480e45e58d7249a20a3c1470bfa317487384190b6e11942f285b90b6a4bcc55c934f0dba1b545fa873513c92ae6639846718cd27c609a91a49373193432289f107421aea44bd29b112d26de7c089308bfb051c55c8c5d171a31742da85b925e602cc3268655183e1234633864d0b6a19142db89b90bfa26da60fc64d0caa19142db85e5091e40c435c90a324d12ae662e8ab9171a31d25e0c5b50b720f64637843d08aa4c2c59f4ba98b6a16dc35b90769573051c1ee80b3092a2ae255ecc7909e22e5a55cc6550c9a12344de45fd8bee1ae44dd414798ba2af42fe8147179e2ac62da85b91599051e5d2804501661b7432686550b6a16e436a8b3300663eec0648179269e2f3c5e18bcd18462abc4a08e49179612345e483d925e62f0439d8467087a2f4c0a3871f157117f655e8c5d0b6a16e45d48c8b269e308c55785fd15624bcc5fa8c1f188e05e45a44c1f8dba1b544a0839f0e72303e92b8b2517c332547cb8c74956331740598c8b155e17f455886551846193424686dd181e16540cb8be0981f2df40ba8b4495632abc9a786dd0dd214540c8851a955f16d402c45fd966203240198c5d1916308c5d680450166193432a848d1756119c2fe90e718ba010436e86e90dd61b8c36a8071215606445d945fd9756308c5d6934f175e102c36e86e90b6a16dc2dc83d925e64a1c21e8bb50a362e1409d84f1155e17f45584bf58c9a191435c4ba997523174645859508aa15aa5f0c7530b092ea662e85b50b722b346424b9f8c9a16d432285b70c463f7435f4abd957a32425c7c04f020a13725c6c41921cd2af60c58bd4957316d42db8abd157217f62fb85fd094d2d5e07f90e7010604723bec77d014d2c8636e86e9163b013c029851a961f01348a54a5d873a3eb2156c2790559296607e8fb0941f11442b54681809a1a023fac5b70b721fd2503c53b03ae14fa26ec5bb0b7200ec26e41e784420a34428400d8f4a1eb43c4813f042a0b94089800d03cd27c611887331e190afe37586d504a60c1c8cf42818c9a191415f828116421aea140c2810c8a412c42a82251e190a0636e86d518b20a022d9c6dd0daa3dbc39b429d8bf217dc592428181461cda044c2811866022418885b70b7616cc044837105020a7464a864d0cae16d42db80a305360aec472862292d70c745c6490f8456))) (q (q (ReplayFast.packedGroup 6 0x19342da85b70daa09542b4859f0b2a275439c862324ae2c945fa8c7080c7054437586d500c6047c0f58255073e0c120f4c1bf00be07a403183d9874207ae9448b53019e30420f4d275037e017c0638657004a0e741d0887e80c700ec2dd85b9161d017e5a4805f01a603245a98057177e065460b405f80c6017c03087f51692032402b8065077e16d42db877703d20e1c1d08b87169e2f345e98bbd16262f2418e84f1178a2bb45e3819f24ea3eec4e741e980ae0e1c46381e917420c5460441e9870e0e644b540618dba1ba4030851a83cf01942da8b6d09ce075c5bf8b670b7e2bba031c0631691017e5a480d518ea017c5a480d30192031c20f81bf02b2079c5a9804d07c607a426983d903d601dc00a9251146203121ecc6dd0dd24754168c1950a3d07ae3268645173a1aea0f4c1e71692034c0648b5308fa305a0f3c1bf00be2d2406481e707c62d8a0f3c3a103ce1ddc1c38a3703d607a45b08b590bb62d420f5c3870dd616d401f803d05a20f640f58fa111a60e7c5ef43d9980e0c5461841e78eee1bac2da85b7070e0e840f381e9007e00f44a682d111ae27b403283bf0b7e2fe448e8315171107a6026877702b2107c36e86e90daa40e439b91d50a3e17f423e91d283cf2d345a8831516a906fe02b8bd480bf2d2402b805f00c6168c2ce8bce80c7035463a405f9692035436e86e900be146c28c8571114e31d202fcb4900ae06fc0f4806303ce017c5c385a1172d079e5e685a118f1018e03283bf0caa191423085a117a9017e2c380d30192015c02f806300ca16d42db8291169e2efc5e4877703ce0ec42788b1307ca2a6457687eb078a206c29d42918b42322a0f4cb4901aa015c5e58c6f0b2a31c20dfcb49019203542db85b90fea0fe45ad848518e10186209925880af018c03280d101960f6402b927b16561ddc0f38b47166e0f8c59e83b10bb601845978291166203e40df81e907ca1e6c92e41e987c62cf427784f1168a2d042cb841f02aa154a0dfc05701a20184597806324f6032c59583d903ce2cdc3bb8b4707c62cf42ed81bf00ca0ec402680c7165a07a42788b41083e20ac18a8b38852306845a241e9a5fa1ef20dfc0650b6a16dc01f894d0b7e2cd2030c05701a2032c59581a71689015e1ec80d900ca0efc2db86d50076095402b8c5304b22f9c026809503ce30ec5fe80610b7e31cc0f484a5175a0a4452c81a516ee312c17381bf0622069c61391d118f5129612a8be70ede3cd45bb429181b2015c5c983d900ca09545f380610b7e31cc62981e717fa013401d80951f62031c37486eb021e0a4418e8c4a852308bc01d86dd0dd216dc2dc8291187206ac9788f6902aa14620f4c0d900ae0f6412a8be718a6079c5fe804d007602547d880f304b2017c3d7878b03d22e4c18e831518960e5461341e9987600ec0f4406181b20f6412a805717ce314c0f38bfd009a00ec04a8fb101e6096461d805f094a312c03087af0f160c745c981e9971e296493e8b7705ce044a030c1d500c207a2252c3d9072a015c06c83d918a6079c5fe8259187616d412a8be70dd616dc36a8c27060a0b8452a831103f2312c1488a0080af032c02b8b6287c711e4453405780ae4c9c0d08c8483d701941df8be30bb62fe20b2c707059e200202bc04d007602547d883d903ce1ddc12a8057018e1bac25283e3018a09c4436875d114e05940f58bee82cb03cc03285b7170a2e245c58b91146e07541d881fb151605943da48a78b6e16e48f041eb8eba02541ec803b14b2069c4538b7d012a01942df804d00763ec407981e703d60b9c12c8c40914f096493e41eb80be044c3c587af03d6300a3aec3d90eee32521f1c4a5009a00ec04a8fb101e60f643bb825508ca11f423c83e282cb019401c81d502ca1d721f1c6eb07b2079c02b80650072195c2da85b718062fac5d98b9b18ca323c0ea83b10b7e176c1f187ed034a1d741b18165150d1dde2108ba8894b025494084a48d030ec41f044a587b2079c0638c01094a0314148831d1899129623e8c8487b3035c60d406598ba4d3c03241c387fe3fc2054c4031fe1019662e85b50b724bcc34080a900ca31f41088c5917fd01960548681094a01920a3cbf104aa2fb2032c0a9038608441ec868118ba322c61181470eee2ff42c480648eef3164340406580ca018462c8b6f166e2fb493082df25f1070e1ec80a900ca01843408c5d1916308c0a3927316fe070c93082df05ea310c0be8777236a2d1a3bbc681015212960e1825518b22fc21ecc0a90d0249d40e1cc5917d902a63408c5d1916308c7f381470b6a16e40548c6d03862b340a98b41235e2ebc98292871729070e0548fdd18c212940a38c5d1916308c63680d918fa16d42dc929316f200d48e787a707b211540e18b40894b31746458c23028e06e468440a998ba322c6118147114e051c054868118ba322c6118fe71fba2abc3bb81450b6a16e425280350ed240ec1ec8c5d1916308c0a3858918f6051421e8455167e05ec7eb930b03422d6a252c147015216243408c5d1916308c7f38fdd155e051419185b50b7249bc566815307b230a45788b3f087a1da481d8b56815331742da85b9157231746458c23028e229c6458c5d18463f9c3408fdd01522abc0a38145064612944eb8af116921da481d8b5715622dd49c58baa9563308c5588153235e) (ReplayFast.packedGroup 6 0xfc02085d526ae174a00ac03d003201dc03a853b0c524054100803b002900f629d8629202a0e2403b80790b7a189a01dcefb04fe3a6200dc53b0c5240542f0827d0712171400d803b12c217dc4aa403b8c5214ec14983890075006e47d85f711f10056314801500e601d414980c51a82006403b80750a7618a480a8201002a01cc14980c5003600f401f8d211a2e33ec13a82e705ca34ac69d839b1a6518a61c2853a807701cc01d804100f245349ae86430ca2116c230859309a517861c489708b7b00fc020807700f21784337862b0ba509f6149890900ea23041c4897100e601e41c48293087a133c29d801500ea031401f84990b7a2f94689827d070a39aa13ec66304f209f47f1868710b516f601e8da700360b94761801b05ce3b7401d839d115633ac0bd8e4c8b2f10cc47b4293852614ee034898485270e244b8807511820e142c1914d23ce25ec2cb872312c9006e1c488d900d2239c039801b00f214ec2de88d10c52233c1c28293202a134c46583f111ae12741ef8f088c5301a49b388e68b7b14ec034919d11cd14ee1c488d900ea22cc03488e7003201dc03c87150e1e080446b88db0c5642ba1c4c7b50f820dac2de86c90f820d941c48075117a23bc4aa905b207a1e6a1c4c2cb06521c0429d8075007e010448a88e9116e199c1c485d306e624642fa90048a771c0403a803f00820cac29d88b50cce0e242e98a8b09b217d43b945bd80d226142de807700f219ac16190370c521cee38a93488d9300ec01f87b511b6213436488c88a0314042a945c58b8a1cea364c32b11991aa60fc86f48c071c3c8ce45c58c0617e44ae44d1885a4eca034c86d007a00fc034878d11e608d43eb88a70f5e25ea034c8e109a225ec034897110da00fc020935512b219bc48185d289a3134401e803f0b8a1b246bd45c580d217844ac89710cc21aa4268886d0d0a00ec01f87071faa22bc44588f3107a213c1b5881b0b8a1aac665843f11f91b2636484d110da00fc17188c7072a0de473646c98d52134401f8e608d5313444368685054a4e4c1b2836b115623cc1bb8235059a1b243e288d305d91346436868509a20a949c9836506d623cc11a8f9889a324744368685007a00fc26888e10f1a0cd44798303046a0d947cc44d1923a01a44b8886d00ea006403b85e112b219842688233046a23cc1b5928f03fe190c7ea888b108e213c9a9877d12ca17d42e844d180d225c448e85e112b2198401e804109a223ac42d877d0b7e367c17382e51daa0e6c75f44d180d225c448e85e112b219844368685007a00fc0208d8527261344173836b0d5223cc42d83770d91247648e897a914f229c436491d80d225c4436891d12b20de4902491d80d225c4436803f008219bc88b85d311c2240e2fa934291ef19c422e48eba73621b2469c1111241231e01e803f1cca0b9c6c648af859a40aa453c6850f1a3e644794069807600fc42c866b114e01a44bd48a7807600fc453884d11e5229e37d836510da40ac166836f11c121b603a88c0903700ec01f823d06d649223fac68912cd1f0601d803f10b11ed633580688713199c1c447af86ca41623cdc03f0082199c2e983890bea41e44b0478d807a00fc00983691e7d0e2601f804127050e0e6b98da50b1236a203ac38911e60e0c1ba807485fb004c87f4075924201d401e803b007e010411c82fd056217844ac836f115609a447081110ce223f41e283811b2d1df633b86a88bc300fc02085e08ebb05c40b78cb28a77245419588ea80eb24844bd853b225a165c03b8075067a238401e90511b191cee2ff894c8bfb16bc434438986d60bf21c1c3831eba0e221a6c34d0abd0e261c488ae8bc31bc488a43898bc2249c11c88e7022200f401d803f00820ac46cf82690cde19c41c4895a8bc30e0c252c03d007e415a1c4c3c512050e0e1c483830949176e6558d6b02e235821c1c07500e601dc03c8383202a3d7c2f0453b865623ca1c4c53b1fda3f1403b86990712090c00c81a105464054101459791c20ca44bd453b9302249c89688e7065201dc03a833d06f6090c01e88af1e52362c1b5803d007632a41af8d87031605fc6b444a5924e260419588f687c7022c064877d272d0f661f9851e85fb0ac49c942d18762019c3f891b107c100462df8011079107ae07181ea852f089420b85e70c4d0a463e081c083d7104c23c84ce83d3038c209847925620fca0f3d1f90f1a4ae20dfcf8f22ce07fa031d18700260bf2030ccb91385017e0df8063052206fc02f815900c6107c1ec81eb0dba1ba42ad8553052e07a41f182d080bf0f640f58063037e017c36e86eb0daa01843fa84a518f2318c55e853b04aa1ddc182873b190e499c0f38ac88a7706fc1ec84a500c6017c06381e90c8a195c133803b186e4b5c0a892852656494451884ab24e112961ec81bf00be096460980cd16be065464243d980c6283c02f41eb80c606fc02f81eb0b42283a0f5c1bf00be00ec32b8645073a0e841339275171a07a660980cd16bd018e0df805f00c607ac0f483d907cb00ec5c641eb80ca0efc32a864508b24b5c63780cf16bd07a603181bf00be01941df86eb0daa07a412a83090ad2167c1cf929b1f9e292a0f4c063037e017c01d8b8d03d5018e0df86eb0daa07a4933921d00be06fc0f48063018e0094322865500ca0efc05884590dba)) (q (ReplayFast.packedGroup 6 0x10b423587f910a60d041a48e1091630dd41b9899311620dc416a82d70dd61b9c3359359086e31da177c37506e6264c1b8914484cf0dd41b881cd06de0dcc4c98acd13661bb437586e10dce08e433882b104ce0bbc1d14acd86ea0dcc4c98371039a0dbc21e86ed0dd61b8437382b107460bbc25292d704c92b2619a83a685e30bc47b6486d89b6432c7fb45778aee1d5a40dc86d110d0c9e193881a957b10dc7d34ab982ae03b431643f58dd60fd2558d1371fa900560268014953303e42058c3303ae14fa543c21d006a04fc8e746b78c9e196424645cb8caa193424644cf88aa1eca20ec0e908324ba21dac0ef0d6e1084267428f83b20a3c028841d0b96510c21b83b4950b13c407a853c94df05642a94a69a36e08944844a67a82e45643044a65854a0eaa400c16310010d460b18351202e37b252cc1df040529560b78db0948b05b4a0f4a378b12386a475d33d11d505760e2815c9467038404349c3821a270a516ce351d8e16247614a0b99de387c0ba8dac8fbb1f747de9462940349040db81b101be021a4f6c051044a021a4ebcdb102de39524e7c7052185270e87d816c92ab12e425980869007200c6618e37030235b2401c80302fa25524dad1e51e2526b65148499142d26162508497137526064ed89ad093226d24bdc335241a0c0c031913c92e30de44c8496d8b2a3b9a4b5c07314d22a02039c07314ce127453249679c0e386c3528e2490731c4c9f287348fab1f54542837314591f561ba8379141517060b1941a869b136c1a6434b859a199481683c5107217043ea863f0695005e968801702d9259604280810aa5182e10e8139019a100c3b645bf8b7e1024305496185962912366c6510755157e798882502c64d2c2af863f0d9925761b388ae92b707140e488f291a336bc8c38f189007200c6c746c38be6209a0e7c1d1039e2344479854d0b461b0a468c1d1039e234447984c7247520fe0fc883e92b305f4664435d85b605a41ae49559ada05fc656470186521c04392494d810644724a3c22b04620c22493c2cd0bf9248623a85848cfb19f433b8a32923b10741db83d6923325b41ba837913f5245611c946e92130c1416a81fe8c6f113c1e9453f827614fc60580748b1719e424e858a8c6b18dc31a90f08ef34b9421f8778920f43843a54903a7ea1d2a422c369108923f60af8dec8c770554973455d8e0e1d2c7de84d90aba18dc31d874910ce221a3a5c88d0e9523c6388860f0de21cda1a9c2cf02c60d4a419cf3b25b5162e2c588330d4d237e0e481c5010d22a60198037007200d46bc8ca708aa35da3d0c37f20e10bb61bf913b2441060e1b5836f06ca00cc01b8035115223c446f82cd02c6060c3d087c905d9203e8c184d7101d23ee65a8ced09e2339a0e5c419099d071e0e381cb010d23e60e6857921ae16ac259865091ef1484191873c914f0de445348d78982235a366c6cd06a11fee38483df0cfe10b426d87fb08d1005600a8cdc864f0054193482f802a20ba479c015173923be00a89068d8700543614247802a091a475c015228123a600a915a87db00541f643cf802a0f3a261c0150985239e00a904891c3005498b48db802a4c72415c0151055236600a92c291af005491e48d3802a3d52468c0152471233e00a917a919b005489348cb802a429a15bc015056d232600a8f94918f005460248c1802a407245ec0151f9910de00a8436916f00547d848b5802a3dc2459c0151ed100c600a8030810f005404348ab8d0a20f2453c1f9114d0b461fe82d0914f1bd47d991989117081489182250e7921b62d7886690b7071c844484d802a107c80641c38096070a13ec14304f9004610b8010908b0b4c6a948018e0a2002105c03704150c6e556831a907b1c14a3a483b928e019240dc743221d1fbe2db883a87831a141e041278866049a089c13502251a1e07b86868d030ff4340403d882a00f23e0c7171a991ede26f94228f6b004c88d47af8026409a182c01306090c2e009830a860f004c18346f780261bda3cdc2c306d64d822e3d0e70b8d0cb633c832c8f1b004ca1647818df64d7a3bec01324151dce00a8423045e40e2089c0f50225172600985c8838703640e14723878a3c0a312d09b21721892364c1d503cd1a1e0bb90548613004c1844667a086281a309c61320bd194600a8f568c5b005496f43e18196316a005c7810fde02dc00583e087970ec41fe83ca8c5308a417d92332329189e1ef919a8bc301fc03e862a8bbb177442284688bab03445ab45d3880a103477f45c5806a00cc652406382aa018a2dec27904ee3a1a29dcd271a3a09d469f44a58562459c14c8f8d26490fd600a86e720323f7a1c4cd9502f63382149c029005a05b213ec1711f0d09b607191c68403101c1e34079827604e4762403b82e200ea02ec14101b216240be805c80ef004c16b830a80eb04ec0944073894212645374069802a021c415822f0e6d010600a80ef1eaa20ac39b403f802a013c641403d8a0e042401683f4807700cc06892ce8033190c329826c802b006401d801480330054020911700320b0c4b84019802a0064152803b86de4e4a00cc9590d3e01dc03c803b0c5a01d4460867b00d2261400a801900ee1e3447981ff046a0dcc9ce87b712c900ee2528014803700ec6aa40158a7601d4314803d007e006c00a88c0807f) (ReplayFast.packedGroup 6 0x30c60d183a8976733d472b817b1b652d865b08bb298532ed40bd8b6896c315ec5b04b4d80ca30bc5a683fd18bd305e0ad855296c32d8434f8f4f1f7e3d22601c0cb01a2327a5f9c6d50d6a1cda5b0cc0316c21ccc03981a30316138e5f983a687770eec2714c038e1e01cc0d18753180615ac60b4c2782f6335a612c16b05b200c260bc70f00e6068c0c585830ea647645c44b6180e6305c0d1870f0ea630946018a9b0ad22eac9bd825908362d82612c073184a3d3c3d94c258b06305c2b28b8898473934675817b1b4d2e267298cf11e222e246d74c17831601ca608ce351817370418a8e2a80e715ec039869f1e9e3d247df8550801b00347394c0582de05f47094af18ce2094432f40738aa21c3c0398f51180a22dc1c285510e1e1d4c2b48c0b15e24dea5d5c56912c92e4e5cb8967172605bc5d54c0b8aa21c3c3a981ad029e154c20d856926f530162a8870f00e60e143a98c038ad24762130c36f04c12cf606b8b3c980305d40bb8ce097fb19c41354bf582f632f25f9c25907552fc609b81431b9d2fae6f58dc90d4a37825a0c6a51df521864308b40922b24548db826897cf0c7418a8ebc97cb375c6e383111b9d2dde2b2896496c30ea41d380e710550f8e8d38cf080e715ec34f8f4f0b7a15441f185211f7e159c0398385130240548ba8e191db23bbc1a18b6080e7159c7a7807307c62ddc96b80b1004a0e141d381ad02b604c2039c3e30d3e16642a88f4f0b7a3efc1c2856522ea3bdc7728e211e220d0c0394be39dca38840bc8cf097bf1ccc4b24bc9860a047a5e3ce53178b3b940b98e2080d3039c0344bc1804a0ac40624bb599ae33d43528cea8ab301c4036855896d32da46c243e387c62ece2bd855096d336cc3528da687c72da41f14baf873623925b4c5910add2d4609b8cf116a235424d6c2191fe50f8e1f1870f0e821d424b2cf111d661a9478f47519916018a2dec41f09a90f8e1f1857b1f7e159c34f84cb173a260478843e3873e15ec2b28a6f08461c3c3a88691032e06544b2869f1f7e132c7a88521073a1cdc00982050b7a14ec12f89ad07c639c45b48da2975b03840344bab9b0a1a946d94ba99c9a369c0b78e1a974f2e9c718486b90d6394a5cecdaf1ca605bc7104b9392ce2e5c0b78da696df185c04345bd8d3e132c0c8839f16de2e744d6853b8b7a14ec5c98ea4974f36140b78e06973b368c67481751c312e5e7b38e3096f3377c76083151d192dde5bb8b7919be05c47074b7982e62de252ccf6314b20c225cac0471bb51166322865508b11186322865508c122c6122835d11612e4e13f8e76821f1bac374810e9723236c183448fa39a123a130c30706061bac1304b8d8dd6510a5c4c17b13012e1602580471b792cc603f807b0aad092e12d824a90d7422c6b28171196115060ad833c801f21ac0078541196e357a596cfbb16663f84596816f16612de60bf8cba96ef38ec66381791be102ae0558f8696eb2cec5e745bd8b7a14ea3e8c21d02861f425b8c22114b12dbe4c08b5a968b48040584ac19b2205bc7064a138c8650124d5ca13135635c2509d38f02fe05f465849aba5fe331a4c2ca131689260634f8981130a12744d543f7882a0fda501d2d9036927f633b8ac087c7280c4fe87fb13fd0986130930884e709cc1f14b6d829e4b625b4c2e51d812d9ea358d8116192d8e5458a7f1f6a2a2249ac13d12692d865458a7f0ff629d25a7c04b0092011468d450d806a00e40198cae81ab14348dd8b4e81a703540694b45968a355c09c8d6881ab035c06a40d381aa036c0698cc48ba70ffc2e94b5b96b63aec6e983151d092d6e5ad8dcb062237125adc313063a39f245bc58324e117ee04785fa821f043c45b4b598b7241725a6c03901b22d325abc0d701b23aba430c0d710c12d065a0886096ab03640658d2e942704f45094b4181b62d025a9c50d005e07648df4b5181163e1c6a487a4969f16ec3774b4d880a30ba5a3c047168d2d2e0288221010d2d1e0228cfe823300d408c48e191c242325a2c13f027a04d46dd4a33809a28ca0f7c1ef06620c0a201cb451e2a100c7844b45881a0ffc78740d581aa034406c8cd081ab32fc06a8e2c8d5f1abc68580c9197d284e0a181371ab1284602680dd010d21868c888611a491abe06880cb19311ab64619155131118be357862f0d5926b634f8a11135a284a5a0c0cd1a192cfe09e81ba967b03340698c969673053496c4b37854e3fca2fdc0b70ef617ea59ac18b265102a602580a8965f03a426a466f8cde1bc479e4b2b8f7a45f48de4b13807243aa587c4f112612bc60ac92e695df191432a845c8f0b119c95f87850d010bce00982f30ddd0a2e1458e2a95db2bb474d82131cc52bb610a82191cb92b3673f820d1d3d293e0ec828a93eb06ec82280b48797475c1e549e991de108c87b49bf844207fa4d9ca41149e0ddc4ff48b1a25e00c2435c00f02fe21aa42ec7190a351de68ae93c68bb70df4122454182ee05e4652400f9982176a004c54109ce00240078778887f3c44678843f1e0d1d463a881970ea5214e3eb89f4904714ac4118ff685df20fc545415d825a0572133c2d3134e1b841338f5105dd0d2642e8ae6868316048a642ef86e62642133c36f06ea099c4ef837313260dc417788b113ea1a6c96284a5137e27a40598195030e19e424e85af0cc2))))) (q (q (q (ReplayFast.packedGroup 6 0x238e4a7866920c241fc468854b06ca0dbc471896128a226041b2836f0a42280450291b3143528065008a55859e223e1bb94712016223c38388649403290c1bc855c9303269c4ce89ef0fbe2642471c521115a24348d988e2856719ac34782b310a90f4e33585490d82367435d868d18aa23741ea807d10d609a414983d30b9e47ac0fa49618cd6186447984c5015e1f3422d8653256a09a2468c36f0a423aac468494f86de253a468c56911a1253e8c3800d0a42297c57089f3022215a46d691b30afe2b0a49bca8d06ee28e248ecf81129d1d463a88d8c8fa71f4c72a4795809a2eb22f7cd511bce38843ca8e5287b317bc1ec48cd86263632006c00d07360e4428985050fd715a464c47838f0641923e9cdb102f633ca3dbd09504ea09e4691478587fe02da323c6470cb21172006c56900191e0e52a8e228eeb0864566475182f6336a351cc271b0918de72387851c9502de3de800b0f2d000602a902f00021d7c3bf87eb016e1a046a2461d9b4205ec673401180223aa22eec137037516f607c925c8a0f448c63344798dba2fca230c169184910e61678960814302840b6443581ca314a0f7c36f03dd0fb620c863687cb10d4a01432f88721eda16ec7111199010620f804085a315fc16e42ab8cfe177213ec71907d9099e3c887bc83072d04778403b82e22d0a006c00d128200340ad8183001a00ec02685490ca2038c3998baa807700341ce803b001a056c13e803b17be003201dc00d02b61a7c20f826701d224dc597844723ba22d43db857f0076025c8e1825f04a207841c7829b836a4dac082803084cf00340ad841f0ab61cc4395803b05360aac027819b09fe329c9ef8ef7191a322c13342ab871e06d214dc19d16a100ee1c78cc0801b00340aa803b03074d042ad841f12c900ee2de800d801a00ec155803b001a1e0c2778b9d1ca636bc7108965065e30ec07b93410376053c3d194551bcd00ee0c1803b0d3e107c59784470fa647720c1c00d00761e0c34f818305561a8a0c1c41f23ba156c0ac8460801b00ec34f85490a961c4c00680e50726060c0ca818d07ca284496b861d04c609441688bab24064dec4f6829b24e10b46598847908e61b9428f4183801a00ec1c980e50a9615240c18bab13da3b2c77b83111d29060e006803b07261e0c2a585490d3e24dc59884650afe49040db92bd0a0e08240c187511b5e3b2c7598d511e160b44783400d80761e0c48e87750a92152c5088b9d1ca625946d78ecb065e30ec115800d03751dd63c1891d173a21847298ca90f461dec02a8f111b5e3b2c7598c3b0eea00d410c849b1fe524762a4803b0d3e2cbc22391dd0d461f4e23f8c8d19162bc2351c03b0f061a8a3bace2123263542351c25f0d46394a3a8c04b008a351a168c13f019a0b42351cc83173a32a46d7800d1d9511862bf8cb3035d0cbe06b80d91d5900ee1978461007605545bb93410b7b1c4c2c5cc8d0ea1115e0258b94865f118401d815509de115c20d90e70ab61c4c197446180761e0c34f841f08c24c842de84cb01c615fc94381ae8947193c32c849288c300ec20f815509de156c3898461065f1c6c0aa9287230e047416f80f3182a018c5cc8c2b027204a410c87d3065d11869a78460853f065478e427da682259201dccb70eea1e0c13e803b18724d040ac8b888077115c20d855b02b2053c43580611ca63c447658eb319e238846f384a3043200ea13ec7750f0624742a5854904fa1dd43c18457053e064c0ca818d0c3a280214fc27d075606ac78e427d8eea1e0c14f891d087a115c13e841b04dd0a7e3ba8783123a1dd44b291d90f0610f413e854923da152c290839303920a7c4f6853b12ca17d47888eb3186e0f8c351858b131d24767888c3713011dd63c18cb70ee918763898cb10e6e187448e8ad48eeb1a7c6628caf099610f413ec6af1c42394c6d78ecb19e24bd43ba827c998b107c661c0ed09a533060d68505036532fe36893e2997327b414d4c9b9b62326c76647839e3a062c3c14cb78afe3c72659c57f025a141c9d7855a95ab016428f431b96120c6c56a478383460eaa155c15926822eaa05cc0cd01721e0c155483399e236bc6a88de710661ef25a8c6af16a132c638986d70f7e147a5a8d3df16a2394a657c0e31e9132b62bf848a9387140c28481b484cf1bbc13389c299571d0c8b04ca78e86329a654cb3f0376050c6c44ca786aa20bc3774ca588461ca42ab4c9b85ca39d264ccecb1bce0c4c77b4c978dba1b6c5784c879e263c8475a4c859bd23b341898ef887c70f8c6a84c838196035c6934c7b9e4e06c263bc5b90b6e1954326942a8c87190c325829a98e3050c09b8dcc98cf46dc10382d5060931966c98d8905c235e2355c6770e0e3ea43554c15982a304c0314c6186ba215c08f4c5f99ee326c0ba8d0498bb009c0ee887e98b7394c67881711c41314e92f91f0989b025c07f816c986b0cd41d64c2995060d9c5294b31883e168c8ee4073986a01cc85e855116620e142bb81cd27da053c7954389871238fa3abc3850ead2fd66148b968ebb41943ae8bf51acd2cf665a817b1ab91abe59e86ae989705fc0be8cb296a32d446f34c41827a04dc6ae4c3b827a050c6c64c398d3e132c5bb4c379c4236bc0ba8cf097131a7c2658b88986b01cc9eb4b61845a1502039cb6125a601ca619c8db0615) (q (ReplayFast.packedGroup 6 0x28044ee48a78bfa192445381b10366053c09880e1178128062b4886a914f17f43248b6d10230ac482745fd8c9217f432cc733075517f632488a702b61cac3988339137200542fe80bf18ee23bc40881b123ee193c32c84889023030406183a906d620424efd2d70ade423a4dcc1b3167206d22fec6490a421b042fe81b1024a321c5748b07156a1c147fb90c91fdd17f645386c1066a057c6438ae9160e2ad4528870509b637b416586cf104e4b3440a85fd15fe43d457d48a78c920eaa408c7d502da314408646498aa22804399815903920e5c1d0833911de24144ef83d511721b043248d9d13721fd432880151022229a482c9052299277e50083a10e6629bc20f89de8fdf30b45cd83150fdd280645d839914020f545374a01929629bc21189df97562c124edc27904fe39e24ecce0519aa05d46c149d1884629ba4e5cb0713b62ba45408a290e0a3d024e3c013060e1b8439b49c18dda423245dc8bb0a25229e0288299114d26d616183a4934b0dd41a7494b883e29ba482c52100e6160c9ee90151349060e0c18ea6917715a44da48a7928a24ac4a58905114e22ea4dac191193126965748ab515fe268e38483df10d9248e491943c9343300c0648d10931f0b0ca1c4417882e4adc4f6453180ca0efc57743e9931e14c41f4498fa8da2b8a03dc08300f6134a4c0ca371be923ce4da8e54811b02340478c9e8b93023c15645359426099429a866b2872172418681d9286e4da21f0ca4b0a462932005cc8b1e3a26040058f4707c216140d3869b0faa23ca1f0c9810016263c0d483e105be161434d91ab0faa2f1c69f8e411c2a36640658c7e87c33c9c48b8bc71b26383c76f8e3b1a6e3b3c4ef89a302820ddc1f0498f930206b41b8800b131b27743558b0a93030684005815f034612945758b0b14560de4455491798522772479c47d035612147778e151de6375477584f115311aae5758a8302cb058c0b2462d828a378a2f7c9df122e263c55889d8896b12d458545cf9e720c6a25acb051602173c2fb8afc89571a343e644718a4627421f1c9cb0a562702005cf1d19120f8c0d483a7029a16142f7847108f646ac077862d00162f1c116803f096a1064098835d004a00b464684ab092a0a94a218c33277627cc54f8ee50d5623ca490c0cb05c631fa2f7c3e303520ea21f1cf1d00160f8c0d6858508fa32221f1cc890b0a24840d58465001617bc78c8de709e23c2a005c00b033a3c72005cf1d19120f8c4c085850342068c4908465074e49141d4943307f6253c0054981834603fc04b816d22164952419c47b1f4e0dea1f1cf1d0b0a06842328833087a26044d583e29303161441981a3191211ec1d4824d191a472a419cc891302161423281a112423c646f38f0b09e220ca4c0c37b191102de27880b681570344055400b9ca63c646a88de71e16051406581bb09e2002c3d4496186ee3fa24a7cee51ca605fc67849259ca605f46d7491b86ce29d2481d12513e50dee07487b28487090c1bd901a92030b0c61a48f39476267a1dec41908260ef2217c42f165119964d3866513ed238e4c8944914192346952809724c522be33b941a80f331c403c8dbe898b131425f80868b7f085c2df45fb819617ea429d3890346442a408c66b1fa11c8e32b86eb105e3eba323c7231649116e323845b274d1c8e42989a48e07388c67981751b611af68e586be82f733346be817b1c511ac66cc8e1502ea338a332c7d713f112ee1618381017a0e0425d4641960e1f5c540461999fa09dc6bf44af8d1212ba2e7cb01156228aa29bc37d036112be1ea84ae8a1b19343228b9f0d710c7e345831e897708e4a28868f197110261ff84051df90f56211841f0d810f4e5468a5f115e28e2000c3fd08ce0002006c00d0ad2322a1a5c04d00a6122a15bc4d920a5031e78591ff1d2900361b59367001a0b0c063400d818e152c2a4800d056e246c46442b7818e152c2a4800d069615fc4ba82b7164e24dc561874b1f7a41b21a5c0c707220e7c2a58549058b4dac46440bd8d1e02f48b342b394ea455450d41f58cd21af20f1c04f035d031e9b3836b06de1c0c4688713129e22e40318365018e1524389834b0cd641842b7854b152e29ec4e6892515b212ec1e988f30cca0acc1628a1f15560ddc11a8640818f1c0c2a48713129e0d2c9ea866b20c215bc45c8063001a078c3608d9d0d761a3462a88dd07aa01f406380e304d20c340fa850d005e0fcc5a78eb31e0e36bc78f8d511ca63a5410d8409027a353a1a5c8b90de2173c8818b592729078e4a7866b20c21c0c468854b06ca0acc30c93d50ade1c4c45c806303c60d2a159c66b20c21a3c11c90a1056623ca1a5c9dd153a294c4088afc83c7424430c93d50bea15bc38988b900c61484a27834b0f9a1a3429b86b103c6285451784970e451ac654a8a4910222aea0f1c23506ee1ac47e588871e623cbc52381e314ad1ac655081e3161914de4d889e70a6e26f21a5c5210ade17d430c944f27aa1c4c45c8063092a0d2c3588a15140a204451746b18a961ac42908619289e1cb433588b906ee238c16288f312062402471c56f0e26018c2a488dd07aa4e9c435434b936226744f3899106ee0d2a381c94f11a2238c1b7854b06ca1c0a3efc9971342271c3ef898c8e0719a48308a4b14f6249456e82cd12c21c0ca28902b143d) (ReplayFast.packedGroup 6 0xe8e50d83a31e8110c63448611131d0cb63eb8a3c85df1f5c57b42b3810e23043094165943a1f5c50c40b5848605942bd80b514fe29d4546867909b610b41598a0d071a1bcc8f386f90e1e2a2c54883df28ae210c4248825201e20642b1846d09f2057c0598125036d0ace2bd910105dd02d605a8ac315ea1cc4416900b28761c7451c40b58e3a15ec3019101016a2bdc51082b315e502d605a832d068f058c398901710810cb65628abf0567058ca1440b5943622fc05a8a34846f1bc439a4165846e2be411b816515662bcc53f94631f7a22341ba8fca846f05941598b23158e260c5498b27016b0f7c33f87090b62136c21687311052209c3fe8847102a11b4234832d10fa13cc27c86a10936180499b8347279e1dfc11b80b488232b945318eab22ee23dc27542b385662b0c3418a8d28321cc2159c24302ca27f4159896f14e90ace4fe82b287470d940b1934d14360b3c23f42b38e0a1d1c443882507461cc41b28163269a0aca1d1c7050e8e221c41284db02c6158c31f8f9882cb059457c8ab30d0629fc1ba87070e92221c4129387159d05960b2824284f710c456241f383e610420b2c27b06e20e040b28ac7152628fc11a8353202e1cc20b2c27b06e2059453a860f233109ee13d873b0dea2a4c5948ac7164e1c340e681630e62209c416880d2016210451f82b106de4b141d18b190646489237ac70d0dea29d4341860f0e8d1cee386827b0e762b1c5498a6314761b2a39dc70d0dea29d45218a910d060ca43a38889101a4ddc53d46f5859e1b3e1ba88008d97136c0b187b31fed1a9e530895d1479183e37a888687eb0de436742eb91920eaa13dc4db05d623c419a827a85d707341fa870d0d4e183c16782eb06ce298c52b90db1f090bae38681cd059e26947558b1914c616bc49387710fb21f1482d82eb147e0c8c15883aa8c1f1c345498a890c1e290a353cac714ea29241ba82cf06ce1b2a307c81b1f090fd61b78ac884f71c4437885f10c1e104447890ef219a08a45a9424381222772060c5830ead02461fa809104f62c0406086a707ea2bac55b923f107e090c51546f5904a3fda353c583247d090e12181a11f8914961c2883484f70fd439d80918bde0fd4060838b0e1e488c0488ae915a22ad483688270d4e2bfc88593a105962942048c3f501821c3c911881115d6252456984db156e2c0433c906d085a1c241ef8829104e21b440587fd108e20542928469065a1bd443e84f90d42084499b93cf0efe024413d80b490230fd4353c6912441030606085ef96122ab456940c18bde0fd4060913e8c7b20dc35345ef87ea245c5758a8314a62b4c26d82cd02c62ab4584870d0c7a3efc2f745d18d2617421fac3f513b91ffe1c084a48f371b8439c43f587ea2c2a005c66b047a3d1c161836b001609aa324c42d1f3a3fda0edc37d22161e6c161836b22d60ea41d286e1038a2d940ed909f067917be57587ff156d0fd632485ef06fa1d0c060823d0cd645ac7a382c306d61bac0af826b00161f2c1fa881115d50fd634790a107e9204690d941a801715ac93c92eb001517ce4448887229e17ca2f7caeb0bde2c12401c8131e8d17be32485ef1e8d1f561ef82aa8c73058c1a8863928351ece166863c8e63058c3ff464385761bd443e81f70bea190c82546cd92b61b32324ca830c922c2a395c1f70de919063208b088d5717d4558464986ea1aaa257c4af0d7d03060608550896b06044ac40c181820e1448240c193ba030458541698e1a0b3c43440c1818212d42c285690d1a05a4324866b1e9e22e483e855302aa21ac5e3825920fe02647c98bce80772f3c01d8bb08e5349f45e146a39b2a38fc0b78e12896b12d40b486490ad20df442b8659a30e2e7225ac0c10b0a05a425a45cf8ad22e7225ac5690c92148434d8bc706de173c48b8659096a1d1c3828a7c8cb322243f48aeb15a6460452945fd8dc247da2e7c67722dd12d60b1865882d3277406081a30c9216140b4868d0bf905a658585cf01822a6c417816b02d21d0c2b4858525a63d3c0d18649047a1a6c1b58245135622f441987b3079e19c47ba84b48b9f15a4060858525a6068c324815f0d3619641b2891713560cd42e74659939622bc57545cf86ca245c9e685ce8bfb0b0c32c898e8bdf057c45745cf86ca245c19a83a288ff2194799896081834f5c06042d593ae388a162c6a31c61096e4928ee4818303041be83711319092e4b38b9702e22ed2060c0c10e6617f41258649029e138c0aa83a704b650241b589dd0faa339212dc6491021092e06086490bfa108c394872d0f2a030e50181b2818317f416188a70bfa19249b580c1083e03bc8f186510866030c0a78155036a502423f824b04b61c8c7d3425b8faa277c2e783030dce2e32125cbaf04961b4c36d87368187030420f85fd0c920b12060c8a70bfa19249b5825b02b61cac398833513720e6c3ca80c301820b54187c35d048a45ac45e89c100610b563ea89de84b7096c7a38b6d1909096e45385fd0c924dac12d814f02aa06c4a0487d5061e277c2e783030b9a1b9c08582d504aa095c12488cf100617ba187c7d504b233944ee425b8bfa192412d81b1235628041d3425b914e17f4324936b16da0c3c0da94090faa154c8d7841b04b6277c2e78b910dda23824efc9171da1096e12c825b13ba4f6c4ef4a0184b2))) (q (q (ReplayFast.packedGroup 6 0x1de2088c2bb07020eac0e284ba814b002c08880a48173076c05c81f514fe0adc218909912ba288434782bb070224fc12082a1131d0ade1b38af50e4e157c44341f58172076c00581f48543187c36641f5a7a60f4453a41db80160df405c8111127e076c5598af506d646140af88091f5504469e981f10b0e16142c381111555076e1be823d06d60bc416181db27ee0e940e283d506724af2088c5690a4604446d691871e2d02e657c80a580162b1c0f88ff7104e1fa416e400b81820c3c052868d0172049c161869b001629dc0fa85f505420adc38283510b8621d4439882511050a863918fc680171a6c161868d024e161c00582a1056f0c9c15b42a1859a2984150837714090b3638283d709b61a1431a82cd14190d46382835080173d1c1b588d100150a8638289fb0d0a0a843a3432d865a2832150c52b1112223440687630b8617d4a33400b8d1a1d0c11e8fc700160dac9fb82a101310ade52089ff1366058c1e08906814b0c3c05c8127056e1a6c0528a4d064f2bdc37d8a7f12ba2882052c705014a240c1e940a5a82e222440688150cee1c141a884db0a564fa40528724856f0c3c15b867108661d0c11e83271eea0f0c33e880287a30d9c1e843a38a561c021a8c6a7152102e605c941301720c3c1a883a287d73a7472f82e51b050e8e52683c30d360e8a1e1c1270b0e1a6c3388743047a0dac1be8f7506b63e942b483c286a30c3c05c81270d360fac34d86710e8608f47a38f7502be0d421f5c3eb11c61c141e98a05143e044453343eb8e0a1a143a38889111a1fa43b183eb07ea292c1f0858d02fa18221fac7050d0a1d1c446876311121fa41f58a4b14860f8426b8f43277e16321f5c7050d0a1d1c44487e912ba460c53d40b9824e0adc2c3856b0d1a1194335869b0f9a0b0c4c7907d20c218841028f1d1d663a5498d820d1aa209dc05c43d7a7d6170453543d1859a18e21a7ce971d9a0c546f442b7861e0adc1a7869b149a0e8e5108a7f06ce3e6a1a7c2b7061e1a6c1d18903126e0d3c54643a3a82e221c41286770b82426c53542b7824e161c2b5830f07461a6c1be8f4722d60b6415b820707872bcc1e18a2087470c3c34d837d1e8e45ac0af82d9056e0d4633e941a869b1bc430d83d0861f2be4187869b151e10e4549816315262c0c1a6430f824e2be47a3815f1bda209c3f4830e864315a4772430f94c60b768c18ae4856f1b8434993bd24960fac2304127807a51dc0f8803d04860df42bc81cd26d60b7409382b685bb0df42bc81cd26d60dac1d383a911f20b042a6882a856f0adc2d5412786fa3d1c1b5816b024e0e9c1d4830f10550ade25682b68507167405a41f1848600f40f8857b0f7507c601e82dd007a51dc01e824306420d1c57c8ac7085a2624044828303e22ca2190c03d04860c841a3893f0e462bd4559842d1e8e0a0c0af8af726de15821a3c1cd06fa0bc2190c03d287e200a16ec243039a451a141c37d039a0dac14182dd0bb60d7434e8abc85070df40e6828285e30dac7a942b983f23a0a15bc37d05070dac7a3910d07520e9c0b582f1058202c414142338cfe08ca0f8ceab15ca149c15b41278582217a05ad3df248e316a04dc6ff0d9500f612180b51e5a02d434d809b048602d45498a0d064212b401e84ab151900f653f8127151629ec01e8a910bfe2ac201eca8b0b6212b40e68a7f09ae1a1438288f50af2216c2d5837903f2153445583470e92057c83c8b63110e00f42fa866d10ce231c99981f11485049e2568a7b0d0a1c142bc869305720f741bc8127152213b4222432194fe2a4c5068a7b064229aa1a3c5b111ea210c433834714850c863428379139d026e05a82431e5a026a0b8ce3f19c205c470942ef95ee1d6c567409b816a1a6c04d4283a89612d41c4417b99e23b940c08dae8137026c1a5842f02c60cb4342883d05dd02fe5b38e028137090c05a8579013602fc25c84ad0ada0d2c16783f5050608d438581f902f6222c74a417b8b46153c0bd8321023a00ac01282071bfe38a40b880b119990c865e3886b06ca4b5c7ad832082f747ac1bd91af040e05ea1a5c375160502fe12180b5039a026c05f83f485072bcc4008b22817f08d41b982cf0af216a42b683a30b56153442d834b050600f432888c7017e08bc2fa83ad06ca416c3ed884720f22bcc1a78b22817f0d1c09188c9075a2e4c1b2835115e900f605f933d007a06ba141c3730af216ac2a6834b02be0a4c42094150fb60ae456d933d0f7219cc059819f0ca22994141409b8d261c449de8579039a049c25c84ad096619442b685a707ea236430b809b0e6e07f4009943d06ca416c3ec87e90f92295457c84db0821049e2bc81cd0d261c449de85b70b5216ac2b6854d0866049c15c8651118e0fac478861707ae026c39b81fd0da650f4578859686ef058c1bb86850df6257441e8a4c87eb0b3c51f86cf14410e8e3468579024e19a425b834b10b647f4a17434786de232461a42a3829a47da05ac243016a288c05a824307460d1a119c3df0b62136c83a880b0c9220a40598233108e1cac15143a3a7820aeca22838106de1a3c335823928ba459c96b946504d10d1e1a38a9314fe136c3828a0d07ea29d21a3c3a3147e2be41a38ac68747090c0b183a31566288421683770782158c7de888d1fb10e8e38283a30e623ef444683752331) (ReplayFast.packedGroup 6 0x66c005805924aa26141be83ad04be04bc0e087a30f2216a42d58543242615b42778455015e22a46d880170f7a082400042979b0a1ef46e4412f80b201e400583ab012a066c07c92550566067c1be84ef025e07a660882bb06922e5a097c861021339346ba8e4b1a2237045528784812b01e402c83ab075a002c04a842702120aca04ac07900b20eac1d6800b012a3c9c084c1a5025a04bc027858709de1d745ce8ba704be040c2d58ba90212150c2b6805508aa02bc4548087041207a461d891107fe101478041e99bea18dc688410388a215b204ac00b00b201e41d680f90206461c4c282970ada07a40d7804d0eba09449878095090e043c2248b83177205bc5eb4297835e21ac2d4930f095a4b5a0f4ccbf0a8e150c0d785870eba2e745d3825f04c64c3c96b8a110b3a22a42329153087a115410485d71752188c06d85d31726129c17c8b848207002c1d5838100b201e40d785170b4e16ac2b6845103d21c6404dc12b0eb901ee38c81e880f3144c02cc3ab00b2068c00585750b9d01661d581ab0352002c2bf8575075a03e4277810301361c6c389800d0ad21ce4378851b0e7a048c09080790da61b5402c829700f60c0423083a310c232245bc8aed078610142058f048137002c1d581a30aea0df41d6838101f24d9c18d9187013615a462d409b8136020409141118d3a325a04dc57f013602bc1288575020606a40888f6b055b15a464441038dae1b9436f86e90205044604d885d0a361a7410286db0dba112423f40f981f2044416a81850559116e02981c9038a22cc46f84130d8105960b28a0888731edc7538e7b04fe34b220ec4391d910b560888c85022203e40c582ad85860eaa000cddd1bb234040008de082230b0c1c080f906fa0ab408842b38a8a424a156c66b23d611b2088c0f90336068c1a740f9858603e4088819505aa3c72088c2b3074a002c07c81c526ce116c08882ad216a126c7a3825f08390ab607c81c50566116c08882d50d3e0ab2088c66b091e412c42a842102210ab61568cd8893703e4159819105aa3262247c11f005611b624d81fe88b70acc16a846d08b606dc7938a0a88db002c15983a526ce116c0db8f271e8e097c14c841c88b703e416a819108fd0ace07c8393056614d416a846d01f10ace1c080f907260b5415991a1236e11b2159c45b070203e41c982d50392071433484bf08da01448db82b318ba081a236c18f08fd116e1c080f90726063c16a81c90d82104423f441d9df2326c48c42d581f209a60e6856881f309a407c8f1c84d309a48c380f905a909a607c83ab001609a4027841d0ad2235c2b6441d81f213941d5800b01f20df41348f270eba002c9b38a0f11e60c6a134c66b070206bc28b85690b56418c13681e924e2009c11f87190ece1a24926826881f311b432c83ab0702123c07c9311111503e61d58381091e46dc23681ab0352002c2bf857506fa1a7c9b384ef063619ac64480f9083a116c48a849b8c26081a07ccaed00f2118407c80551e323c1c7598407159503e67178b471b7e393c7228d0f1be203e403a8407019a42fa247c46d075606a423fcde71d2a0c54765446d801615d42b4424181ce0902230c039006e39ba120c2412701116e0ee93d0888b179c7e044399bca0c5474944319b5a0604677442ba1da4ec410341bf844606fa196c32d147d109e389812a855b1ac46698c5f04321724156808b197502e605c8ee0882343b48db8c5c808b011420844178a6232ac22d441184f21f0a1facf27001d0f8648d8a4887af3c9c92a81ae87a71b4436b851887a33adc6c481771c110f0e0e087a7183a13a481743c1825e4bdc27f8ca727510e8e7148dbf062a38ca019c71f2795000e01a8033000604a46504349882e179c2f042dd85ba0d2203ec207040a009c03e80c486ef4c94247405b903e016a1b3c54b0a92021a1a8c61516dd0d265608e38864f2cec5e1430f80de01b419e42f183b2317216ec2dd02e605f46b142dd9bde05dc6b742cd943e0cac50642bb964a1fcc570412b824604848c3812a856f104c2694241849a11220f8c15125950296347936c81273e8c31883488017024c5268093014a002c0f88a490482296c38483df07c221b2120c3850d221c549ae934914c2297c0fac49d104502e676d85891c79024e00580a501262acc1c2901515e616c4165870b159e1b0c8364093814a002c04980b88137161c2b584cb1911024e1c281f1012607d47fb8829104e1ff44238815101a0adc38a934904822a34892809b164909067fb8fdb106220b48058829109e1ff42168679093a517c2348a9107ba0d9c2f6879f0bea18cc57341f581260e140f88f5d27ba10b47fb8829104e20b43fe87e92016460c0fa8a8d224a28e411a879e83eb4d7433981f481270e140f880931fee20a441387fd108e1fa440a880d2306090415bc2b705760e8c58f86430d5228f215dcb1b0c4e2c9215bc42d0cf21274411846907be2c7a120c71526920904592919b0856170a120c49d10462b8a049c38503e21e843878f5d26ba19cc2168ff71052209c3fe87e9230607d4049883f147107d680a849d08d20f7c56e41db9d1e4aec74540b9814a002c0f88385202a1c341658abf0b62203c55540a5814a2934052800b14924f4c53140a5801602e40528af915ee109c5598af915ee1a0c7a3815f085a)) (q (ReplayFast.packedGroup 6 0x19342da85b70daa1cd42d6873908421ddc1bd89d521a505e659d8327166605e45d242af8b0e15d401e429b825e0a5e36e86d525a64e2c39c417580ca0efc36e86d50b2a16642cd90a30e7211641188157052e05d4072843525d64b5c45985cb176231bc63c8b7b18c62d7c273846702c629b20bac5990daa1b7439c85950b3642040ba833524cd0a5e32b86eb073a0e5c1ad417597622d0c0ba8b7a852301c403584d484db15a41364283803e01b408e427781d2114404c426d83322f1c16181991861099e58489430bf22512131c259025d0946038806f0eb1092e18e90b0847f118c8eb849084773bc42c48ef484232f94189826283c304e40a18dc08367004c2fe419986de0002085c6e70216027a0c0c64d1fa60b0c8ef943882e309dc73f416b86fe48c20aecc1916662f0c0c08b6a825f24a45e7410981da3daa081c9811c39034e013801d004a08fc47440959d122f9c6eb40798d4601e404a8d74816b1064266409b88a2132a03dc45111b900ce1288170800702b42198449091a08ec02980308003000c0198000801722c40b580308003002c0018001084e01ec2a2800d04b60004005807b0a8a15a2000c001013600444ab80b503322e7205ac001000601ec081809b002216a44ab815b002a088c0d994308023004403d800116c2040c2ce89570b0e056c8d6833d041215b421e8bf501a60b145d98c23081a12a41578804802301ec005800116c2040c2ce809b12ae150c2c3815b09de04bc50892d7046208a421e8455016a0ea41b582bb17262e5c5b48199027a0be43cc87930f221ec43f287a30382035c06c8b570022396a05ac0010136002c03d8b610206150c0ad8a11046204bc4ab819f06fa0e3c125409b80f6042405a810904ce000403d815b0016000c19e822916c2040c2a19447116a46b418789570b3a1b045fa809b075206d44e18c6b09fe0aec0b58357194e0d542b686f703c20f9414d4109800201ec0ad800b00060cf41148b61020646b41878957021216a4108837b089e4eec37b815d03670e3c12d410980f6002c000800316c2040c2ce81b302b60c3ca2391ad067a133c11493bb0dee04240aec3a9078206d2084c00100f6056c19e82290016000c5b081030b3a46b42a19447116a06cc0af858706fa0e3c0cd8293264a0ddc89a83f310c200044ab8003001613bc552810907c231040ae41b3800201ec0018b6112ae06cc8d6837d071e1b04125cb93224a1a8a081c00100f6056c895833c80f70004001810300f63db43e9409b871e04aa03dc00b0206000c04d875d1e4e513403d409b8206002c001824b0e26026a125c1030eba040c133800b26ce000c0008f27218e054c0d885170a6e009419e8395070208c4136824b0d8223cc3204267800600040d981af071e0fd2081c00304ce16ac08185a684cf000c289421183660e3c5e340a9842202a2001c003034206740d1818b00023db400585750ad2096c1cd836b23d606fca184003801600041418575073a099c0014283801615d42e7826792ae000204dc09b0015098e18e8e7e84a30944a208df484a305cc0bf8cbc83d323141ad41e383c607a412c8eb883d31d4471a41e39c6a05f46c6407b8aea01ea0aece3f1d4637445d19410825f4b5ca22907f24e10446993812a81e321bc459873c80f330140bb8df4800304440e680790002002c0789255025e0e4412c936b27be05742a185471191057692a815d039a0e449b585ab05d612f42b6412f839a0e9c12d837d0256039c99382bd242616ac2a18016825704a41c440f18222073403c800102560e4463d80f0825704440e680790002002c1d3838100f61d745ce8103242616ac15e85431422078c464407b9e4e048c1eb91870256484c03d85168253312c66481811ae9044603c851281f3300c4d08cc881e309643ae409582e6359a03cc00b0aea000403c839f0316499c0014079801615d400085691ca601e41d3809524aa138c9ef409584b2316a03cc39103462f1202cc25f0e05000e2b48004800300040018033839a144a002cdaf1c4205dc77240038002065c0c881cd0fd500061d580f9001613bc02c80790b0e02540cd819f056649544c280010d5e001428b82c501e207043d187910006015459e87bd1b1a36ac18a8219006635fc1a48db281e3002c27780f900f2161c1d580950336067c02c82b324aa00040028517058a1abc4c285c5168e39446088e35069208640198e56800b0014000828300f1001603c80590b560eac04a819f000203c40059213000a23bc10486af033603e492a89850566161c1be84ef058a0aec0f4829117ea070459e83490f46099c30c400580b201e400585ab0a860eac04a819f000203c490986af033603e492a89850566161c1be84ef058a2a940848c230576070430e8bf50f520ffc4f68775000900061d580950336002c07c805900f249542c3837d075a0e049b384ef04a2098c000932706f612b422384bd05264ea407984e10222147c1f989851d6604bc06b81c10f461e440948de6825f30445eb8f7e82231c64088400187560df41d680950336016403c9255130a067c2c385ab0b52218409781c10f461e44000800b2426097c2778055052e0b542b642f996d21ef45f542d58b0e13bc22a80af11524ea447780f3041204a44888dd9080a3782000c079075602540cf858710c2) (ReplayFast.packedGroup 6 0x2494d8995132e0cac4cd4089845e002419e403b815a00ea010c02100af14c42b6403b801219342da86450b6e1afc311813e804300ec0104041801219342da86450b6e1afc3118c0e8077002432685b50c8a16dc12c86bf0c462f84592894124ad00862b68259087a04bc0a08587001201941df864d0b6a19142db86bf0c462f84592925701aa31640a38021009225445fc8c06804300242db85b50c9a191435f862317c2015c032803900ce201c2548c74801304cc0048041003e47c401d86eb0b6a079479c8021112d01060448009050205640f280ed083e021c09986450dba195c36a8041121e1cda044c28100121b7436a829701121dcc39b408982660a0414b803b0dba193437586450b6e1b5439b81530d7e0e942fa83051ede461c518929b070a26644c58ab101110a5e00483a10e66193432286b9007601941df85b517c2278c19a926111090a0636a86dd0e72079600483a10266195c32282c882671b7436a81e502661cda0f2c1e50846322c006800902b2167c2a941e594ba0022099c39d001304cc0f280090dd60a0418282550cae4fdc472428183ca00244728133233e3f4a131c065077e16d42db8885123900260048297191607942dd81330dd60a0418582550b6e493c32286d5001208b4399815b007601941df86dd0caa098c921845d008223bc14d426384c615ba14dc5b71f022292140c0090e6607948cf803b00ca0efc2da888513cd079609983ad066a04cc9308bf682a71b7432685b50c8a16dc36a86bf061e1cda09fcbe1027d04ce0998c8a827f01942da89c913c60f144d741338012003436e86d5026605544a08263027d00362a2800c827f154c211873682670024099859d0ad104ce14086dd0daa1cdc0048281084604cc03283bf0caa191412c845d027e01941df86550c8a096422e856a827f2394004803b00ca16d42a781e5118104ce0048281026619342da86450b6e0afc11586bf1e9504ce211864d0c8a1afc0a980570d6a04cc14085b3001200ec2db85b90b0e15142c8941517f6019401c8bd1185a2df409f8b4c8503098c2db85b900120034a0a873301aa00ec03283bf0b6a31647c0888513c1098e00482138b22324206ac065077e1b7437486e30b6a1b5411482f501a9002664580090ad1015e02b8bcb01b62efa004c0091f59082e032803917da1da441087ad17d22ffc99a8c7c8013002419d849500761b742da86450b6e1b5439a88d50bea1ddc11890d320c6130447388a51642228444d88990e120f7c21482aa83cb228c44f83c51131002636a86dd00121ce208cc57523550026157800880d32fbc1058c088013161c0348008814730f4621883b16e501a6851864d0b6a19142db81e5171e028c12a86bf00d2434a051c0a30b0e1bac185811883cb1c6c2c38bd500ca3fac640417580ca00e43b48c2f0f5a2dac5de8f351775054e0a98bdb04262f7209dcf0d027505060328405080e31b2097d2932529028e36e86d50e720e6c051400980ca3204203803b0e3601946408c75170200245a4411980761c6c0328039077e16d46408fcf17aa2fbc5c084070282265c44e89c500ae079481440a38daa1b7439c8735007619342da86450b6e1afc86983fb11262abc09782df05ee0bd40518065077e32047e78c7518362e040a080db057a0462097c6dd0daa1ce44ab86dd0daa1cd432686450d7e24b439c836500760e3c62c935d1ffa02243918065077e16dc7e787de80d3224c1fd803b0e3601941df8c811f9e31a45c08a85174100ee0348175000200ec19a86dd0c9a195c36a812f0e6e256c3bb804f21420e940cb87ee82eb01a4326817507421f3447241758c8a193435f8001066a04be01d829b0dba1bac2da85b70daa0c6c39b403b853601a401d800d12960a6c01d800d00d21b7436a812f13a21cda097c64d00d2191414d803b073e1afc00685b70b7250542dd8733249e2f847c08b1a80d30a6c097817505f205d40978069053600ec50792d3056505d6097829b02aa01a420f803b026700342a9412f80d204bc0ae82c5264e30fc5e7817d16f504be14d803b00d2107c0068175182e04bc12f8263182601942db85b9282a318c1fe8553029e496c02f813300ca00e423c869f05020bac3b642f9a5a605e214bc335230d01a600080690dba1b5487f406985f20a6c01d8065077e1954322806908ba0c04006856f052e2dd2180c29b05f20554211803b0aa501a614d815508461ccc01d86dd0c9a1bac2da86450b6e1b5418082830aa601a400686bf06370c14187c22b1e950c068c3829a85f30a6c399864d0dd616d432285b70002251c1848f4b057e1afa175c2bd02a50b561a5904685673d845e742af866a255a14dc6dd227a00020bac03b0ad1054e5ed8c0c807700ec648413b979a04ec5c3411b8092011c5c5403b82ea0abc08d8591053600ea08dc6dd0daa1ce4159815305aa44f408d42b38dba1b54157817500ca0efc374864502ba04bc5968593082e15b2157c2af05660bac8c392d327110bae159829705a90ace159859119150ace15982d58cae0abc37583610daa1b7439c838f06c50ace36a86dd0e720abc32b86eb05d60d6c1ca817505660bac04b92810dba1b5439a86eb05aa3ce48ef42eb86d60aba16ac64d0cae191435f8b1710fd0b16394927d174a05dc5b542bd842608345ec42b38dba)))) (q (q (q (ReplayFast.packedGroup 6 0xbd4759852101010bfe01483b916890be6042820907e20ebc589410d821a4ea217aceb50b2a3aca03dc47521990026940891300f619ac00442f381ea4724172887a85d703fc04b910b02d90b2611888b2839f19ec2ff863d0bbd071e3498fc902823f0ca37413986ea1c1c9a340ab8a8a1c4c055904d0dae2c7439e81390d82131c26486508273071c2a280ab0e7a08b4389904d0dae2c7419d808111ce04e20e3c54501561cf41d0854501561b042cd81ce815715d4164861f0c4218442a281c7015616ac39f88e6859315142ba829a839f0a6c0e742c5918e03ca09cc73d074216b206dc4ff09fa137c27084fb0dca1524389854b0f2a151427784650912197421985c70aca3c447598f0b1e0e379c22b840901b61a0401c87ed0fe240ec162820900ce04d409c8daf1d960cdc9ba42c58a9615240268a1106ce33c406f8b1124fd016e02d8a06857f09e402b42bd8846261c04342b39a460c5468042af94e62c12155c54500e50a8e04085a6851f0884147429d91e617ba120c25d04810a6e027909c852f4d9c121428985be0002052c19900d1022624e922e80d30a2409781c900d20b0c3458583063e5094a1c40698512065c052808900d2062c097856b02c63852044c0010512065c052866b0586442414b818b226206540dc812f065a2a0c54982d50d0a1d3424a80890ad614ea14bc0010512065c19a89b4851f46dc4844289825e09b2069c33501a5051e2c88080826325c44c98373135104463358146815712dc81f4083822201e2040c0f30b2602ac29280f301560a2438e85932202161c9eb838526ce15dc01e808301c64c8c9f68025010204c2041c587007a164c06181b50103020c040814d0c563de44fb409d813a4c8a144c5930f7509ee38487d481a70b0c85940b3872a0e6c1ad40ab816603cc2c9856d087a114472a8f1b19e6051405540b381e6164c24a856d095a114408785870002049c8ab842f04f610b434180d30f064a1c28b81af03620f74059837108d21d3c3fc86c7219d034e217827b0d0610b40af860710521ff423483dd0a2e4a1c3e940098012034a13bc00904ed042e004810a8007002400141b3801206ca120c009048107c600481f085030024151426780120bca131c0090d7909660048abc84a70024147409f8012027a128c00912f508be004944280c70024031409980120262109c0091945082e00487ca83d300243d741e5801211ca0e0c00905110436004810c8303002417f417980124c0a0bac0091f05041e004810682bb00248c6415380123dea0a3c0091eed0506004865e82770024377413386620ccc47340f381e604ec2d589f90af215d4099413f8bea1d1209dc12f0b5504ce4e993d3137904be2c38575024d046e1b487b482333e2c7fb400b848a002a087d477000103ce2bd85aa81ab161c09340bf8db21e6a05ec1370381028e4df846c811326fc2154069867e0d2a032c2b501790086041802080231524008405f828a199a02ec37d18c1015e06589f4807700dc2df4021810a27a2008c3d310710026645801100421ba436e805f0b3e002403891d5123e062c02e81990002065c9c48c4718ae23d41a18bb680430044010803b00ad017e0088b21001209440298051009e16dc6408ba11f022c3c634405780120944029804f0dba1ba42da85b7123e15643f18939125e24c42fc8c8e80770174008801d00764a0402b405d915a004202bc01100da01ac03780710cae1bac0cc817903d2005a01dc02100120044128807100ca066402e928b00ae00ea02ec00904a2014c02785b50b6e2c84684892b04ce3082010c009002209440298051009e1b7437485b70042247c02e859d0fc626da02ec01100421ba436e891f00da01c400485570b550086004801104a2014c02880710b22164c286805d17c2017c1318c95188e095401089e480bf164c004801104a21644038850d00ba2f84029805104a6098a02ecb2100120944029804f0b6a16dc499895312be0a74610404181de010202bc6eb0002057412a830a8083107c415403b807630c4162403b8012193432286bb24d100462b480110b263242008c213183e0042010cbd502fe2d22008c057002216ac08c8011004205042c380090dba193437586e30b6a19142db86d500be04ec01d825500820c141c3811b00ba1ae492b81230106082c27790ad017e308202ec009173e020c0914041804200443b780090c9a191402086b924d22f546238173176d010601080110076255c16f85b50b76095409d805f0cae050400485b70c462204034403b8cae191493b80408023008400886eb171e0b1401d825506160174032c0090c9a19142f2405d8b6a00242db81810c4500ee00480650c9a16d432285b70d7e188c4f28be118fa2dfc27389c88023008401d84dd01e6161c02e82550112193432286b90dd60954185805f025e050400482b11f722144008811b02ea028a044c6eb0616017c09781410012195c2da85b70b76188c0448881253601a202ec00900ca0efc32685b50c8a16dc35f80410c462f8406a926105be01747e780090b6a16dc56b405d801216dc2da864d0c8a1afc3118c4318fa2f4c639805d16fd035604b80090cae1bac185944710fd00ee01086570dd60b141b0810f0012193437586450076095418580d50bca02260048b9f0106022206ac6eb0616) (ReplayFast.packedGroup 6 0x3b5c0ea93350f5607ea162c0d901963b9476e92831a79094e75c8c49041e086410e8e811d463ba4129802d23810af616b830485570cc455383048543107c2d18a6e853747141f6424b9546154a0eec3b32592113494b85e703ba11bc0a041cf845a1064077803e838f107c8dc406d844201b20bad367038d018603089f9137a0a6c4e6906d105210a433c87fd08d6213c26c82c70d8a092a030c43d0ada0a6c21e869f054201844fb870f139a1d044de829b055619e4331843d0d3e3c443e3817527e60efc1ed93150de21fdc39a8863245101864de871b139a073c3b08060839f27340e7857300e63c6429389d2839f0a6c85e91011322198c0e789ee8543132c788429b893226f2148c24108f6026a0e3c0730af607340e385a680170d7400542838b420202139c00113f109ae2ba82a284b317bc1aa83e28497198c2218fe304e64e32123c98f08421f3211cc49d2022518a0e3c1cd26ce01cc04041ad866a0dac1698f3906da4e249a892d3235e4524069876a8237444c0004031835a00c44fc85730a3900c60188347035900c60e386fb139a14844f9811b0ae200544f785ff00621c8437e887506324e7a08dc1c70df606b43a18521137a5004444880d0e4a1c8419185ff13de1c64031811b0e0226720d6c1ad038f15144fb41ad939a0cac4d3401587de0052001c0030579060e00182c482db000c4224133800604ca005c00300150106001804082bf000c55c415d80060d4209dc00306cd041e00188de81f7000c15040db80061312043c00304b101c6001895a80df000c5ae406d80062132035c00301f5019e001824680a7000c1e740518006130a027c0031055013600188d28087000c46540238006232200fc003086d00760018086802f1944001c04d00a6057c001848b121a000c0af80da8007000c0cb88ad0002057c0218051009e01c400b8973003a0cd41d090d102760bd45f5824b0305007603385690039005e456806d0086005c4bb813911d9005e03682d1115a00040338003066a065c03680170122262447a806b0cee0d5a00ec003032e013c64c400380da000c0d181c68007013c02681ad115a005c033809102be014400f800307220e5403c826b18224abc0b98102800722b400b8067003a0134000815f00a6161435b801f00460dbc03c8033178e0eb493c82fb264a000a00ec06d003e00741c28a4480db22b4429800080d7057c0218051009e25d4486849d16b5019e09788ac802f005c0e6804d002e15d402781af02da4daa00bc8ad0332019c08388ad00da01ac03780710506005c03c413b808625d2083c10705a613da083c0011159019e11c819702be01340298cad009a019c0af8053121a041c0ae831d027508e6456806d00d60004037807104720624885801684730a6c03688ad000201c49208397072608e42ad41c780da01ac026804f00de01c400b81ac82bf057c0e388ad025e07349b5415f808625d403580710086134c19780c1131219dc47a82910866071c029804d06ae3d34920815f0d590d5e456857f0b8224fa197c36b008601ac03884d3038e0d5c456832f01050d5e4568053009a00048828b3510ad0cbe0e3806d003e442c08f40838106096a0e3c1c702db007c00e837d02d9071e197804300a60074026807106ae330c9908397032e10cc1cc83930926071c9408a1286af0cbc4568053009e161c2cd85a30a2e049a197c8ad000222b41b78bc7115a0dbc00e928100650a162cc859f1e3908e6389891f05061bb418341c780a2013c23f40db80a6013455240438086043c456404391ea22b40b182c30472036c46180530fea25a447a88950d3e22b40288043009a013c000836f066a034c1d28189038e509c6fe8db51a0637e43058dfa81b708e446188f5065e0a141b989890182036c486432f870a0b461428988857304dc31642959b8e3a2c2788e90850b23d43eb897e847308e415a868f214109ae028804f1ba2089674083151d71071e46181f912d1036e06d88c300a601444b9931912d224fc1ef82b882bb01340338053009e4fbc6ee413b9de2119c7764107809a019c02980511d16119c74740db80a20134a0540318df6487c2ec401586ae036ca29814f22da4d0438c8693277a45b42118fc9044a036ca29814f010e18443968285267a12c400a8f3723f6128c197843b020e057409d803105b20b4206dd16d08463f2411287190d264ef40e39341010e003406d80ef002a03a456f932904d5071e27f81c722a615520e3d085038e441c2aa41c78dca1b5c8b68fc90d264e944a684330cda124c0a08295038d036e36b80db09150d5e8b684231f92089438c8693277a151c4aa88ea8277004c46d813a850b0fbc2f84125859e0dcc11a867b285217fc2ef81f902be1f3c42581250eca0a140db435583ae11c21a5c3f723b61cd21a4c595028d08ee11d8e42867f223c4c84337882a1644280432787960452033c8ad066e34f40338d1102fa0a0c67e406780ce34d40288d23009e34041cb8326866f019c69a80511a46013c680838f064f0c746a1406780a2013c159403b8b0e0ec401c804b042e019c3f887e10792128424b803b25c21c6c2778550863f178c24191da80b7102c04884ef00b50c6e3c487a5167d0c3e000899085eb0bd42b48eb28603004c11488910de20cf217aceb305ea3ac42c88eb485eb)) (q (ReplayFast.packedGroup 6 0xdc6e8802d1b2a03d409a8047080213c4773804501ba017c076803b1daa01b4048843d051208fa048c069099501b601f8ee3006e37442788401005a365407a81350a7a47cc193843d0c0a5094774405f805a365401b8dd101062caa022c03f005a4f9c772844b0add010601c8d3d007e3b8c01b8dd1005a36542328045008202dc76b4045807e3b8c2008ed7008311d4773403980723b9a01dc419008900e6002803f00763b5c0208038808b082402681570039010601f8ee3006e374427880e308fa06542c3803f005a365401b8dd101063b9459593e7089602d201dc0050b0e00fc0168d95006e3744242803b0082065479280e308261334772844b27ce2caa020c03b090a161c01f8ee3006e37440168d9501ea04d4277852325563b5408a878b0fce00e40718413103a13341d7843d040100ee01f803b007306547924005805a010402f8ee7007200140ca81a100f100ee01680830342166c2098008807300fc77180371ba213c476b8ee709de102c203803a800b00b46ca80371ba204d402f80391a7a0104277803f1dce01b40228eb905e639a477184f11dae00d40238c4901220d242cd800502f6039497582550ce2093c17a88771eea086418a90cd20523a0417f937b02a64ffa036c02d04b6051c0484045807e3b8c01b8dd100be13c476b8ee709de01040168d95026a00d40ab80910692166c0bd8edd01ca0e5c1648ed307423ba417a86a50436011202fc041007e3b8c01b8dd1005a365407a805f093e010402f803f1dc600dc6e8802d1b2a03d4772853f00da075a02fc03f1dc600b42058407081e100476e8ed51dd23b5c041815f1d7200dc6e88c49062a077474040419dca01044b689dc808300fc07e403b80763b7201cc03f1dc600dc6e884f11dae13bc01693e70a4e00e402f8b08807300e4773403f806e37440168d9501ea04d462283210b0e02a471f803f008202f495681bd0f461e943c887890f7a044c27784d705960c949168eb90f8a4bb417482171dd102f619080a9005a096c036c3491dcd010619080a91c7e00fc2c380371ba200b46ca8135006a011c02080831dba01b481787a70179010619080a91c7e00fc2c380371ba200b46ca8135006a011c617806d00823b72036c321015238fc01f8587006e37440168d95026a0ffc20684051dae3ba476a83b3024606f43d187910f7a13bc0364123815200b41c4928d04b5037601a92911fe200043c592fa8013384c0168d951892002400240d98636045206bcee91eb23a02054cee5011b167c2b44063832a3b9a016cee7005a018c190407b82a2167c05440638b2a3b9201dc07b1da900b6773802d00730d24772402d80c6384c01d80391dc63b9c71f80371ba2312477289dd1e4a283c670808d09de13c412c8ed7257611d4209871107e2084c39c802d00260482046c5bd0f2640ec2ea843d0acd018e773938b03460e9a01dcee7025e0c8201ccee71c7e00dc6e880471892055401d8123023a4b4c0318ee505be00b401280330a0632942c88337251a4a042a88ee908063b5438d817900ae00e43e88eb880773b9c01d85911dc900ee4ee8ee51c7e015c0aa8ee7006e374409b804718920cdc76b80d70aa618ec2a881c707f6108c76a8edd1dd200e401d8e69011a501c75c40d79dce312428180628153092c031408d82f24652036c0371ba24bb47ac8224807f036401f8edc80bf43347b287bf2352352c2e8405781a20b1467040418b3a3b9201fc0d701a2032c01f8ea319c234f425680dc807f312406b80d101963a8c6708d3d25ae49c42238453038100de01b8ee6801300246004037832238fc0ea803700be01047718f2500da06740d48e131da6069c0a28d3d011e0afc751822d01de00fc02b827104fe4ce4740406d83520e9a020c1a7033a384c71f81d51a7a023c0548ed7011a365409e806d03523b4c15f8ea300823b7423385fa80db02a476b819d1c2634f40a781d500da06a476940a9829e017c2c38037082a154a02fc0371c7e07ac0ea80a91dae0674709805f034e34f40a1813d0395050e0de87a30ef6464c232893c815302a475c805f033a384c0468d951c7e04f401a814f009607ac0ea93b7037a41bc3d187a70ef62a1c9608ee91dba108c11583ff257e00744d68d3d01c23a8a054c05f033a384c0468d951c7e04f401a814f006e07ac0ea81bd0f461ea43bd92c125da3b7477492bf038602a410d8d3d04123a047518a33051a4ce2046c037235501b60478e3f1d72050c2fd8057057e119c13f8ea31dba01b4740405f83aa03f2026ceb9042a094c7344037809a00dc6ca80351c7e07ac09681e4809b01342828ee30a1e3b5c2008e3f028a13bc0f581d5033a06a40d3857f0aea384c7698d3d00be3b940478f2501360afc1618ea2809b053401b8d950a0a3b8c2878ed70802012c71f814509de07ac0ea819d0352069c2ba8e131da634f4046805f01ee0afc7928ea3039e013476a93e71dd20c9c49a86050a7903f6772808113b900de07e850b0a22312471f81eb006e06040a44037989200dc73482671e4d07ae06581a71a7905260a481e59d721414771850f1dae10040258e3f028a13bc0ea857500be26b47928ea3009a3fcc10e8ee883ab4a1c0ce8078839746ac6ca40dd81ba312412a824d04ba39a40f29271076a09c415a828d1dd2072c0f58e811daa) (ReplayFast.packedGroup 6 0x140e680070022013402c91b70a0e29a4132932512120c149068303057a07f400a898f010a1b9c376851904fa330c03d80ad1e2238840b1896a80b30014020826908fd013601d8041008a0e040cb8193000e0bd44c8804d212d0046002803b0022010402283810326001c17a8001016a264402689f7065205c4004404d80760104022838106fa065c0089367039a001c0e491b704ca4c9420882f1131e081c0ff8647273202146618c868083004401d8007038a07241cb8041009a00047b980ba809b4d9c88584a5009a10e4196404d81b206fa020c1cd0ad20a7a008c03b000a07240208193032a0114008801680831c4c01d802d000a07340e281c9009a0e5c0cb8011007e15a423f89ed043e0bf402080b4809b1c4c01d802d039a001c0e281c9008a0cd419c8001016a04ec05d80ab0ad201066468e7303e20b9c6d7403b839a0e4c1ce88ba800b00140c6818f000e035c14c8041030a064405f899100024e2401d8045066a4eac196403b81ae0644020839d007500160c6818f000e035c14c80410322071400280bf1322000402691ab06160e741844005831a063c00380d7053201040c28191235602fc4c8800127122834075800513b2381412f83431d4100164c891ab00b2283400283431c450016066800481d7341c64e834304be34e206bc0d706de064406b839d016a3c9c0758f63193503ae003818d031e064402080d7073a3c9c075869522cd03ae05a8001236e2644075827907d503ae6988cf905ca345206ec64f2745035e06b818f000e072406c81ff0446011206cd1b705e2099206bc18d031e1292020c18f0081035624a8382819f05fc72a40c986660cc400e40bf93b6347c13a8d28817b0a8c479824280df1734037911681770a6421c8990816f086c1068e98816b00044ce408d9cce398c1738eb6810f02dc11e8087011a02d407292d525d60df4122910b008a22441a68016816b0d7c1b08397017d02367a380b701ca08f496a80b502ae0e5c114910b0679021e11e84f5011a02dc7a382d305b20b6c072823d06b24bac0c392d5010e12947c680010a76264205bc23d17fa15b478e40b586fa0112055c30d03b20c047b18d4b0be102a617590d8812b02ac06a401587de00549984091839a020203ac36b008901864d8806113e501b6387823680970dbc19a804505860eb40c78013117209c403881970e7a1cdc4e383d50e2201ec283841c8093012c0248e8a80c70b54581405f800e116a02bc38b00ad01761a48568809b1b9c0d940478b3a0a0a022c3a5000e0e9a01fc13b01e1008626c85f280130acc69a4007873e0e841cc800700420004158828f250e002201dcecd06223a5a010c007073e0e841cc8021030a43640238008804300840038151073e017401d83a107320ac4098828f008900ee003815107420e64793811f001200ac01f4021873240540038151073e0e849d591ab001208841018b711ec600ac5e4400984220252003c021073e0e841cc80090076001c1088185009a05dc70083111c1501361cc83a10076001c10881851e8a013202bd11f031645d2026c03b056226441b989a6800f00ec1cf83991f12013402b835b000e0ac4098405783be00fa026c39f07420004023c2b1051d00ee1cc803b03163be201dc04700420e7c00483a107323af417181cd0076385c07b86870f0e1dec3ce80571bae0c5c4f884ef000e3be400481951a86023c0b383450099001e1cc90150562001a026c1f7054a161423280bb04e23e44026405787320102026c28f133d011e1d08399008b0254020c1911df100fe15889be8043008402283a106223632010cd7f007e0e7c1d08399004201046cd402181d6052c5a5822103220004147830714b21b9c37086ed03660f9c0108514808301041cf8009007e06146b38343074236341cc8f8906be0c0c6bd82e1132901161cc8d9a80830ac48db403f8732366c6ae83a1119900ee70b81771b3500e60cc829f178d00de36d86e50a3100360069142806b108c4f6402d800a002402b8e3e8013001462480631a7a033c06480cd1dba33847518ee70b363b9412086b30521001601a8eb9000a00fc77180410a4600247738f25007234f401b8dd1005a365407a83a105ea062c0cb80751c263b4c3cb808f04f24ff201ac02d007e01049f380051dc6148c0048edd081600dc6e88d9501ea04d401a80470646013401d875e808300dc6e8802d1b2a03d409a8041007e3b8c01b8dd1008a13c476b84ef00123b74773840b005a365409a8035008e31243c58ff100be3ae4179820f043208747348e811d463ba40ec85e7088a0c7c12b8f23050e050202fc0371ba2011c0168d95006a04d401f8ee300123b74205878b1fe201142788ed709de001479283a105ea086c10680d6808b00fc77180371ba200b46ca80f5008a00ec3c34045806e37440168d95026a03d4020c1150512045a01dc79100e9002677380050b0e00dc6e8802d1b2a03d409a8045001238fc04180d8801300142c38041008a00ec76b8413007e3b8c01b8dd1005a365407a8135008e31240768109099a19a421e800909de14a486683f12576120476a83af0d120be458983c7028200743f081570f1e3ae408b821920de09247514009800a161c02280371ba200b46ca8b2b000a161c01d8ed70826062c004403b808200142c3803f1dc6))) (q (q (ReplayFast.packedGroup 6 0x6a00ac007006e161c0d181270546151c2a18014806f0e441ca8007006e04ac12a8303000101060678cf2806f00dc0118391005a0e541c080010346066c1478f1d000e4b4c05e932719e605fc605403781fe0b0c1c88395000e4b4c02080ef06fa028400081a3033600dc28b918b056e0c1423b822e80834b4c00081a322860a72011c391005a0e540038e350046078c765817302fe382c66d819f03364c9c9698bf1145a3b0c0798b5500b63b1a011c3950046068c7664023872a01040118dce80830e54705837d000e38d409b8041035634d406581bb0f461e4403d85bc80830e54766402383523b3200dc01b0cca001c0178569003619940038041004602040248077275201e2024c0070036161c332928725a64abc15e83950136049a020c665005f096c4a78c4d178d008e0958033005a4a1c9c592d300ba11041828081231603d200dc77d0f1a0af41ca88568033008c00c811301260d0438790e5229a4054445801b03f23a44744852d0a4613c41b98dc7235606740c881a71afe38047158d2302de023a00dc0230e1e439480a888b005e0064089809306824534024804100461c3c8729015111600bc00c811301260d043a986970ca6453495d92b31eca476c1a584390cde1cf400d86d9000e02cc2fb823b06e629c2024c49d03f2076a017c0230032044c049870f21ca4054445802f0a4607e4748402f80461c3c87290151116006404987530d2e41c4017804107be2aa2020c1f91d1500be011870f21ca4054445811301260d043a986970ca6453483892bb2566476c1a584390e7a1b6400380b304760dcc53c40238682005c011870f21ca0ce439987530d2e00640129015040a0fdc0634023808a03dc1d540198682006480a907100e62c6a00cc02f01260d0438790e5229a40543a0801900460bd44458439032a0eac3978041050209d408a40418e5e0a04445829480471c3c08987530d2e00942f5800700810066036873d0e1e1cd4017901512c6044c04983410ea643948a6907106760ce4445804900320bd421c80b70046007406f80e3047609d47488e8f0b1238aa011c8b70e1e1cd4009873d07f6000402b81a721be23ec15c94688033004c36c8653202a001c07b80b31516008c00c8c8900ca255c041401981ee00b436c86530166001c34b804d003218a40948064809b01fc026823b084a0d0c2678102805f044c04983410e1e1d4c34b90e5229a405495d92b307f2476c017873d26e610e4003805d1911044e012829681270d0438787530d2e439480a8025022601cc0498a27142e04642fa85f700da2892049c341022601cc38790e5202a045c51a80930bea17dc0368a2e8127127413d809310f9045e38790e50ea61a5c50d4115a1823bb2089c70f21ca41c451c40d7801a035a084c3bd0bd103f600880dc81f73b3c6cc81771c2903de07b836f01f5031e2b480c681f7000405a82cb06ca0dac158833f134d03de07b836f04e503de9b3836b03320372043c011002d01d61be8007010e062c7a24017800603741be801700e9000e1428551000200d40e48003002e00041b7804481db2a9407b4003802e05641c98003138d005e0e68159002e03b420f801d0672005c20f826e802f004400b855081ef10e40b24017872e072400b80f1073a037420d835d048a002c01480f70ad602c421f89b081ef007c2b4920080af03c41ce805701b903d61f485ee81e30cd400040eb8fba0d4a04dc5750361023e047809a8083010464440dd80f6274a00ac001000e0e441ca8015279a04aa03dc07b00ca27e203dc0dd01ea01ec4f392c50b9a07cc078899080f7269c07589f30e4e22244e685af00f503d64d380eb13e61c9c4448815059e0374382899d09b6249c4f389cd274243d44f740f18d5627ba075c04b01bb1994032c0c1137a0e1401289dd202a27bc03289f3093a1fec29189cc80cb03044de8385202a27bc1ef867f004a277402589f70a56136c3fd8625102e125409f89b08097012c161838128a2019407d404b934e2644025899d27ba03664fc83750aba2732055c71102ba1cda018c03104d502761c2802480fb28f403e811b01822a445628385004a2c2404e81b904710276152800106de0e141d4407d800251dc33d8b29152208d40b18870804b1c742c387c10af61d540b5803d106a40542bb8175039a0a8c012859d07ee26444f581f913762a9403e8e96804b0a8c2d480250156030a012c09d264606c401292f681ab0ea40c3843881770dfc8b54035806a07447a74035839a00d406c815101aa15443a080ba81ab035400380d90aa203ac3a18c930ad2065406e8131189d03ae01a80d902a202ee022833502f2047a01ac0d901aa0e742898569054206540c58007017600d417a8d511dee3c7c7108ecb12ca08742e440d9832e144a06ac1cd000200142b480d5072e0e0406c40d581aa01140e68001066a154206cc47f236e035415e91f081af0cd402240d5839a15a406a80050726326206ac2f700010326211815b003902fe1678a8c8113148c04440b99ab605dc6db403582b200d2046c08d18c902b6a3c8b1e8157053c0da409b81ee419c08a4085844e46ea03dc4d702d101660648044809b011c04d40418b0e15a201dc0b905ba03540be81771be50056969811d250e0b5c0d782ab1465004601d8041008a0e041be81970312) (ReplayFast.packedGroup 6 0x1cf2005c00b025e002c2c381270036002c00692130002004c8d7811d0202073400f81af0a8601d41558a110065006e94380138016073401b800b021e02d42c3803d002602042a1856d001a484c05781ef0039004e006800b0b520a142d2400d8016161c093800b025e0034151841f0002004c02385470036011496993df04b6097c04b837b23860a6c017802903da242c0288293021a4ea402189470c9e04141ec40458b162e72017c41f25a64f7c12d91c30089006e005812f001a0a8c0238509003600ba022c0e9116a0c22017c00b025e008e01c81ae8037002c097800d0546011c969807504b500360e6800b80460034044802301820034011800b0bde006c24e801503724d9c11c802e8037008c005800d003500be4118a7e8047005400680010a2606640c58197032206542f7805905ea00440e481c5010e00bc1fd8073008a0c8c02a9131094a01bc031832d1c2e3bd40118dd7054e0aa40b085390a5624ec9ec4073894a01f202cc007002900d603a8bfc805f072402c402395121e04549401b804629d200ac56900520664017400d80ea0034078801a801b03c40068073250e000400881c9032e0e0401a8015014901ce0788044801b000419a801b0002004c016800d031615a49898f390dce1b840868430801b0004009856900e60e5c18386e100220032039c02d01f6000419a800507a20c4c05c404b81060ab201fc1c90032065c01f8058806f01d40954021803601fc86a4009801200a40254009806e4d9c0398021001202d2010c07313f21c1c7d581ad133a0b2c01089cc80e700a4332403780520372012c0b50216027c07f83068047002c0118073004a008c2f7808900160bbc0fa832b1555009601285870af600f401b82a28047022485d931f0b02002c1c28023024a0b32044c00b01324c7c044803d13ed02260608ac5263e2bdc0448ae2813302745848b1f0cea030456280990cc22c5405590bb01762b8c51e849d085a25f44bc906d245e14bc29988291fb61ff4427883108d618bc2c780cd00fa2cda05dc00b0bea173405a40ab893a2c7c57b83e90ff502660608ac5163e002c5488099147a1a641c690bb04662bda04ccb1f0cea16c411a84d115c500de1bf80fc805351dc000800b00ea0df401b802880eb0dbc1b580b480db0134051836f00ea006c03680ab013203ca05ac001016a03744d3936701b1012e06e936700961992052c88b069d002600880088033029400c404b8096006204ac095003102de12380188167044400c40ad81a60062055c133003101a60348018814f240400c40a385860062050c2770031026e1368018813312bc00c40938146006202fc05f0031023e8bc8018811b20d400c408ba7ee0062042c0db003101fe1ea8018805700ac00c407180e2006203dc60d003101de04c801880cf019c00c4075a4120062036cb65003101ae22f801880cb082c00c4061a65a006202ec8590031016e843801880af41fc00c4053a16a0062027c68b003101363358018809319a400c403f897e006200bc6bf0031002e0b58f510016444c187400b84e2444c1bf80bb06d640547a28fa5000203541b5800a801b0e5c00b873880130034004403786d601d2018c231019100ae3348262805300c41d4400981ae002461a401b80360eb200cc9f3005200ac59380190afa2b0c38b8001217605b451c8a8d267e08d4075402b805227cc00c8139151a00041b4912d00d6141c51c9129163500a64f9837d070a2a3409c8b26803f07341354019803200a40158b2700320e2c01280c1158605ac57a801f06d20bb40f4835d055e0eec4d18b1a8057006457a802b14720de43a58fbd13e6000447e938880570064014d12d003f00044f9401980322c9c57a8a8d06ea02fc40089f280332bd41c280190575002e0048031004a15a4004803706ba002c12282c300620304012803f003e00a408486ed221900a60048037048a0d7401f801f001600a4018816b004a0a5c003805324020f341db81e900562674024823d06b60214046804f1911012600480e711fe476443c403f806203041618060806f00c400493ab01b900c61588007006e00c42b48991006e002477b813100123bdc00382450016248c0148e9504fe35440708cb7018900de00d8009000e03743a18245006e0ac48b589230db21b841409430806f001c2b4808102b6011c0a38009045a030c070818328ee1502015c00928ee5072011c0ad15b9006e0048044802b004c8a481550155002600d8009044e00541c2839506fa06a416080dd025a00fc33240098092006c12a82b1000e008c00a8395005603e401b82550bba015c3d2903b014e022c8db80088057006c12a804d00b60344015405b8036001c1ca8036809b067c024801b04aa0ac400a8023072a001c01b804d00af0c548db8cce809b17743d2903b23d20c548db8e008093006c12a80070046078400a8dc1196a03440dd87a52076029c8f4808b1b72067c6804037949e3042015c1ab19e5006e01581a31cea006c01b402b8036008c1c8802d072a001c02480371b860c5472c943d005602d417181211af500de0118391006e00b2024c01500460e4400381a51e4e01246fa8e271aea079c36481d30515012601680371bee34644908d7a806f0b8405a401580020e4400380150066095400dc391072a0c14373838504a2)) (q (ReplayFast.packedGroup 4 0x28c010804a800700040c3800b0316003402d8049016a00440018007031202340e280a300a601d4884800f015207bc0ff808500be03b2007c0750016003402480a3000200d4509865b002e03fc04f400d801602d4051800125d6013403a805d011e284c32d801705f60092003c3350019001600a800b01360104016400180160014000800700da07340024007800a002c04a40058032002c00780750116000400380690ad60012003c00b000e07bc00c81c5010a01ec007801300ca15a400e8f1c80271d0c05a864f0032001c00581ef00250066003807500f1003e00c800f0cba194c00580b3015a02d200cc0070cba194c00580b3002d003e00580a30cba194c32d8007005201d405a801700ce2f1c007809b0bde0284130856b007601840578030802f02d40f7800b0ca6004e05b8106800f001c00980910026001c2cf8015801602540368000802715a4003c013002a006c00380111e3a00642c2800701ca002c3a0804f002e01dc325802a8033002c02b8018800b0014072800b25ae02c40db804d00ea1ffc0138397012611fa00dc1cd002b005409792870045004e62d81cd00263c74005806b0036007600885848037002c0248017801606640278007000200fc00b401398b600440098039235606dc1c98be28027002c00c400d80e2) (ReplayFast.packedGroup 1 0x9021e01d40018001002a001a000c0030002313400240078016000c05a80a70bde))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26615 : (runProg 6 (evenMask 217) (s26615,get4 s26615 0) p26615).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3895 := (m.poolC true [13] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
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
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h27 h45 h46 h47 h58 h62 h64 h78 h79 h86 h91 h96 h106 h109 h126 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s26615 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3691,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z966,Z5202,Z966,Z966⟩,⟨(R u4 Z1827 4),(R Z6434 u46 46),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2673,(R (R Z7331 u64 64) u128 128),Z2673,Z2673⟩⟩,⟨⟨(R u68 Z171 68),Z3875,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1151,Z5568,Z1151,Z1151⟩,⟨Z2014,(R (R Z6686 u64 64) u128 128),Z2014,Z2014⟩,⟨(R u53 Z2819 53),(R (R Z7596 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4508 u62 62) u126 126),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1334,(R (R Z5845 u62 62) u126 126),Z1334,Z1334⟩,⟨Z2220,(R (R Z6916 u64 64) u128 128),Z2220,Z2220⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7802 u64 64) u128 128),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z669,Z4726,Z669,Z669⟩,⟨(R u96 (R u79 Z1587 79) 96),(R (R Z6166 u64 64) u128 128),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨(R u79 Z2446 79),(R Z7114 u46 46),(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3729,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1002 68),(R (R Z5283 u62 62) u126 126),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1863 68),Z6498,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2710,(R (R (R Z7394 u46 46) u64 64) u128 128),Z2710,Z2710⟩⟩,⟨⟨(R u65 Z219 65),(R Z4016 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1180,(R (R Z5700 u62 62) u126 126),Z1180,Z1180⟩,⟨Z2044,Z6731,Z2044,Z2044⟩,⟨Z2871,(R Z7649 u47 47),Z2871,Z2871⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R (R Z4582 u62 62) u106 106) u126 126),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u27 Z1367 27),Z5867,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2242,Z6969,Z2242,Z2242⟩,⟨(R (R Z3073 u58 58) u64 64),(R (R (R Z7852 u47 47) u64 64) u128 128),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4816 u78 78) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u96 Z1649 96),(R (R Z6230 u64 64) u128 128),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2495,(R (R Z7157 u64 64) u128 128),Z2495,Z2495⟩,Z3454⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3784,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1062 117),Z5331,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1945 u46 46),(R Z6558 u47 47),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z7457 u46 46),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u79 Z322 79),(R (R Z4246 u62 62) u126 126),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u96 (R u86 Z1222 86) 96),Z5746,(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨Z2070,Z6783,Z2070,Z2070⟩,⟨(R Z2910 u128 128),(R Z7719 u46 46),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u4 Z561 4),Z4620,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1449,Z6010,Z1449,Z1449⟩,⟨Z2268,Z7007,Z2268,Z2268⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4859 u78 78) u106 106),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1720,Z6306,Z1720,Z1720⟩,⟨(R Z2581 u58 58),(R (R Z7201 u64 64) u128 128),(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3548⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3830,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u86 Z1121 86),(R (R Z5415 u62 62) u126 126),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z1975,Z6634,Z1975,Z1975⟩,⟨(R u53 Z2754 53),(R (R Z7511 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4306 u62 62) u126 126),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1299,(R (R (R Z5784 u62 62) u106 106) u126 126),Z1299,Z1299⟩,⟨(R u121 Z2125 121),(R (R Z6847 u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2938 121),(R Z7760 u47 47),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z605,Z4698,Z605,Z605⟩,⟨Z1498,Z6094,Z1498,Z1498⟩,⟨(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),Z7058,(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61)⟩,Z3331⟩,⟨⟨Z859,(R Z4889 u78 78),Z859,Z859⟩,⟨Z1787,Z6370,Z1787,Z1787⟩,⟨Z2639,(R (R Z7282 u64 64) u128 128),Z2639,Z2639⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3707,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z970,Z5224,Z970,Z970⟩,⟨(R u4 Z1834 4),(R (R Z6446 u64 64) u128 128),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2691,(R Z7349 u46 46),Z2691,Z2691⟩⟩,⟨⟨Z175,Z3883,Z175,Z175⟩,⟨Z1158,(R (R Z5575 u62 62) u126 126),Z1158,Z1158⟩,⟨Z2024,(R (R (R Z6697 u46 46) u64 64) u128 128),Z2024,Z2024⟩,⟨(R u117 Z2833 117),(R (R Z7604 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4546 u62 62) u126 126),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1338,(R (R Z5850 u62 62) u126 126),Z1338,Z1338⟩,⟨Z2225,(R (R Z6931 u64 64) u128 128),Z2225,Z2225⟩,⟨(R u57 Z3013 57),(R (R Z7822 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u79 Z734 79),(R (R Z4732 u62 62) u126 126),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1594,Z6178,Z1594,Z1594⟩,⟨Z2472,(R Z7124 u46 46),Z2472,Z2472⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3738,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1010 68),Z5294,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1874 53),Z6514,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2716,(R Z7419 u46 46),Z2716,Z2716⟩⟩,⟨⟨Z250,(R (R (R Z4041 u62 62) u78 78) u126 126),Z250,Z250⟩,⟨Z1192,(R Z5713 u106 106),Z1192,Z1192⟩,⟨Z2056,Z6737,Z2056,Z2056⟩,⟨(R Z2881 u64 64),Z7661,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z515 u15 15),Z4595,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u27 Z1398 27),(R (R Z5872 u62 62) u126 126),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2247,(R Z6979 u47 47),Z2247,Z2247⟩,Z3086⟩,⟨⟨(R u79 Z750 79),(R Z4825 u78 78),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R u96 Z1656 96) u128 128),Z6254,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R Z2504 u128 128),(R Z7164 u47 47),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3472⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3791,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1103 86),(R (R Z5371 u62 62) u126 126),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1959,(R (R Z6568 u64 64) u128 128),Z1959,Z1959⟩,⟨(R u117 Z2740 117),Z7468,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4258,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1228 96),(R Z5755 u106 106),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2076,(R (R Z6792 u64 64) u128 128),Z2076,Z2076⟩,⟨(R u57 Z2922 57),(R (R Z7727 u46 46) u47 47),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4665 u62 62) u126 126),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1461,(R (R Z6026 u64 64) u128 128),Z1461,Z1461⟩,⟨Z2276,(R (R Z7021 u64 64) u128 128),Z2276,Z2276⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R (R Z4864 u78 78) u106 106),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1735,Z6322,Z1735,Z1735⟩,⟨Z2601,(R (R Z7237 u64 64) u128 128),Z2601,Z2601⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3837,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u86 Z1125 86),Z5528,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R Z1998 u47 47),(R (R Z6650 u64 64) u128 128),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2782 117),(R (R Z7530 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4382 u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1310 u58 58),Z5798,(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6870 u46 46),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2942 121),(R (R Z7768 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z4704 u62 62) u126 126),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u96 Z1527 96),Z6106,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R (R (R (R Z2397 u78 78) u106 106) u109 109) u126 126),Z7071,(R (R (R (R Z2397 u78 78) u106 106) u109 109) u126 126),(R (R (R (R Z2397 u78 78) u106 106) u109 109) u126 126)⟩,Z3351⟩,⟨⟨(R Z887 u22 22),(R Z4893 u78 78),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1802,Z6382,Z1802,Z1802⟩,⟨Z2658,(R (R (R Z7291 u47 47) u64 64) u128 128),Z2658,Z2658⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3716,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z980 4),Z5247,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1848 68),Z6470,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2697,(R Z7359 u47 47),Z2697,Z2697⟩⟩,⟨⟨(R u1 Z187 1),(R Z3895 u78 78),(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1163,(R (R Z5584 u62 62) u126 126),Z1163,Z1163⟩,⟨Z2028,(R (R (R Z6706 u47 47) u64 64) u128 128),Z2028,Z2028⟩,⟨(R u117 Z2843 117),(R (R Z7626 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z459,(R Z4555 u106 106),Z459,Z459⟩,⟨(R u27 Z1346 27),(R (R Z5858 u62 62) u126 126),(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨Z2234,(R (R Z6945 u64 64) u128 128),Z2234,Z2234⟩,⟨(R u121 Z3027 121),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u79 Z738 79),(R (R (R Z4782 u62 62) u78 78) u126 126),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u96 Z1634 96),Z6206,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2481,Z7131,Z2481,Z2481⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3758,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1016 68),Z5302,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 (R u45 Z1891 45) 53),Z6526,(R u53 (R u45 Z1891 45) 53),(R u53 (R u45 Z1891 45) 53)⟩,⟨(R u53 Z2724 53),(R (R Z7433 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4048 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u96 (R u86 Z1210 86) 96),Z5720,(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨Z2060,(R Z6744 u46 46),Z2060,Z2060⟩,⟨Z2891,(R (R Z7681 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨(R Z543 u91 91),Z4604,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u96 Z1431 96),Z5966,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2254,(R Z6989 u47 47),Z2254,Z2254⟩,Z3094⟩,⟨⟨(R u79 Z754 79),(R (R (R Z4847 u62 62) u78 78) u126 126),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u1 Z1663 1),(R Z6278 u46 46),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3495⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3801,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1110 86),Z5399,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z1965,(R Z6592 u47 47),Z1965,Z1965⟩,⟨(R u117 Z2744 117),(R (R Z7482 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4286,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 (R u27 Z1250 27) 57),(R Z5770 u106 106),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨Z2080,Z6823,Z2080,Z2080⟩,⟨(R u121 Z2930 121),(R Z7738 u47 47),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4679,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1472 u61 61),Z6050,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2289 u106 106),(R (R (R Z7033 u46 46) u64 64) u128 128),(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u96 Z804 96),(R Z4873 u78 78),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1750,(R Z6338 u47 47),Z1750,Z1750⟩,⟨Z2608,(R (R Z7256 u64 64) u128 128),Z2608,Z2608⟩,Z3585⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3854,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1129,Z5536,Z1129,Z1129⟩,⟨Z2005,(R Z6662 u47 47),Z2005,Z2005⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z7553 u46 46),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨Z384,(R (R Z4413 u62 62) u126 126),Z384,Z384⟩,⟨Z1317,Z5808,Z1317,Z1317⟩,⟨Z2198,(R (R (R Z6880 u46 46) u64 64) u128 128),Z2198,Z2198⟩,⟨(R u121 Z2974 121),(R (R Z7786 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z654,(R (R Z4714 u62 62) u126 126),Z654,Z654⟩,⟨Z1553,Z6126,Z1553,Z1553⟩,⟨Z2432,(R Z7078 u46 46),Z2432,Z2432⟩,Z3357⟩,⟨⟨Z905,(R Z4898 u78 78),Z905,Z905⟩,⟨Z1813,Z6402,Z1813,Z1813⟩,⟨Z2663,(R Z7303 u46 46),Z2663,Z2663⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3722,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z987 4),Z5265,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1857 68),Z6486,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2703,(R Z7384 u46 46),Z2703,Z2703⟩⟩,⟨⟨(R u65 Z207 65),(R Z4004 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1176,Z5675,Z1176,Z1176⟩,⟨Z2033,Z6719,Z2033,Z2033⟩,⟨(R u117 Z2847 117),(R (R Z7632 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z466,(R Z4570 u106 106),Z466,Z466⟩,⟨(R u27 Z1352 27),(R (R Z5862 u62 62) u126 126),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z2238,(R (R Z6958 u64 64) u128 128),Z2238,Z2238⟩,⟨(R u121 Z3039 121),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4794 u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u96 Z1640 96),(R Z6220 u46 46),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2487,(R Z7141 u46 46),Z2487,Z2487⟩,Z3428⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3775,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R (R Z5308 u62 62) u126 126),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u117 Z1909 117),Z6542,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2729 53),Z7447,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z306 u15 15),Z4220,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u96 Z1216 96),Z5740,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2065,Z6769,Z2065,Z2065⟩,⟨(R Z2906 u128 128),(R (R Z7696 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u4 Z554 4),Z4612,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1438 96),Z5986,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2261,(R Z6998 u47 47),Z2261,Z2261⟩,(R Z3101 u128 128)⟩,⟨⟨Z758,(R Z4854 u78 78),Z758,Z758⟩,⟨(R u65 Z1698 65),(R (R Z6292 u64 64) u128 128),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7187 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3540⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3823,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u86 Z1116 86),Z5407,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z1971,Z6602,Z1971,Z1971⟩,⟨(R u117 Z2749 117),(R (R Z7500 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4298,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1279 121),(R (R (R Z5777 u62 62) u106 106) u126 126),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 (R u45 Z2089 45) 57),(R Z6835 u46 46),(R u57 (R u45 Z2089 45) 57),(R u57 (R u45 Z2089 45) 57)⟩,⟨(R u121 Z2934 121),(R Z7755 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4686 u62 62) u126 126),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1485,Z6074,Z1485,Z1485⟩,⟨Z2293,Z7042,Z2293,Z2293⟩,Z3263⟩,⟨⟨(R u65 Z840 65),(R Z4884 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1763 u106 106),Z6350,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2613,(R (R Z7271 u64 64) u128 128),Z2613,Z2613⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3861,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1137,(R Z5547 u106 106),Z1137,Z1137⟩,⟨Z2010,(R Z6674 u46 46),Z2010,Z2010⟩,⟨(R u53 Z2809 53),(R Z7575 u47 47),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u1 Z398 1),Z4490,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1327,(R (R Z5816 u62 62) u126 126),Z1327,Z1327⟩,⟨(R Z2215 u47 47),(R Z6898 u47 47),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z2999,(R (R (R Z7795 u47 47) u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z660,(R (R Z4721 u62 62) u126 126),Z660,Z660⟩,⟨(R u27 Z1571 27),Z6150,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u79 Z2436 79),(R Z7091 u46 46),(R u79 Z2436 79),(R u79 Z2436 79)⟩,Z3380⟩,⟨⟨(R u27 Z935 27),(R (R (R Z4903 u62 62) u78 78) u126 126),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1817,Z6418,Z1817,Z1817⟩,⟨Z2668,Z7320,Z2668,Z2668⟩,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3692,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z967 u91 91),Z5203,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1828 4),(R Z6438 u47 47),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2677,(R Z7339 u46 46),Z2677,Z2677⟩⟩,⟨⟨(R u68 Z172 68),Z3880,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1153,(R (R Z5570 u62 62) u126 126),Z1153,Z1153⟩,⟨Z2020,(R (R Z6688 u64 64) u128 128),Z2020,Z2020⟩,⟨(R u53 Z2820 53),Z7598,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z422 65),Z4510,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1335,Z5846,Z1335,Z1335⟩,⟨Z2221,Z6919,Z2221,Z2221⟩,⟨(R u57 Z3010 57),(R Z7804 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4729 u62 62) u126 126),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u96 Z1588 96),(R (R Z6168 u64 64) u128 128),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u79 Z2447 79),(R Z7115 u47 47),(R u79 Z2447 79),(R u79 Z2447 79)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3733,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1004 68),Z5284,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1864 68),Z6502,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2713,(R (R (R Z7396 u47 47) u64 64) u128 128),Z2713,Z2713⟩⟩,⟨⟨Z225,(R Z4028 u78 78),Z225,Z225⟩,⟨Z1181,(R (R Z5703 u62 62) u126 126),Z1181,Z1181⟩,⟨Z2047,Z6732,Z2047,Z2047⟩,⟨Z2875,(R (R Z7651 u64 64) u128 128),Z2875,Z2875⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R (R Z4583 u62 62) u106 106) u126 126),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1394,(R (R Z5868 u62 62) u126 126),Z1394,Z1394⟩,⟨Z2243,(R (R Z6970 u64 64) u128 128),Z2243,Z2243⟩,(R (R Z3074 u58 58) u64 64)⟩,⟨⟨(R u79 Z747 79),(R Z4819 u78 78),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u96 Z1653 96),(R (R Z6232 u64 64) u128 128),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2498,(R Z7159 u46 46),Z2498,Z2498⟩,Z3469⟩⟩,⟨⟨⟨Z88,Z3786,Z88,Z88⟩,⟨(R u117 Z1064 117),(R (R Z5338 u62 62) u126 126),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1948 u46 46),Z6562,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2737 117),(R (R Z7460 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u79 Z327 79),(R (R Z4248 u62 62) u126 126),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R u96 (R u86 Z1223 86) 96),(R (R Z5748 u62 62) u126 126),(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨Z2071,Z6784,Z2071,Z2071⟩,⟨(R Z2911 u128 128),(R (R Z7722 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u4 Z563 4),Z4652,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1450,(R Z6014 u46 46),Z1450,Z1450⟩,⟨Z2273,(R (R Z7008 u64 64) u128 128),Z2273,Z2273⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R Z784 u32 32),(R (R Z4861 u78 78) u106 106),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1726,Z6310,Z1726,Z1726⟩,⟨(R Z2582 u58 58),(R (R Z7214 u64 64) u128 128),(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3550⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3831,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u86 Z1122 86),(R (R Z5417 u62 62) u126 126),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1976,(R Z6638 u46 46),Z1976,Z1976⟩,⟨(R u53 Z2756 53),(R Z7518 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4308 u62 62) u126 126),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1300,(R (R (R Z5786 u62 62) u106 106) u126 126),Z1300,Z1300⟩,⟨(R (R Z2131 u106 106) u109 109),(R Z6852 u46 46),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u121 Z2939 121),(R (R Z7762 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u45 Z609 45),(R (R Z4701 u62 62) u126 126),(R u45 Z609 45),(R u45 Z609 45)⟩,⟨Z1499,(R (R Z6098 u64 64) u128 128),Z1499,Z1499⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),Z7062,(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,Z3337⟩,⟨⟨Z864,(R Z4890 u78 78),Z864,Z864⟩,⟨Z1788,Z6374,Z1788,Z1788⟩,⟨Z2645,(R (R Z7286 u64 64) u128 128),Z2645,Z2645⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3708,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z973 4),Z5228,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1836 4),(R (R Z6448 u64 64) u128 128),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2692,(R (R Z7352 u64 64) u128 128),Z2692,Z2692⟩⟩,⟨⟨(R u1 Z176 1),Z3884,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1160,(R (R Z5579 u62 62) u126 126),Z1160,Z1160⟩,⟨Z2025,(R (R (R Z6698 u46 46) u64 64) u128 128),Z2025,Z2025⟩,⟨(R u117 Z2834 117),(R (R Z7617 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4547 u62 62) u126 126),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1339,(R (R Z5852 u62 62) u126 126),Z1339,Z1339⟩,⟨Z2228,Z6934,Z2228,Z2228⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u79 Z735 79),(R Z4768 u78 78),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u79 Z1595 79),Z6182,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z7125 u47 47),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3739,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1012 68),(R (R Z5296 u62 62) u126 126),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 (R u45 Z1879 45) 53),(R Z6520 u46 46),(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨Z2717,(R (R Z7422 u64 64) u128 128),Z2717,Z2717⟩⟩,⟨⟨(R Z254 u22 22),(R (R (R Z4042 u62 62) u78 78) u126 126),(R Z254 u22 22),(R Z254 u22 22)⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R (R Z5715 u62 62) u106 106) u126 126),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2057,Z6738,Z2057,Z2057⟩,⟨(R Z2883 u64 64),(R (R Z7666 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z523,Z4596,Z523,Z523⟩,⟨(R u27 Z1403 27),Z5954,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2248,Z6980,Z2248,Z2248⟩,Z3088⟩,⟨⟨(R u79 Z751 79),(R Z4838 u78 78),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R u96 Z1657 96) u128 128),Z6266,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R Z2505 u128 128),(R (R Z7166 u64 64) u128 128),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3488⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3792,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1104 86),(R (R (R Z5380 u62 62) u106 106) u126 126),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z1961,Z6578,Z1961,Z1961⟩,⟨(R u117 Z2741 117),(R (R Z7473 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4270,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5756 u106 106),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2077,Z6796,Z2077,Z2077⟩,⟨(R u57 Z2927 57),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4672,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1469 u61 61),Z6030,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2278,(R (R Z7026 u64 64) u128 128),Z2278,Z2278⟩,(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,⟨⟨(R u79 Z793 79),(R (R Z4865 u78 78) u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1736,Z6326,Z1736,Z1736⟩,⟨Z2602,Z7242,Z2602,Z2602⟩,Z3574⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3839,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u86 Z1126 86),(R (R Z5530 u62 62) u126 126),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R Z2001 u47 47),(R (R Z6652 u64 64) u128 128),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 (R u86 Z2783 86) 117),Z7533,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4398,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1311 u58 58),(R (R Z5800 u62 62) u126 126),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z6873 u64 64) u128 128),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2943 121),(R Z7778 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u79 Z639 79),Z4706,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u96 (R u86 Z1528 86) 96),Z6110,(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨(R (R (R Z2398 u78 78) u109 109) u126 126),Z7072,(R (R (R Z2398 u78 78) u109 109) u126 126),(R (R (R Z2398 u78 78) u109 109) u126 126)⟩,Z3352⟩,⟨⟨Z888,(R Z4894 u78 78),Z888,Z888⟩,⟨Z1803,(R Z6390 u47 47),Z1803,Z1803⟩,⟨Z2659,(R (R Z7292 u64 64) u128 128),Z2659,Z2659⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3718,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z982 4),Z5251,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1851 68),(R Z6478 u46 46),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2699,(R (R Z7361 u64 64) u128 128),Z2699,Z2699⟩⟩,⟨⟨(R u1 Z193 1),Z3963,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1165,(R (R Z5586 u62 62) u126 126),Z1165,Z1165⟩,⟨Z2029,(R (R (R Z6708 u47 47) u64 64) u128 128),Z2029,Z2029⟩,⟨(R u117 Z2844 117),(R (R Z7627 u46 46) u47 47),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z461,(R Z4563 u106 106),Z461,Z461⟩,⟨(R u27 Z1347 27),Z5859,(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨Z2235,Z6953,Z2235,Z2235⟩,⟨(R u121 Z3028 121),(R (R (R Z7841 u47 47) u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u79 Z739 79),(R Z4783 u78 78),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u96 Z1635 96),Z6210,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2482,(R Z7133 u46 46),Z2482,Z2482⟩,Z3424⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3761,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1023,Z5303,Z1023,Z1023⟩,⟨(R u117 Z1900 117),(R (R Z6530 u64 64) u128 128),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2725 53),(R Z7440 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z281,Z4190,Z281,Z281⟩,⟨(R u86 Z1211 86),(R (R Z5723 u62 62) u126 126),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2061,(R (R Z6747 u64 64) u128 128),Z2061,Z2061⟩,⟨Z2895,(R (R (R Z7684 u46 46) u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨Z546,Z4608,Z546,Z546⟩,⟨(R u96 Z1432 96),Z5970,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2255,Z6990,Z2255,Z2255⟩,Z3098⟩,⟨⟨(R u79 Z755 79),(R Z4848 u78 78),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u65 Z1689 65),(R Z6282 u47 47),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z7172 u64 64) u128 128),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3498⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3803,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1113 86),(R (R Z5401 u62 62) u126 126),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z1966,Z6594,Z1966,Z1966⟩,⟨(R u117 Z2745 117),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4290,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1268 121),(R (R (R Z5772 u62 62) u106 106) u126 126),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2081,(R Z6825 u46 46),Z2081,Z2081⟩,⟨(R u121 Z2931 121),(R (R Z7740 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4680,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1473 u61 61),Z6054,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2290 u106 106),(R (R (R Z7035 u47 47) u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R Z3259 u128 128)⟩,⟨⟨Z811,(R (R (R Z4874 u62 62) u78 78) u126 126),Z811,Z811⟩,⟨(R Z1760 u106 106),Z6342,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2609,Z7259,Z2609,Z2609⟩,Z3586⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3858,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1132,Z5538,Z1132,Z1132⟩,⟨Z2007,Z6666,Z2007,Z2007⟩,⟨Z2806,(R (R (R Z7563 u46 46) u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨Z387,(R (R Z4414 u62 62) u126 126),Z387,Z387⟩,⟨Z1322,(R (R Z5809 u62 62) u126 126),Z1322,Z1322⟩,⟨(R Z2210 u47 47),(R (R (R Z6882 u47 47) u64 64) u128 128),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2976 121),(R Z7787 u46 46),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z655,(R (R Z4715 u62 62) u126 126),Z655,Z655⟩,⟨(R u27 Z1564 27),Z6130,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2433,(R Z7079 u47 47),Z2433,Z2433⟩,Z3359⟩,⟨⟨(R u86 Z908 86),(R (R (R Z4899 u62 62) u78 78) u126 126),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1814,Z6406,Z1814,Z1814⟩,⟨Z2665,(R Z7304 u47 47),Z2665,Z2665⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3725,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z989 4),(R (R Z5266 u62 62) u126 126),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1859 68),(R (R Z6490 u64 64) u128 128),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2706,(R (R Z7387 u64 64) u128 128),Z2706,Z2706⟩⟩,⟨⟨(R u65 Z208 65),(R Z4008 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1177,(R (R Z5678 u62 62) u126 126),Z1177,Z1177⟩,⟨Z2036,(R Z6727 u46 46),Z2036,Z2036⟩,⟨(R u117 Z2848 117),(R Z7639 u46 46),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4576 u106 106),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u27 Z1355 27),(R (R Z5864 u62 62) u126 126),(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨Z2239,Z6964,Z2239,Z2239⟩,⟨Z3052,(R (R (R Z7847 u47 47) u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u79 Z743 79),(R Z4796 u78 78),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u96 Z1643 96),(R Z6222 u47 47),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2489,(R (R Z7144 u64 64) u128 128),Z2489,Z2489⟩,Z3430⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3776,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z5309,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u117 Z1913 117),Z6546,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2731 53),(R Z7449 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z307 u15 15),Z4228,(R Z307 u15 15),(R Z307 u15 15)⟩,⟨(R u96 Z1217 96),(R (R Z5741 u62 62) u126 126),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2066,(R Z6775 u46 46),Z2066,Z2066⟩,⟨(R Z2907 u128 128),Z7699,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4613 u62 62) u126 126),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1439 96),Z5990,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2264,Z6999,Z2264,Z2264⟩,Z3102⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4855 u78 78),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u65 Z1700 65),Z6294,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7191,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3543⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3826,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u86 Z1117 86),(R (R Z5410 u62 62) u126 126),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z1972,Z6606,Z1972,Z1972⟩,⟨(R u117 Z2750 117),Z7506,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4302,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1280 121),(R Z5779 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 (R u45 Z2095 45) 57),(R (R Z6838 u64 64) u128 128),(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨(R u121 Z2935 121),(R Z7756 u47 47),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4690,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1495,Z6078,Z1495,Z1495⟩,⟨(R Z2294 u106 106),(R Z7049 u46 46),(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3317⟩,⟨⟨(R u65 Z845 65),(R Z4885 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1764 u106 106),Z6354,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2623,(R Z7274 u46 46),Z2623,Z2623⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3863,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1141,(R (R (R Z5549 u62 62) u106 106) u126 126),Z1141,Z1141⟩,⟨Z2011,(R Z6678 u47 47),Z2011,Z2011⟩,⟨(R u53 Z2810 53),(R (R Z7577 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u1 Z404 1),Z4494,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1328,Z5839,Z1328,Z1328⟩,⟨Z2216,Z6899,Z2216,Z2216⟩,⟨(R u57 Z3000 57),(R (R Z7796 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z663,(R (R Z4722 u62 62) u126 126),Z663,Z663⟩,⟨(R u96 Z1581 96),(R Z6154 u46 46),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u79 Z2437 79),(R (R Z7094 u64 64) u128 128),(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z3382⟩,⟨⟨Z940,Z5194,Z940,Z940⟩,⟨Z1818,Z6422,Z1818,Z1818⟩,⟨Z2669,Z7321,Z2669,Z2669⟩,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3694,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z968 u91 91),(R (R Z5206 u62 62) u126 126),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1831 4),(R Z6440 u47 47),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2681,(R Z7340 u47 47),Z2681,Z2681⟩⟩,⟨⟨(R u68 Z173 68),Z3881,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1155,Z5571,Z1155,Z1155⟩,⟨Z2021,(R (R Z6690 u46 46) u47 47),Z2021,Z2021⟩,⟨(R u53 Z2821 53),Z7599,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z424 65),Z4528,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1336,(R (R Z5848 u62 62) u126 126),Z1336,Z1336⟩,⟨Z2222,(R Z6928 u46 46),Z2222,Z2222⟩,⟨(R u57 Z3011 57),(R Z7808 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u79 Z732 79),(R (R Z4730 u62 62) u126 126),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u96 (R u79 Z1589 79) 96),Z6170,(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨(R Z2448 u109 109),(R (R Z7117 u64 64) u128 128),(R Z2448 u109 109),(R Z2448 u109 109)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3735,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1006 68),Z5292,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1865,Z6506,Z1865,Z1865⟩,⟨Z2714,(R (R Z7397 u64 64) u128 128),Z2714,Z2714⟩⟩,⟨⟨Z228,(R Z4032 u78 78),Z228,Z228⟩,⟨Z1182,(R (R Z5705 u62 62) u126 126),Z1182,Z1182⟩,⟨Z2052,Z6733,Z2052,Z2052⟩,⟨Z2878,(R Z7656 u46 46),Z2878,Z2878⟩⟩,⟨⟨Z493,(R (R (R Z4584 u62 62) u106 106) u126 126),Z493,Z493⟩,⟨(R u27 Z1396 27),(R (R Z5869 u62 62) u126 126),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2244,Z6976,Z2244,Z2244⟩,(R (R Z3075 u58 58) u64 64)⟩,⟨⟨(R u79 Z748 79),(R Z4822 u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R u96 Z1654 96) u128 128),Z6234,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R Z2501 u128 128),(R Z7160 u47 47),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3470⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3787,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1067 117),Z5339,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1949 u46 46),(R (R Z6565 u64 64) u128 128),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2738 117),(R Z7464 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z330,Z4250,Z330,Z330⟩,⟨(R u86 Z1224 86),(R (R Z5750 u62 62) u126 126),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2072,Z6787,Z2072,Z2072⟩,⟨(R u57 Z2920 57),(R Z7723 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4656,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1455,(R Z6018 u47 47),Z1455,Z1455⟩,⟨Z2274,(R (R Z7015 u64 64) u128 128),Z2274,Z2274⟩,Z3211⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R (R Z4862 u78 78) u106 106),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1729,Z6314,Z1729,Z1729⟩,⟨(R Z2585 u58 58),Z7221,(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3563⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3833,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u86 Z1123 86),Z5521,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1977,(R Z6642 u47 47),Z1977,Z1977⟩,⟨(R u53 Z2759 53),(R (R Z7521 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4309,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1302,(R (R (R Z5788 u62 62) u106 106) u126 126),Z1302,Z1302⟩,⟨Z2138,(R (R Z6855 u64 64) u128 128),Z2138,Z2138⟩,⟨(R u121 Z2940 121),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u45 Z619 45),(R (R Z4702 u62 62) u126 126),(R u45 Z619 45),(R u45 Z619 45)⟩,⟨Z1500,(R (R Z6100 u64 64) u128 128),Z1500,Z1500⟩,⟨(R (R (R Z2395 u106 106) u109 109) u126 126),(R Z7064 u46 46),(R (R (R Z2395 u106 106) u109 109) u126 126),(R (R (R Z2395 u106 106) u109 109) u126 126)⟩,Z3339⟩,⟨⟨Z879,(R Z4891 u78 78),Z879,Z879⟩,⟨Z1789,Z6377,Z1789,Z1789⟩,⟨Z2646,(R (R Z7287 u46 46) u47 47),Z2646,Z2646⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3710,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z976 4),(R (R Z5233 u62 62) u126 126),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1837 4),Z6450,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2693,Z7356,Z2693,Z2693⟩⟩,⟨⟨(R u1 Z180 1),Z3885,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1161,(R (R Z5582 u62 62) u126 126),Z1161,Z1161⟩,⟨Z2026,(R (R (R Z6700 u46 46) u64 64) u128 128),Z2026,Z2026⟩,⟨(R u117 Z2835 117),(R Z7619 u46 46),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4548 u62 62) u126 126),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1340,(R (R Z5855 u62 62) u126 126),Z1340,Z1340⟩,⟨Z2230,Z6940,Z2230,Z2230⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R (R Z7831 u47 47) u64 64) u128 128),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u79 Z736 79),(R (R Z4774 u78 78) u106 106),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u79 Z1599 79),Z6190,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R Z7127 u64 64) u128 128),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3741,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1013 68),Z5297,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 (R u45 Z1885 45) 53),(R Z6522 u47 47),(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨Z2718,Z7428,Z2718,Z2718⟩⟩,⟨⟨(R u86 Z264 86),(R (R (R Z4044 u62 62) u78 78) u126 126),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R Z1207 u32 32),Z5718,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2058,Z6739,Z2058,Z2058⟩,⟨(R Z2884 u64 64),(R Z7674 u46 46),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u79 Z526 79),Z4599,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u27 Z1404 27),Z5958,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2249,(R (R Z6981 u64 64) u128 128),Z2249,Z2249⟩,Z3092⟩,⟨⟨(R u79 Z752 79),(R Z4842 u78 78),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R u96 Z1658 96) u128 128),Z6270,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R Z2506 u128 128),(R (R Z7167 u46 46) u47 47),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3489⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3795,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1105 86),(R (R Z5388 u62 62) u126 126),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1962,(R Z6586 u46 46),Z1962,Z1962⟩,⟨(R u117 Z2742 117),(R (R Z7478 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4274 u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1242 57),(R Z5758 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2078,(R Z6814 u46 46),Z2078,Z2078⟩,⟨(R u57 Z2928 57),(R (R (R Z7731 u47 47) u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4674,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1470 u61 61),Z6034,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2285,(R Z7027 u46 46),Z2285,Z2285⟩,(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R (R (R (R Z4866 u62 62) u78 78) u106 106) u126 126),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1739,Z6330,Z1739,Z1739⟩,⟨Z2606,(R Z7244 u46 46),Z2606,Z2606⟩,Z3577⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3840,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u86 Z1127 86),(R Z5532 u106 106),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R Z2003 u47 47),Z6654,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2785 117),(R (R Z7538 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4408,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1313 u58 58),Z5802,(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z6877 u64 64) u128 128),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2944 121),(R (R Z7781 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4708,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u86 Z1531 86),Z6114,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R (R (R (R Z2399 u78 78) u106 106) u109 109) u126 126),Z7073,(R (R (R (R Z2399 u78 78) u106 106) u109 109) u126 126),(R (R (R (R Z2399 u78 78) u106 106) u109 109) u126 126)⟩,Z3353⟩,⟨⟨(R u86 Z895 86),(R Z4895 u78 78),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1805,Z6394,Z1805,Z1805⟩,⟨Z2660,Z7297,Z2660,Z2660⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3719,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z984 4),(R (R Z5256 u62 62) u126 126),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1853 68),(R Z6480 u46 46),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2700,(R Z7366 u46 46),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z3966 u62 62) u126 126),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1167,(R (R Z5661 u62 62) u126 126),Z1167,Z1167⟩,⟨Z2030,(R (R Z6710 u64 64) u128 128),Z2030,Z2030⟩,⟨(R u117 Z2845 117),(R (R (R Z7629 u46 46) u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z462,(R Z4566 u106 106),Z462,Z462⟩,⟨(R u27 Z1349 27),(R (R Z5860 u62 62) u126 126),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2236,(R Z6956 u47 47),Z2236,Z2236⟩,⟨(R u121 Z3036 121),(R (R Z7842 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u79 Z740 79),(R Z4785 u78 78),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u96 Z1637 96),Z6214,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2484,(R (R Z7136 u64 64) u128 128),Z2484,Z2484⟩,Z3425⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3762,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z5305 u62 62) u126 126),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1903 117),(R (R Z6532 u64 64) u128 128),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2726 53),(R (R Z7443 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z302 u15 15),Z4198,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u86 Z1212 86),Z5734,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2062,(R (R Z6763 u64 64) u128 128),Z2062,Z2062⟩,⟨Z2901,(R (R (R Z7686 u47 47) u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u4 Z548 4),Z4609,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1433 96),Z5974,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2256,(R (R Z6991 u64 64) u128 128),Z2256,Z2256⟩,(R Z3099 u128 128)⟩,⟨⟨(R u79 Z756 79),(R Z4852 u78 78),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u65 Z1692 65),Z6286,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7175,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3500⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3806,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨(R u86 Z1114 86),Z5403,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1968,(R (R Z6597 u64 64) u128 128),Z1968,Z1968⟩,⟨(R u117 Z2747 117),(R (R (R Z7487 u47 47) u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4291,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1270 121),(R Z5773 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2082,(R Z6826 u47 47),Z2082,Z2082⟩,⟨(R u121 Z2932 121),(R (R Z7747 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4682,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1479,Z6058,Z1479,Z1479⟩,⟨(R Z2291 u106 106),(R (R Z7036 u64 64) u128 128),(R Z2291 u106 106),(R Z2291 u106 106)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u1 Z814 1),(R Z4875 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1761,(R (R Z6346 u64 64) u128 128),Z1761,Z1761⟩,⟨Z2610,(R Z7261 u46 46),Z2610,Z2610⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3859,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1134,(R (R Z5540 u62 62) u126 126),Z1134,Z1134⟩,⟨Z2008,(R (R Z6670 u64 64) u128 128),Z2008,Z2008⟩,⟨(R u53 Z2807 53),(R (R (R Z7565 u47 47) u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4416 u62 62) u126 126),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1325,(R (R Z5812 u62 62) u126 126),Z1325,Z1325⟩,⟨(R Z2212 u47 47),(R (R Z6883 u64 64) u128 128),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2981 121),(R (R Z7790 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z657,(R (R Z4716 u62 62) u126 126),Z657,Z657⟩,⟨(R u27 Z1566 27),Z6142,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u79 Z2434 79),(R (R Z7081 u64 64) u128 128),(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3373⟩,⟨⟨Z914,(R Z4900 u78 78),Z914,Z914⟩,⟨Z1815,Z6410,Z1815,Z1815⟩,⟨Z2666,(R (R Z7306 u64 64) u128 128),Z2666,Z2666⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3726,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z990 4),Z5267,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1860 68),(R (R Z6492 u64 64) u128 128),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2707,(R (R Z7391 u64 64) u128 128),Z2707,Z2707⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4011 u78 78) u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1178,(R (R Z5691 u62 62) u126 126),Z1178,Z1178⟩,⟨Z2038,(R Z6728 u47 47),Z2038,Z2038⟩,⟨Z2857,(R Z7640 u47 47),Z2857,Z2857⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4579 u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u27 Z1358 27),Z5865,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2240,(R Z6967 u46 46),Z2240,Z2240⟩,⟨Z3062,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),Z3062,Z3062⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z4797 u62 62) u78 78) u126 126),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u96 Z1644 96),(R Z6224 u47 47),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2491,(R Z7148 u46 46),Z2491,Z2491⟩,Z3441⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3780,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R Z5310 u62 62) u126 126),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1924,Z6550,Z1924,Z1924⟩,⟨(R u53 Z2732 53),(R Z7450 u47 47),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u79 Z315 79),Z4242,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R u96 (R u86 Z1219 86) 96),Z5744,(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨Z2067,(R (R Z6778 u64 64) u128 128),Z2067,Z2067⟩,⟨Z2908,(R (R Z7704 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4615 u62 62) u126 126),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1444 u91 91),Z6002,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2266,(R (R Z7000 u64 64) u128 128),Z2266,Z2266⟩,(R Z3103 u128 128)⟩,⟨⟨(R Z780 u15 15),(R (R (R Z4857 u62 62) u78 78) u126 126),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1706,Z6298,Z1706,Z1706⟩,⟨Z2560,Z7195,Z2560,Z2560⟩,Z3545⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3828,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u86 Z1118 86),Z5411,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z1973,(R (R Z6626 u64 64) u128 128),Z1973,Z1973⟩,⟨(R u117 Z2751 117),(R Z7508 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4303,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1282 u91 91),(R (R (R Z5781 u62 62) u106 106) u126 126),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u57 (R u45 Z2100 45) 57),Z6839,(R u57 (R u45 Z2100 45) 57),(R u57 (R u45 Z2100 45) 57)⟩,⟨(R u121 Z2936 121),(R (R Z7758 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z595,Z4694,Z595,Z595⟩,⟨Z1496,Z6082,Z1496,Z1496⟩,⟨(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R Z7052 u64 64) u128 128),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61)⟩,Z3319⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4887 u62 62) u78 78) u126 126),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1765,Z6358,Z1765,Z1765⟩,⟨Z2634,(R (R Z7277 u64 64) u128 128),Z2634,Z2634⟩,Z3595⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3866,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1143,Z5552,Z1143,Z1143⟩,⟨Z2012,Z6682,Z2012,Z2012⟩,⟨(R u53 Z2817 53),Z7582,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4506 u62 62) u126 126),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1329,(R (R Z5841 u62 62) u126 126),Z1329,Z1329⟩,⟨Z2217,(R (R Z6900 u64 64) u128 128),Z2217,Z2217⟩,⟨(R u57 Z3001 57),(R Z7799 u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z664,(R (R Z4723 u62 62) u126 126),Z664,Z664⟩,⟨(R u96 (R u79 Z1582 79) 96),(R Z6158 u47 47),(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨Z2444,(R Z7103 u46 46),Z2444,Z2444⟩,Z3384⟩,⟨⟨Z947,Z5197,Z947,Z947⟩,⟨(R u4 Z1822 4),Z6426,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2670,Z7325,Z2670,Z2670⟩,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3696,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z969 u91 91),Z5207,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1833 4),Z6442,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2690,(R (R Z7342 u64 64) u128 128),Z2690,Z2690⟩⟩,⟨⟨(R u68 Z174 68),Z3882,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1156,Z5572,Z1156,Z1156⟩,⟨Z2022,(R Z6694 u46 46),Z2022,Z2022⟩,⟨(R u53 Z2822 53),(R Z7601 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4545 u62 62) u126 126),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1337,Z5849,Z1337,Z1337⟩,⟨Z2224,(R Z6929 u47 47),Z2224,Z2224⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u79 Z733 79),(R (R Z4731 u62 62) u126 126),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u79 Z1593 79),Z6174,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2454,Z7118,Z2454,Z2454⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3737,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1008 68),Z5293,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1871,Z6510,Z1871,Z1871⟩,⟨Z2715,(R (R Z7410 u64 64) u128 128),Z2715,Z2715⟩⟩,⟨⟨(R Z249 u22 22),(R Z4039 u78 78),(R Z249 u22 22),(R Z249 u22 22)⟩,⟨Z1189,(R (R Z5707 u62 62) u126 126),Z1189,Z1189⟩,⟨Z2053,Z6734,Z2053,Z2053⟩,⟨(R Z2880 u64 64),(R (R Z7659 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u27 Z509 27),(R Z4586 u106 106),(R u27 Z509 27),(R u27 Z509 27)⟩,⟨(R u27 Z1397 27),(R (R Z5871 u62 62) u126 126),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2245,(R Z6978 u46 46),Z2245,Z2245⟩,(R Z3076 u58 58)⟩,⟨⟨(R u79 Z749 79),(R (R (R Z4824 u62 62) u78 78) u126 126),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R u96 Z1655 96) u128 128),Z6250,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R Z2503 u128 128),(R (R Z7162 u64 64) u128 128),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3471⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3789,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z5361 u62 62) u126 126),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1954,(R (R Z6566 u64 64) u128 128),Z1954,Z1954⟩,⟨(R u117 Z2739 117),(R (R Z7467 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z334,Z4252,Z334,Z334⟩,⟨(R u96 Z1226 96),(R (R Z5752 u62 62) u126 126),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2073,(R Z6789 u46 46),Z2073,Z2073⟩,⟨(R u57 Z2921 57),(R (R Z7726 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4663,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1459,Z6022,Z1459,Z1459⟩,⟨Z2275,(R Z7018 u46 46),Z2275,Z2275⟩,(R (R (R Z3232 u47 47) u61 61) u64 64)⟩,⟨⟨(R u79 Z791 79),(R (R Z4863 u78 78) u106 106),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1734,Z6318,Z1734,Z1734⟩,⟨Z2598,(R (R Z7226 u64 64) u128 128),Z2598,Z2598⟩,Z3564⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3835,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u86 Z1124 86),Z5525,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1984,Z6646,Z1984,Z1984⟩,⟨(R u117 Z2780 117),(R Z7527 u46 46),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4310,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1305,Z5797,Z1305,Z1305⟩,⟨Z2151,(R (R Z6868 u64 64) u128 128),Z2151,Z2151⟩,⟨(R u121 Z2941 121),(R (R (R Z7767 u47 47) u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z620 u15 15),(R (R Z4703 u62 62) u126 126),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1506,Z6102,Z1506,Z1506⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R Z7067 u64 64) u128 128),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,Z3341⟩,⟨⟨(R Z885 u22 22),(R (R (R Z4892 u62 62) u78 78) u126 126),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1799,Z6378,Z1799,Z1799⟩,⟨Z2649,(R (R (R Z7289 u46 46) u64 64) u128 128),Z2649,Z2649⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3713,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z978 4),Z5234,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1838 4),Z6454,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2694,(R Z7358 u46 46),Z2694,Z2694⟩⟩,⟨⟨(R u1 Z186 1),Z3886,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1162,Z5583,Z1162,Z1162⟩,⟨Z2027,(R Z6702 u47 47),Z2027,Z2027⟩,⟨(R u117 Z2836 117),(R (R Z7622 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z436,Z4552,Z436,Z436⟩,⟨(R u27 Z1344 27),Z5856,(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨Z2233,(R Z6942 u46 46),Z2233,Z2233⟩,⟨(R u121 Z3026 121),(R (R Z7832 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u79 Z737 79),(R Z4777 u78 78),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u96 Z1633 96),Z6194,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z7128,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3756,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1015 68),(R (R Z5301 u62 62) u126 126),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 (R u45 Z1888 45) 53),(R Z6524 u47 47),(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,⟨(R u53 Z2721 53),(R Z7430 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u86 Z270 86),(R Z4046 u78 78),(R u86 Z270 86),(R u86 Z270 86)⟩,⟨(R (R Z1208 u22 22) u32 32),Z5719,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2059,Z6740,Z2059,Z2059⟩,⟨(R Z2885 u64 64),Z7676,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u79 Z532 79),Z4600,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R Z1420 u32 32),Z5962,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2253,Z6986,Z2253,Z2253⟩,Z3093⟩,⟨⟨(R u79 Z753 79),(R Z4845 u78 78),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1659,Z6274,Z1659,Z1659⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3493⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3799,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1108 86),Z5389,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1963,(R Z6588 u46 46),Z1963,Z1963⟩,⟨(R u117 Z2743 117),(R Z7479 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4278,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R (R Z5759 u62 62) u106 106) u126 126),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2079,(R (R Z6817 u64 64) u128 128),Z2079,Z2079⟩,⟨(R (R (R u57 Z2929 57) u58 58) u61 61),(R Z7737 u46 46),(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩,⟨⟨(R u68 Z581 68),Z4676,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1471 u61 61),Z6042,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2287,(R (R Z7030 u64 64) u128 128),Z2287,Z2287⟩,(R (R Z3237 u47 47) u61 61)⟩,⟨⟨(R u96 Z803 96),(R Z4871 u78 78),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1744,(R Z6334 u46 46),Z1744,Z1744⟩,⟨Z2607,(R (R Z7247 u64 64) u128 128),Z2607,Z2607⟩,Z3579⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3841,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u86 Z1128 86),Z5535,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2004,(R Z6658 u46 46),Z2004,Z2004⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z7542 u46 46),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4410,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1316,Z5804,Z1316,Z1316⟩,⟨Z2189,(R (R Z6878 u46 46) u47 47),Z2189,Z2189⟩,⟨(R u121 Z2945 121),(R Z7783 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z653,(R (R Z4713 u62 62) u126 126),Z653,Z653⟩,⟨(R u96 (R u86 Z1537 86) 96),Z6118,(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),Z7076,(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,Z3355⟩,⟨⟨(R u86 Z901 86),(R (R (R Z4896 u62 62) u78 78) u126 126),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1808,(R (R Z6398 u64 64) u128 128),Z1808,Z1808⟩,⟨Z2661,Z7301,Z2661,Z2661⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3721,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z986 4),Z5261,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1854 68),(R Z6482 u47 47),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2701,(R (R Z7369 u64 64) u128 128),Z2701,Z2701⟩⟩,⟨⟨(R u65 Z206 65),(R Z3988 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1172,(R (R (R Z5670 u62 62) u106 106) u126 126),Z1172,Z1172⟩,⟨Z2032,Z6716,Z2032,Z2032⟩,⟨(R u117 Z2846 117),(R (R (R Z7631 u47 47) u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z464,(R Z4567 u106 106),Z464,Z464⟩,⟨(R u27 Z1351 27),Z5861,(R u27 Z1351 27),(R u27 Z1351 27)⟩,⟨Z2237,Z6957,Z2237,Z2237⟩,⟨(R u121 Z3037 121),(R (R Z7843 u46 46) u47 47),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u79 Z741 79),(R (R Z4789 u78 78) u106 106),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R u96 Z1638 96),(R Z6218 u46 46),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2485,Z7137,Z2485,Z2485⟩,Z3427⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3763,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1043 53),Z5306,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1907 117),Z6534,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2728 53),Z7444,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4214 u106 106),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u96 Z1213 96),(R (R Z5736 u62 62) u126 126),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2064,Z6764,Z2064,Z2064⟩,⟨Z2904,(R Z7693 u46 46),Z2904,Z2904⟩⟩,⟨⟨(R u4 Z551 4),Z4611,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1435,Z5978,Z1435,Z1435⟩,⟨Z2258,(R Z6997 u46 46),Z2258,Z2258⟩,(R Z3100 u128 128)⟩,⟨⟨(R u79 Z757 79),(R Z4853 u78 78),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u65 Z1694 65),(R (R Z6290 u64 64) u128 128),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7184 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3539⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3808,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u86 Z1115 86),(R (R Z5406 u62 62) u126 126),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z1970,(R (R Z6598 u64 64) u128 128),Z1970,Z1970⟩,⟨(R u117 Z2748 117),(R (R Z7488 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4294,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1271 121),(R Z5775 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2086 57),(R (R Z6828 u64 64) u128 128),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2933 121),(R (R Z7753 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4683,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1481,Z6062,Z1481,Z1481⟩,⟨(R Z2292 u106 106),Z7038,(R Z2292 u106 106),(R Z2292 u106 106)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u1 Z819 1),(R Z4883 u78 78),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1762 u106 106),(R (R Z6348 u64 64) u128 128),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2611,(R (R Z7264 u64 64) u128 128),Z2611,Z2611⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3860,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1135,(R Z5544 u106 106),Z1135,Z1135⟩,⟨Z2009,(R Z6673 u46 46),Z2009,Z2009⟩,⟨(R u53 Z2808 53),(R Z7574 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z392 1),Z4418,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1326,(R (R Z5814 u62 62) u126 126),Z1326,Z1326⟩,⟨Z2213,(R Z6897 u46 46),Z2213,Z2213⟩,⟨(R (R Z2998 u106 106) u126 126),(R (R (R Z7793 u46 46) u64 64) u128 128),(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩⟩,⟨⟨Z658,Z4720,Z658,Z658⟩,⟨Z1568,Z6146,Z1568,Z1568⟩,⟨Z2435,Z7087,Z2435,Z2435⟩,Z3375⟩,⟨⟨Z917,(R (R (R Z4901 u62 62) u78 78) u126 126),Z917,Z917⟩,⟨Z1816,Z6414,Z1816,Z1816⟩,⟨Z2667,(R (R Z7319 u64 64) u128 128),Z2667,Z2667⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3727,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z999 68),(R (R (R Z5275 u62 62) u106 106) u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1862 68),Z6494,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2709,(R (R Z7392 u46 46) u47 47),Z2709,Z2709⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4012 u78 78) u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1179,(R (R Z5696 u62 62) u126 126),Z1179,Z1179⟩,⟨Z2040,(R (R Z6730 u64 64) u128 128),Z2040,Z2040⟩,⟨Z2859,(R (R Z7642 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R Z490 u106 106),(R (R (R Z4581 u62 62) u106 106) u126 126),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u27 Z1363 27),(R (R Z5866 u62 62) u126 126),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2241,(R Z6968 u47 47),Z2241,Z2241⟩,⟨Z3072,(R (R (R Z7851 u46 46) u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u79 Z745 79),(R Z4798 u78 78),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u96 Z1646 96),Z6226,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2493,(R (R Z7151 u64 64) u128 128),Z2493,Z2493⟩,Z3446⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3782,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R Z5312 u62 62) u126 126),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1937,(R Z6554 u46 46),Z1937,Z1937⟩,⟨(R u53 Z2735 53),(R (R Z7452 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u79 Z316 79),(R (R Z4245 u62 62) u126 126),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u86 Z1221 86),(R (R Z5745 u62 62) u126 126),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2068,Z6781,Z2068,Z2068⟩,⟨(R Z2909 u128 128),(R (R Z7711 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4616 u62 62) u126 126),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1447,Z6006,Z1447,Z1447⟩,⟨Z2267,(R Z7005 u46 46),Z2267,Z2267⟩,(R Z3104 u128 128)⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R Z4858 u78 78),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z1712,Z6302,Z1712,Z1712⟩,⟨Z2576,(R Z7198 u46 46),Z2576,Z2576⟩,Z3547⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3829,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u86 Z1119 86),(R (R Z5413 u62 62) u126 126),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z1974,Z6630,Z1974,Z1974⟩,⟨(R u117 Z2752 117),(R Z7509 u47 47),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4305 u62 62) u126 126),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1288,(R Z5783 u106 106),Z1288,Z1288⟩,⟨(R u121 Z2123 121),(R Z6844 u46 46),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2937 121),(R Z7759 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z599,Z4696,Z599,Z599⟩,⟨Z1497,(R Z6086 u46 46),Z1497,Z1497⟩,⟨(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),Z7053,(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61)⟩,Z3323⟩,⟨⟨(R u65 Z851 65),(R Z4888 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1782,Z6362,Z1782,Z1782⟩,⟨Z2635,(R Z7279 u46 46),Z2635,Z2635⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3868,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1146,(R (R Z5557 u62 62) u126 126),Z1146,Z1146⟩,⟨Z2013,(R (R Z6685 u64 64) u128 128),Z2013,Z2013⟩,⟨(R u53 Z2818 53),(R (R Z7587 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4507 u62 62) u126 126),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1330,Z5843,Z1330,Z1330⟩,⟨Z2219,Z6902,Z2219,Z2219⟩,⟨(R u57 Z3002 57),Z7801,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z666,(R (R Z4724 u62 62) u126 126),Z666,Z666⟩,⟨(R u96 Z1583 96),Z6162,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u79 Z2445 79),(R (R Z7106 u64 64) u128 128),(R u79 Z2445 79),(R u79 Z2445 79)⟩,Z3385⟩,⟨⟨(R Z964 u91 91),Z5199,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1825 4),Z6430,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2671,(R Z7328 u46 46),Z2671,Z2671⟩,Z3686⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26615 ok26615)
