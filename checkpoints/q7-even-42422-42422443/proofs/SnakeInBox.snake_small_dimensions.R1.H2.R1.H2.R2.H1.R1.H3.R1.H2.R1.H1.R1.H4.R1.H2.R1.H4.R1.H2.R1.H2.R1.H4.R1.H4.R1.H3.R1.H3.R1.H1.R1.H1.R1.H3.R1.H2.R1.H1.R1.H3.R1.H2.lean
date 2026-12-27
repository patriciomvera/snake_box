import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s28120 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391835) (lf 90117) (lf 90117)) (node (lf 99517413531813) (lf 116560715481146) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 126451354222692) (lf 1630279) (lf 1630279)) (node (lf 1958059) (lf 6125039690877872898070) (lf 1958059) (lf 1958059))) (node (node (lf 7379454317793767374980) (lf 11678048302) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318390292645) (lf 6420241643651337650206) (lf 97318390292645) (lf 97318390292645)) (node (lf 12322920480632667160590) (lf 1022431474689376278) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8121131093) (lf 1153029267484344352) (lf 8121131093) (lf 8121131093))) (node (node (lf 14027202705) (lf 98964972798004) (lf 14027202705) (lf 14027202705)) (node (lf 12550840499) (lf 1144008871808794668) (lf 12550840499) (lf 12550840499)) (node (lf 12618104419557713788998) (lf 17181376635) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 17249059068) (lf 1153049060707205182) (lf 17249059068) (lf 17249059068))) (node (node (lf 10404224882845061103626) (lf 116558836432926) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 139100906021045) (lf 954865383100809274) (lf 139100906021045) (lf 139100906021045)) (node (lf 843875) (lf 6493929531958414721038) (lf 843875) (lf 843875)) (lf 3522861))) (node (node (node (lf 1597579) (lf 3457383) (lf 1597579) (lf 1597579)) (node (lf 1035923583082487942) (lf 13691191372) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5973286983) (lf 1022399588180606988) (lf 5973286983) (lf 5973286983)) (node (lf 16980484301) (lf 936849887629803542) (lf 16980484301) (lf 16980484301))) (node (node (lf 7453250302387237781643) (lf 1089626) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1433647) (lf 7822347315643144585246) (lf 1433647) (lf 1433647)) (node (lf 12396716465226540187664) (lf 124806919094304) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8523800679) (lf 1044936279760633894) (lf 8523800679) (lf 8523800679))) (node (node (lf 46732801155093) (lf 102263507681338) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424759972) (lf 7822257255745224917044) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16577650839) (lf 1022435875420307518) (lf 16577650839) (lf 16577650839)) (lf 3195149)) (node (node (lf 34636831121431) (lf 117659287601196) (lf 34636831121431) (lf 34636831121431)) (node (lf 8523341871) (lf 112156897656908) (lf 8523341871) (lf 8523341871)) (node (lf 131407277777095) (lf 1153009475066789902) (lf 131407277777095) (lf 131407277777095)) (lf 3391803))) (node (node (node (lf 188423) (lf 3391859) (lf 188423) (lf 188423)) (node (lf 12416589993) (lf 14227996756) (lf 12416589993) (lf 12416589993)) (node (lf 15638077641) (lf 1022401787338113038) (lf 15638077641) (lf 15638077641)) (node (lf 16040911023) (lf 828759098794573850) (lf 16040911023) (lf 16040911023))) (node (node (lf 81604190059559036492267526) (lf 16912523388) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 105015105904783) (lf 86869472477214) (lf 105015105904783) (lf 105015105904783)) (node (lf 14295916691) (lf 1044959919126413348) (lf 14295916691) (lf 14295916691)) (node (lf 1040507) (lf 8560172052492199690288) (lf 1040507) (lf 1040507))) (node (node (lf 47832447049751) (lf 116557158842452) (lf 47832447049751) (lf 47832447049751)) (node (lf 1531963) (lf 963883575726948406) (lf 1531963) (lf 1531963)) (node (lf 6107521051) (lf 7674485122781442850828) (lf 6107521051) (lf 6107521051)) (lf 3162391)) (node (node (lf 12819112095) (lf 11677761582) (lf 12819112095) (lf 12819112095)) (node (lf 139650796044446) (lf 9298122900026426048596) (lf 139650796044446) (lf 139650796044446)) (node (lf 66527500754985) (lf 5903651739295679725588) (lf 66527500754985) (lf 66527500754985)) (lf 3227973))) (node (node (node (lf 598057) (lf 3416479) (lf 598057) (lf 598057)) (node (lf 12550791339) (lf 17046683738) (lf 12550791339) (lf 12550791339)) (node (lf 5167947789) (lf 1022408384810631188) (lf 5167947789) (lf 5167947789)) (node (lf 2023669) (lf 7231916398394055458848) (lf 2023669) (lf 2023669))) (node (node (lf 5435957263) (lf 1135001673023848492) (lf 5435957263) (lf 5435957263)) (node (lf 7583703085) (lf 7822257251347178405932) (lf 7583703085) (lf 7583703085)) (node (lf 119311307530389) (lf 1022431476434206768) (lf 119311307530389) (lf 119311307530389)) (node (lf 1139548161054703804) (lf 972885284000301124) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 5972959257) (lf 138547391594596) (lf 5972959257) (lf 5972959257)) (node (lf 9224227824150619963546) (lf 1135033558256894006) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 17114521759) (lf 8560081960708442816524) (lf 17114521759) (lf 17114521759)) (lf 3178789)) (node (node (lf 2617548835) (lf 12080578612) (lf 2617548835) (lf 2617548835)) (node (lf 13624729795) (lf 1144030862041284692) (lf 13624729795) (lf 13624729795)) (node (lf 893027) (lf 140749837598740) (lf 893027) (lf 893027)) (lf 3211601)))) (node (node (node (node (lf 548875) (lf 3195229) (lf 548875) (lf 548875)) (node (lf 810742502202318980) (lf 126456320278586) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 98531217821732469624815622) (lf 139646433362020) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9224444023323630321834) (lf 7231844335302459260950) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5033271307) (lf 442375) (lf 5033271307) (lf 5033271307)) (node (lf 103915728511141) (lf 810734800385507358) (lf 103915728511141) (lf 103915728511141)) (node (lf 131405666967751) (lf 1022405086678351898) (lf 131405666967751) (lf 131405666967751)) (node (lf 8389566517) (lf 8560226086891635212320) (lf 8389566517) (lf 8389566517))) (node (node (lf 1812127763) (lf 98964972961844) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 95665028251694) (lf 12550824083) (lf 12550824083)) (node (lf 119311441748119) (lf 891816086956720188) (lf 119311441748119) (lf 119311441748119)) (node (lf 3293443) (lf 8560226106682844512324) (lf 3293443) (lf 3293443))) (node (node (lf 102815008776339) (lf 126454441230366) (lf 102815008776339) (lf 102815008776339)) (node (lf 138551150198964) (lf 9298122885732774887482) (lf 138551150198964) (lf 138551150198964)) (node (lf 1859779) (lf 1153003977508569102) (lf 1859779) (lf 1859779)) (lf 3309873))) (node (node (node (lf 7158066364012550996100) (lf 3391851) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288670247) (lf 117661569302606) (lf 3288670247) (lf 3288670247)) (node (lf 7047028805) (lf 1022408384273760268) (lf 7047028805) (lf 7047028805)) (node (lf 7584211047) (lf 8560145016600784257046) (lf 7584211047) (lf 7584211047))) (node (node (lf 81000834017446539126980612) (lf 1106020) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34637904994319) (lf 8486457123895660675102) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027448465) (lf 1022425977802244128) (lf 14027448465) (lf 14027448465)) (node (lf 7986798647) (lf 846777896827060272) (lf 7986798647) (lf 7986798647))) (node (node (lf 10182981059645284720644) (lf 1144016568860000314) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 9002857885867424645268) (lf 954862084565925940) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 66526426882133) (lf 140752723673156) (lf 66526426882133) (lf 66526426882133)) (lf 3162383)) (node (node (lf 34636696870927) (lf 11543642156) (lf 34636696870927) (lf 34636696870927)) (node (lf 69823216705591) (lf 112158239916108) (lf 69823216705591) (lf 69823216705591)) (node (lf 9076870068535266394310) (lf 1153018271159943182) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3522875))) (node (node (node (lf 1237127) (lf 3252619) (lf 1237127) (lf 1237127)) (node (lf 3154485291) (lf 14362034262) (lf 3154485291) (lf 3154485291)) (node (lf 6107537483) (lf 1022413881966198798) (lf 6107537483) (lf 6107537483)) (node (lf 13577312605488510992464) (lf 140749837647898) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 96217938911371) (lf 17046683655) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781505959783715651750) (lf 1134993975838441502) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1744981) (lf 846767996055027750) (lf 1744981) (lf 1744981)) (node (lf 2089211) (lf 1153040263674527792) (lf 2089211) (lf 2089211))) (node (node (lf 118208171532435) (lf 116557159006292) (lf 118208171532435) (lf 118208171532435)) (node (lf 94905178124558541550665770) (lf 1035944469373550646) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8389353549) (lf 7674539165976971395084) (lf 8389353549) (lf 8389353549)) (lf 3293463)) (node (node (lf 10671579279) (lf 138550143057966) (lf 10671579279) (lf 10671579279)) (node (lf 4228358177) (lf 1135023662652145748) (lf 4228358177) (lf 4228358177)) (node (lf 66527500738633) (lf 8560009907512451268628) (lf 66527500738633) (lf 66527500738633)) (lf 3162439))) (node (node (node (lf 1384583) (lf 3359103) (lf 1384583) (lf 1384583)) (node (lf 1417261) (lf 16912449636) (lf 1417261) (lf 1417261)) (node (lf 130306155323589) (lf 1022425976996937748) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023651) (lf 1153018272367902752) (lf 2023651) (lf 2023651))) (node (node (lf 3288604689) (lf 95666437914670) (lf 3288604689) (lf 3288604689)) (node (lf 97318524526761) (lf 954857687056285740) (lf 97318524526761) (lf 97318524526761)) (node (lf 134704738771093) (lf 140752723509296) (lf 134704738771093) (lf 134704738771093)) (node (lf 1720444884832141374) (lf 140751448506448) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 14563877015) (lf 138547391594608) (lf 14563877015) (lf 14563877015)) (node (lf 4094124085) (lf 138546787582006) (lf 4094124085) (lf 4094124085)) (node (lf 2105561) (lf 1044936278015803404) (lf 2105561) (lf 2105561)) (lf 3309861)) (node (node (lf 11476983971) (lf 13690830902) (lf 11476983971) (lf 11476983971)) (node (lf 55531042086981) (lf 1135024762163773526) (lf 55531042086981) (lf 55531042086981)) (node (lf 909355) (lf 1153029266679037972) (lf 909355) (lf 909355)) (lf 3359063)))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (node (lf 56628540203047) (lf 139650460008506) (lf 56628540203047) (lf 56628540203047)) (node (lf 7896134315035445444742) (lf 1144040757645934694) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584194637) (lf 1153009475603660822) (lf 7584194637) (lf 7584194637))) (node (node (lf 10403029131) (lf 13690830853) (lf 10403029131) (lf 10403029131)) (node (lf 130304812916909) (lf 1035914782559354910) (lf 130304812916909) (lf 130304812916909)) (node (lf 13893198023) (lf 846761398985261082) (lf 13893198023) (lf 13893198023)) (node (lf 16980549845) (lf 6936768495413189017636) (lf 16980549845) (lf 16980549845))) (node (node (lf 14161191059) (lf 116557158711350) (lf 14161191059) (lf 14161191059)) (node (lf 11363716799950764785700) (lf 963865983809404974) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 135804250415303) (lf 1022435875286089788) (lf 135804250415303) (lf 135804250415303)) (node (lf 3383707) (lf 1153049061109858372) (lf 3383707) (lf 3383707))) (node (node (lf 102265185853586) (lf 139648580960286) (lf 102265185853586) (lf 102265185853586)) (node (lf 4228341815) (lf 1144016568389943354) (lf 4228341815) (lf 4228341815)) (node (lf 107598678076773038304280644) (lf 7010456380421731205134) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3473717))) (node (node (node (lf 303109) (lf 3285391) (lf 303109) (lf 303109)) (node (lf 7046832169) (lf 13825343566) (lf 7046832169) (lf 7046832169)) (node (lf 13490512069) (lf 1022420478901846028) (lf 13490512069) (lf 13490512069)) (node (lf 8523735143) (lf 7674737329858134196246) (lf 8523735143) (lf 8523735143))) (node (node (lf 112711552868493) (lf 1089648) (lf 112711552868493) (lf 112711552868493)) (node (lf 91277957943849737030778894) (lf 963857189192777758) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1728595) (lf 1022408385884373028) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 1044936280431722544) (lf 16577781975) (lf 16577781975))) (node (node (lf 810731505810817156) (lf 1135019265209892940) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11437512784544503480342) (lf 98963563429940) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 103972048106303450790821912) (lf 140752723689542) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3293455)) (node (node (lf 88521357615255) (lf 98967723868206) (lf 88521357615255) (lf 88521357615255)) (node (lf 69823216672815) (lf 954876378753957966) (lf 69823216672815) (lf 69823216672815)) (node (lf 9076870067985174806694) (lf 1153025967741452302) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375425))) (node (node (node (lf 204807) (lf 3449251) (lf 204807) (lf 204807)) (node (lf 3154468875) (lf 14362280022) (lf 3154468875) (lf 3154468875)) (node (lf 13758980235) (lf 1022425976594284558) (lf 13758980235) (lf 13758980235)) (node (lf 13577312604388730732592) (lf 1153035864151556122) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7600770206283894702214) (lf 783720902088310828) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8781505959233624260750) (lf 7822203208151649861676) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5704933445) (lf 1022431475763118118) (lf 5704933445) (lf 5704933445)) (node (lf 14020088513050675347516) (lf 1044938479991849020) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 963857191877664902) (lf 117656670634070) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 94905178124557991190806554) (lf 117653784674358) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1761487) (lf 7674566187574735667212) (lf 1761487) (lf 1761487)) (lf 3277083)) (node (node (lf 12819095703) (lf 112162266251316) (lf 12819095703) (lf 12819095703)) (node (lf 175926021685280) (lf 1135023662652227668) (lf 175926021685280) (lf 175926021685280)) (node (lf 108807456308923179341512744) (lf 6936768486617095995412) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3342663))) (node (node (node (lf 1384581) (lf 3473791) (lf 1384581) (lf 1384581)) (node (lf 26941055082509) (lf 138553901154406) (lf 26941055082509) (lf 26941055082509)) (node (lf 936861435992506508) (lf 140752723279892) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2056371) (lf 972878685319921696) (lf 2056371) (lf 2056371))) (node (node (lf 10805715087) (lf 1135002772535476270) (lf 10805715087) (lf 10805715087)) (node (lf 97318457409680) (lf 94565516918828) (lf 97318457409680) (lf 97318457409680)) (node (lf 1098997070630109332) (lf 124807187726396) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 141304358953151) (lf 1153025970828460092) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 12416458905) (lf 1144052852743716988) (lf 12416458905) (lf 12416458905)) (node (lf 68723570860085) (lf 918836586081779770) (lf 68723570860085) (lf 68723570860085)) (node (lf 2105505) (lf 1153035863212032012) (lf 2105505) (lf 2105505)) (lf 3227943)) (node (node (lf 55528357437477) (lf 737334) (lf 55528357437477) (lf 55528357437477)) (node (lf 97926681115943860034904068) (lf 139646433263706) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 614443) (lf 1153049057888632852) (lf 614443) (lf 614443)) (lf 3490135)))) (node (node (node (node (lf 1204359) (lf 3457381) (lf 1204359) (lf 1204359)) (node (lf 127005338427555) (lf 13690945612) (lf 127005338427555) (lf 127005338427555)) (node (lf 8486466157489704943750) (lf 138001326563388) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315693613) (lf 7010555464011580047382) (lf 7315693613) (lf 7315693613))) (node (node (lf 11476787339) (lf 14227767301) (lf 11476787339) (lf 11476787339)) (node (lf 8707655931444491223180) (lf 7822257243650597011486) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62127843434573) (lf 1044959918455324698) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523817079) (lf 140749837729828) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013756563) (lf 8926462006) (lf 12013756563) (lf 12013756563)) (node (lf 103916265447573) (lf 1144009971320356910) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134423) (lf 140750105829436) (lf 14430134423) (lf 14430134423)) (lf 3260681)) (node (node (lf 18144022454295) (lf 102266124582956) (lf 18144022454295) (lf 18144022454295)) (node (lf 4228309039) (lf 954875277900152908) (lf 4228309039) (lf 4228309039)) (node (lf 57731273252903) (lf 828750301896114190) (lf 57731273252903) (lf 57731273252903)) (lf 3424567))) (node (node (node (lf 1351813) (lf 3457393) (lf 1351813) (lf 1351813)) (node (lf 15637749927) (lf 117661971955796) (lf 15637749927) (lf 15637749927)) (node (lf 14027399365) (lf 1022435872064864268) (lf 14027399365) (lf 14027399365)) (node (lf 8523735087) (lf 828750302701420570) (lf 8523735087) (lf 8523735087))) (node (node (lf 918828891447050372) (lf 1089656) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318524477583) (lf 1134993975838195742) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107586627) (lf 1022421580024102948) (lf 6107586627) (lf 6107586627)) (node (lf 1693419988264583256) (lf 7231979457584931782704) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 954862087250813060) (lf 113258624122958) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12416614552) (lf 1035926877858742324) (lf 12416614552) (lf 12416614552)) (node (lf 14564368585) (lf 1044959922616074328) (lf 14564368585) (lf 14564368585)) (lf 3227925)) (node (node (lf 88521357582479) (lf 113261375242286) (lf 88521357582479) (lf 88521357582479)) (node (lf 140200551866527) (lf 1135020364117508174) (lf 140200551866527) (lf 140200551866527)) (node (lf 57731273498665) (lf 5903633724897170210836) (lf 57731273498665) (lf 57731273498665)) (lf 3522881))) (node (node (node (lf 335889) (lf 3187075) (lf 335889) (lf 335889)) (node (lf 11611234467) (lf 15435874394) (lf 11611234467) (lf 11611234467)) (node (lf 5167996941) (lf 1022399588717477908) (lf 5167996941) (lf 5167996941)) (node (lf 974899) (lf 1153011675298037792) (lf 974899) (lf 974899))) (node (node (lf 1187857) (lf 94566926286892) (lf 1187857) (lf 1187857)) (node (lf 3288719401) (lf 810742498443296812) (lf 3288719401) (lf 3288719401)) (node (lf 5973385237) (lf 101166881923120) (lf 5973385237) (lf 5973385237)) (node (lf 1153060609606975724) (lf 972881985465417790) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 2214797335) (lf 7517011973) (lf 2214797335) (lf 2214797335)) (node (lf 103916399583387) (lf 8053801014) (lf 103916399583387) (lf 103916399583387)) (node (lf 1695903) (lf 1153012773467504652) (lf 1695903) (lf 1695903)) (lf 3211553)) (node (node (lf 2214846489) (lf 12080332852) (lf 2214846489) (lf 2214846489)) (node (lf 1597507) (lf 9298194957620464107604) (lf 1597507) (lf 1597507)) (node (lf 128108541313192) (lf 855785094202769428) (lf 128108541313192) (lf 128108541313192)) (lf 3440975))) (node (node (node (lf 1646737) (lf 10603446279) (lf 1646737) (lf 1646737)) (node (lf 90673421238059478307651620) (lf 17046683760) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1695823) (lf 1022408384944848918) (lf 1695823) (lf 1695823)) (node (lf 9224480056518695862450) (lf 8560145022098342395936) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11879456909) (lf 918833288956182580) (lf 11879456909) (lf 11879456909)) (node (lf 3691421747) (lf 1035922479812231212) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 124809066774616) (lf 1761367) (lf 1761367)) (node (lf 17114783935) (lf 1153040264479834172) (lf 17114783935) (lf 17114783935))) (node (node (lf 1269787) (lf 10603642910) (lf 1269787) (lf 1269787)) (node (lf 8389107757) (lf 9298086856935755857978) (lf 8389107757) (lf 8389107757)) (node (lf 17248690337) (lf 5903624714399380570126) (lf 17248690337) (lf 17248690337)) (lf 3375405)) (node (node (lf 88255274378863047984037892) (lf 16912449590) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 918844288368394372) (lf 139646433362010) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1941707) (lf 7010456384819777716246) (lf 1941707) (lf 1941707)) (lf 3227993))))) (node (node (node (node (node (lf 90119) (lf 3440987) (lf 90119) (lf 90119)) (node (lf 774711505958748292) (lf 117660227125306) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 56630687948871) (lf 1135033558256894052) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859787) (lf 6493974572352735019030) (lf 1859787) (lf 1859787))) (node (node (lf 1138699) (lf 12080685108) (lf 1138699) (lf 1138699)) (node (lf 103915728511147) (lf 774706003366477854) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912858300615) (lf 1022435872735952918) (lf 114912858300615) (lf 114912858300615)) (node (lf 8121131061) (lf 7674737335355692335136) (lf 8121131061) (lf 8121131061))) (node (node (lf 1204243) (lf 98963563118597) (lf 1204243) (lf 1204243)) (node (lf 12148170915) (lf 810743594062610478) (lf 12148170915) (lf 12148170915)) (node (lf 12618104419557713788950) (lf 855787289937690684) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3162371) (lf 7674737355146901635140) (lf 3162371) (lf 3162371))) (node (node (lf 10404368998033136959498) (lf 117658348077086) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 139100906021037) (lf 954865383637680186) (lf 139100906021037) (lf 139100906021037)) (node (lf 811075) (lf 828744804337893390) (lf 811075) (lf 811075)) (lf 3457327))) (node (node (node (lf 1335443) (lf 3506535) (lf 1335443) (lf 1335443)) (node (lf 1035923583015338118) (lf 138552156323916) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7047028807) (lf 1022401787203895308) (lf 7047028807) (lf 7047028807)) (node (lf 16980484269) (lf 972878684648833046) (lf 16980484269) (lf 16980484269))) (node (node (lf 1155085) (lf 1106010) (lf 1155085) (lf 1155085)) (node (lf 26941189349415) (lf 927828392710619166) (lf 26941189349415) (lf 26941189349415)) (node (lf 12396716465226405969936) (lf 846764697520144416) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8523800663) (lf 140749837746214) (lf 8523800663) (lf 8523800663))) (node (node (lf 10182836929063844724740) (lf 102263507779642) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9002857885867424759956) (lf 918833286741590068) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116066455) (lf 1044959920871243838) (lf 135804116066455) (lf 135804116066455)) (lf 3244301)) (node (node (lf 34636831121423) (lf 11543461932) (lf 34636831121423) (lf 34636831121423)) (node (lf 8523341855) (lf 1144026463994593356) (lf 8523341855) (lf 8523341855)) (node (lf 128108608413863) (lf 1153012773601722382) (lf 128108608413863) (lf 128108608413863)) (lf 3440955))) (node (node (node (lf 319495) (lf 3424627) (lf 319495) (lf 319495)) (node (lf 15637815465) (lf 14228062292) (lf 15637815465) (lf 15637815465)) (node (lf 15638143177) (lf 1022405085873045518) (lf 15638143177) (lf 15638143177)) (node (lf 17114718383) (lf 7010555466210603302938) (lf 17114718383) (lf 17114718383))) (node (node (lf 81605370651179753903570950) (lf 16912539772) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 105015105872015) (lf 1035914783767707678) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430134467) (lf 140752723410980) (lf 14430134467) (lf 14430134467)) (node (lf 1007707) (lf 1153029268558086192) (lf 1007707) (lf 1007707))) (node (node (lf 84022336846697872777953286) (lf 116555749425157) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638710399003) (lf 113255738097718) (lf 34638710399003) (lf 34638710399003)) (node (lf 12765696388194831515674) (lf 1152999579327774732) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3211543)) (node (node (lf 105014032031895) (lf 126455514972206) (lf 105014032031895) (lf 105014032031895)) (node (lf 1144019321196232862) (lf 1035944469373599828) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 66528037642341) (lf 6493974571253223391252) (lf 66528037642341) (lf 66528037642341)) (lf 3260741))) (node (node (node (lf 79791760605869320014184452) (lf 3441021) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11745452171) (lf 15435874404) (lf 11745452171) (lf 11745452171)) (node (lf 7315496973) (lf 124806918995988) (lf 7315496973) (lf 7315496973)) (node (lf 2007267) (lf 7674638256163890004000) (lf 2007267) (lf 2007267))) (node (node (lf 2214731789) (lf 810743599364210734) (lf 2214731789) (lf 2214731789)) (node (lf 7583703081) (lf 918828889500385324) (lf 7583703081) (lf 7583703081)) (node (lf 117112149942421) (lf 1022435874480783408) (lf 117112149942421) (lf 117112149942421)) (node (lf 2089087) (lf 1044942878038360132) (lf 2089087) (lf 2089087))) (node (node (lf 10268893333) (lf 139646903238756) (lf 10268893333) (lf 10268893333)) (node (lf 9224218816401005428890) (lf 1144040757645852726) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 17114456223) (lf 1153018271025725452) (lf 17114456223) (lf 17114456223)) (lf 3195173)) (node (node (lf 11208532131) (lf 138550545711156) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 1135023662652391508) (lf 14161600707) (lf 14161600707)) (node (lf 1007725) (lf 1153024868632461332) (lf 1007725) (lf 1007725)) (lf 3244369)))) (node (node (node (node (lf 548883) (lf 3244381) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 12483166266) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768226848774) (lf 138546787582052) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1941613) (lf 7674566193072293806102) (lf 1941613) (lf 1941613))) (node (node (lf 1812062219) (lf 1105974) (lf 1812062219) (lf 1812062219)) (node (lf 97318390243469) (lf 810734801861902366) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858267791) (lf 1022407285701640218) (lf 114912858267791) (lf 114912858267791)) (node (lf 7852564565) (lf 1153035864554209312) (lf 7852564565) (lf 7852564565))) (node (node (lf 10134659219) (lf 1135006071070359604) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 1144009971319881774) (lf 1482805) (lf 1482805)) (node (lf 14564384967) (lf 936852083230507068) (lf 14564384967) (lf 14564384967)) (node (lf 3416479) (lf 1153035866970128452) (lf 3416479) (lf 3416479))) (node (node (lf 102815008776331) (lf 10604118046) (lf 102815008776331) (lf 102815008776331)) (node (lf 138551150198956) (lf 102262098313274) (lf 138551150198956) (lf 138551150198956)) (node (lf 1859747) (lf 5903651735997144842254) (lf 1859747) (lf 1859747)) (lf 3375413))) (node (node (node (lf 1089541) (lf 3457387) (lf 1089541) (lf 1089541)) (node (lf 7046766631) (lf 13825163342) (lf 7046766631) (lf 7046766631)) (node (lf 5973352521) (lf 1022413881831981068) (lf 5973352521) (lf 5973352521)) (node (lf 8523751535) (lf 1153025968278323222) (lf 8523751535) (lf 8523751535))) (node (node (lf 9887797121270128132100) (lf 15435874311) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 34637770711055) (lf 954849989938020382) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027432137) (lf 1022431475360464928) (lf 14027432137) (lf 14027432137)) (node (lf 7986667575) (lf 855785096081817648) (lf 7986667575) (lf 7986667575))) (node (node (lf 117108257235091) (lf 112159112331340) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638307581975) (lf 954862085102796852) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882073) (lf 1022431477910601798) (lf 66526426882073) (lf 66526426882073)) (lf 3211535)) (node (node (lf 34636696838159) (lf 11543707692) (lf 34636696838159) (lf 34636696838159)) (node (lf 34638576082975) (lf 1035940071998275660) (lf 34638576082975) (lf 34638576082975)) (node (lf 9076870068535266394278) (lf 855785093800116238) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3244349))) (node (node (node (lf 1368199) (lf 3375481) (lf 1368199) (lf 1368199)) (node (lf 3959791659) (lf 14362116182) (lf 3959791659) (lf 3959791659)) (node (lf 6107553867) (lf 124806918946830) (lf 6107553867) (lf 6107553867)) (node (lf 13577312605488510992432) (lf 1153024869035114522) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 113810124955787) (lf 17046757502) (lf 113810124955787) (lf 113810124955787)) (node (lf 8781442908838841073806) (lf 1144001175227400222) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5973385299) (lf 1022420480646676518) (lf 5973385299) (lf 5973385299)) (node (lf 2056379) (lf 1153049059767681072) (lf 2056379) (lf 2056379))) (node (node (lf 711652314142883974) (lf 1135023663256404052) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 94905178124558541550665754) (lf 116556286296118) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389304397) (lf 6493974566855176880140) (lf 8389304397) (lf 8389304397)) (lf 3326231)) (node (node (lf 12819095707) (lf 139649654702126) (lf 12819095707) (lf 12819095707)) (node (lf 4228259873) (lf 1035944469373681748) (lf 4228259873) (lf 4228259873)) (node (lf 66527500738601) (lf 1153009475469443092) (lf 66527500738601) (lf 66527500738601)) (lf 3211591))) (node (node (node (lf 1646727) (lf 3383707) (lf 1646727) (lf 1646727)) (node (lf 33538124898341) (lf 17046683748) (lf 33538124898341) (lf 33538124898341)) (node (lf 114912724033677) (lf 1022431474555158548) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023635) (lf 855785095008075808) (lf 2023635) (lf 2023635))) (node (node (lf 5436088337) (lf 1035923580733145134) (lf 5436088337) (lf 5436088337)) (node (lf 97318524526737) (lf 9371900847131911159852) (lf 97318524526737) (lf 97318524526737)) (node (lf 134704470204565) (lf 140749300523056) (lf 134704470204565) (lf 134704470204565)) (node (lf 1720444884832075838) (lf 1044953873154637912) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 10805780629) (lf 139646903238768) (lf 10805780629) (lf 10805780629)) (node (lf 4094124077) (lf 139646433427510) (lf 4094124077) (lf 4094124077)) (node (lf 1777825) (lf 140749837533196) (lf 1777825) (lf 1777825)) (lf 3326245)) (node (node (lf 8338730055520019054755) (lf 13825065014) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926090784102505085681668) (lf 1135024762163953750) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 811083) (lf 1153035863748902932) (lf 811083) (lf 811083)) (lf 3408215)))) (node (node (node (node (lf 1335429) (lf 3375461) (lf 1335429) (lf 1335429)) (node (lf 88858040197222780681601030) (lf 113263388508236) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486430125394151096454) (lf 1135033558257041510) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584194605) (lf 7305658333195195957270) (lf 7584194605) (lf 7584194605))) (node (node (lf 11476770955) (lf 13691297868) (lf 11476770955) (lf 11476770955)) (node (lf 130304007577741) (lf 1134993975837900830) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893165199) (lf 1022425977399590938) (lf 13893165199) (lf 13893165199)) (node (lf 16980549813) (lf 1153018272636338212) (lf 16980549813) (lf 16980549813))) (node (node (lf 10403111059) (lf 8926216246) (lf 10403111059) (lf 10403111059)) (node (lf 11363716799950764785684) (lf 9298122879135705120814) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 119311441649815) (lf 1044938474623098940) (lf 119311441649815) (lf 119311441649815)) (node (lf 3178761) (lf 8560226107782356140102) (lf 3178761) (lf 3178761))) (node (node (lf 102265185853578) (lf 95669054717996) (lf 102265185853578) (lf 102265185853578)) (node (lf 4228341807) (lf 1135009369001164858) (lf 4228341807) (lf 4228341807)) (node (lf 107598678076773038304280612) (lf 7231817309306648477710) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3522869))) (node (node (node (lf 565253) (lf 3375473) (lf 565253) (lf 565253)) (node (lf 11342766245) (lf 13825409102) (lf 11342766245) (lf 11342766245)) (node (lf 14027399367) (lf 1022421578413490188) (lf 14027399367) (lf 14027399367)) (node (lf 7449927759) (lf 1153035863883120662) (lf 7449927759) (lf 7449927759))) (node (node (lf 774698310208405636) (lf 917511) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105015240155307) (lf 9298122870339612098590) (lf 105015240155307) (lf 105015240155307)) (node (lf 5839167571) (lf 124806919127076) (lf 5839167571) (lf 5839167571)) (node (lf 139654554501334) (lf 140749837828144) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 954846693886673028) (lf 1144026464464650316) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 93696104730988573316399126) (lf 98963563511860) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12691900403601495359512) (lf 1022435876628267088) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3326223)) (node (node (lf 88521357615247) (lf 11677384750) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823216672799) (lf 9298113889528636407886) (lf 69823216672799) (lf 69823216672799)) (node (lf 1908841) (lf 1153035863346249742) (lf 1908841) (lf 1908841)) (lf 3408193))) (node (node (node (lf 204805) (lf 3473785) (lf 204805) (lf 204805)) (node (lf 3959775267) (lf 138552827412566) (lf 3959775267) (lf 3959775267)) (node (lf 927853687049044106) (lf 1022431474152505358) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 958547) (lf 1153040262198132762) (lf 958547) (lf 958547))) (node (node (lf 7600842263877932630150) (lf 810742499852582956) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1450033) (lf 9297942734051098345516) (lf 1450033) (lf 1450033)) (node (lf 5704933397) (lf 1022435873809694758) (lf 5704933397) (lf 5704933397)) (node (lf 141304224719085) (lf 140750106329148) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 963857191810515078) (lf 8926396506) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105016045559987) (lf 1135024762163740726) (lf 105016045559987) (lf 105016045559987)) (node (lf 2089175) (lf 1153009474932572172) (lf 2089175) (lf 2089175)) (lf 3359007)) (node (node (lf 12819095695) (lf 113261777895476) (lf 12819095695) (lf 12819095695)) (node (lf 1441185969645944864) (lf 1144030862041186388) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 15638249672) (lf 7010555462912068419604) (lf 15638249672) (lf 15638249672)) (lf 3375437))) (node (node (node (lf 1646725) (lf 3506559) (lf 1646725) (lf 1646725)) (node (lf 33538393350157) (lf 139653412798566) (lf 33538393350157) (lf 33538393350157)) (node (lf 1062963875027697804) (lf 1022401787874983958) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1859795) (lf 1044936279357980704) (lf 1859795) (lf 1859795))) (node (node (lf 11879456911) (lf 1144009971790233646) (lf 11879456911) (lf 11879456911)) (node (lf 97318457376912) (lf 1144008871808548908) (lf 97318457376912) (lf 97318457376912)) (node (lf 9002984002601856041108) (lf 104465953480766) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17249067247) (lf 1153029269363392572) (lf 17249067247) (lf 17249067247))) (node (node (lf 14563942553) (lf 94568603549726) (lf 14563942553) (lf 14563942553)) (node (lf 68723570860077) (lf 918836586618650682) (lf 68723570860077) (lf 68723570860077)) (node (lf 17248755921) (lf 1153049057351761932) (lf 17248755921) (lf 17248755921)) (lf 3260711)) (node (node (lf 55528894308389) (lf 819254) (lf 55528894308389) (lf 55528894308389)) (node (lf 117111747289283) (lf 126451354222682) (lf 117111747289283) (lf 117111747289283)) (node (lf 109412288176133264657432618) (lf 5903651740395191353366) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3539287)))) (node (node (node (node (lf 1335431) (lf 3359079) (lf 1335431) (lf 1335431)) (node (lf 783718705347707014) (lf 13691027532) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1646665) (lf 127558583541864) (lf 1646665) (lf 1646665)) (node (lf 8389501005) (lf 7674638250666331865110) (lf 8389501005) (lf 8389501005))) (node (node (lf 13624270987) (lf 14228168788) (lf 13624270987) (lf 13624270987)) (node (lf 8707709976289488486540) (lf 837756399626174494) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62127843434569) (lf 1022407286104293408) (lf 62127843434569) (lf 62127843434569)) (node (lf 8121147495) (lf 1153024869706203172) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161240211) (lf 138547391594550) (lf 14161240211) (lf 14161240211)) (node (lf 101716973625493) (lf 1135002771931463726) (lf 101716973625493) (lf 101716973625493)) (node (lf 118211661586583) (lf 140754334220348) (lf 118211661586583) (lf 118211661586583)) (lf 3293449)) (node (node (lf 18144022454287) (lf 112161729380396) (lf 18144022454287) (lf 18144022454287)) (node (lf 4228309023) (lf 954875278705459276) (lf 4228309023) (lf 4228309023)) (node (lf 108203214782563847118798918) (lf 7010483402019495477262) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3473719))) (node (node (node (lf 1613957) (lf 3482023) (lf 1613957) (lf 1613957)) (node (lf 11879653541) (lf 14227816532) (lf 11879653541) (lf 11879653541)) (node (lf 14564270277) (lf 1044959917515800588) (lf 14564270277) (lf 14564270277)) (node (lf 7449731119) (lf 7010483408616565243930) (lf 7449731119) (lf 7449731119))) (node (node (lf 918828891648401540) (lf 983047) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 105015240155279) (lf 1144001175227154462) (lf 105015240155279) (lf 105015240155279)) (node (lf 6107586579) (lf 1022425978070679588) (lf 6107586579) (lf 6107586579)) (node (lf 1693419988264484952) (lf 7969849220534656024624) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1237015) (lf 1135020364721520718) (lf 1237015) (lf 1237015)) (node (lf 101716906541208) (lf 1144013269855305780) (lf 101716906541208) (lf 101716906541208)) (node (lf 14564368537) (lf 140752723837016) (lf 14564368537) (lf 14564368537)) (lf 3277077)) (node (node (lf 105014166282391) (lf 116559910174766) (lf 105014166282391) (lf 105014166282391)) (node (lf 140200551768223) (lf 963886874530332756) (lf 140200551768223) (lf 140200551768223)) (node (lf 66528037642343) (lf 828744804740546580) (lf 66528037642343) (lf 66528037642343)) (lf 3547567))) (node (node (node (lf 598033) (lf 3219847) (lf 598033) (lf 598033)) (node (lf 12550774955) (lf 917594) (lf 12550774955) (lf 12550774955)) (node (lf 5436448837) (lf 1022401787740766228) (lf 5436448837) (lf 5436448837)) (node (lf 811059) (lf 1153012774809681952) (lf 811059) (lf 811059))) (node (node (lf 1140973581) (lf 94565516541957) (lf 1140973581) (lf 1140973581)) (node (lf 3288719377) (lf 954857684640120876) (lf 3288719377) (lf 3288719377)) (node (lf 48933972254741) (lf 846773493613166640) (lf 48933972254741) (lf 48933972254741)) (node (lf 9445872513900345131196) (lf 1044939579503476798) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 5972893719) (lf 8926396516) (lf 5972893719) (lf 5972893719)) (node (lf 105015911276699) (lf 138546787336246) (lf 105015911276699) (lf 105015911276699)) (node (lf 2089119) (lf 828759097855049740) (lf 2089119) (lf 2089119)) (lf 3244321)) (node (node (lf 2214846481) (lf 12080414772) (lf 2214846481) (lf 2214846481)) (node (lf 4765294659) (lf 9371981933915436531796) (lf 4765294659) (lf 4765294659)) (node (lf 128108541313192) (lf 882806691967041556) (lf 128108541313192) (lf 128108541313192)) (lf 3457359))) (node (node (node (lf 1384601) (lf 10604306462) (lf 1384601) (lf 1384601)) (node (lf 90673421184014633310388236) (lf 16912449656) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535523106831) (lf 846759199962005526) (lf 44535523106831) (lf 44535523106831)) (node (lf 2007157) (lf 1153025968949411872) (lf 2007157) (lf 2007157))) (node (node (lf 14026940557) (lf 927840488345157684) (lf 14026940557) (lf 14026940557)) (node (lf 3959857203) (lf 1035922480349102124) (lf 3959857203) (lf 3959857203)) (node (lf 48934106587159) (lf 127558584041576) (lf 48934106587159) (lf 48934106587159)) (node (lf 17114718399) (lf 1153049060572987452) (lf 17114718399) (lf 17114718399))) (node (node (lf 50031738740763) (lf 102265185058846) (lf 50031738740763) (lf 50031738740763)) (node (lf 68723570810925) (lf 7896161328929044070458) (lf 68723570810925) (lf 68723570810925)) (node (lf 140751985574048) (lf 1153002877996924942) (lf 140751985574048) (lf 140751985574048)) (lf 3391789)) (node (node (lf 88255274414891845003001860) (lf 17046683702) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 954873085387358340) (lf 138546787582042) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1941675) (lf 7231817313704694988822) (lf 1941675) (lf 1941675)) (lf 3277145))))) (node (node (node (node (node (lf 548871) (lf 3490139) (lf 548871) (lf 548871)) (node (lf 810740302977712260) (lf 12482986042) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 98530627489893313900199942) (lf 1144040757645852772) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859755) (lf 828750302432985110) (lf 1859755) (lf 1859755))) (node (node (lf 1006739467) (lf 12080701492) (lf 1006739467) (lf 1006739467)) (node (lf 97318390292621) (lf 9297942726354516951070) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912858300559) (lf 1044959918186889238) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389566565) (lf 7969885240535582031904) (lf 8389566565) (lf 8389566565))) (node (node (lf 1543675923) (lf 98964972896308) (lf 1543675923) (lf 1543675923)) (node (lf 12148170899) (lf 810743597954924590) (lf 12148170899) (lf 12148170899)) (node (lf 12618104419007622332438) (lf 1022421581634715708) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3195139) (lf 8560181070686570725444) (lf 3195139) (lf 3195139))) (node (node (lf 10404369013426501148690) (lf 10603937822) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 139100905971885) (lf 963872580879171642) (lf 139100905971885) (lf 139100905971885)) (node (lf 811043) (lf 7010438366023221690382) (lf 811043) (lf 811043)) (lf 3522863))) (node (node (node (lf 1597587) (lf 3342697) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 139651667968076) (lf 1384489) (lf 1384489)) (node (lf 5436416069) (lf 1022405085738827788) (lf 5436416069) (lf 5436416069)) (node (lf 15906480301) (lf 140749837615126) (lf 15906480301) (lf 15906480301))) (node (node (lf 9887652990688889487364) (lf 1089636) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 34637904994343) (lf 9298086841542593069086) (lf 34637904994343) (lf 34637904994343)) (node (lf 14027448525) (lf 1022420480244023328) (lf 14027448525) (lf 14027448525)) (node (lf 8523800631) (lf 1153024869840420902) (lf 8523800631) (lf 8523800631))) (node (node (lf 10182981044251920580612) (lf 102263507845178) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9002839869819446395028) (lf 918833287546896436) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076770979996205891734) (lf 1022431477776384068) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3260685)) (node (node (lf 17044242358287) (lf 11543543852) (lf 17044242358287) (lf 17044242358287)) (node (lf 34638576148527) (lf 1035940071327170636) (lf 34638576148527) (lf 34638576148527)) (node (lf 131407143297191) (lf 7010555459613533536270) (lf 131407143297191) (lf 131407143297191)) (lf 3473723))) (node (node (node (lf 581639) (lf 3506547) (lf 581639) (lf 581639)) (node (lf 15637881001) (lf 138552693194836) (lf 15637881001) (lf 15637881001)) (node (lf 1663051) (lf 1022407284896333838) (lf 1663051) (lf 1663051)) (node (lf 16040714415) (lf 1153018271965249562) (lf 16040714415) (lf 16040714415))) (node (node (lf 81605370723237347941498886) (lf 17046683653) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 131404458745999) (lf 1134993975838375966) (lf 131404458745999) (lf 131404458745999)) (node (lf 14430134419) (lf 1022413883576811558) (lf 14430134419) (lf 14430134419)) (node (lf 1007675) (lf 1153030368069730352) (lf 1007675) (lf 1007675))) (node (node (lf 84023517438318590189256710) (lf 116557158940756) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 33539064487963) (lf 963886874261880886) (lf 33539064487963) (lf 33539064487963)) (node (lf 6107603021) (lf 7674512144379207122956) (lf 6107603021) (lf 6107603021)) (lf 3227927)) (node (node (lf 10671579287) (lf 11677859886) (lf 10671579287) (lf 10671579287)) (node (lf 139650795946142) (lf 116555749474388) (lf 139650795946142) (lf 139650795946142)) (node (lf 62129454227529) (lf 828750302298767380) (lf 62129454227529) (lf 62129454227529)) (lf 3293509))) (node (node (node (lf 1187975) (lf 3473789) (lf 1187975) (lf 1187975)) (node (lf 12550758563) (lf 917604) (lf 12550758563) (lf 12550758563)) (node (lf 100344827885064449117683724) (lf 846758100450377748) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2007251) (lf 7969786161343779700768) (lf 2007251) (lf 2007251))) (node (node (lf 3288473613) (lf 918829990421299246) (lf 3288473613) (lf 3288473613)) (node (lf 7583703057) (lf 918828890037256236) (lf 7583703057) (lf 7583703057)) (node (lf 134704738771141) (lf 1044959919931719728) (lf 134704738771141) (lf 134704738771141)) (node (lf 1720444884832141422) (lf 140750643200068) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10805780631) (lf 139647037456484) (lf 10805780631) (lf 10805780631)) (node (lf 9224227823600260169882) (lf 138546787516470) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139652339712158) (lf 855785093665898508) (lf 139652339712158) (lf 139652339712158)) (lf 3227941)) (node (node (lf 11476967587) (lf 139650057355316) (lf 11476967587) (lf 11476967587)) (node (lf 14161633475) (lf 1144030862041350228) (lf 14161633475) (lf 14161633475)) (node (lf 892971) (lf 7969849205141493235732) (lf 892971) (lf 892971)) (lf 3260753)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342685) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 12483231802) (lf 30239724216359) (lf 30239724216359)) (node (lf 127008023044291) (lf 139646433427556) (lf 127008023044291) (lf 127008023044291)) (node (lf 7584194661) (lf 7969714098252183502870) (lf 7584194661) (lf 7584194661))) (node (node (lf 2885902347) (lf 12483338298) (lf 2885902347) (lf 2885902347)) (node (lf 130304007577765) (lf 927828389891850270) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027448463) (lf 1022413882771505178) (lf 14027448463) (lf 14027448463)) (node (lf 7852564533) (lf 1153049058693939232) (lf 7852564533) (lf 7852564533))) (node (node (lf 10403094675) (lf 1144013270325116980) (lf 10403094675) (lf 10403094675)) (node (lf 33538661834773) (lf 954858786567913518) (lf 33538661834773) (lf 33538661834773)) (node (lf 16577667287) (lf 1022431477239513148) (lf 16577667287) (lf 16577667287)) (node (lf 3514795) (lf 8560262135479863541828) (lf 3514795) (lf 3514795))) (node (node (lf 837756402512576650) (lf 10604183582) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 138551150149804) (lf 102262635184186) (lf 138551150149804) (lf 138551150149804)) (node (lf 57731139018789) (lf 6493947546356924235790) (lf 57731139018789) (lf 57731139018789)) (lf 3391797))) (node (node (node (lf 106501) (lf 3506539) (lf 106501) (lf 106501)) (node (lf 3288670245) (lf 13825245262) (lf 3288670245) (lf 3288670245)) (node (lf 7047094345) (lf 124806918930444) (lf 7047094345) (lf 7047094345)) (node (lf 7584211023) (lf 7305793441184017317910) (lf 7584211023) (lf 7584211023))) (node (node (lf 9887797121270329483268) (lf 15436144742) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 91277957943850287122169894) (lf 9298113863140357341214) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027432081) (lf 1022435873407041568) (lf 14027432081) (lf 14027432081)) (node (lf 17114783975) (lf 882806693846089776) (lf 17114783975) (lf 17114783975))) (node (node (lf 117110136283283) (lf 112159112429644) (lf 117110136283283) (lf 117110136283283)) (node (lf 11437512784544503578662) (lf 9371900851529957670964) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426865689) (lf 1022435875957178438) (lf 66526426865689) (lf 66526426865689)) (lf 3244303)) (node (node (lf 10551816850933027127318) (lf 138550008840236) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 69823216705583) (lf 1035940072535146572) (lf 69823216705583) (lf 69823216705583)) (node (lf 8781695141208057757862) (lf 140749837549582) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3277117))) (node (node (node (lf 1630343) (lf 3408249) (lf 1630343) (lf 1630343)) (node (lf 3020251147) (lf 126458199326806) (lf 3020251147) (lf 3020251147)) (node (lf 13893214411) (lf 846754801915494414) (lf 13893214411) (lf 13893214411)) (node (lf 13577312605488510795824) (lf 8560145018799807512602) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 113811198828687) (lf 954849991347306526) (lf 113811198828687) (lf 113811198828687)) (node (lf 8781505959783715651726) (lf 9372080983420424912926) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 48933972369477) (lf 1022421580158320678) (lf 48933972369477) (lf 48933972369477)) (node (lf 2072701) (lf 855787295641944124) (lf 2072701) (lf 2072701))) (node (node (lf 7895918115861830975622) (lf 1144030862511161428) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 94905178124558541550600218) (lf 1135023662652096566) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 191321063718988) (lf 828750301761896460) (lf 191321063718988) (lf 191321063718988)) (lf 3162395)) (node (node (lf 105014031999119) (lf 12080037940) (lf 105014031999119) (lf 105014031999119)) (node (lf 4094042145) (lf 116555749556308) (lf 4094042145) (lf 4094042145)) (node (lf 66528037642313) (lf 828752501322055700) (lf 66528037642313) (lf 66528037642313)) (lf 3227975))) (node (node (node (lf 1187973) (lf 3408255) (lf 1187973) (lf 1187973)) (node (lf 33538124898317) (lf 15435956326) (lf 33538124898317) (lf 33538124898317)) (node (lf 130306155323533) (lf 1022435872601735188) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023603) (lf 891813892027105312) (lf 2023603) (lf 2023603))) (node (node (lf 5436219409) (lf 95666438012974) (lf 5436219409) (lf 5436219409)) (node (lf 797232803100295312) (lf 963864884297777196) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1098997070630109380) (lf 140754334122032) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 14093884496544902529086) (lf 140751985377368) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12416393365) (lf 138547391594616) (lf 12416393365) (lf 12416393365)) (node (lf 8389107771) (lf 1144052852273938486) (lf 8389107771) (lf 8389107771)) (node (lf 2105553) (lf 1153024868095590412) (lf 2105553) (lf 2105553)) (lf 3162407)) (node (node (lf 1351717) (lf 14227767350) (lf 1351717) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 1135024762164019286) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 811051) (lf 8560262109091584475156) (lf 811051) (lf 811051)) (lf 3424599)))) (node (node (node (node (lf 1597573) (lf 3391845) (lf 1597573) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 116561923440716) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466154191170060422) (lf 1144040757646000230) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389501029) (lf 1153012774138593302) (lf 8389501029) (lf 8389501029))) (node (node (lf 13624254603) (lf 13690830855) (lf 13624254603) (lf 13624254603)) (node (lf 6936768500368374268044) (lf 1144001175226859550) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781587041621250719886) (lf 1022431474957811738) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16443416757) (lf 855785095276511268) (lf 16443416757) (lf 16443416757))) (node (node (lf 12013723795) (lf 8926298166) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740181) (lf 1144009971320176686) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415255) (lf 1044959920737026108) (lf 135804250415255) (lf 135804250415255)) (node (lf 3211529) (lf 1153049061244076102) (lf 3211529) (lf 3211529))) (node (node (lf 102264984453258) (lf 98967589650476) (lf 102264984453258) (lf 102264984453258)) (node (lf 4228341791) (lf 1144016568390123578) (lf 4228341791) (lf 4228341791)) (node (lf 107598678076771388835266596) (lf 1153006176531857422) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3359031))) (node (node (node (lf 1155205) (lf 3408241) (lf 1155205) (lf 1155205)) (node (lf 11879653543) (lf 138552290541646) (lf 11879653543) (lf 11879653543)) (node (lf 14564270279) (lf 1022425976460066828) (lf 14564270279) (lf 14564270279)) (node (lf 7449927727) (lf 1153049058022850582) (lf 7449927727) (lf 7449927727))) (node (node (lf 918813498284261508) (lf 1106032) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 97318524510351) (lf 86868935524382) (lf 97318524510351) (lf 97318524510351)) (node (lf 6107603027) (lf 846766896543399972) (lf 6107603027) (lf 6107603027)) (node (lf 13872496543863466164312) (lf 7969840213335401267248) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 7822230218758660702340) (lf 113258623959118) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101716906541208) (lf 98964100382772) (lf 101716906541208) (lf 101716906541208)) (node (lf 12691900403601361141784) (lf 1044959922079203408) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3178773)) (node (node (lf 105014166282395) (lf 102266258800686) (lf 105014166282395) (lf 105014166282395)) (node (lf 105015911243935) (lf 113257751461966) (lf 105015911243935) (lf 105015911243935)) (node (lf 62129454243941) (lf 1153049057485979662) (lf 62129454243941) (lf 62129454243941)) (lf 3440961))) (node (node (node (lf 335877) (lf 3506553) (lf 335877) (lf 335877)) (node (lf 3959775243) (lf 139652339056726) (lf 3959775243) (lf 3959775243)) (node (lf 1679437) (lf 1022435872199081998) (lf 1679437) (lf 1679437)) (node (lf 958515) (lf 1153049058291286042) (lf 958515) (lf 958515))) (node (node (lf 7600842271574581174406) (lf 94566925910060) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 3288719405) (lf 7527082324569524437036) (lf 3288719405) (lf 3288719405)) (node (lf 46734814781461) (lf 1044959919260631078) (lf 46734814781461) (lf 46734814781461)) (node (lf 141304224719037) (lf 891817192172601406) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1253401) (lf 8926462042) (lf 1253401) (lf 1253401)) (node (lf 105016045559963) (lf 126450683035702) (lf 105016045559963) (lf 105016045559963)) (node (lf 1761439) (lf 7674584201973245181964) (lf 1761439) (lf 1761439)) (lf 3490079)) (node (node (lf 7010483411371519295630) (lf 116560312827956) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 175926021586976) (lf 1035944470044786772) (lf 175926021586976) (lf 175926021586976)) (node (lf 15638249640) (lf 1153018271562596372) (lf 15638249640) (lf 15638249640)) (lf 3359055))) (node (node (node (lf 1253521) (lf 3539327) (lf 1253521) (lf 1253521)) (node (lf 33538124849165) (lf 983152) (lf 33538124849165) (lf 33538124849165)) (node (lf 1062962225558880396) (lf 1022405086409916438) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1859763) (lf 140749837697056) (lf 1859763) (lf 1859763))) (node (node (lf 14026940559) (lf 98964972421172) (lf 14026940559) (lf 14026940559)) (node (lf 97318323159184) (lf 94565517000748) (lf 97318323159184) (lf 97318323159184)) (node (lf 1098995421161226388) (lf 124807321944126) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141304358887615) (lf 1153030368875036732) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 14564139161) (lf 95668115193886) (lf 14564139161) (lf 14564139161)) (node (lf 4094074925) (lf 7822347331036307374138) (lf 4094074925) (lf 4094074925)) (node (lf 14564335777) (lf 5534689832924518449166) (lf 14564335777) (lf 14564335777)) (lf 3309863)) (node (node (lf 55528894341157) (lf 917558) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111747322053) (lf 126451891093594) (lf 117111747322053) (lf 117111747322053)) (node (lf 1958125) (lf 6493947550754970746902) (lf 1958125) (lf 1958125)) (lf 3178841)))) (node (node (node (node (lf 1204363) (lf 3408231) (lf 1204363) (lf 1204363)) (node (lf 8486285992611741450374) (lf 126457528238156) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4899528773) (lf 1022395190134030348) (lf 4899528773) (lf 4899528773)) (node (lf 8389500973) (lf 1153018271696814102) (lf 8389500973) (lf 8389500973))) (node (node (lf 11476885643) (lf 14227767303) (lf 11476885643) (lf 11476885643)) (node (lf 8707709974640019669132) (lf 9297996769550045495326) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843418185) (lf 1022408385615937568) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121147479) (lf 828759099599880230) (lf 8121147479) (lf 8121147479))) (node (node (lf 7748434236364146507923) (lf 139646903238710) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025301) (lf 9372080992216517935150) (lf 134702591025301) (lf 134702591025301)) (node (lf 16577650887) (lf 1022425979815510078) (lf 16577650887) (lf 16577650887)) (lf 3326217)) (node (node (lf 34636831121435) (lf 113261241024556) (lf 34636831121435) (lf 34636831121435)) (node (lf 8523341879) (lf 954875279242330188) (lf 8523341879) (lf 8523341879)) (node (lf 108203214782563847118798886) (lf 7231844330904412749838) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3522871))) (node (node (node (lf 1105927) (lf 3506545) (lf 1105927) (lf 1105927)) (node (lf 12416524453) (lf 14227898452) (lf 12416524453) (lf 12416524453)) (node (lf 15638012101) (lf 1022398488803180558) (lf 15638012101) (lf 15638012101)) (node (lf 17114718439) (lf 7231844337501482516506) (lf 17114718439) (lf 17114718439))) (node (node (lf 1171471) (lf 1106040) (lf 1171471) (lf 1171471)) (node (lf 131404458762415) (lf 1035914782559731742) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430150867) (lf 1022431475628900388) (lf 14430150867) (lf 14430150867)) (node (lf 1693419988130267224) (lf 1153025970023153712) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 47830836387863) (lf 963886877416013908) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416516248) (lf 9372080995515052818484) (lf 12416516248) (lf 12416516248)) (node (lf 977398781112287384) (lf 140753059471464) (lf 977398781112287384) (lf 977398781112287384)) (lf 3293461)) (node (node (lf 10805829783) (lf 117659421818926) (lf 10805829783) (lf 10805829783)) (node (lf 105015844126878) (lf 963886876006727764) (lf 105015844126878) (lf 105015844126878)) (node (lf 62129454243913) (lf 7674521155976508391444) (lf 62129454243913) (lf 62129454243913)) (lf 3178821))) (node (node (node (lf 335897) (lf 3375485) (lf 335897) (lf 335897)) (node (lf 11611234443) (lf 983130) (lf 11611234443) (lf 11611234443)) (node (lf 44535388872717) (lf 1022405086275698708) (lf 44535388872717) (lf 44535388872717)) (node (lf 679987) (lf 828759099197227040) (lf 679987) (lf 679987))) (node (node (lf 2214731791) (lf 94566926385196) (lf 2214731791) (lf 2214731791)) (node (lf 7583703087) (lf 94565516623916) (lf 7583703087) (lf 7583703087)) (node (lf 5704818709) (lf 855780692867924016) (lf 5704818709) (lf 5704818709)) (node (lf 1153060609606975676) (lf 140750240546878) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 2214797333) (lf 7517011975) (lf 2214797333) (lf 2214797333)) (node (lf 9224227824150620029098) (lf 139646433181750) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 17114521807) (lf 7231916387398939181068) (lf 17114521807) (lf 17114521807)) (lf 3277089)) (node (node (lf 1297054836638023696) (lf 126455917625396) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 13356277955) (lf 116556286525524) (lf 13356277955) (lf 13356277955)) (node (lf 15638003880) (lf 972878684514615316) (lf 15638003880) (lf 15638003880)) (lf 3490127))) (node (node (node (lf 1646745) (lf 11543830572) (lf 1646745) (lf 1646745)) (node (lf 90673421238059478307651596) (lf 17046683768) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12322920481182758551622) (lf 1022420479572934678) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8389599349) (lf 7674728328156437577760) (lf 8389599349) (lf 8389599349))) (node (node (lf 11879587985) (lf 954862085975212084) (lf 11879587985) (lf 11879587985)) (node (lf 3959873587) (lf 1135001672419770412) (lf 3959873587) (lf 3959873587)) (node (lf 48934106488855) (lf 17181376611) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445881521099734106302) (lf 1153030369009254462) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 50031738707987) (lf 112160789856286) (lf 50031738707987) (lf 50031738707987)) (node (lf 11658900734477227950124) (lf 954865381624414266) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1859683) (lf 5682272792713718054926) (lf 1859683) (lf 1859683)) (lf 3440941)) (node (node (lf 99517145063587) (lf 112162668904506) (lf 99517145063587) (lf 99517145063587)) (node (lf 954875284410613892) (lf 139646433427546) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1958115) (lf 8559982887014198624278) (lf 1958115) (lf 1958115)) (lf 3342681))))) (node (node (node (node (node (lf 155659) (lf 3539291) (lf 155659) (lf 155659)) (node (lf 810742502000967812) (lf 12483067962) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 98531217785703672605851654) (lf 138546787516516) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1663147) (lf 7010483406417541988374) (lf 1663147) (lf 1663147))) (node (node (lf 1812045835) (lf 1089590) (lf 1812045835) (lf 1812045835)) (node (lf 103915460059277) (lf 9371729702649489375262) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027448519) (lf 140752723296278) (lf 14027448519) (lf 14027448519)) (node (lf 8389566549) (lf 7969930276531855818784) (lf 8389566549) (lf 8389566549))) (node (node (lf 1812111379) (lf 98963563118599) (lf 1812111379) (lf 1812111379)) (node (lf 12550824099) (lf 954858784151748654) (lf 12550824099) (lf 12550824099)) (node (lf 14564384979) (lf 882808887701962812) (lf 14564384979) (lf 14564384979)) (node (lf 3260675) (lf 1153030369411907652) (lf 3260675) (lf 3260675))) (node (node (lf 10404369013426501148682) (lf 10604019742) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 103916332548268) (lf 963872582355566650) (lf 103916332548268) (lf 103916332548268)) (node (lf 1892579) (lf 7231799294908138962958) (lf 1892579) (lf 1892579)) (lf 3260721))) (node (node (node (lf 1597603) (lf 3359083) (lf 1597603) (lf 1597603)) (node (lf 2751782949) (lf 116562057658446) (lf 2751782949) (lf 2751782949)) (node (lf 5973286981) (lf 1022407284762116108) (lf 5973286981) (lf 5973286981)) (node (lf 1957999) (lf 1153024868766679062) (lf 1957999) (lf 1957999))) (node (node (lf 9887797105876965343236) (lf 819207) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 26941189316623) (lf 7896161313535881281566) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027448521) (lf 1022421579755667488) (lf 14027448521) (lf 14027448521)) (node (lf 7986798679) (lf 1153025969352065062) (lf 7986798679) (lf 7986798679))) (node (node (lf 83418980840614172431630340) (lf 1135009369605242938) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857884217955877012) (lf 954862083760619572) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1777753) (lf 1044959921273897028) (lf 1777753) (lf 1777753)) (lf 3326221)) (node (node (lf 34636696870935) (lf 126455380754476) (lf 34636696870935) (lf 34636696870935)) (node (lf 34638576148511) (lf 112157703045196) (lf 34638576148511) (lf 34638576148511)) (node (lf 135805189808295) (lf 7674638246268285353998) (lf 135805189808295) (lf 135805189808295)) (lf 3506491))) (node (node (node (lf 1171591) (lf 3539315) (lf 1171591) (lf 1171591)) (node (lf 1400875) (lf 139652204838996) (lf 1400875) (lf 1400875)) (node (lf 5302231115) (lf 1022408384407977998) (lf 5302231115) (lf 5302231115)) (node (lf 62129454063665) (lf 855785094605422618) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 96216999387275) (lf 17046741118) (lf 96216999387275) (lf 96216999387275)) (node (lf 7010555477762724118670) (lf 1144001175227334686) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 963886882651390098) (lf 124806919143462) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2072827) (lf 1153035865627951152) (lf 2072827) (lf 2072827))) (node (node (lf 84023517546404981246148614) (lf 116555749425159) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 32439015923739) (lf 116554273030198) (lf 32439015923739) (lf 32439015923739)) (node (lf 8389353557) (lf 1153003977374351372) (lf 8389353557) (lf 8389353557)) (lf 3277079)) (node (node (lf 105014032031887) (lf 11677925422) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228358193) (lf 116556286345300) (lf 4228358193) (lf 4228358193)) (node (lf 62129454227497) (lf 7674566191972782178324) (lf 62129454227497) (lf 62129454227497)) (lf 3342661))) (node (node (node (lf 1253511) (lf 3539325) (lf 1253511) (lf 1253511)) (node (lf 12550758539) (lf 983140) (lf 12550758539) (lf 12550758539)) (node (lf 114912724082829) (lf 1022420479438716948) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007219) (lf 8560081971703559094304) (lf 2007219) (lf 2007219))) (node (node (lf 5435957261) (lf 927837189676056622) (lf 5435957261) (lf 5435957261)) (node (lf 91882494582086001678942224) (lf 9371864818334892130348) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311307415701) (lf 140749300326448) (lf 119311307415701) (lf 119311307415701)) (node (lf 14093884496544902529086) (lf 140750777417798) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12416393367) (lf 1135033558861054054) (lf 12416393367) (lf 12416393367)) (node (lf 1548349) (lf 139646433361974) (lf 1548349) (lf 1548349)) (node (lf 1777873) (lf 882806691430170636) (lf 1777873) (lf 1777873)) (lf 3260709)) (node (node (lf 12013838499) (lf 12482723894) (lf 12013838499) (lf 12013838499)) (node (lf 1613893) (lf 117655797973078) (lf 1613893) (lf 1613893)) (node (lf 909411) (lf 8560172037099036901396) (lf 909411) (lf 909411)) (lf 3342673)))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 1138821) (lf 1138821)) (node (lf 30239724199971) (lf 138550948364346) (lf 30239724199971) (lf 30239724199971)) (node (lf 127008023109831) (lf 1135033558256975974) (lf 127008023109831) (lf 127008023109831)) (node (lf 8389533805) (lf 8560009908611962896406) (lf 8389533805) (lf 8389533805))) (node (node (lf 9597722763) (lf 12483354682) (lf 9597722763) (lf 9597722763)) (node (lf 103915728511117) (lf 954849988058726430) (lf 103915728511117) (lf 103915728511117)) (node (lf 131405666967695) (lf 124806919045146) (lf 131405666967695) (lf 131405666967695)) (node (lf 7852433461) (lf 7674593222366639472676) (lf 7852433461) (lf 7852433461))) (node (node (lf 12013707411) (lf 102263507337270) (lf 12013707411) (lf 12013707411)) (node (lf 33538661720085) (lf 9298113871936450363438) (lf 33538661720085) (lf 33538661720085)) (node (lf 14564384919) (lf 972880880249536572) (lf 14564384919) (lf 14564384919)) (node (lf 3547567) (lf 1153040265016705092) (lf 3547567) (lf 3547567))) (node (node (lf 86871821664394) (lf 138549069316126) (lf 86871821664394) (lf 86871821664394)) (node (lf 1564735) (lf 1135009369000984634) (lf 1564735) (lf 1564735)) (node (lf 64328745918533) (lf 828747003361181710) (lf 64328745918533) (lf 64328745918533)) (lf 3424565))) (node (node (node (lf 172037) (lf 3539307) (lf 172037) (lf 172037)) (node (lf 7046766629) (lf 126457662455886) (lf 7046766629) (lf 7046766629)) (node (lf 7047159881) (lf 846753702403866636) (lf 7047159881) (lf 7047159881)) (node (lf 7584210991) (lf 7674728322658879438870) (lf 7584210991) (lf 7584210991))) (node (node (lf 112711552835723) (lf 917509) (lf 112711552835723) (lf 112711552835723)) (node (lf 91277957943850287122169870) (lf 963857187716382750) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 941365585509941392) (lf 1044959918857977888) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17114783959) (lf 936849889374634032) (lf 17114783959) (lf 17114783959))) (node (node (lf 117110136316053) (lf 112159112495180) (lf 117110136316053) (lf 117110136316053)) (node (lf 11437512784544503578646) (lf 963869283820683316) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12691760790363645214744) (lf 1044959921408114758) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3260687)) (node (node (lf 10551816850933027094542) (lf 139649520484396) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 34638307647519) (lf 112158240014412) (lf 34638307647519) (lf 34638307647519)) (node (lf 9076843046387410583718) (lf 1153024868229808142) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3350935))) (node (node (node (lf 139271) (lf 3424633) (lf 139271) (lf 139271)) (node (lf 3959808043) (lf 14362214486) (lf 3959808043) (lf 3959808043)) (node (lf 13758980291) (lf 1022420479036063758) (lf 13758980291) (lf 13758980291)) (node (lf 13577312605488242360368) (lf 1153025968546758682) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 6420178585566483398790) (lf 86870345056286) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781505959783715618958) (lf 6641611587432091074604) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 48933972369429) (lf 1022425978204897318) (lf 48933972369429) (lf 48933972369429)) (node (lf 8389566525) (lf 882808893406216252) (lf 8389566525) (lf 8389566525))) (node (node (lf 963853893275631750) (lf 117655261069317) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 94905178115550791936065562) (lf 1144030862041055286) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 191323345420364) (lf 7231844329804901122060) (lf 191323345420364) (lf 191323345420364)) (lf 3244315)) (node (node (lf 10671546511) (lf 102266661453876) (lf 10671546511) (lf 10671546511)) (node (lf 175926021685296) (lf 116556286427220) (lf 175926021685296) (lf 175926021685296)) (node (lf 66528037642281) (lf 828759098391920660) (lf 66528037642281) (lf 66528037642281)) (lf 3260743))) (node (node (node (lf 1253509) (lf 3441023) (lf 1253509) (lf 1253509)) (node (lf 33538393350181) (lf 15436021862) (lf 33538393350181) (lf 33538393350181)) (node (lf 1062963875027697860) (lf 1044959918052671508) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2056419) (lf 936849888300892192) (lf 2056419) (lf 2056419))) (node (node (lf 9731956877) (lf 95666438078510) (lf 9731956877) (lf 9731956877)) (node (lf 97318457409704) (lf 9298122878036193493036) (lf 97318457409704) (lf 97318457409704)) (node (lf 972894631594852500) (lf 103366441852988) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 17249067255) (lf 140753059119208) (lf 17249067255) (lf 17249067255))) (node (node (lf 14563877013) (lf 139646903238776) (lf 14563877013) (lf 14563877013)) (node (lf 33539064504365) (lf 918836585276473402) (lf 33539064504365) (lf 33539064504365)) (node (lf 1712289) (lf 1153029266142167052) (lf 1712289) (lf 1712289)) (lf 3211559)) (node (node (lf 55528894275619) (lf 14362001462) (lf 55528894275619) (lf 55528894275619)) (node (lf 97926681115941660810297348) (lf 126450683117658) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1007659) (lf 1153040261795479572) (lf 1007659) (lf 1007659)) (lf 3473751)))) (node (node (node (node (lf 1138823) (lf 3424613) (lf 1138823) (lf 1138823)) (node (lf 127005338443943) (lf 117661435084876) (lf 127005338443943) (lf 127005338443943)) (node (lf 8486466157489772093574) (lf 138546787582064) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7315693645) (lf 828759098526138390) (lf 7315693645) (lf 7315693645))) (node (node (lf 10403045515) (lf 13825531982) (lf 10403045515) (lf 10403045515)) (node (lf 8707709976289488486564) (lf 7600896314765679738910) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1712209) (lf 1022435873004388378) (lf 1712209) (lf 1712209)) (node (lf 2023543) (lf 882806693040783396) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 8926396470) (lf 14161207443) (lf 14161207443)) (node (lf 103915996995733) (lf 1135002771931398190) (lf 103915996995733) (lf 103915996995733)) (node (lf 14430134471) (lf 140750105632828) (lf 14430134471) (lf 14430134471)) (node (lf 3227913) (lf 1153049062452035672) (lf 3227913) (lf 3227913))) (node (node (lf 1302559) (lf 11543167020) (lf 1302559) (lf 1302559)) (node (lf 8523341883) (lf 1135009369001230394) (lf 8523341883) (lf 8523341883)) (node (lf 1892455) (lf 6493974567954688507918) (lf 1892455) (lf 1892455)) (lf 3408183))) (node (node (node (lf 1220741) (lf 3441009) (lf 1220741) (lf 1220741)) (node (lf 12416524455) (lf 139651802185806) (lf 12416524455) (lf 12416524455)) (node (lf 15638012103) (lf 1022431474018287628) (lf 15638012103) (lf 15638012103)) (node (lf 8523735119) (lf 6493974574551758274586) (lf 8523735119) (lf 8523735119))) (node (node (lf 7527046280383705464964) (lf 983045) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105015240155303) (lf 86869472395294) (lf 105015240155303) (lf 105015240155303)) (node (lf 6107619411) (lf 1022420480512458788) (lf 6107619411) (lf 6107619411)) (node (lf 1693419988264583272) (lf 1153024870511509552) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 954862087049461892) (lf 113258624057422) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12416614568) (lf 1144013269855141940) (lf 12416614568) (lf 12416614568)) (node (lf 14564384981) (lf 140752723771472) (lf 14564384981) (lf 14564384981)) (lf 3195157)) (node (node (lf 10805829787) (lf 112161863598126) (lf 10805829787) (lf 10805829787)) (node (lf 140200551866543) (lf 1135020364117442638) (lf 140200551866543) (lf 140200551866543)) (node (lf 66527500755045) (lf 5682272796012252938260) (lf 66527500755045) (lf 66527500755045)) (lf 3473729))) (node (node (node (lf 204817) (lf 3539321) (lf 204817) (lf 204817)) (node (lf 11745468587) (lf 819290) (lf 11745468587) (lf 11745468587)) (node (lf 44535388921869) (lf 1044959917650018318) (lf 44535388921869) (lf 44535388921869)) (node (lf 974947) (lf 828752502127362080) (lf 974947) (lf 974947))) (node (node (lf 7600842271574514024582) (lf 837764097616855084) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 62125695688749) (lf 810742496966901804) (lf 62125695688749) (lf 62125695688749)) (node (lf 5973385285) (lf 124806919225392) (lf 5973385285) (lf 5973385285)) (node (lf 141304224653501) (lf 936853188446388286) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1677910037) (lf 126452763508836) (lf 1677910037) (lf 1677910037)) (node (lf 103916399648923) (lf 7516930102) (lf 103916399648923) (lf 103916399648923)) (node (lf 2089167) (lf 1153011673955860492) (lf 2089167) (lf 2089167)) (lf 3178785)) (node (node (lf 1318945) (lf 117659824472116) (lf 1318945) (lf 1318945)) (node (lf 175925887369248) (lf 1035944470581657684) (lf 175925887369248) (lf 175925887369248)) (node (lf 128108541313192) (lf 846777894948012052) (lf 128108541313192) (lf 128108541313192)) (lf 3408207))) (node (node (node (lf 1384593) (lf 10603446277) (lf 1384593) (lf 1384593)) (node (lf 90671650296583557193433100) (lf 16912449648) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1062963875027648652) (lf 1022407285433204758) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1728691) (lf 1153024869437767712) (lf 1728691) (lf 1728691))) (node (node (lf 10805715085) (lf 837768495663366196) (lf 10805715085) (lf 10805715085)) (node (lf 1466419) (lf 1144008871808630828) (lf 1466419) (lf 1466419)) (node (lf 1098997070629994644) (lf 124808529903696) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 17249067199) (lf 1153035866433257532) (lf 17249067199) (lf 17249067199))) (node (node (lf 7969822190145161576596) (lf 98966650126366) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8389107765) (lf 927843783860142138) (lf 8389107765) (lf 8389107765)) (node (lf 17248755873) (lf 5682263785514463297550) (lf 17248755873) (lf 17248755873)) (lf 3326247)) (node (node (lf 88253503491431971867082756) (lf 983094) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7822338331541218279556) (lf 138546787516506) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1941731) (lf 828747003898052630) (lf 1941731) (lf 1941731)) (lf 3211609)))) (node (node (node (node (lf 1335435) (lf 3424615) (lf 1335435) (lf 1335435)) (node (lf 1035920284480454790) (lf 13691125836) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5436416071) (lf 1022398488668962828) (lf 5436416071) (lf 5436416071)) (node (lf 7315497005) (lf 855785094336987158) (lf 7315497005) (lf 7315497005))) (node (node (lf 13624369291) (lf 14362402902) (lf 13624369291) (lf 13624369291)) (node (lf 8707709976289488437388) (lf 918821192918990878) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12396576851988690042896) (lf 1022413883174158368) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8121147447) (lf 1153018272770555942) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220629) (lf 954865384510095418) (lf 1220629) (lf 1220629)) (node (lf 6936804533563976614036) (lf 98963563135028) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430036119) (lf 1022431477373730878) (lf 14430036119) (lf 14430036119)) (lf 3178765)) (node (node (lf 18144022421519) (lf 116559775957036) (lf 18144022421519) (lf 18144022421519)) (node (lf 4228243487) (lf 9371909871923351961676) (lf 4228243487) (lf 4228243487)) (node (lf 108203214782563297027211302) (lf 7674566188674247294990) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3359035))) (node (node (node (lf 122887) (lf 3359091) (lf 122887) (lf 122887)) (node (lf 15637749925) (lf 126458065109076) (lf 15637749925) (lf 15637749925)) (node (lf 14564335817) (lf 1022399588314824718) (lf 14564335817) (lf 14564335817)) (node (lf 16040911055) (lf 1153009475872096282) (lf 16040911055) (lf 16040911055))) (node (node (lf 43433863667727) (lf 16912449541) (lf 43433863667727) (lf 43433863667727)) (node (lf 131403519221903) (lf 86868935606302) (lf 131403519221903) (lf 131403519221903)) (node (lf 14295916739) (lf 1022435873675477028) (lf 14295916739) (lf 14295916739)) (node (lf 1024123) (lf 7674728336952530599984) (lf 1024123) (lf 1024123))) (node (node (lf 30238650327059) (lf 116557158760532) (lf 30238650327059) (lf 30238650327059)) (node (lf 101716906541208) (lf 954876376337989686) (lf 101716906541208) (lf 101716906541208)) (node (lf 6107586587) (lf 5903597691702104670220) (lf 6107586587) (lf 6107586587)) (lf 3326229)) (node (node (lf 10805829775) (lf 11677679662) (lf 10805829775) (lf 10805829775)) (node (lf 139650796044462) (lf 963886876543598676) (lf 139650796044462) (lf 139650796044462)) (node (lf 66527500755017) (lf 1153003977911222292) (lf 66527500755017) (lf 66527500755017)) (lf 3195205))) (node (node (node (lf 598041) (lf 3391869) (lf 598041) (lf 598041)) (node (lf 11745452195) (lf 16912449626) (lf 11745452195) (lf 11745452195)) (node (lf 5436448781) (lf 1022407285298987028) (lf 5436448781) (lf 5436448781)) (node (lf 111830139851395718072385586) (lf 7010555469509138186272) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3288473615) (lf 94566926450732) (lf 3288473615) (lf 3288473615)) (node (lf 3288702993) (lf 1144008871808253996) (lf 3288702993) (lf 3288702993)) (node (lf 119311307530437) (lf 1022425978875985968) (lf 119311307530437) (lf 119311307530437)) (node (lf 1153060609606910140) (lf 936856486981271620) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 5972893717) (lf 8926462052) (lf 5972893717) (lf 5972893717)) (node (lf 9224227824150620029082) (lf 7517012022) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14430101663) (lf 7674638245168773726220) (lf 14430101663) (lf 14430101663)) (lf 3326241)) (node (node (lf 88521290481808) (lf 12080513076) (lf 88521290481808) (lf 88521290481808)) (node (lf 14161584323) (lf 1135023662652325972) (lf 14161584323) (lf 14161584323)) (node (lf 909421) (lf 1044936278552674324) (lf 909421) (lf 909421)) (lf 3178833))) (node (node (node (lf 1646761) (lf 11678031918) (lf 1646761) (lf 1646761)) (node (lf 90673421238059478307602444) (lf 139654889193596) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12322920481182758551566) (lf 1022425977131155478) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8121131109) (lf 8560172043696106668064) (lf 8121131109) (lf 8121131109))) (node (node (lf 14027071633) (lf 98964972716084) (lf 14027071633) (lf 14027071633)) (node (lf 3691405347) (lf 1144008871808729132) (lf 3691405347) (lf 3691405347)) (node (lf 65426915254295) (lf 17181728952) (lf 65426915254295) (lf 65426915254295)) (node (lf 17249067261) (lf 1153035866567475262) (lf 17249067261) (lf 17249067261))) (node (node (lf 50031738707979) (lf 113260301500446) (lf 50031738707979) (lf 50031738707979)) (node (lf 103916399665325) (lf 954865382295502906) (lf 103916399665325) (lf 103916399665325)) (node (lf 827491) (lf 5903633721598635327502) (lf 827491) (lf 827491)) (lf 3457325)) (node (node (lf 99517413499043) (lf 113262180548666) (lf 99517413499043) (lf 99517413499043)) (node (lf 954875284611965060) (lf 1144052852273938522) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1958091) (lf 1153006177068728342) (lf 1958091) (lf 1958091)) (lf 3359067))))))
set_option maxRecDepth 524288 in
private def p28120 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bb478c87dca0db03d4242906a8907120c1f08412a0d7026c06850698d861b145c750658c3207d413c4ea79b620a9c7534e3da0ca288a704c1b70af536766ce8e09034a38f2833c0170032063a832ca450a8a297a434c5810c6a1aa44345063849e1e7e1d6879e90d308442ce479f8c721afc43447118e221e7a830c89311431524450505f8d0a1854368c6bf0da11dfe41d877ea0bb0e7446a4f8f849e3ffa797c24f1e5d21a63688f8f10d11f6e41d87daa0b7219c3dc83ce9f971afc7e586d0a0af07d482b477d83ea1df282cc2fb0621415e30c857f0d1a0dd417c859320ab0c4440cc81910761e42829c24b06d63ffa3bec68d0afe186416a824906ea164c13c881710a21df2156c2d50559414617c832c9e833d0432f504f844e335281cd03900c5413615a82bb06c9412e03190390159412679e87b0855b0924156481f903e21443ec504790762062394c03f10b21ca406150458c62166a38bc8490e2e018a821c7e703ba1ebc3af501d80c640740fb5041902e2144431503f856e08723fac7f50e8321643a0502382e2408a420c8611082197a815c1dd20561d1281ec7f70e6f216c39b503b884e14d281cd0270e2940de08281448e4305a40a54187830e1c8281ac32f10de1e664288798a0671a34421c8511086197a3c6c8610f191fe642487f8a0631d5c817c8590e5140b63fc902b90921d6a7d7c6a10c62125420086ed1f5e166a814c7e1204f216c390502582e6408e07e8080a04303fc040501f80c607e480ec7630e29406e2a38a56a03314d438cc0630e321fea80bc42b02c214d425190158ff221243f1476590921d924b2c96312ca0202807c0f501013c7e78f83ce832705d40404191832600740c844f7869a403c2a144ef89de199427b501387c60f74276501186120c1c7de4fc58d92190c7e2500f8f521eec403500d8d921ab431e86fc9feb1b141d48fd29fbf1aac7fa4f918d8e3e427d1cfdf0df91fb642887ec904f17cc3248fa3104d402e40887dc9f8318ac3518fc0a013040404050078f761ea2802c79b104320ec4104f938d8a0ea47c9500385aa0aba434c8690f3e1b9e36086e70cb20d22800cf3d10b93ffe36283911f253ff61ca8f229ff71b2c36d866706b93fe63098f9a8fab21ac3ea4ff781e603427fac14106653fce201859a9fe316d43254fef8baa3fb6120833e9fd711342374fe9887a02027f3c1dd03021d5c3a6c8590e993f9638c80629fc708fc2ed4fe1896e140a388c7110ef13f7e336835c9fbb18ac372482b905617ca42fc6bf0d461ba2385c70b10bd3f6e24c864c9fb3098430447ff90d61ffa375c6c10dd53f5e31b86ea8dc31b2c3704fd590be21843d94fd38d4a1ba27e8c11302a53f3e34884f085e312fc260802885df0bc403b82ee9f9b18e436086a507621b9a7e5c7851f931b0435086310dcd167e2c0859e9f8f11347d04fc5876e1bf27e1c5870b1608727e0c8290dc9201638888270be51c3638688049f7f21844004fbd88a2113c0144f3b9e7620027ddc025031d3ee633c83e5813e0f9408d80289f6f0e0c31182969f6b0adc1794fb385c2192a7d8c6910a6e13c27d7cf9510dd3eb62c4858b00513eae35186e49f53188436f4fa790be218441a4fa59e3a20ca7d1c86b10653e863128f789f3f18ac7cec6c10dcd3e6e170864c9f33033413083b505993e5e13082cc8f0b3e3c434470f8e1e1e127cac851103d0ce619c85f29f270bf41a446e58d821b927c8c6910db13e3e435885c8f0720ec3c14f8d8f0620ec4384f8b81ae035400e807502993e2610d8641043d1c6641887189f0f0f742094329807208cc0f18204863f0c7c33383289f0b012c11a82b7043502ce01a828f01653a1e39b818790b61d620c2c187000e0612087c111021e19e202ac05900aa021c0524e8586020d72283c5070a1a19e2741ce831d0a107c7434f839cba08c47394e83884210ac7414f81806e05b40404f698b4610dc7b445a58b0e16943044f7f83c6080a7bec23504660a5a744cf7d1cfe1094744449189220f842084f7d885a10a473e4f7b886210cc2374f798d96096c3044f7782ea110c7b74f758c7e11343044f6384ae3d8a7b9c0090002136c1f54f718012000426e83ea9ed3012c7b44f6f809608dc0404f6d821a04c27b5c10d02da04c27b4c21f004e10527b3c51d0a2e19e27b2c17103bd3d8e32082ca9ec3013421b80809ebf3a343238e8a9ebb0a3c17a4f5b8b0e1b2435686789eb3043418d81309eaf3d3405a8f558c4a0a5a7a9c35503193d4607b81de9e9f0cf403e85da9e9b00d4059476390b61d8a7a4c04b1e913d2e119804b03c6087a7a4c21f002602023e4c8590f913d1e22080809e8b2174388879f107e0d242f6865e9e8717842f2865f06923d0642188510f453cfe08581369e7b21ac3cf4f3b8e1621b2795c57f0d1a18647954f3986020c9a370c35f06c2199c2fd86e08f731c3c3dc4f3782f60d4279ac14103593cce344861d06f61b42794c34b0caa3ca2798c86d0f4321843d04f2f85f60d22796c6c70dc13cae0fa85949e530d342f286d09e4f1ca442c87de905317cc436833990c220a219bc33900f60cda792c6830d713c8e361817b06993c8616a863907420f3c3738f1f8f623c7643588689e371a443704f198e1a21ca20cc3e10831175603a807b05e9174e2e9807f0ba9) (q (ReplayFast.packedGroup 6 0xdb479451018c461b6a87fc6950cf143f603a8132a1f707b42c9440f8c7e1ac420785a8a1f3110c2ee50f783ea1a342c950f5876620c2879c2f9108543c62f88350a1df0dc442750ed8c721baa875c6930db543a612b8608a1cf07d418850e586ee0f42871c23b05e51c3e225863b090117ce38785f2a1c305042948502a1bf05042018504a1bb058c0a550058d52084443490050659436e40b86b8a1b302fc31d82aea1af19f43438bdca1ab05047f050d382821aac7f050d1889602fc31d847ea19f0bf41a54fb982d20542430c7930cbd1bd6321826110c11bc637a86f11f723de2866c3f909dd432e2f88542a1930b541e750c782e20cf2862c3f309d9430e1808322a1830d540c850bf82ca052a85ec3811e5942ee1b5824b069942e63228608a16f205c3d150b584b60d72859c3010cf142c604c80d6a15f096c74250ad84ca42ae13382f0a153024c7a650a783fe0a5a7ebc3a31fad429630e83790da1428e1d186e8a1431004280509f8b6610042d4509d8f0a1b4284dc6410b51426610584010b61425e1ee8410a12b1b44800834aa12712ac849482d8fe220b2849c1df0af5424631e86ad086a110c2d4508f8c7a1ab42d885a9211b08e42ee508b897a13b2131c1991c55031e13180c7059942261fc84eca10f08e410d508582da0cd2841c3eb0f8e018a840c67f0b2141fe40e886aa0fb21ac35a907b8fd2212a83cc26105a141de04b80cea0eb1c2c4265073822641c60b3814aa0df0094209506d8cfe16dc35b48238d72205c401481d889612dc40e88231f7e402c3f8854309020694282506b84561c5a826c16d0261412e130835ca08b025c06b503f821e04c281bc09701a1408e07a80d4a02f188436c4ff39b4206846c44fd38226052a7e0c54716ad3ebe12185da8fb31f643f685009f4703cc06a4f8b87ba10527b9c7030e0d3d7629486b49eb31b047d74f57805a412a27bc6c509ed3d0e3608fc095a7011c5694f37806a3d5a2f1c5e31e853ca635f8f289e431b047904f2f81d6405a435c6a71fe521863648fa290b709047a748598d8a3cda428c6cb2099213e3628f2e9093010481b48478b024112422c04b207d20fe12090229077059c19a483980923e2a418c6c11fa504e601a8138905f109c7b9481b82da3d6240ac0f91eb90d36362834c8b2315fc2c84123805e048a2cdc5810b3507e601881f883f700c40fd41f7806207da1f6c03307d90fae01983ea87df00cc1f740a9805a02a2055c02d0155029601680a4814f00b405340ad805a02b20a3c041028d05160208144828701040a14127805e049a060c03f0181031601f80c4818700fc061421580860852109c043042504a6017812887e300cc1f84125805e0492203c045080d10260228408880b0114202440b808a102a374c6c10dd116762c0859c8ef721843bd481190c2205238ec86b0e391fa6435881a8fcb21ac3f4479590d61e523a9c86b0ea50036418800c8f8720c43e1477390621dca3b3c8310ecd1c9641887248f0f20c43c3472f90621cba3e7c8310fc91f3641887ce8f8321243e0477190921dc23a2c8490e891ce642487388f7721243e6479d8f761e723c9c7bb0f251e063dd87808fe320443f8475590221d52415c83b1055209641d8838902f2144427478f90a21e3a406c851102d1ebe3d7880c8f8f1ebc3e3480f8f5e20923fec7af0ff91f9e3d787e68fa31ebc3e84789901e1e223bac80f0ee91da640787688e0b216c382480990b620223dfc85b0f7d1c0e42c87028edb21643b6465f908e197a416c8450cbd1c7641f865e8be720bc2f9471b905a17ca031c71d00c51c5638d80628e271c5403147078e26018a006c70700191c26384800c8e0b1c1400647a98f521eec43a8f9c900321b443088010a853f5e3608fd686931b141a443518d8a0d421a5c6c506950d3e362834e8a871b0c2a145938afe164a2cac57f0b29120e0268482a0d3011c835472180921c827fbc0471fed3e260258f88816703e40594f1b8d8e3c6a7c3c04d1f0d3ede12d8fb69f3319147cc4fd180923f427d4c6c71f513f0e31b8faa9d0b1b2c7424491809a12427bfc2331efd3dae01b8f6a9ed308e47b44f6d806e3db210dc04b04350876025821c843f012c10f42238096088a20ac04d0829104e0268412882301342084417809a105a20cc04d08311bf636486fc8443012c11042038072080a1b2c6cb06c91b7636386dc817300d405c40b5806a02d20f5c58b03d504de01b8136826700dc0994131806e04c2069c04701a5035e02380d68b63161c2d84f3f806e3cfa0a6c0490299053e024814e82a701240a941518092054206ac04701a9033e02380ce81a3011c06840b7806a02da05dc035017504d601b8134829701240a54f33806e04e22d7c5870b5d16b62c385ac8b57161c2d545a98b0e16a2104c0390411081601c8204840f00e410343f980760fe21fbc03b07ed0ff601d83fc87f700ec1fd43ff80760ffa1aec6cb06b90d7e365835e86c31b2c1b043638d960d8a78cc6bf1e651b7e36386de8db71b1c36d46d98d8e1b626abc04720d92c5e35f906895fb012c7e1427384e609bc6ab47038e060032569c0cf0132026c30447dd9b6a066c72a44c5898a0b741708ad2898b2c5c16a8afc8987181413382650cf2130c26280288143181430180a11f591bb6360863708fe) (ReplayFast.packedGroup 6 0x1b441b386c110fe22042c091f710820bdc8d684ed1fd611c485684c1215617d4048835d031e27041c781c70b6a3d628d6d1cf2359475e315885d1e3a3eac4de8551068946b61f391b113810d1619c89c90c1e473c4dc91ad137e475c4dd84bd137a3f0c436834523c71c2c3684345a39e151c1a289baa35b26e48d691f3137546b68e791ad0a4e14dc4e389bd23c63f0c437881723b61ad28d6c3391392183c4d8862b09da271c34c86e510e2411c8ed91aca3ef473c29389c70b761ad28d6c3e7239e16444e049b186722724307862b239e46b4372886d0e1626c436851f58b861ad28f9c3391392151c4df49b186ee26c434a89bf0a8e26ea7bac5871ee947c60bd8dfea3df46d42c951eb873a3e728ebc54722f30ce44e447918d6a41ec2cd4339a39e0ce434889c11376271c3c891d70dfe1b4c4e589c50d3218ac2e1860d0d6e214c82388250b22164c32586491f660f9c1f481ed05a6125c4c989b722f211ba8ebc79123ae1b7c31189c513260bbc1708eb6a3af0ce43c8869313621b7c311837513251e4619c89c723c60d9c4e0869313621a444dd91eb136a0e0c4e0899303ea18648e791d706221e443c9904710ae165426b86b8a3d7478c8e791eb138947b67ce85e9069147ae17d86c50afe170c30686b710a62134823878d1082164426a8312a3d31e3c40b88430626133c35c51e58d6e477640b8836901b0b8413c433986721bfc4e591c7067227148f2899305c2271c37f89cb23ba26d4406862b0d323e7443a87b91e5a0d9c1e751e78d6216a28f2c9c70672271437f89cb23ba26d440683831e593ece3098fb2901b18ac34c91cf0bf6182c31186d71326270417085c30c9620dc419880d1e3a164c7ce81f5071e3a144d851dd86721bfc4e589c70d32271431583971f3a21bc40b91cf0d6e476e2e189c0868f17b41a388408673271436e9017136e0d9c36c86231326476c4da86c50496271c4e085c30afe264c30882e123ba192c41a877b0672116413e51e38d3a1a644de91e18aa6272a8efd1331f39477631591d5939618b48ea51db84d20e0417782e1066e3aca430d15105f22182104c23f0411476617c871ca3af0be44d951d58aae26e28e9c62b072e455a8e8c17b028237fa8e7c9c10cfe271a8e6c39120a6412682483cea3970b841e751c984960d228e3c39d1365471637f8f90a387091419e51a78c561a642e191a71f390d164368fbf10de1afc1b3887f110212c425e89bd137e1a8c225854302f242ac4da8345108615fc4e050ab8cee467485583629fd712947f551c187663cd28d7d1af10e146fe1808f39064205b40994811902220d28dec85510dd46ee2e18593237346d435b51b78b8616428dac811109943ee82390faa3670a7c14d81ff04ba00a28d8c5b50b2146be412864aa35b1a944d951ab9e3a1b921b8c68906e21b428d4cfa50dc9469e7d28648822f045c08a8678a34b023c0778f4d016a456406791a3889a19148c351a18fa21cca8cfd1950e0d049e082812688ef11dc2fc8470a08703ac821849ea33b0c1c1328362a33705ac09947c58ed21f128ccc5990429465e075875b0fc6077424f819708f245623bbc599042a102c3e88776a32b1d043b681430426065c15080ce88d311a41fc51938e261cdc09251918bf6181c239518fa04e02a41348208a31b0c6c09a474b8fa21d2a3c4c3db07d51c5638a878905cd16f6021803103c216f410a876d0ec21c1c2e281f8a3170fac3e38726a22301ec88851898cc219ac27851878c4a43a280fc7b107a116f601885bd0b6a407a8c2c17506791ca60458728a307044c390518188461c5a8bfc07f05e545f68728fd522f7183c34483770da145e62fc8607052d45de31191758d263cb2236c46708da1822272c4df09ca19e28b9c1190cf145c6082812483cf079c10245118a2214f28b7c233043545b62738132a2d7144c0a7516980ee17628b3c10d0265459688a8124a2c7041c0925161890e147c208515f812202d239ec7690e79457604280c3014e409c395515b8246448c0a2474f8212060c0a287450e9d456604780ef01a11b9e78e8f3d0dcd455e362865710561e9443886e68caf195c32d91559f3a3cc41a45153847a080a8a8c2f906213fa601d8fe890ab205c35b47f18fe22152595c68b0d1a19fc595514f896e12cc5e4514d8d3e1a745a9514b8e3a212a820d0410b21452606f80dd1cc5451e04580c2a28b03ac0708d96a2870b0c1e25141885634d289fc16d064d44f66968cd30b3234e289dc4d9024944e603e807f067944de03b913697cb01dc03a833e9677059c19e4b2d965a2cec3478be4965b1a043418b2ca26f01d419e42af849e0aba7c5c4311f1544d63508fc920da44ce40b886e83ef07840fb512f8516080a884c25b225e4422898c16f1e6544be3338362835f1aac1cd8141035e11ec282512d86120d8a895c0f7017544a60b28150a24f03c406a51258246448e39b8742a24302440c7511f812e063a6cdc1a51b354476349838106021b6c2fd8362a2170e6c885482d8b0220b288dc22f1fc944661db82611f8a19b41b251178966438288ac7250e75444e17d83690695444603a82f2a21f09841b2510d8d321ba2263c11b098e00840c7510b82821aac88246f5876e1bd2884c62307061b6a883c1130299441617c832ea2070e7c12490d89e53))) (q (q (ReplayFast.packedGroup 6 0x3e9c326531185ba192a987c43308254c360b581de859f13bc27686951ed90b1e1678601058d4c2e7428693261317ec796530790ea1baa982c86d0f42433a97bd2f708dd4c0e2c483faa36318348d8530181e240da8e0d0f523821d5443952ff89fa3bd297ec0911e994bee35385291eb14be633e8992a5ef18947a684769d2307d4748517182ae45c28b9c51f02991dde06880cf08f20a843bb411b823645ca97ac45f25e7021406d80a6a5e301ec03b81de8427078410952ef806610947f252ed803200440b7843f01014bae0718087246b48d405352e9886a0202973c08b25394b960d4929ca2c310cc8b052e3839e486a970c493037e456296fc46b01694b767f2875d03b94b6e24680f501a13aa622085dc866b05d419a429f866e3aa214ac2950bf60a7a96cc50f0a794b5e27c853ca5ab06cc8d245238a4614ba969c40925260fba968c5a3043d4b3e0ba92cd888614f2965c0f701694b2607b8f4c87ef0f7421883f6a58f039c22e80a6a58b117c05352c3810e029a815c159033240ac0a252c1848a020295fc1b1220d4af604280db01854aee0ba8f6ea57310d420852b78392469295ac10524e94ace04780ef01694ac681387bf255f11841f58009014d3cde0488f36a55b01148c052ab8022006404052a9801e005c040410f821e04ca8c1c1c523050c7623080a6826b04d418a831d0cf14a9e0ae9162a54b046c0ca52a386323daa049c093012a1822950c43d07f54a7e15580c0a53b11ec061529b834a0a9c0605299834a451a8c9c02f232541de017815f0856464a0e3c1c720ed4a5e14882eea2db04348b652958d221b72247c0ef1e991216242848f0c114a4e3df87ca909f0da41c9884ea52319f436846e7872e092c37351778d4a0e7478f8f9c9c7b0e148bb42bf9c7a0afc947854b14314a3e51d82bf8a8e152450a42b5856a0afc304528d838a441a13fc4fd028909de13b85e504fd4a2e21e85dca5131364816c1dd205a14ba943c07900ee0fec942c0270409446e018815b008210bc88d528382b204240cc902b02854a06083927f82be136481ec125207a14ba93ec493082149ee11381e103f549e603a80790a7949de04c82b501a549d60ee8e87024949ce2188493212d3d1e0808f46a4e300cc2138fe4a4df022c060526d8d260812935c297053a03e405a526989fa3212933c0e3015920ee120883aa4cb0f2467a5263812e3eb2659ccb319e20c3c631526181ba314a92ac64719552f2e2dd8bca97af055c0828142975f161c92a8bd707d22ebc5d6c5b5175949562e185b717560fa45ea4d259a4a349c2128d34a09f49548278cc0a4bf0c3c0fb525d807200d414e525b99e20f3466b525982c6042c0994f4f8b0e09147a752278c46489c92bc6631e5944fe19b913f06794956117822b1961349621684291a4940760f0901ca4a7038c0758c36a4a328742db8a1aa49f005c03280b4a49b485464c524b8636481a924c16d248f090419e5245807e311a921c08f01a533166628ce504523352662c2310456331290cc4352431490690a8d3ca47f0a9c62b523d80fa48f28d3c60d234d48562c3921498db05640ae8c83240231b2913c385066e489a91ec07f067d2f760b58f3297af161c5ee8bcf0b6a2f5a3fac1450fea14ba91dc10d026d489e2c385d319f6485690a9223244d48e67b68067240948060b19200a46f038c0438199014a48d60c381dca40f162c90352339e7a1e2a918c01d016948be0ac8144a45b01140208c7ea45713744ea52298cd219cc2c385890a4a121c20952278b0e489653685b714c9488e2dd85c314c548862c385d2a43f08fc102521d9a52136c69d521b891a456290cc5870b12142c20a488391062214040488190fe2204040521788720fe2902c037240948562c3921394ce29d42da8a6ea42305b4799520f8b0e2f6c5204be180c61f1c1f84bdb947e16d451e4bd38b0e2f4c5f085b517b5483610f82c8a41705d40408241047a0a62904c76d0e0d481e11e8204866b091419a5205821a02447d652038c561a647ce51fd808247f46c447198e3214ba8b5c16922d548060858130a3ff0f741fd45238f861fea28dc51b0a4619e28fec0431b4647f459d8daca3fb08dc6d651fb846e087a8fcc10b02c6053a8fbc691202d47ce07c8f4ca3c30c1c132835ca3b716c484385a8a3ab189414e51b78cfe46da8d5c4b70a85436e1ce883121b621ba8bac6a51f3943fe8d5884a835f06bc4e2507f870245d283ec5b7237926de2c386b1136d271e1c090ea936f12f487f4993a13a1b92435c1f510c11d4e2c0886a868b20947d941af938e0d148ed81ae868b0d148ea41af868a272c19c89c9138e41f44de869d0c1e26fc25b91cf0a9226dc4c989b90ab625d44d986b710a6213442588250e161d4c3f2864b0c921b441e681ae93270d144e5907f138618f42c383391392473c2268fa11326475e8528fa71f6541fe4e3907d137a1a744df8345139618a42dd85810aae156c4dc8975080641fa8d6c2f90d561c7283ec34523c116f611785bc9eb318b42c085bb20f926ee0b3815093632194238c8250c910d164df83450672272430791cf23ae1b442a489b7089a11c44e185870c7e3e841bc899288e318ac19c89c913620d148e7860f23ae15444de8fab10de205c438904710da12dc3518549136e129422685471376) (ReplayFast.packedGroup 6 0x4dd2566c37513c92b1e03187e7093d2a5603c807d03bd2a1e34e85290d71208e1708a7883cf2ee40f386ff1045079e5dc838f1d22096c857835d06c219d41848a8703ce2b3454a8623066e2b1c585818f0c82027c7bc41e7871e096c1b0835d215e062c0f38a7e950f0e3c12d836106ba42bc543818b163a079e3338623266a49ac0f38077047602d414d4e9197724df453f4b1d963a0e645b64b0b8992174c7488b0b0aee4d2477584d91bbd4df61c784c926fa2daa748c5c318092fde1ba8e9097732ee49cc855b17ee27e29cdcf7f05920b4411d938ea7332ee43805397892e11da3f4c7e910654e4e0b4814ca1ef1754739c0fd03bd2c664d782e105aa2c625b5cb6b14f930162dd8c0497731bfc5dc8a7c9ccb027c048847297730e041c18b6b94f226bc58dc9e514d643dc4fd4b0b9da20f247394aef82020bd2565c2c91fee0b42563cb6b07362b2a54acb6707362b1a183c30723ca0d92543ca87073e0e6c5854a87950e0e6454a4823a7260e3c5668b1b04b642bc1b08aef066e15c42b485570aa6208a58dc701071e15c42b485570aa62c6c130937515de0cdc4118360963713141778b1b177214a475a83c91cc92fde1cd898e8b3b1a6c31485bb0b3a41ec35b4bb995660e7c5894bb78c2609f258dcb1b073e2b22552cfb323ba4c4a411d14d0d0205e47e88bb707362a945598ab9089614a425b8822976f2a4c5a985291c4606847384aef96d20e6c56448239046150a2cfcaef17ee305c5db8beb158a1a6c319859e95df18a45dc86810b761a6c2ce8f95104220dc4298fb30d6a14a45774bb997f62ee45648bed0d4e167e201881d0b3d4e5636184b510814e4e2ad8700a7230cf4192538f81e60bd297dc68125f54e36410859e959b2b341cd8b6c90bf0e8c42f538b873a45d29c4c261076a0d929c3c3a30dd54e168f29152a707024405c50b78cfe4c7485b90cea7033ecc4028832a6ff170c30690470efe20948c6827d08ba194287dc5c30cfe1834406920305a621c487d8296a2a70c048a9537d8d26478418090af06be454e9be810d1e72454c191537d860246fc101807b047a04cc191537b813e063a9bcc7830f35429e12c90a684df411c412859304de192a9bbc16702994dd61308e84a6e70b7440653719b5a26ec6c44099a08a035c04c8362a6df042c0a6536d8d0a4da48ee931c8be718ec16a82490be54dae17e817b096e3d0486753698b864b929b3c6a51e3a3cf47ce85e91ffd4d9634c86a516954d8e30a86850b254b9631792e4a6c300e4038803700de0cf418f535fa27e0c829aec1ff03d54d6e30685c3208e20948c6845b0c91436634c92328be7112c2f990d8a6b347948ce52338b8646be8de9202901b18ac30692030b8646ba1b7c36903ea0dbc91990588e230da4306880d0e220dba9abc62b06ea0b848bb535586ea0b541249064a6a70e44766500186da093c82f90011ffd20360fa824b10194d461b686d110ba3cf41cb86a51ffe17a484e534f886e10427f8c2dd1fe143d636887858f0a43d29a6c68d263b170c98951e5803e008c0c751c9a3ca192a87bc6190d1a170c98991b521ed3fee311825b1ff543be89992028f0341943c08866a13b42747ce437186e2400487748698b6a21a21b7c2fb06de47225e5c5c317954c4e34f86b6a623057498e4523884e148a944c16125114ad60ac92b4826b05b409a50db8d32436a93ac15d24e93d663538f58a1c31aac87044c38d96130a3d4c6a50f514be63079312a5cb183c98846e786d61b9a815c10920554ac607092e4a5371a6497c50dd81c64ac232bc08b253517be08590dc868f17bc1a345e78bce195a88bc6ab222d4d1617e9344a3b718f48ed51758c5645d2810c04920414b9e07092e6a53b038494e427f82b609fa92fc22724bd31b60b08c6ca46f056491b534b82ba04928aec0db22b9466611591988a23110c288506d8d3641b299dc0f926754cbe246932e88d311042344489886e1222985c381261545b60b7916ca5a308fc94551b784724b420fbc22703ed463630691b6a29305b48c647538c661d4a884c383221144be11d912ea28b03848a4484981da4512423c15710911a863508846908b08d4422413982d604e240dc037103520561208814936b06bc4da448f811e123a9a4c16b22cd49de0799276a3fb00fc8fe51ff886247fa921c0ef24854d1e3108f1aa12f10c484b44838866120a7c3c4311f0d3dfe01c8f7e8f530ea43d48f92a68b092c1d48348a3b71ab48ed534186d20b749a0534386ee0b7482d917aa0b31a0c82c503d82be40f29a0c3932092213a875c38521d54cfe2ef85e522a9064e1208192a67b19042d6533b84760a2c17a533990821e5c196532b81f602ea3e2c4290b1a02d47a6845504d20fc43e2932aa66f10fc29e53358c423cb2999c433090e105a998c43d0bb113ae27184eb0cf116be35885aea65f073c811532d8082056c38b532b845616340f081f8a65303d42469327839240da992c43d07fd4c8e1209111067944ee083815f22754c8601987c10e2e00141f5531f81f24bf2793cf27093d4c7626e9274a637423c2e95319833649ba7a3c2431e8d168604f809d0c1112262d0848908254b7e07d92dea62f090c2ee516f83c645ba810c16520414c5621284d708b6148e29183eaa1671b2c85951cd86d64732989c2e1214a)) (q (ReplayFast.packedGroup 6 0xf4e2a389f0869b012c02685b0855f0b74317834d055e066c1e9452d8d3e0bf41c8914b150e0f441e7832f05ca40aa12ac8670f72217479e8863102e1e6434f82fd22963ffc54383d10d720cbc12a852d03321d3a814cb0505aa2b62541ca83013e151c52d4a83813e2a0c5444aeda052127a544c54714b92a0e943809f140a27c4343855b0dee154c5448a83214a3f54431839b102e2a1c5574a8395062bb488b87f1150d3f568528fd523d12a266e7833726760e6c5578a89150e41d48bd533b8ad23b64904c52914910bfe197833105fe010c9048214a06340c40ee52878a8e027a892d12502853a1e74381dca4d716ec34d86b6a3d30de48e54c0f82f6303a5b5c62d0c95027e5b5809f14f946ee36282fd20a61aac7a0409f96d6027c53c434d8726093c1a645918c32411c3bf859104fa0f9c05184768b2318642c8514b8722433a7aec6811eb92a1e3408a86a1e718b440850af803a04ca7aec69d1eb9196632c8312a0b303ac8155055823606526aec07d00f6177259bc5e90c952b3630981f50b86189c2c9865920a9204624c8648877f18b42e1860d07d212648c688110c91027e5b589fb013e2dac857834784be26ba090c5d5248d027e5b589fb21e62dac8578269013e0d9c4f283470f463ffc09084b514c1027e85790f3066e2dac380809f077e095c3118681166e07b414b82d307222794535836915992cde34f86c50d02189c59b836920b235743c984cb10ae1ae21dfc391066e0efc766910f86d22792879cb6b1c7a1c02857c09f16d62842824c36926a53f6e31485bb15493eee12782dd20920d227bec3031ef916f631e86ad0b550d1e1c883691f760f3c172934105f61a042de412187220da47dd83cf05ca3f6c34f934105f61b1434085ed068e197c4308797109a1e4c0904fdba6820da417d868107223eec86783cf0f460b942dec78f0f32205c82c8121862604842de43518d8a200c4038843200e17b41a84fbb8d3e0da417d86c50f6a1ecc6ee87a10bda3ffa6eec68123d116f634f93130b7a414240ec403103a1d4a60bcc171bb93df612c935c8bf317e4303829c96d71bfc53d86ff14ee027c75f86ff14be1a0437f84b513f22dac534425f85c247320f5c25f043207aa7bcc039006a0a52770c68107d24c748da918c96d715fc36282fd16d53b060bd8a5e9d7f1bfc5074ebb841616aa22bc4570c993ae640b93129d6b0dac4d64e9189560fea6f2c4a5089a11ca6efc69f21e537465f28f649abb33bc43044c581f202da0f3c61f1055027e0f3809f0dfe357426283b71bbd305e26c84dd1dc1131626484c51b9e37946e884c903fa0cdc1848137182d379637f8d5d1bbf29dc16e89c89bbb376c26b8ddc9bb305b48b34d5d8dee35726e9c25b06020dfc1b14d5d898a373c37f84c91aba374691d8337182d373e1bf90ae982f305c6ec4d5d84b60d941b082f706020d9c19b83cf19e61ecc53d89f90d021a7c9ca8a5e99bb066470f4c178ad2136476c4c0f896a112c2a145f38c5a3f6a2cec2110b39131637f8c0f0dee131437f85f326ea0cdc4d689e306ea3b322f9c6ff05de156c4d68a771392263c30985f314bd303e4d682e114ed301e60b8b2d980e16dc607459f8b86304a262cb2d06b21314321835519ba0b4c164820b059a1bfc2ad85570aa62c7481b859f00f210448478a7099bb2cb41aa86ff099215a42ab855319ba17548b38a7714f628d45298a690c5a14a457f84dd1bc9131659686ff05de131466ec3550992156c2b48b1d1d76135c26c8eb91ba60fec03e9166965b1bfc53b86ff071a0c040fe84c505de1bfc1c6830103fa26b44e48a5f0c26156c4c785f38d861bfc37b855719ba17cc51a41fd876e443a04fc1fd013e1c0235ed1111ce5027e53c8e3d013d189e30691ba813f189c66c84c924760e0c19b8b2d244e188c12d8f2d14d6199c306835d076a29f42e186bd05a60ba415e8f79013e3574935844d146e18b43258837102e4c744fd4d5da6b249b235ec38304b6188c796866706ba0ed491386cb1f6e0a6c0f68329234a3d8c2e985931bbe411c26c88530d7933661c1825b0c460d8c3338f2c8127024c05a4b6b8d3e452c98e4af794fa1a7c4fd462795ee0e0c12d86231e5a199c1ae862707892c0693580910539189e1c191111fda132412d86231e5a199c1b1923b14d606247488a7d0c4e08ec99d82f3250e040423b46278b860b4c12d83830c464974913829d01f20bcc0348f7d048607ac7de8fa10c4e2bfc26e8dde95ff18342e1918d1022192a57bc34115ee0b744da4af78706132412d86231e5a199c1b1923b14d618347db81ed1ba215fc264923b165a0cdc66c8dcf09ba134c4f28a7d13f61654186869f0e3a204a0fec1fd0e012b7e07c80ba83fb2b7c0fe8fbb05de2dac3498b0b09924e12573c43b07f52b7e0fe8fbb05de09841b1830116d507f69be8fbb03f92b3698e8823879e1ee442b41fd8992208c3499153266a3cb4013801f0046182c1fe80b9237e07f45668a7905c229ac53e8a250b860fa47608d5d0bba117c2208ebe959b2bdc57f8b0115ce1a2c2e183e90b22411c4298ade9047132491d89af159a208c6e8cdd109b215a475a537d9f762dac180869326134c241b14fbb87022daa56fcaf715fe2c0498e8ade9dd718bc3254e91944a2ee62a28a60963b00847dd4b0b876a) (ReplayFast.packedGroup 6 0x42821a4c449105507be25b85e2811b4d344258795109a1e343d0869f0cfe189c0f782fd04aa0e441b490b706920c4c197808d0d75438633e9385109a42863d0870b1ffe17962f286d0a0eb0db498e907520bd0c1e13283069d6b0db475a507d87424dca7fdc08b2561195e06f86569feb1b1c8744fbb87063fea7c7c043233d1bc636586f09bd31a1483e4c0f8cfe46f23bbc22b0eed164e2db859320d92fe60ae9192900f0bf49ef8f8e8bdb1ab49d0434f9006201c42190070bda0d3a5f8c43b0a792fa624b8472962b01f458a4ba38d5a42849d04b9f89ae37a258ac075095d2b5630790949573170c53545eb820a456a2aec2e714c10d46127834884ab15741a88391162a17ac12a8ab88abb0db458a85eb0aba1a0434f8ab9146a2b542ad898e957313242a9855b17d22ae48a78a870fe243822f9c6110be52c562f582e7173e2c545ff4b9f8bd60b9c56bc54714fd2b5625a8c0e8bd70bf434f83910bd60b9c04f8ad5173e2b5c2a98a48973f0dac9fd8f9513452b561738a610bd70b9c04f835106ce2b521a8c4b507221a0434f82fd0d8a2b5c32d87970f660cbc1e883cf01d240ac1a8834b0f46210c2f5854295e70db453f455d95e615741c8825505ce155c5ff4b1587220952579c5570a8e0b9c2ae8a7e95af1a049d9455d973e0b9c04f83910d021a7c17e8ad706ce2fe412f8fbb15e615749d98a4895e71b1c5798bf1162a489c8d18ee117452fe62ab8bf895af1b7c36e86230d260cdc769836915ad2e7e25a82e7013e0e44340869f05fa2b541b3865b0f6621341e88a87270a075c293857b0a8a155c2a884a5173d2b567d486df0dba188c34983371da615141b4836b15a90b9e1738ff4a36b10bc38c46a18f324ef22c9d1b50b250b9e43687a120a60b9c350867f13491a86437886d0f42414c1738817134a4c744d442e78d420b9c311937d0cf63cb29bec6a11c7a4ffc1d482fd0bce4df29ffd3ff10de205c51e931d148150061b48310a7ff1a8431182e71e354ff63118f1aa7f70da44ec46a1a7f60db435053fb90de205c534867f263a29da9fcc36913c54fde1ee83f8a1e31e847df90f08feb056c3fa43338086010419950eb8d2a13b427883f521d54fd627884f50a720fe2878d0f10a854fce3628639049e20aa9f8c68326254fbe8c691f507ce149c27651f58cfe47d29f6c817277909be33f826ea6fb277c3a789daa68b10ec27a50eb825e020230bc3e709e9164e33f86170b253e5631190ea8f0f19149f746bba6fa45c2350c69f0cfa4cfa173d34506ce0ea417e869f277a205c7ca879922aa4d9c197832d0f620f3c1e8815901d21a842f482531f3a21b43d082e7219d1a869f68f9285cf066408481dd04521d5c3ae87410eda1e1c10a82e70b761a8413f86baa7df0334165534586ce4d149f6d00710ea3fd29f5c341070d4fa631b8f9ca67f0bf41d4933ea7cf095c165428d8d6219042d5428185020a3430442d78a8e281213dc24905ae09ea8f3c64123cd045608a8152981f4f6c6074ebb8c7a1ab475d426f8b8609ba9f2c78f0621447e0e4911ea7c709047c051bf86020c9c08691be83ab012402381d48e9f1d3c90153e184961ea29efc2110f461e64196509f888e192484f847ca71b4e343f749c787023a142fd89c683cf1b14125844703cd4f761d382fd0d8a12d40bd93db0a8621662f885eb1e8221629edc3a705fa05ec1a853d98b76166a7eec6991fb93cee79d8faaa7af18ac7d553d58b0e174c69e52cb81224b2a8aac3ad0c72093c8aa53d38b861a6434091bc8e9f170c2bf86990d821a04438886f208e205c3a78842a3db180414d479f9e3a3cf48f6437386e6092c30e879e9ebb1a7429484b30fda205c280909f1eb94f4607880d0a79f1abc33c53cd8dce1de29e5c6991e414dbe0b1936e9cbf0e849e24da59cbe38640cf8da4a2070b5488153c98d261b729e3c62120fd4efe36093bea67f4cfc9a853b389664ecc32dc6c50f42196a9e2c6391f394f0e119821ca78318ac307909c9e430dd479053ad8c424eb22f3c3970d321b0417d83690bce37749dec7a327794efe2f3865f1086401c9dec86f23d9179e2f685e6a77718ac94d53b99df23bcc26d8de2a76f021406d80a8a76b08d417653b3909a2a1a8bfc07922fd4ec626d8ee4a75f377443153ad8d261b629a0d34106c9196e32d8840a1930de486444f7889605ec1ca84f6a75710e41ff53a98dee0752892c10502ae44929ccc381273141562d09054a74f0e0c85a53a5a74a4e1256bc36b15ad4e968ec884aa7470edc82551d98d3e47629d0c63d0b5143a6311922721d13bae16e8eeaa73f10ec1ff539d85ba18bc3264acd86ea2b329ccc3b726e94e1634f86b8a6fb003439d535d85a60a6a864c39921914d4e1bb89e49e8b1ce43f14e9188e63a4423a45e386da1afc1c882fd0d56178c7a286d0a683096c1c6465b8bda196c1a4533b82f629821b0c36506c20c041c652878b1a0fb288bc42d25b93f0613083b506c114b61809388813f027c366852d0e012a0e2a38a608a5b027c541852d222e0e447e0511794ea151c4fa825586da1a1c88b82550bca4a4288bc36d0d0e1a7c17e8fff04aa1e8c94888170bc6132c35c452d813e14b454447738ee61d723a7c6b5099a4632296c09f15061a1c1b6860f0da2218c3cc881710ba3cf443387b90a5a)))) (q (q (q (ReplayFast.packedGroup 6 0x1a941ce90509fd718947f553b3879a0f2c77852e9809a4ba29bcc6231e590ac67ef937905614e460b3928ca6e70cdc76e537187024dd29a8c78f27794d362198414900f1a8c7ce46a98d52201a8bac613270145362c385d8a2971a149a8512d875245d2870c60f0da143562d885ab07c24d3a80dc3d322de086c11b83209eab08dc89f4bf387a60c9c191823d218d2e8e713819f1b5d2d9625b8842965b04dc91d912c96230e649a14a89812200a2542caf314212a061e98039006e0c9235ac3d300e200e401b806f27211a4e7bf85b1276616aa2b1c2e115010f4e2b18bf30a8e2a242b18b110a5212cc34e940b20361a4c33d83d30b66170c5968ba30fca212c9c28b6487a72a242b18b110a521a747aa940b07a6406c349867b0cc21ad44298825013e4354562860d1dd62a147e2914aa1ab158c5448b110d3a19ec29486b510961f945f990d528052fce5f9940b17ff155c5154bf39512158c588852909661a74a05901b0cf61e445ff87ed102e140435a91f5080216cc2f68bf297ff19ec80d856316222ffc30a88630da20d9c8a6847909f23d54a0583d30cce027c1b690e1274602644da8b0f13e143865ff867b2036185443190e10da145367aa8984a2972a74549c255152543861b68a049eab156ca054bff8d26297a588d40b0aa62c425c4c25b06fe3d52588c56327421a4c544914d1622406c33d8b8917d52e4e6d68e25033e39d25c4c60d0b864dc25a9cb8916a52c4e5b2825517252c465888a890ac6502c1e986930cc2027c2a98b1316a63f145c4c25517112c46544940b0ac62ffc1e9809f0cc2154c5888b511f8a09545c24bff8a8e158a5a3c04317fd2a961b690e08d2b1a548a547538b6e1d4a34ac3950d3e0bf49b94563954a1a542b18b7d0ac62a249a6901b0c2a1a541b69291168e2f129b9c32f26a706641e84b479512406c43188170cf64c745a3856395124d342b1901b0c2a2a94a0586950cf6156c500836d2522218c42e88170ffe4d4c9b9931d151d4dce33d934d203618542b18a890d2a502c552855b14020db4948885d0ffe2aac9a9c36d08960e540bd9353212941d625b817b0a85158e34a8a411512406c9a68615281a0db49488863102e19ec98e8b47154a502c34a937320ea2a642b18b74a0eb4dcc9a6940b1512406c34a867b0ab62aac83a8a8ea6e72a94a05869526e6406c9a686150d2a19ec0bd940f06da0e5484a82fd167d503e2ab940aa81b2a94a05869526e7155c5ba537185ba18bc8e453538cba150a9a6c6930d2a29123c8c69d080618cc3c84b0f817e05049b84aa5954a1a545204aa59512406c34986950cf618342e18aa5161e3bac9a98836961f2a24552901b0d2a4d32552c34128162c3c4da83b715492c3ea0586930d2a198458783b726e63f12a05d40b0d2a0f4c52348118c5a2042a05c3d30d2629fc1e98a8296bb09545ae46078c0e11baa04cec30b1a3a4a9dac0f305724ed2980c1b32601501e1f486990b8646e48c650ef8d3243bc8fa53a18a8e29223c8c5b70f2148262ac8a34a2671a6431585c317a2417c9d083c721b12f4634c885510c520462e1881087a70f4c80d8a890d2a19ec52086e98b8646f21e9cbd107a61ba45448bd10a8e19ec90490da8dd315543744bd18dd21554544901b0cf6500c1ce8bd121b614a434c92330d262faa5e8ca890d261a5433d8bd1237a2f7a5a3c695168d1ba680d8a8922664ac4374869314ed1ba654491330d32406c2a386e927a6296a374c6e907460e744bc540585ce27e2899c69513022a2480d86950cf60e8c86c8a409fbb1a647ee913323e9500e34989f8a7ff0e7441850ed874243b29f2c19122be096c14d53dd8a8e2e0a544d3e50d2a2a24521538d8d564f727c9d38d0a093d0636082fd1e823e4a9fdc5b515854f969f2869317f5426684c8504a7cb1a54521869327bf151c53d46eb8c561baa40ec6a71039406e80d869514794ece21b823f0bb9406e80d93b28dcb18dc37253b38d2629a29d0c60d0b864e828dec699237a3f729d0c64b15fe20dc26b881723e92f465ef8be30b862f429bec865104a4b929b9c6e30d261a5404f8aa514894d4e40b931316992a9634a8a3b0aae1a5433d8a41148628f451385c30c5a154c51c84b713da2a942f1899f1b9e28029a6d36d13d94b06371809e981716ec2da8c0aa5634f4c7ee51eb886a10528cfc2dd0be5456e88a9170a29f1104960510f8d061ada874c2e10be542e634c86e4a16f0be43478840a03b1a948f54f6d8dfe405a240c7db090134061d18a1097ff089c80e4bb9810a030259ec28f263d2b5e21d803b008e03cc0c948c99d92375426d8ec2918b0e0c9fe485782d63db23c9c3cb1db9196e07c82f489972794462865b06ce1a0419b808d14220e0c26591510e3b26bc0fa8a6a89970be4340869f0f161e4c42b9385013e340467e84cb0e39231656b8a8317fd196e32d809f066e3b4c462837714fd231632d93531679196e5dc865b14491d461ba886a8cb7027c7d4426781724e0c1338362801b00343a88180868f4f94431417d84c242e2046c2e7068e023434189e4811b0b9c1a3910f13ca29e453082e711922314535839105fa1a7c98e90b7109a05f432d84b901190d1e1a382e714f229fc33e86bb109a4c7453543479c7a0b9c1a38a78a14313bc25f83f88f1b04148c946bb86da) (ReplayFast.packedGroup 6 0x5ce33986630ace13c2062c0c502e51cc62438f8682e7349c2fb85870b1205cc21c942707f217646f292210e6117662c4843907f2161c2528f868473485461d41739a4e05cc30185fd017a1254693878d087a161c2ec80bd0bfa1814121823919be333c16582a713711e3605e85fd0c06161c0b984950e631cc469741738b0e3e1c2a88f8a818b02f469385fd0c06161c2008173018a48842b784951a6a1cc65178c67145912860ab878c88171dd439840c58b0e16246558439284e4c0c1fc8c2508aa00b404280db014e4574391871f032e40bc06282a10816507c64e82a71f5e327a205c7390f76132465784a1195a509462e917118ea32845b38caf084610045e9840b09f226ea250c4230ce6198c29384f11942492c64d822f265a17bc63a41738802107c693817314521282643c6730b12198c1fe944707f128a630184010bfa02f424b84951a4e17dc2c38589145a28bc514847307f2284c21e845f18ce30ea514cd270c0610042fe80bd092e12545148587145e28b46478a33243a16dc64c4c678b6e28ca514c603080217f405e8495112e349c3348673282a481463394450a4a28a464384fd242a34e2633cd2728923052250c6030bfa02f424b849501c200fc2c38c890942505463a8a2d145e225c9028a8918ba040c0ab8c67087630542649193044a16e42eb8cae98cf3174339866309e232b426c8a2689430384612808508be2bb405341738c06022c20085fd017a125c24a841f01c2161c2c4817308aa117c1fc8079087a319c94e87330fce12845158549145a28bc51a85b5244e02ec61d4c6788aa1f7c0cb858907f201f403c8a35244e02ec0ef8c248fbf152451541738c0605e420085fd017a125c24a841f01c2181433a849f0fbe40bc9738ffb02e60d9c1b189ff02f628aa1e1c0f7261905ce070808b093e1f7c81780c50542065c94c87e30e7205e430185fd017a125c24a86050cea05cc7a7836318fa341468883c32276154c9b78c669e9f180c2fb8f4f08e6284a7a7c1971e9e03dca2681de9e9f02f47a78cad227631749008319194105ce0cb86030bee162421d83f908e605cc7a7850f137632820b9c0f702e6077a394c0e1017a161c7c38f8b08f2127c28f87df1e9e1ca2674cd3d19d234daa26c03b0ce6162403e807b00ce01d40b9930307f243ac339866307ea13c40b592ab0261512e339866309e1509e2c48439284d4afe0b292bea82b01240898a88990f19cc33185710ad613c4981806b282a2a240898c86a89319cc331856b09e1511e21d84f0a88b19cc2c4866309e24a82a21c4fd205551063348673009201342924d278b0e174c693543f82163eb2928c58724a142be8578f4ca87b0c2c900543b803a466a5cac04717294d362c3858926992a262c58589006a2a22a1cc23505722bf2693d2151a4d50de11892aca86b021405254338576071a2bec2690af950c61878122a85f05c47394b09873a2c22a10c167248d5046021822b0e25499604780b2989303740748c4899e34994678540f8b6e16d453a4c41833e31027a7cf4f270306640cd8c3e9f4f192c7d390e0a6770e444fd52578b0e162c8a0c235043d42f6078930c9e9f31d40d28c42972b00dc2c58589012e04340144b1986aa0e22279d33b132109ae135922109e633ea38ecc79190a166463f426b9e9e09ac38e4aeb8aaa17ba135c701172a09ac5b38f4f0bfa18149138337217a027c09084f31982339458c82cb091e30ec138942115d542f62fb85890cc63e4480b83fc9a5329f4661c9fb011a2842602cc051a552f4e5e98ca8983711e47c34c11982210bc2168d329823450469c4c0d8846108469c4c059a6a16646684bd3993a16646574b95a49608f413586730cc6461419e807d09e24c0a5b3c5870b1647ea38ecd3d09e7303453c426b84d608f4903831b0ce6198c38e918509e51c7638e826b047a481c18d8bd3281e4614638471d8b1609ac11e8203244e3d3c3808d3c8afb0904577426b96ce30346028f4f1a4e2e5466086730cc6291c1358701244e1c7427a831913c909ae6028f4f1a4e2e545238cc118362d9c68a870114d618342c38a730c5215f49139347135e2894530826b08924e025cacf4f172a132460484dd18dd302618c9210972b1c042fb925696cf30242c38c1116ce16dc53a4b6796ce17dc331833714ea504404690bd172930167a78d3d1a52330c2c68c05181150b60e58362a81b0914a06541784864532998c58b282d48762c38245266131c690e8c70a857309464f8271193550a611c821c991b322c646827118450bb6038806d05d9509e23583f88a27161c2c48513082950962738c14a0b7416c82f542381de0202a10c5f71e3619cc33183190ad213c2a0fc23915f945a603c9168a83b1a14a0dc62923ad30362c38c0c982b10ec9814c0d980a170c2da8c14980b161c6028c0c99d3191c67454198b160a24a0bc23b040549566579255193d505630186730bee16243318439087611cc27883fca827001c9a554118e024f52931c11324c5503e04f8bd2a47f48fc66a540d888245327d8c4bd1f614d0653e8a6b0b6e29ca807c43f201d0d7e9a0835ea8170dec44150b985aa0b844764bd18c6e42e21a6c63d0d5a0d321e3c67d0c1e18ac34c8bd128160f1c8e4540b8cfa46be34c91ae97a3183c33e8bd12521400e1249002a807)) (q (ReplayFast.packedGroup 6 0x31d43e780eb1952117c61a80451076329a654c587143a286c2da84a298eb03140758d270b1217dc301847307f210f420d83fd0992161c61d8c75143a286c056854f283a128a64ac0c502c2028469385890bee04ac301847307f210c421e841b190e161c27c92151a5e1e3463a936f143a065c2019042986f117c608d251144120ee9258c2c8143349c2c485f70256180c23983f9086210f420d807d00d60ff42648c87018a00ec6998c371a6a34ac0b0802d01c6011441d8c950e3213e427e8c1119024a340504c95845e33dc9258cbc982313e427e8c81039e4dba41dc10d021632a464a412b818a349c01d94271076036407580e917a63384023808f1f5a04aca138a89a42a34d2095c58925425114121812b1fd120ee0628d27284e19cc2c386632442304441d8c8709e2115498191ff00d6485469c8d351a5e31bc26c8a3f15121e342019415093e32643f18739254d2a2626c903d2502040c5448c989a0b29c46828a3e9e5f28e451f8403144d34162a38a58980b073c0a84af583362bd241dcd052442349ca1380c51076459ca0a92050992493c22a9441009a012c2c388ad1152227c89e8c050f1a16dc2da8f2e9e9f161c64b8c8b18e600c411780410e3213e427e8f8b192520ee910924d1e9e492c910921510752bf6024943e9077349ca138c11018a00ec2c585891a7220ec0b0804902162bf4014808f18ad3d3e693942724423044062803b0b0e162c2c48c5d1e9e4854024810b193200a40478c57184a2bf4150912f19ca4f0c91f4f4fa49a485441dc0c51a4e161c642883b205613e47c54d059a4e509c9108c11007619cc2c585890cc601f403d806700ea055498183f921d613c40959239040a00a4047921519322bf462b4cdf8856127c80a852e995b066c9734ca9a8863202653cc43187630e46138161045e1c62652c199038d328607480e31855320e6418ca0981b3034696842f1a5d320e0b08159190532867f287130eba409c0ee80a7184206646114c9f988648b462b8c55188a307461f8c51085e058411780e3193b13f438c4c9b832e067c8398c84991301140218cce98eb34d422f8c3a98cf156c62fc55722b131760b08cf8988700c40168c2695fb00fc0628d270b0e066c61281dd05421d5c3ae902f228e11e47c38afd1fca00c465e92e719752bf61128afd209d30960cd903126312f4e07592609797161c2c58713209e33c4422925a95f330f46348c6b15eb11ec8214a4d805e00c462f4a2983a6033a41dcc991a6a321482c878d9a7249a4697417393de0b9c50140c582e615c406247658212069c3fa4513a742294a0e3c1090fe903160628d271886071c90e8ca0838f011c0e3843901ea144c3b293e319411d960e3851308724c0c3398663149a13c2289c439260603d4a138c670ce6198ca158513145213c2289d427184a327c0728c67285632bc2c385eb1952108c022858908720fe422a80f5193608bc01d9425172a32b46448ca1010e05b47ab80a71ede056c3918c9d17a631d43b881e1042a0a8499741c7995e319c64d822f0062011c01d85870b1632ac21681c7284a32b42898c9f24aa3284076878d0eca4cb463a810b1f5a023ca1591fb193a50f40fb478d81da1f8c251845508be4acc6124513838e492465041c7995e32ac2168c5d038e3094073878d0a26057c6508ad71959144e6338c9b287232740f08043195e08bc018803b0b121c4c813873710763224961851322c520eea1c8c9d01e6011c2c58589012e498c0148c7502063e3c1959433194d1e360e38caf18ce18142fb858724aa50ac14c8af5281e2be2289c4c908aa0ff20e3cc5d008e00ec2c5858901de023c0148103038e057c6508cad0876305456b83f90992327c92a878c838f011c2c4858b0076023c014810318ba32ac6578c67193608bc3398663179603b464f9439193a07840e382a10576329441d81230e6a1db48cc8513195120ee185883b194132966538c9b287232740f08103011e03bc62e86730cea31d408e832b167a465465287352861071ea1c8c9d008e16242c5803b011e00a40778c5d193619cc33a8663019e073c63a811d167a071c6528327194e0c3c19589cc97974acc6578c67193608bc0188cab085a337c7f287fb0e2e1f8c02385890b1600ec04780290206317422a8bcb182a13248c94bcb98ba10b433985870cc632b427884d909462f2c29a4cdf8ce6198c0228041195231d4289c43123fe144c2784c679942319c11e924b19be32b462e8caf0ce6198c27884d9241d337e023803b0c0617dc2c4843b02ea0fe4a11847298cf011c01d86730b1210e407a930307f2328411e9207010205d48754a29a84a16241fc845526061324612803b14521cec39280ad01ca327c526cad7194128a662e80470c0a17dc2c3917118ea3284289816924163dbc5e989a6937309147c0478d88aa32ac657842d0b0e03b425187e30e7204948b8815518ea02046508513046e2f4c53645eb89163e1a0b9d2212481031669380c502e6349c2b7858708f23e1c2e992151a6a11ec69745c1911e22f4173888a8a63055c2f541738b0e11e47c3803b0cd219cc2c48ca908f632ac21c942726060fe461284c908aa00b406d92f30e461fe40b99425195a10843c68c750a4a13f4996815b149a089429885c1229a32ba3c6c0bd0092042c05081c50bdd) (ReplayFast.packedGroup 6 0x328401e815d190e115460a84c9281a30ec2568c990bd61d640ee8c9b0e5117ae81387372826029a24ac5f72442125469380a1284a321c30184730bd623ec90a8733008a107c45548fb800e161c2c58225043e3312455c0c5007a057469380a1182a132406484a11932505464247338142486469745eba4422a2224ac007018a03ac0748ce0807b349c050942518c6487490a8c6e800f349c0509425190e10ec01d86030bee12542398101282e001c637803d0456318c95d8c60807b001c69380a1284a318c06284951a4e0284a128007183e038c016843b0bee321c3018473282e31bc080845500762b5c0c98c3d009200f402692f318b231a439181592301001e69380a1092a031400380e301ba307456b8c2c800f349c0508c150992001c3918739018a0574094830b0bee349c0509425190e180c24a8473182a15cc29d8fed19fd001e69380a1284a321c24a85870e66001c2f58c3511563e1a2f5c733000e031469380a10bee50946438603092a11cc22a8c15099212b497980a11a4e161c47d85eb2652324a47dd21918a11cce69380a1087617dca128c870c061254239941708aa305426480c5187612b49798c990e534ca462b4007808a03140ae85f71a4e0284a128c870c061254239810108aa3054264843b0076108c39484a12326001c0538c210092064c61647298bee349c0509425190e180c24a8473020210ec01d822f04561ca461692bb18511ca669380a108765094643941708aa0314979926704d24cc48279439188912b607192a7222a4b0a24ac495167a349ca1380a1284a031401d86730cea12b45e98047011e3eb408e81690a1e3012256c495167a349ca1380a1284a321c22a80c503ae12b46358c5b11f630f40cd89c10e6640bc3f3875703ba017c24f872908f631a24e0c0c50336349c05094250b0e32b48a38c1b18d123ee69380a1284a12b456b8c62895b125459e8d27014230542649425018a00ec3398675095a011c0478fad0206047493a87af82d2065c2878150895b125459e80f91a4e509c0508c15099210ec062803b095a064c62585b91a4e028407c803b0876064c24a8b3d191d16e6083819b24e912b6062815d1a4e028460a84c9009201344e084ad020a49d49c08c40895b349c0509425190e11540628c7f187e31cc20f8af4892b03e42c5912f1a4e509c050843b284a031401d85fd0c0619d43318327095a16e456b819317a60124025804d092a27043d78c7f187e31dc63e847b061e23ea3d7c0c51a4e0284a128c8708aa3054264810522e249d439d873f033e1d9c3d78c45188e313c92f83790a9d27060628bd31a4e028460a84c918a63204459c19f2569229e20f8fe48e63108c7f245b99a4e0314a1385b901d633da2dccd270142305426484ad018a05742c5912f284a32cc09487370e72509c21d858719e2211467b8faf018a33ec69380a1284a29346438455085a50445e59197248912b669380a1284a03e421d803b095a01240c98c62895b349c050942518b2318c06281591a4e0284a12942718d603e46438455087600ec56b8193187a01340cf8c69083e2be218cc0f3286508e60cb907082c703cc993412b96ce3222064c1072325028691085891a4e028421c83f9095a031418c81610b12349c050843907f211543398663260613c409585870b1616e46508163043e089411c8c37019248a47c58c0d245a22cc5ca89c08193031409580a10b12349c21c83f90632198c0b182390b0e3d2c621858b043e089403d82230b7232840b084550ce64c0c278803b02162bf40a580830192029c453873082c716e40958239198a03140958ca1063205842c48d27014210e41fc84550ce6198c98184f1099200ec2c3858b005a058c9148f8b181a32243898f57204e09a405392f30106021c4e18fad025a04341038c8c9387162c03480470406327a2dcc3190256161c92b89c300920134a2088ad1152227c38e878d09fa16e462a8c349387495c69380a108724c0c2c483f9025600ec4e1823918ab495c062831902c2162469380a108720fe422a86730cc64c0c27884c90256161c01680e302c648a47c58c0d19121c4c7ab902704d2029c9799331010e327c5ca8f4f1931058e06280e302c2349c01d810b02c62bf40a58083032e48d261bd21519c91cc63989038938719cc2c58225209e43ac10248b3805a3d5c38b826904e21c8c7bf92c3191522ae2fb8de4914f161c01f88a71156315c2da88b2938300b438b8f570e4609a413892f31efe3112398cd270b0e1cc460645d99382270c2da89c48633176418c483b848a3fa22eccd27243a33e218cc6730cc6349c0508439260613c42c483f908aa04ac61c80c501c620ec813843d005a34e42ec8c0d227a334c18c94109077029c979808718aa2e5464b4319987218142fb858718da317418c924b053a344465f8275134d1766050812b187210f46068d391a5a011406280e3005a1624693843907f211543398663260613c401d804b1076315407a8b952872325c67180870462029c641872324021764875483b81c600b42c3858b25e61c8c10f85d9844a08dc62e92ac887b176469340a18256349c30185f70b1211cc1fc843d014220ec69c8c37187120ee06280a11a4e16242fb812b0c0611cc1fc8431087a106c1fe84c9190e058464a852f0fee1fec81388090f9e))) (q (q (ReplayFast.packedGroup 6 0x1dbe33f800f0d320e04487839d2466248a3a7c2690e96003c17393eb1222003c35a82e705ee0e5c3a789168ecf230445288b90ec20fa4038806f067a003c036876f0ece09a417a8035007200ec74b8d6704e23ab23b7c68b280e245a3b3c2551dc2248c16b88dc8ec31d2c007936512922504488867f073a48cc4a2474b806e00ec277852711722294007867f0e96436c48b474b9fba003a3a4c3010d690cee17388d480230e741e7400f8022003c19d8933006e00d401d84ef087b159c23b433b8022003c4b5807100e617744b78749087a0c2c0378035007601c419d8ee308c235a221ec011001e10f23a4c06f00da01c403985c312c910f621e890c8e6715fc819472987164d8238ec4bd09e915f630a860f12b5114e01b803b09e90d0e01b803b07a62a0400ac67709e9003e01b803b09de15f43218035001e005438e84f50cee155c2b4856708ee1ad42298343252a3fd41c3471d806e00ec27780350d22159c23b83428e270db49fc457d806e00ec277857d0ad23f122bec0370076198433584f4892b0e6c8be44419c76366c7034011892a110424a857d0022003c0ca457d892a15f4389891f122201bc00885530ab6053c49e88cd028247c449f47138e26249448c85530ab62544467895f12aa1a2c9c64713911a0954443457d892a027c2be46059bda137478645fd92360954493458b922a0954490457d8dee247c488806f00e20e4419e894900e201cc4a289410bba170c76d4495913612541db82610b16027c2be458b813e446216bc38305ad15f6321806f00da01c4039900d1e920b44008911e892b253448e896f087a132a220c91d129a25bc12a8928887b25bc48e86b5011a0c044944343a0c22302193c57f100a1de483242d784ae188c92e4213a5e611ec57641f788624fda0c4c18906124e220bfc1a924dd052607092ee825744c41e9810e816713842748678811f2834047812b0166283a095ca0d011e1a641e989cf0cf61a445008a0702561adc2e18a0a825715fc34c8a05109a1b0425a90b713cd032e16b8a0081670f4c3668389139e0ddc3718701066e3b4a047c08f140d02862a98a02811f282c1e989cf0b8618340508a010d22283c1bb929110c6205c04740a187a6273c33d857f1422281436184b50aa6280c29493a513cd023e9f889e6809f19a43398525086648a201ec05b000e038c06e80a1007a494c60e80b3287230ec614804f186a0f6c2cc808f18424ca461181090332032c204874b245d032e0278c3509fa159c61c408f81c600f40509253016630ec06e8c1d287230a40278c350b32032c0239263011d032e00385870072255c2c68c26811f038c01e8c230142037460e925301b2023ca0c803d01c6028406e8c1d287230a4613800724a602cc61d858d009e30d42cc8587025630cc0ce81cf1579023e6119439185202cc61d86050cea30c41b1808f019630cc095c2bb265d032e2c38343033a28244bd85990196084c61a408fa87230a40598c3b008e161c0958c33068606744468a0912f63eb42cc8149269a30d201ec0eb007a001c2c580a1225e32f4047858d1a6a161c42d8cf6811f03ac2c580a1225e00f465e8bd3287233440f08047006a023c7d6810324ca343402b817f1a3e07dc3b087670e760c9c6408afd286231aa193c05700b20364195919483ef078402c81f904d247ca0bfc0a1007a2f4c04780d9057628a201ec0dd007a028462582410b1644bc33a8663102a44fa08ec487042500f601e804f8916084a01ec0a1007a02cc33985f701422cf43318f2d000e0f9c023920509ea19d42c5912f064e023ca1c80d9009e04740fb8c6f02fe48aa0fbc0070b3231a465d84dd0f89047600383e70cc619cc27a8675064e31846588ccb061e48aa027c5871a0900f60238035011e3eb405094390166162c897804f01b219d401e848d01a60a8442881f704264b8c08180070b0e31cc63b8c7918fe1c740f083db2332282408e876e8427161c2c4930e83ef0284047803d008e00d47d68103287202cc2c5912f00ae321466a8cc115fa31bc0bf81230e761d9c0fb857d19f505fe637858b225e33041878cfb102a3452095c1cd0576033a08ec0070066161c0f0858d0e0a05fc5f740b38882505a01ec03d011e0364059848d01a503161ed8404816702840478047006a3eb433986750276047415d80b302060284a1c804700ae0364917814309f24d34062832b1a3a33d413f824102da403c69040c58206333c13f8cc719a6090497640b381420aec150808f0166011ca1c858b225e01643a48775018a04ac66683c9199504ae2c5912f006a016406c832b197233d40f08241281a05b410a80811a4610cc2cc8d1c818b1dd406283c91972084c66640c59996084c65b40a181d231240758ce1091a03a46508c4901b2023c2fe860522b2034c0e982c916ce335a01ec1972435001e062803d02ba00bc0038d27014250946438455182a132424a942719421ca421e812b0eb21d6c2f58c2b286e30d2095c0c51a4e0284a128495284e001c650803d02ba321c22a8c15099207740cb812b0e6e17ac0929171185a040c8388c208257031401e815d1a4e028424a9427000e328421e87290b6600bc3998b67198a04ac38984230ae634c221ec43d09291cce24a80a10ae633fa394c5870ba633ec0628d270142509424a9427000e) (ReplayFast.packedGroup 6 0xe67378d9908f639b201bc03308ba109484140358bea180414e40138aae1042007c00f10fe004c01b888c802700dc01a801300de01c41b6839300721ad419e82f706a2401c433905f0686135201cc95f006a400448c40378e92004a01ac0130e9211644938037006a00e401d836706d60a54470403b88b2249c48d803b001e23c41278fff1e7a1ec41d283ce8077116400788f105ba25a201bc013006e11649b0837f12da0f4c35a85fd0cee114c4a54037801e0bb2009c459001e004c038827d043a16cc01b896912c216d43258966806f00dc01d892b006e00ec496821d0b8624ba01dc21d06e600ec46e88d90b86237a01dc21d001e00ec47688e90b8623ba01dc74b00da18bc344803500764e5c97c406d86e6003c036807105e61d2c22c803912b642e41c68bf6843b00dc3a5821d076224b41b988dd0efa256a1d8c21d006e1d2c22c82d712620dcc470877d12c10dce007806d00e20bcc22c83b10e510b5e9be917a843b003c01b87610e96116447888ed11ce2394344862d23ae23441d8838906e501ce2fa86fc806f1d84007803711ce24dc22c893b0e9645ec432882512724da449a4037801e0b5c47684990c5a1164478861b088e01b4039876108aa12bc13e874b002600e40388767006e21943ed882508fa192420085b30ede17b410e88eb0b323a3a3b3c03b0ece3b7a01bc61b0d121b4423080368edf003c2c688e885af1dbc22c82d712d11dbe03680730ec211542578499001e01b4038876705e60b74757476780de01c419f4037806e00d401c8d45061e35523b0c55704fb09f44b5874b12c609f400788f308b225c48bd8865104a4b942e1896e8e9f068c0d58e028e971164007890b11c6241447a890926da2402394c3891ef11aa675b8d6304ea3a4a345c3910d51192e10d85bc8afb1b643118386899f1a348734459914a003c037806d00e201cc44088b9001e01b403882f308b20b74458445988b201c403985dd1162170c765445984fa1bfc46343278c320c9a1b8c36b27c109f645884cf04fa41f4452427d899e09f47e6891884fb0dc44af800f00da01c417984cf007221c43bf827d124a3edc46f935512120e049b0427d94ea133c16e837112be003c036807105e600e401d860d10e22094775940910da1e843bf857f049e213c9f989090afa4d8446f83670dae116413e45f98c1a0e8431c8ff11f4a3f222e8c3d31e71162e17d915488b3111401a803b08ea1164449437186e223022bec00f00da01c41c282f31ef1133e007806f00da01c4039888086e7189401a8039007617e423a4371801e21fc443837105ba0dcc1b8860f0c5600d401d8fcd10e220949cb864c8763003c0368035007201c4312825b05e60a621b9c3730a96224a1b9c89b006e00d401d84ef087a00dc01d84ef0a4e22841b8892f1fba24aa1b8c2d7099e0dcc496890511ba18944ad861507620dc434c8a748763003c47683b1122d0dc6344800f11da18e41b8909d12460d9c12d925c899f0dcc007806d00e224b446e82f30072256c342857d001e23b401a829517120d9c831892286e7003c01b8039099e0f4c476895b0d0a0dcc4918f3906ce0b541d0905a899f003c476890504920ddc78c82d50f02256a266c2f90e6512861ce82e11e3e4e2a1bdc6a506da4cfa1a3c62b0c950cee3158fb285af15244a9402b80821282007c00f0e960b5c45c867d067600ac266891105ce247c3a488fd1e320dec0fa82f9068d133626682d70a8e244a266c33b05ae01bc036807100e61334a0587491172003c173888c899b22e401582d7001e417c43188170d821a6419d857f0b1619f435c84cd10860bdc2678a810a8e23fa267c06f00e20cf2266c06f006e00ec03884cf099a0cf46ed458b9e320dec17c93ae89ab162c4a0402b801e0b5c45c833b0cfa429443387b910c6205c3cc83790c3a1a64150802b09aa245c1ce9313270a00447e583d1085e058411882df0ba20bfc407804100c51356038806f067a003c16b833b04d21b34371806d05c21c0417a8eb286770b5c45c867d001e1d8419d84d52266236226ac8dd06771d8400782d70d9a1b8c037803b00e21c0419d84d50c4a24b44ad83e9067a3b9226ac33b001e0b5c12b803500720a6492e82d306ce256c82f88670f72004448b433b84ae003c16b88b90cfa1a6401a80390c56183c19d829924ba0b4c1b390e1213a2194412864b0b860e7448a433b8ec2003c16b88b90cfa1894899876105ae152c49542d791721d9c26a868b06761ca43a782d711b21dbc26a88dc8edf1a0c007869920ba48ca3a7c74b0d161d9c26a833b0e52223400782e70bce2442394c00f006a00e448088d311f2095c312829905ae2414169872911ed0cee34584d5001e4d841c083850676235a394c39710191a2e00784d511c200d412b87671262189401c829912d218ac16991d506ce45dc48d44d5801e1a2c4b6874b129609a426a89270bce1ca448544d58d1613543a4890a89ab1a2c4b6874b129609a4037807106160dd419f838d0d02003c3608037007633bc7678dd71236136c26a93a48d172294038806f0d160c2c19f81f50e9600dc01c803b1d2e373426e889a8d1715fc3a5800f0e9e2524484868b26c20e041b389250496255425a89190d4a3d023a7c74f26c21dd23a7c74f0ede1dd6007867f0d3223d41ce92331209)) (q (ReplayFast.packedGroup 6 0x3a8c1148eb292ab0ae411a821a865f0cbc0ad86b892a737e471d819f1b2125464a881a9033a069c6bf49518882066c0cc8d84929b456c052481389ba118450a46a98d52117c22d8d6e8d533c2c2308d7084e736a423d8ec484e31aa413982708cbf38f432f47f385ce29e232fc65f13e91e7612a8a268cbf197c52080cb04aa29d232fc0cb13ea26a482990070cbe1bfc0468a748cbf27d406586c505ee4a5418b8a651f6215fc5278a7514b61aac25b867f0cbd1c3e04689fa88e327ec0468a7c81970c0450680cb141e279c3338a0b0e1e28447b686ff13fa3e542ab899913fe18b424c861f08e220da387c301141628344f3894b240621bc238c8170ef2281a065c30101960c045038301141a279c2388a110d4a252c33b86670e1e204c42593ef14151c3e78e88308a0b152450244718602279c4a5847113fe2834505867d1faa2664502850512a226d2282c6750ce2468c4a94471929a1bdc4a6830113ce252c182866d05ee1c3c4da83bb0c86154c4bd8153140628143558141096e1e7428284010806282c504860f0c5a16c484d820b058616cc7ef8d890f3611ec238479d85ee1fcc3ce88931419254e2a489fc8e1f0c04181870e8563084420182b08e1f0a844f3855b0aa628144bd8a03017e1aac0a0870f0802100c8ed8a08929b0c044f3894d136a282c4a8ca0d26da281a4a6c55b0cda190c37e83010dc6279c4a583050cee199c4bd8553013e15a40a98a03140213c40a083151c3d252e4a683011296279c1ce855b142125364a5855b07220e5c4fd494b92960e541c8897892970c044bd839b13cd252618a8f6a928b05ec3ff8f3d21963c8a4a0c2e115a124fe4688fa0927b0e0c7d4493b82e203fc32242ed8cea0bb249cc549143524de3208ff48903043489042b1817e18ec7ef82b10f3617c4240453382b613f4299400f808e003a49ac45b084a039c24f87e30fc21f048138f71063924ce333867709d924c604b809d059924be0b0902c895b0fec1fc84c908aa12b2496c0f5008e05d4322492b82264dda281c15902c2140a458c8b1134124a66c68e37033e37d2493c6ab13f5249625986ab21bd248e2fb86d89243386c7188e2f1b7a03a4022841d019120660798080895312a42538080899f133c40c8f2a923f391472886471ca92476352832c92374aa4955819485830b046ab860892330f4c18083812611245e34884ec922b0504449491381ae035400f8077043524468788796921f11242a1490d84621c62485c67909da0f9c00349098dfe47da482d305225924061cd82f90d8612dc0a088410f2e441242ac67f10a9115e315824b05c20e5c1b586e711d2455c4198456847f08fc12283248c3f187c7cd48ffa68a13c247ec3971f3a3cc488948fb96562cd43478bce91f30c84181821a91ef00b40728fe491eb039c96148f3a58e11748c54183821206940c148f1823e13c2477c02f02ba03a438348ed81b640c443f48eb84760c821a5c65d069523a6125862b05c24f345db48e783da189a1a4c6c30691239605c80bb003a43f213dc61304f52206016803105c209da13dc02d006209ea209c2a911010886110822300fe009c20947d98d4e100c319844b096e1f6423e400f801e403a471c00f25d1238600790ea91bf003c8104193801e064a46ec00f1e8d236600791b291af003c85648d5801e42aa378c00f0de1130e00784c287cb003c1f2483f801e20fa469c00f202123460078fbc85e3003c17848cf801e3dba466c00f1eed231e0078f608053003c0144081801e0202460c15b193922e64da82d5133522c64ce89a7134620744b948ab8536097412d818c84e335b41388e9a8c2f19cc30b80068f434fc43d0884a914f1b249e746dba4da1b6a452c00f087e4022450cff30356068c708461982b613f423d8cde84df18641374761808a1d822f5c0e30bd504ae0b7812a913700c45a348118c1a20423c8c67f0f21224e34f832e903f183440f417d8d9605f20a4c03f0291223630a914a910f17fc86a481d8c66207201bc157006d122e07a848a818b1074062427d860209f2036c3d300d9220606e931890ff036c5dc485b87a6430a1d5c3d321650c861e9832086470f4c19142af87560aba428c6c526d5213e34193a4907b0f4c8a9477788461dda40fc6291fe1205607192ae901f0beca00480587a646fa3e6c68315991e8634191d88f031a0c6ef46278cfe189a3bec67f21b11de633f931c8eeb0e749b3476f975e001a3b3c00f0886090c8124037820a048a001c45d26421c8c0538003001200da2a7c54f09924522145c28b263d1d8607588a68e1f12dc282870f0fb61fba3a5c1610d711d261c5838d06ae0c961e983248e53143c7dc46b582c20772343c1670296054429081168c97402c41e4645801e453a059c16f016604aa0a2c199028916e606e85b88c37037461245fd94f6166e510854914b916661bb83791329101639787cd01860024202448b8916034226ac6cb060226da257c69d0c5a100c2dd84598b36207c23e40cd819a19141da907888a719f43438bc6876310942168f04874b18b441287db0932427a1b9c8170f321a7c9f8832d0b663aea1a1c4c1031d0bb6007867120223f6214ec2f9099d09f61e9837f064108763c98e7483cb109c1f54071838641ca037c15b028901b61c08f3880770a5414d81e50409) (ReplayFast.packedGroup 6 0x66c6a04283857e04a611f85670ad2149c264856b0aae156c29d853905061a447c88fb907c617d4311908f05220a3c09487d885233fdc7d182bb00421bf433593f482532bb44b8929722320e1c923830b02510a0e29c853b0ab6155c11f8fb9050649dc7d182bb10320ba462d42838ace15a411f856b051e2bb42ad85390aae30b426484410df2254413482910506307c4a683e1093908fe11f835f8ad2159c62190f90ad6156c2ab92790a4e2d9c7dc835e893b309c3ee435f98b2137c56b835f01aa0b0c2de423f847e1a442b585670ad2149c2ab855b0a720f8c7dc908f263631641afc91f093a1f6211fc567047e1984336866b0d5a1be447f856b0aae156c7dc85690a4e1f6426f85db06bd137e5f78c5886a737c43238dea8533066c6d8423f8a72159c2b5855b0aae15a47dc8299047e456456b8c2c847f15a46168353071608fc1a08fc509be22e21a9c35307a60f8c84783d307c615a498d891f18b212760cc8c271c690d4e134856915ae2bd430b84c90d920e247e2835312260cdc06a80d709ca2a244b180210eb6247c2de895b2572309c0cc8921093a37c214cc5690a4e1bf480685f50c02190c5e98c5b22b20a625e9c4410fb10a66293829917a6247c62c87d9033a066c5f788391b611f664bf8c49130a260c3ec898897df247c5f78c39033a191c77f47619b3a1d840cd81991b0d318626e845b142931766ea84dd1d852d9e4c289810a8a25f2147c28f15bd2b5e56b8b671b2a067c6ff4c0da8123b2a5b3c19b03323622494c92916ce066c0cc8d8096cf365c0d28e029173175c35488b892a30bbc7e2838a847f0e341c583ab0602161c11f449d92a22a24083849d2326066460645d796ce391211fcce9047e175a62dc361071531667af8e68984b185c6124c39987239340cc8e2898af26244c1898112fe4bec4c64c15982a180a62ac47718a700841fd4c219cde30847574c518602099a18fc6290c5a28ba00ac63d0d5a42441e983e30bda16c400a91371199005618f832325a20052627d097211d312e4c7898d12f22a944bd4c4992fe12644be46038bee180c2374c478b3226b41ba89e2988b0b844b94c338d92046c6199054968f17b45a390970c0d169614282930b49300e0b7916695a30ec460192dc8eb72b443ad84dd1cfe39843238e7c988701fc03d853c988345fc888853c987f0f2c6b24afba1222bea18bc317016530f636485870d5a3d6c18bc317184530e60ce81a11bf930de05780b125ed30d6048834286bf0d7c1c44c338772063a618c091021a0652616c985131e30ae2a4897c8f2326244c3898312fe1e444c64c298bea47b25d2c5c30b762e925a3d09107c12a265448b46984f488c9094c2589ca11da611c16f207d0f8636485bd0bda0f842d24c2187963b5a60fc539262d302e306867f23de47d2567c2e105ba2b3a601c42908463c0a4d8c60f136230722cfcc0b0b3e300a064c15d0191307634490e097a7110c7f14af595ea2f4a60dcf13083a3c22606c41f084a38b25a3cb471b892fbe5f7819d033238625f7ce43034237d257ac0e915e912766e28b47024a1cec3928bef084a12740568d4e97df00ac8c980431c012f4e57a80ed01ca3542560c35b0cf12af65e98ac10b762af24a9c1a11c41185e33186168883254c2204bd38b864fea00ac6670029181e2fd860692c701dc2ee475b8eb62b423b0cd93033e37ea2b1c2dd0ac51d6e7448f8312c62fba1d8c0eb03ba1d6c3ae87170ec20ec24a8c04117a521260748848888311044a88d8b035637ca568cad11b8d25be4b78848951305745444c05845a395a4b7c0ed12dd25b6121896c97c300cc38b872308c20c74004908295a3370c3238dc892c7125c4b1864715a10f861f084108b1b00c42c6842917c12fbe744802b1c152f4e02280431c252f3e07581dc9797012c11a8080978f36ac0d08d82977309841db82d0976f36a472281a51c392ebe9468e44972b39a46d4819f1c392d9e73481991c3922864508db11cf6067c7154afd838a1492001c45d258e000c39185c70f820fc24b8cafd12e123ce21288f2968f05740ab8e04966b10941f74b2b846e0cf24a6cda11aa602144a64819808e206257ecafd033606646ba4afd9b7206946bc4afb892217b24a9c95112a6068c0d08d7c95f308ec120831e95eb2bd407180eb1abd2bd66a580e71cc52bb65768af501ce038469f4af59aa2036c6cf4aed81c603ac06e8d4095af38fc6d081a51c212b467318e671c0610b401541299cea2e4c0944acd9b66067c71948ed82b223b2544c1591b752a0602380ef010121268a288491b4d293623c90968ca3194474943258476090419248518d562142328d27b1d3d193e32885df0c9d28a6307867d1f4d16e66d48e691baa16e4722494d9aa6372c4a68e109387417c34290408bb70f4c11f8f5b0bb5269e4d38ed29383394474581991c65269e1e68e7492cf05744b349719aee37040cf8db692df037c6cf496d8bb60d34040496b809a10c404044f58b8616d457d4147820a051a094c15d1d0e04a21f1d09708220f8c27a48c1808223024b4ce35033e36d24b3c15f02ae3832398c0450e612596161916e91db067c47649639b9200ac7074961908e448c8b8495f8066420a062c4f908f64b9c8d080c48387070c2f7495b92b608c41148ea092b73a741158eb092af))))) (q (q (q (ReplayFast.packedGroup 6 0x1ada4bac67f0d6d25c63158f3b0a8525be9ab8978873f0e841cf899092c711244b1425984b200a24b6c44b10024fa24b4cdd30396373a386c70d0a85258e2bf860d1e8516de4c3898d0b6e26223f9ca7514161fcc4fa495ba80a29fa4a9c699072e0bec9f68f2492a337dc6c7819f1c712536803930685670acc15e8608854b3a9c15282a91b45248e491894d034e06a46c4494d9b2a06ac6ff49239b6238ac0d28e4e8f271e4c759414582120512490c5a9184d244e08991208ec31d8423b48ff931a26444bd82e712f10c5e18b80b28427107c10943178cce0c5a45cc2351f69221e30a89c28a67108429944578c22115a0a2c1590289049e0ab812689cb03dc272414782ae051a378c197161d0d6e1ad86f08c671a6c6f444598c661162109c0e7042521164a98ed69027396c70a819f1b451d3e6d2874f1b0206846cb449d893a3bfa3eec3951a011f1633189228f2326ac4cc82e7132d19c610e8eb28443168c11041838116060a18bc6710cea0c5a3b0c43b089e4e7a37acc051cb9185e2e088ca89d32e9427446019f3e3e941a342c98bea17ec16445a58c1e4eea2bed1a90c9913d63068613134913a65d68ba889cb48c48cd44c5944e28d42a38a2a887b03840768da88847188c8e243e389ea26921afc2c115a5039607280e71d8d0b5e11f8691071108fe2be8388825310a42118f06802b04a400a810d047e1f1400a816f05ae14f499b888685af139c21e423f8122156c0c741198756064205bcba31ced00560948761002a072462f4015825200542ad87612242110c01280130fb900560948761002a02dc93c92fc816f15a426480150ace15ac09487610122460c8f9823e802b00542b3856b0aae156c0948761230615a43128b47032224f405b8119167a1bd4620411989d2180205bc091031e04640c8893d23ca02c42b3856b0a7614e49558617099202448c186c91226204c59e912f108a2be417486f909ca0d7c613896905ad00562b3856b02521d840489183002a131405b856924f2132411fc3e318b208fc27492b509bd0056094876111fe15a409487610ab622e4860856b0aae1b243c88afb0bda16f400a85a5066e0a3a3c8c56902521d842ab855b0ace15ac8c185270f22457a489cc5907c608fc27492b5157a38d23c8c0f909d21e4245cc1290ec222e447fd27922bd22e62648569201a15ac2ad81292306204e4508abd1b6a3a3471a8df101ba4ad23b0c129102607242b487610aae064482283550de91d860948813039215a42ab819123ca1d82443c43b08ed204e2ad87c50252155c2b38b1d08ee4ae421d931b0aae156c0948b1d2572159c3e28477032215ac8c186c915ce221c37c8812910f17b42b4852711421e42424c9691d19204e1ad8c248fbb110c98d47c58f8a04a42ad81908fb338740d08ebc8f8b15ac2ad85570252460c29391e5163a4ae43e283b723b641140d787d90ad20b745ca932317251f162ad812923ca15ac2ab91830ad2149c806876111421f623b0d00d264e058c82280770c86098490645b98df22b02274cc5912d22e5432384e0875f03740718d4285630ebc15844e1959a3a2a1afce8d1cb23a043e28e5a825304a42ab855b0ad6159c1af85b90df21b243b0856923ee139c27484e108ee180c8ac86c926de15a461183ab15ae149c6254761982a04aa1d8c3b125ba2b4460d45b98ab60d7c0b785670ad6155c09485b922b211dc2738bf08b7315a4806936f0a4e1d821f9c98d130225e412a897a86bf0d7c2ab855b07e645642b3856b025216e47dc856915ad16e66218c570c02424431085dd168d0d7e3ee86f907e6159c2b5855b0aae04a42b485270a7614e47dc915915ae47dc2649159131a263c4c1897f0cfa3d644c48c4f102616e41af80f9179616f2409c87b188a0b740588c3712ea020410b88868fbb155c2ad83f322b215ac2b4900d0a4e3ee43b0c4410f210fce094856708ee10ec2ab855b0ad60fcc2278c5524f203443b0444f88ee1884239844f07f51d8629e81690ad6156c2b48ad70c011d6e75a899906f2283a300c98f095b26142a3898087e711dc84b843b0ad20fcc627931b184e35cc7468df1095a395216bc977131e0b5c4ba45f78c4a0a6a2edc1591c49137e71a8e1d0c8e38ca24ec6471e010f8e424896e86bf03e44b64283834a392a094c1290ad20a0c1f186df0c46310c93c82f506bd0f8e15f82838ab6159c0948569252a155c2b5853b185a0a0c7dc924706a62e4c148c2bb1f450a0e2b4828323860a3e4d38eb2850715a47dc8c59123e06644e085d70c8e38d2094c569025205bc141828f188649e479982bf1f2a0bd2147c12909c213a461e856b0aae156c9b785690d92149c1478f910fb217dc18b86f906a50a3e1418539025213842748c3d1f5e0a3c2b585570ab64dbc2b486c90a4e1f6461382910df2254418b8269187632646429237195d0d4e1318e3f1c22069c73d4291987239e470781a71c7d0a0e094816f0d920a0c22185d30a7a488435684e9062d0a0e1af856b0ace15a467481290ab64dbc2ab86c909d20a0c27084e90a4e30f43ec428389be1be418b426384c6393c0d08dfe84c70674131423f86a63752094c23f0252310c93c85570ab60a0c1488fa320d2190c7fa82f4852315a42b381290ad608fc147855b273e2d9c7dc89710ec2204c6308d491aa6) (q (ReplayFast.packedGroup 6 0x4d64311825b22122c0436d823b80ee08ec9f2483d907a44720f7c9c9137a26d48e789b303de26fa54ec98d1527260c27d89788f3b27ac3ce89fe8d4f29444f78a3904aa280a22cca9d15922a4c55642c58d4e1162160d023058a0b022f5c5eb0fed30461e08e4e800f001c60a44eb800e13aa5d6c00717592f2e003903e959b001c5664317800e0c5a159c0070565024e003809286bf001c1af4119800e04625d5c007186524fe003893e8583001c1604687800e1a1a5d3c00725a905f6003817c8503001c14048a7800e229a059c007016504ae003812a9743001c7e345a1800e16825cec00723450eae00383aa890b001c24242b5800e0ad25c2c007256d046e003811a821f001c0874135800e04d228dc0070a35045e003811696a3001c8d24aa3800e461a236c00708d90d6e003835a9543001c7b34507800e141a304c0070c1119e60038678900f201c5214a9796a22e12546ca9715462a8412a8a8c89870f4c18084c297370f6c2044b998742471a5aac9e905ce2882589c6990d4a27da56fc1630ce10c96192938e95132c4c53a44e98cba13a2486c1a31c3d16e600386c90b711ade35b890d0d71291644981c72709254e097924692033f4445047c58d3a050484c83308d370e6c44946558caa1a6c3e248e9821a447a460cfc5035d21461cd8f34900f27b41738a008f8b18a49ec478d813e2ab23c4c09f14891dbe04f8a428997132c4fd401f81762b7c03b801e8de30e5c4f340c79f3e201c54440b992ee0ddc4c7401fa56602e405d82c7003e031a337cdd318a1198e1cb897a8c6f18ac31b8a3085270a4c56f4619813e291a0d4c38f0351180e2168bca88330da45aa424380ee090a1a8c63906a10ab631c82ac882f106420b458986d2254a2c3c36b11d10a2634c828880071094001457989f21bc2197c69f065d152e355890089d31a9c7c9444f81c21862135c421118104761d38850807b47dc227400784d600f400383e70c0615e42ba811c84d700f4003826b0aee15d461b84e884d700f461185710f89013e51083e914cd00f601e87c50ada00f43e28569000e0f9c301803d0f8a1bfc13585870ba619bc331804f1a7234d426b845b173a2e6c5cc867f2379013e3378663000e0f9c301920f1822135c3b7403d809e159c01e44e998224f5201ec04f0b0e162401e91eb0a6e2e8201ed221000e0f9c301803d195e32ac22d8c10807b00f49108007009e15a42a584c9186e001c1f38d250c06161c69e8d3709d21e222a5c04f0ad2001c1f386030a964f523c4c0070b0e116c3c68ba717561f8ca0787c10f1234ba5d0c00707ce306a3c6c45b09451dbe22d8d328b3f041481e404f809e15b43c6454b8b0e167c907876f0a96151c5d0478d800e0f9c3018c22823b19bc3318007185a30ea027c57b023a19bc3318c3d24b2013c3c64c238cde198c15f478d8cde198c2c385d3242a308c3c68512987b512c61e443f820210fc0c94c3d800e0f9c6388c3ba41e4f5261cc98f06da25ea61bc45b1a6d30b626b8d3a984b29a41b68a06984728e4907878c983f147c0a84bc983a226ea575caeb23f12f061ce89ec97672f245d98bd9178220745564c1b8c060afa60ac5210a320eaa605c1cb2181301e29091f889d713ac0874c0585e213c20d4c1a9034606746ca4bfd9b7e067c6bd4bf1840a0a525f7cbef034e068471c4bef9c0a06746fb495192a22fbc6cc81a51c092fbe0cd81991b052fb6246902295a747dc348908895a32b4c5688e708987130c1b24b918d32477c35c48b991722e425f4c22b0e612f9e3108de485131a7c144423f847e1b725efd42d06b90ebe12d90a881b70ebc06d8d52854b0a9475e8e9f055636a2469c5a328511636117858c88e7464423988d306c92d8e61f8d5a85131a6c5b141eb851207aa5e9c6230c424e0a5e5c64709452f0e2d1916895a705845694bbb873a1a9481a901c96272c4c5ef4bb588561c62567cacf20512eb60b5903e8077189401d4b558d320bec1cb879f203d253616b9294875b2f0c12a8b5486a30eb44a6835092e312dc4b84b47968e38e2584c3a1161116762dd83990b390ab61d093c51f1a0ab25d2c399079d2e8e32082cc96a32d445dd825517cd2d761c38fa896a72ed412a8b4291e3170c60548b996ba2ff232ad07b24d516f68e9864d014611145f442439172090c2de45e397da2d4c5e0459f8b3e301a27dc3910cfa13ea20bcf7b082d13ee17e8aa50bc61aec27d87971125167680286550b390dce17c83728a8712c44788312869f0d3c2a1491d897e4312334c0e11e4e451a1d2c611074911662018458869f1b141a746638cd2198a350c2fd0d4224725b3c5bb1451193e24b864e88df0f9c4434095812a11ba33bc38326f119d633b867492171dd480f40c79f12031a24ec49d1d79036e1d780db1b4119d646b83648ce742847e746638cc619d4339890a961f2c3c6cc4b61810e022c6a14b479c8e0f2c7204b3d89de10e486641a99c7e36840d48e7a961f38e40d48e6a87934ecc75b83c91d792bee08287f495f3170c607490f896e243a576c3ff07fa01fc9424ae789ba37ba569c15b1c092b3607d8acd26552b460ac8e22959b42a42364ac18cd613b2490c5b3124105ce0b98a50957b1a8c544c6a513dd270e07d915e938309545b0495b941e256c53d42cb8bf60b2a4d3c69921fe) (ReplayFast.packedGroup 6 0x13e42b78e69001e016c0688e1d205602b2007c56f1cd200ec0918d6322b2003c6d48dd501ba4a22091c56f1cd2058401d80e301122e2c0ee8e4509921d6499490271b524bcc22a93aa801f003c8ac8e451b5203748158aeb1c39033e0678d6308d6003c72280711d8a108427e8ca509924eaa067c089015b003c722408982c200ec07181dd0eb2011476187370eae1d0489d8dd515d63874084902b04fe13e47628071890e425a022c42709ae4372007c045015a05d4044803b039225dc1e9800f1baa4a8c40d894922da048c01d81c9011225dc022800f1baa4a8c9e4898f1d6e206c4de8bcf03ba3b1c1bc80e3187225cc6b18b891385003e0228089015a072400780711c3a00ec4de80370e6e1d645e785671d8d003e4de803b12ee05d475e83c92546375406793911c3a449401b832b0e6e3a7c3ac8237001e07720e4c0ad0112011401d91830396159c0e48e1d1d8e36a40ac8bcf0eb2409c39b92f5006e358c6ea916d18624a8c4a490b506ba181c13341238eb21d8c19e8f55048a303432840cf87a633b427c85311c3a01c428485151d7a252c33c40ad819e02b470e8ec902c20224022803b039607246d480dd03ba1d6439b80371baa4a8c1e440cf815a387476481610112011401d81d710f615ec9948da901ba07743ac875d204e1cdc01b8dd502da4a8c40d8e9322363b2c32280fb1ac609c4a1a40ad8112011401d8ced015a0f4c0e28686815b07144bb400f81d60374763800f1b5102261858337008b033c3c9403b936a358c5bd819703ae01142eb8b9516ea38749948ec71552025c4e580410fb226f422f80ad1baa00ec7f28ac70e7611e401b932706162f9201dc045032e075c2eb87d9218201143ec81d7172a2dec1048e1d032e26f42eb8041012e272c4da80ad1baa04146b193291d8e117c5548ceb19ce3adc01d80890e764d2a056cd6326523b1c22f8b751552025c08692a31bb2206c826818d1d6e0d0c74983d30b7202b411391431d3d02b638b8f57101609c41bc854e807708247658eb71baa04146b18ceb19ce132401d81230e762324044c7250f9e02b424f84a3014e09b4316808922e9232622a845d264a3b0a104c22f04560824749403b9d6e08946ea830f1d2600ec765822b0413259474f403b9d6e37541878e930616132419a88c9041200ec99249b5808a075c4da8b9496f701140eb85d7019e1f625bacced005a2b0e5a88d62955310ac20f84251d923b1476187af8926142c84b423981d6038c06e8ec71ac64b8c6d440459d66011411c40d1884e10847618ec507ba4582067c1d718160a3a022c7af032e009400e81030216044c722819b033a36a475e89cb01a212342498ec71d8a01142a889bb02a23754764807d00ea033c161895720ee13241fd88c881a3044c722819b1b52042c6ea801d0f5e3b240cb80d100ea03d4763842b1533054427c92809397036407580d1091a3b1a4dec15902ba38742f78dd4936b065c6768b50936705c47594963836e3d42015c157020a00ac09282250e761cfc463896b0f861ff47658ec307e2172c81d4945836e0f0a493c245118d24461ba859913c520765048b7b16fa2a6440e8b74920b190c37e48f988be4baa453c4d90a5d050e084832b02851c8656182551551045e08b87209087121c98740138aa6004a3c2c23511f10abe1b690e110ca217443387831e7a1ee415742d989f60b6236dc93d0db51d2e3a583d08eeb041426e81248e7b045c0a945e1897a1a44453434b9e7a05ec1ca834b1289177e4fe825f13d1150e3148b6689a705ec488869a87670bec1b483970c561dd44828bbb0f624d4a16dc36b239507e62c4852705f60da49de878f0d06150c9df41e18cfa1a649e0413f87661a9435f868905f20ddc16d8785214a417c36885df0bc23e745dd886f10ea04fc3c7879910861ee48a883132806439411681e103f2134c39e934a85b70ddc3449177079e177c8f187b2836b06d46e942d986da093c7ff8f3d0f621e8c40b879905fa0e4c5d2867d154a0954989832f05b60b648da409ba162026c06b48278b7620721bdc57f0b86209a19cc4b7128907be19c837b09f207ba1bdc9b522f2473c4de855313960dec4d948f9a2de23e2205c40b10fd23c634885690db2188c36e853711e2005452d8a4f14ea26a4532869d0cfe21ae2bf84b70d860d9c4938a0b0702277c43589f4924f12dc8dd89f491e31a442b486d90c461b741b391f70a6e149c4938c2d11e20e043f989631fba269450d8457140d258e53a8a51135628845338a5d141a092c4b148f18a4e15a48fb86910dba0d9c36c86230a6e249c6168ac911e230ec4ef48f18c5623c47d5886f1fba205c79289da91e326844eb8a4b03ea23c2616ca7d14f226bc5128a6b068b170c17091f5185a214c2f48344924f2af44938a5498771a0c86d89f4986f414c4fb4c33918a330a616d1f526fe214a12cc25d04b1308e7e791fe880b038423d840489e713cc5084c1ba5723bd25fdd38514a12e3e99d8a1096b72d6c5fd8255171d2f161e9935e9717038c4974b57978a2e2c53a825516ad2dde3a592dc96a72d4c5bb409b8136182260ac9e1011a27325aacb5513f92b2653a89ab13ee4d5c4f0494185ba2502556c99b13a24d5c4f444cb948e132c53e49c9a21627ea36dc3830db520f61c09359107926fe8b3885a8db7))) (q (q (ReplayFast.packedGroup 6 0x49e177800282470e049ac86231b9e374c833835a822f045c28a8fb882331a640fc410f872e0b6a068c44912e100ee085803b029d033e3308ac0815b108493f40899b5a019c034833c80ff04145fc404585e6000a015c04320d5003e16181e3210d000e0018e1d001e011476481611cd2057c0158dd4808b003c0018e1d19da15ac734815d1d6637540858045001e15ac73480031c3a05746ea810b02aa053a022c537007714542848134801f011473480ad001e3b242b380451cd200ec0078ec90006387476380eb11f22f3c2878d630eae1d643ae902f0f7e1f3c03f8479011207440e78ebd1b5209cc0bf92b9212e0a84155802707b23b0c74f845b029210941f688d30946171c765408988f205a40a69159004a4ae4139407f808a39a401d8ec7179e1d5c81788f91ac603ac0018e1d19da451c6d481cf16a1011600780ce805706f42f7400f800638740078aeb1ba9003e29380031c3a13647598167005639a42bd803b0472034493a9289020e003a015c0031c3a3acc0b3856f037a3b1c215802b15323912015c56f1d8e000c70e81bd1d661364495802b0aa24c0421e402b8006387495f84f903620594089856f22e61544763930104e6337c22a845f0089003e27c8bae8013044c0d890be8007003c2b78ec719da000c21e80e5037e2b0a001c56f011215ac764802b1baa000c0048ec31d8e10ac0b58e4500fe3b1408c84c9021e048c0938d63005a021c10980a71b521c8c393804701e21fe499687e70a66089425185cf1fd23b2a093c4c902d603dc09c90af1f2a144a091c45508be13946b141198856056c7228109027633b43fa8197176e046422f8ac2823310ac29787f7204e337c23c915927a2358c04180a680ff15bc044856b1d9200ac6ea800300123b0c763842b1c8a042409d807f02321fd40cb8bb709264b849e88d6301064b1208cc43107ba3b242158e450992043c1fb927d082211546d48bb708f219a203fc56f011215ac764802b1baa000c0048ec31d8e10ac0ad8e450e461c7c3fc902f0a5e043c08c40099d8e10ac0ad8e45021204ec26b93150fea14bc00483db176e1fdc76292e1204e358c072831c80073b1c215815b1c8a13e427e8ec500fe358c072808708be029c38f8727205e1f9c08c849f09463b0c23c84d711e6000c1ec934f1d9501fe27e8ec51c8a04ec07b92e11b5210f45db807f08aa116c0fb8ec280ff13f476284ff09f210ac0ad816b008219a423c90971d86135c03f88c71d961634749812304563acc74f831b0651048e020815b0b1a00cc215932d00c640643f187c70946189c1f8407f80fe089420883d912bd00ae09380891c8a055c084856f1d8e049439a873b205e1c942b58ec9085640f427c84fd1d8a0464761845b11ea358c07b92e1087a26cc0154119a4e6425c6d4843d08f24a62044c56f1d8e06040c18da90112048c6ea4089830a060c6d4818101123b0c2b78ec7269245b42718ec91c1225146b1845f089e3b1484b851d023106162b78ec7030610f46d4818101123b0c0208479030a37540b5934922da138c2a88ec91c120464240815b0856358c016845f089e2b1c76282251f1625ac2d3913712ad06162b78ec7030636a40c0812382ae04140914183830215bc7638ced01e206cc5d393011ac611e498680e51baa055c08281831d8a107c22f849f1e8a04920c1c4932601060626493491baa049e26c80cf8ad63b22044c3e7019e31740678dd5020a055c2b78ec719da060c0448ba7126a358a044c56f1d8e033c6ea8157020a060c04484250066010421e849f158e1f8c3f082250e721f0409383f107d60c2c0f980091d26463c0c0418388f24c046d48123824606066b189b312c5048e8b292f4819f15bc763808907ce01040b59349021a215c26483d30ad606dc1678ec9211612048f284bf02b6447c6b18da9087a113c76280cf08f2104403c930c819f1094019849f158e1f8c3f082250f82409c1f893b703e209a41018e928113115422e8045a596358a007ce690112159c0228ec91d86003c0674089824615ea022c0331cd2056401d80410ace3b2426b8427011236a406e88b303ba24bc96e8dd50eb213f411280451d8a358c026843301f63e0475940898ace3b247348ced265212347228089194a358c27c84fd24863b1499984330c8212449598aa3091d048e73480ad1cd200ec0ac8ec701d633b40bc88f92506048c6b185410a7e06046d4818316a10606075902b25061aac27c8109007605645e787590f7e1d5c3a6902f0a4e33ac6738cad0116186c94c8ec50a02060431d824f08f210d484b84110fde1fac17e8ec307b220ac420845b084a163c1f6418383a63af4759832b02ea2cac74f41239cd205642b38ec7179e1d6440487570e9a3914075928311f2358c0c181851b520d0409191592566156c0e984551d7a15341d488b8824715642ab8ab705ce2aea087c4c91d92135c76192591c3a048c76484f90aa215540078ec70af610ac08793491d8a3914084806f0e861d1c81384051b524f448ac80831ac603949624123832e048c2f78e1c824700ec7349349032e04ec5db855128764f42087c56f1d8e10ac28f8e1d09f2048c0878dd48247136457d410f8ade3b1c215851f1c3a145c28e855509f233b40b581191c8a071c2648bdd0a3a0f4c08741198232215a007c5550aa2) (ReplayFast.packedGroup 6 0x26444c582e108ae25ec1c0898d1316053c4c8898705b60964406436ba71625e21adc14f1322197c065862b06e225e21a5c14f278e23fa166c381266909661c7904a817309640a789910d9a261c342905f214a0d9c05c8c3912e61b2c312825b059a25fc226817d1eea262c0f785f913110b364c386150d0a0b342568dd307a6261c18281ed04020d2c4c184d50b6d0d2e0bc8625029e26447e1887110da411c7df859507ce0d2c23a8445235626121a5c0b1186a13b429c853b00c90c1612d8dd30ba212048ea42cd9b9e0e3c3658301029e26441668989095a26dc4c186a31f86303c4c642cd829e26447e486331319053e14c814f131e0de405c8c39060a25ca14cc979029e263c14c89730c3a262c4c6929110c6205c3bc89868533053c4c78299059a0c16180837f274625e44c381ef13164db44c642d98b422eaa166c98d029e263c4bb8689059a053c4c790e113150b364bb814f131e1a24431881713160d2c2e18986853325ec14c81ef05b20b340a78977071225ec1218979066e1bdc82442d9829e263c3578a9c859b263436483d3059a19e44c2814f131e151c4c084bd15250b364c28643029e263c3648305060630ac035c06b15450a664bd814f131e21dc43c898d05b225e2121c557131625e412185b3053220dc0a7898f131a19f475c42998aa600544bf862d029e263c307898d13060a6412185b30d9219245b5849705a615ec7d992e512e607bc3218257154611444bc93d109f60b341db897a869b0b74001434ba62625e2121c24305330a644be42438486154c4c14243931a13e41218987130a12dc1a585ed212e262c2e1834d12ee00541e984ef025e2474009807921250d360a7898f0afe1afc3d089788697261c4bf89890ea62084429906c8533053c4c785491309096661589848487260412c814f9316053c3118973130e090c356898d12f2262433f8fda848726140a7862112fa11244c386ff0c4617d42ab86fd12fe154c4c1898d093218b44b982e1095e2bfc001898907ce090c32d8aef0d51053e8e28981029e155c4bf414f829e096612c898e829f2614371809f0aa6260c4c692fb13121ab431e900d1eba0e3c3da854512fa0a640a7836707063f142b183ce84b3151c4c24017802e096219fc017087d0cf600b84c28677005c49d4329802e3012191c01708e50bce00b867485e3005c49f42ed802e12a2147c0171075080e00b82ec83f3005c45241df802e1d9a0eac0171371065600b88e08327005c0c9418d802e23720c1c01711b1033600b88d68167005c46a4089802e0f92040c017107d01ae00b88d080d3005c1784067802e3e02014c0170051019600b8080809b0ebc8c8404b81660c8a024c62b0af9011e3108182808b1a440fc401b854e000a00cc6e710660cea00bc04b002e019403381c103bd005e02288c3002e006431186df1116012c1c788b5117a011c0f7859d115a0d3400d4047917a22d4025838f05e6006e465877d115100664458019119621f400b806700d222d49c5935710ea22143dc810f01960cf400d806904060c8200cc04b0dee01a4033833d002e019417a828e802f005c00c888f06ce222c30b804b069a0eec456868b03dd006602580451186019c032806900d60ee41da83830702232c0f7887d11064f2c45e40178096006400b8f53009221ec023804b009a232c37b8ad6809b0114461887b009a0e042e0404d80ce011c0248069067e2542025c04b0032005c026819501990136025888f00ce0194026804703be156c2b785710ab2232c44b83971dfa3bfc23d8088819b011c024844103aa21ea025c04b10f622d4066855b1195033645e862b00ca01ac0338069008a230c98588830d06269c2e188a88097011c024819706b60d2c220404580ce019400c8017008e01240348329119622d4022887b03be0e8c375886d0e1645ec442804b088206346e7887d05ea0b843a7404b865201141e0804520ce22d419488cb008a21ec1d186eb10da1c2c8bd888500ca019c0ef8047009201a46e9887d05ea0b844944045865222d4366804b03de1c04022404b86d605e41e4888f114622d419488cb0096033444b844b12e2155444f43c98792222a1b5c88b07920dac44743c98652232c44688a886d722d419488cb271621b4385917b110a21d43dc8dd30a5a21f486481ee86b7019c03281de8697065c8334329916a22f41a688ad065207bc2ce888a865322f433e834d115a16eca0d887d0c52012c023864304ae4f9c16882d3076e2d9c1b6888e85e7012c02386431772006400b804700920bcc0c6887b0dee1102022c06500d20a8416e804485e7019c0328047009201a4035891b27510b6e0f78987131641f44c641c9817e0722155c3870d3e26a452d8a0b0cbe299436182fd20a617842bf867f0f462d9452742998dfe3ea2139c2d5135109c616e81ee84db268412f8a0284cf0db44f34239889a08e2127c2fd06da183c33e84fb0d7642543cb884d2626173452242398c4a1822113c8690fd2207a109c9f10a9227a2104c549143d07c6308910f23ba43ca0e4d19f0c9606c63168447093211fa0c2c44b0301060e315861305c2092c373836b0b0e20cc2de418186da05ec1a5839510ba3ca487087a70ca61c320a7c621132247141f9414d959229f20a4ce7b0532393a09dc39b07222a6a039c0730db1)) (q (ReplayFast.packedGroup 6 0x28341b889f6831704842d9801904d2062c10385b514cd081e00c8a6e83170ed40c486b121360a3420682190052062c19e8ac8825f4f5c4f741218c260b841a388331e3a03469c5801913ed011e4198f1d03de397c35182508033184c1708699008e0064300839d074203440f740478242170c02341218b7616cc17082690dc61c0409380030baa081c097839d0942048476e836706f224441da82b7057629c442d80b91ce60a348fc8b92840f09a43ad84a10de207844fc412f85c21b8c380800304d2081c0978911071a3fbc7694207871e27e41bc81e0825f09a43718701024e184c315937506ce4a6c4fc40d1878e27e44f3861305c21a64300838f26e2184c1708699068e20dc40b910f1399011e0688a0708ae011c50d40d18c260b8406889db26ae27ca068c6990c5641fc48c930b0c4205e41c78a1b0c023e742d98c2710e220942f98a2d081e292c0688a5680db1bfc30c8a79025e26bc1708af700d904be6198a7c80db29f453c8d290682231410380cb135e41fc48c8381261618845e9838f14d628942e1862707ca07b413a806d06422f140979247048a3582103c9e5118a081c535429f81d6445a136cd471a86067c6a94173949e09b40b9829e84db293c0b98a5513de1a9c211826c85ab1a0c1cb91ae8593156c36d42a38ab6053a14fca5114aa294c1518863102e0a7a151c60f22f64a444eb836706da280c06593a3149627bc9b681ee853f27bc3bc8a4a84a34e2c4f7423b87022c2a08fc67d06ee417c443886307ce1e3c40b84ef221e047c32c420f962227ea103ca7914fa1f344d742058b8628a20d8ca470a8a289205ec0bd0e7906be0d7857123ed06be26480b3152a246434888f10d8e06bc5d6816b026219ac012857115a506be26480b3023b23c454a8672817b3ee42f791888167007c05980bd1f8204741dc93fd14f206bc16e82ef123226bc4f28375053d047637080bd817a296c53c838113ea0e0c4d489df14ea1a0c34f856114ca21ac52740bd817a156c1c083831636053205ec3830ab626ba059c01f123202cc1b38383023a081c1da820f134626544cb8205073a1a949c582d310e221bc7cc87db0f322674828844b04160b2416380bd091e06c43768aad092e0c8a107c11d1232081c1da82f307060d9c170862b0dc61a4447884ed029a0f9c57f84a113e5081e08e8383123206bc1b38271040a081c25089cc840f1b8c9e5814c840b18ac8bb8996823b246452d83831352277c36089f5073a04744e283b5066e33cc723853f106221bc3c08a74816724640cb8fc101662c2400f89c5233a4d1c3488f1b27fa4c2430582ef040e0bdc1028b1f15ba2d7c16a8bf6840b18e436086a51f9a21c443788750f321ee4199820515e22b6446d8ae3134a414488284490afe1334107882b097212dc25d82a304a20f543828743245d08167e688710c72092408e8b3116662c942bf8348823b1a9479040b39f8207bc1d08fc11232007c05993470d224ff44788271155a13b45898f1b261218440fb85f50cda2484300401f94820eec00f823b07061b8c311937919b2199c9d383b9023a081211dca3d003e0da41dd862307064de466c8667274e08141da81ef148e41f4521420584b62c049ac823b04090eee71e801f803e28f21b4c4550775007e1b4801f148d0f962e182e10c1a0f3c3db8825166e4dfa00fc6ff089a0f942ad83b71f8a44648068661066e174c5ed8f6d003e2c746b48a1507fa118477143e58dfe0f92226c6ff138e0ee441e417d889a05f21b4ca3b06d20dbe33f86e886d32ba41b7836907021124170862b0c1a15fc3618491161a092441490ec89230c04224860d04c24dd41b1838f26ca05e4300804912e216cc5ed8499177e103c5d844758d021a0c33f8b26870b07dc945909a868b02842828ebe85570e6c0a0869b0cba1f12050c55b08ea283405082ab0d3a28040478a070a521b6436e862306ce282c1a289988557253494a838506ce28344f38045140e0aac4cc839b0ef20b8441144758a0a283a239d36f1f72054c0a884ef004a01f41fc412785c2049a228c9e111fa2832143c287232110fe143846c887b23c48984183815e060a18bd259062e3ccc09b852500fa41ba202cb6f0bce2c8a1f8c943128e2ca45e681f317010eee1b78a15077604721f2c941024d04765218a4713aa1a0c37f8fa914760d9c51e857f0f9a267c1c18a010ab6154c0228a39023a27b21ddca151c7a267c310907f1402097c4f6436f942a201c1dd8a430c4241fc1b789d487931df451e436f8d061a64315836f09ea47242e18a3c8777290c170899f06df188412d8383147a2f0487d436993c24d5c5a5435f962a15ea1adc0f506bd0066315801883e719fc34c839706d20bec20c858906de162c3cf835b02c21ec442581f3079e443c07485c90e290ebe6e7937286d719f4201865486b70bec1cb836926a2203a091c3d31b9e3e541dc812284b314dc12c8553148d096629b8bc11486149c12c8a40869714dc5218527074609668778a3c8173262c022898f0172217478e814f06d62642022c98b029e264412c8977008a25bc4b9404584b225dc0a789910c46262c4c6804527fa3cb44c08667130e4f4c2f3920312f60b6e1c793a6808b053c4c8869904b225dc1c1897b0cc6179c022898084b3096471e897284b30d2c4be835b029e) (ReplayFast.packedGroup 6 0x15fc18583d3022e065c0dd81b91a06313404587050e121cac3b4817f253e07ec1508cc922de32d20cec05f1832160c2c0819d0f96079c63d91f9240213e41e983150812146c68441e782b6343c2bb8d16833b017c02e85830afe1d8c3df819d2402484463d84c90393056c1f78d0f09ce341a0cec5850afe0c2c18d819c834716142bf885710360c2c0cec1fb1969049e587819d0346363a090c1210c5a19f497c81270b862692093c67d25f2183c3248837102e4c4c4cb41218c5a19f430780a30242049c55c81c90c91049e316860f0d9a079c2d985bb0b86298c50d86ad0c7a18941038c25252221943ed8126840f1b241e98dcf05b2374a0f3c62d0cfa183c3248837106a20cc38587d521c20d9c40b867d26260db406582671b9e4e8c1dc81ef21a202e2090c62d0cfa183c09081e70c9220dc41a88170e164c4c8bd89cc83cf170c2d9862d184e049c3eb870b22f6276a093c44b0bda100423e412193ca0ddc0c589b0814704840518127040e079c2a48a5d078e170c52b420794fe29ec34c86e510e220944088a6883cf049c53e867d024218440c590f3039320dc40b931313f5062e55c8a7c825f0eac1e04127824e028c10c412781460484097818b03de0724223812714e212bc2a98a52824f190c35683a50f361fbc2ad85530172049c52941c9825e04842ad85530172190c22384550a9229242578a590d5a0e943cd87ef0556084a0c5c2a3039204820c3c2b10282100c274412794f60aac4fc40d18dc61dba051c121025e08ec05180d10dfe4a540f383bf0dfe4a5400f8a01030e081c88040d1814608ec37f8a5d252a151452140a384760484097812714fa028c52193fd0299028e533857f14fa1b04223862d0c220fa406884650146011c02c89ab10e2188c412882b0c9a091c9ae414d808e26aa068c0d10fa5049e11d8121025e053431681270d220164438935b03cd049e0c5812726f2011c1cb91a71349049e1e98691024d05360369295029908ee05086910476290c2a28a5c84770284348812103ce081e3488811077e20dc40b877913d9079e51e854514ad061e36284470c5a18441df837b0496267a0a6ca6b077e291a093c397234e28f42f389da8193291c023899e81430d9c09084470c5a04bc05080c914fa01b436c8a5d0c46299c36189ab0afe0b840938a0d0702278419389f70492415c46086ad184d049e0f387a5186d0326223862d0c22011c02c89ab10e238f433b882513c228348cf85f30c92474c17182e504a6309c1cb805910de1e642cb8b1313ee500c88283b3121608540ac877303b902861b381210c5a04bc30880a10682049c02c82e710e221bc412878f0be6192417182e50b9a22240a68e3d139a1a6434182fb0832179c47e80c9062505360238790824f111c316861100da1b643118127134a204441b88170ef2265a093c6c504be092c0a640a18242062c036812701422842093c06d0db2188c2238381030e43a40938837106a205c7df820714d6154c88c8a57149605e48d542078f9a07c63bc89cc830f1b643118187132a170c4cb869f03e1062e023805910e220944088187940e19dc4d2414d86f627ca091c9a3008e2982090ca33024628dc09081230fbe28d451b8e3d030e274a091c7df146a04bc308814d13d6062c09189d3040e0e3c1db81ef273a167441b8373145d081e371806d1f75062e097818b133a187c41b881713d61de4516414d8fbe28d44ff814d13d5062e3ef8a350c5628dc18f86ad0c5e062c03688c0831727ac3ef8a350c5628dc4ff814d8f3a097c211899c825f04bc24c87de821f043c8bd412f893228cc24c8a35025e274c0a681878d3201644378817221e170c516414d893201b451b814d08460b243ce414d93a626743e68a2c825f126451a812f00da28dc7ca899d05c2049c9cc8345239a27aa097c499146a38f4090c0191339043e42e80d19e3a016602c862b270e02e202cd38b0c563eac4f7938b16261b942af89ea808f011c43680d0808f011c0a6818b025e011c1bc82e110ea1ee41eb82e10c260484063804706f2043c351814d0ef61c2c44088750f7218ac43888251ff2222402c886f0fda4294329850280b3081c02c822f04f209dc1eb824d08be029c0c38bce840f0a7c1eb414d86f21282087c04706f2062c25089ee808f062c023801914a1011e08780c70316048400c862b029a07bc0238ff914ba18ac1d086a31cbe21c43c1900301c21dfc13d886f0fda10b4156822b00860b841ea92dd02c205647f0414d840e09d406380b9003209a4371823b029909d61038261018e02e41da826914be0d840bc897108964822087c18b0f623c749c5812e818f062c31583a3021e1ec478e80c6821f09d4087801914f509d61d191e8821f00641d1862b03162af47ce810f141a048430982e114a2012421688730eaa21bc3cc81970dc6309c53385c704ea0dd44f08301056e0a841e2930a856f0d9c2cb88b703de09841b189f702f221440a081d9051b076c17f42758746472a0c5c1210316165c613421988aa17f20c5c18b024216cc00c8a33081e29ba0c5c18b03de0864128c555017108667eb8f8d2205062e00c82e104d218ac371818b01723f5c43888251ff217cc24b8207029a28841e98a5d059a02e400c82e104d21b8c38093df00060d2c87b857a8317062c103c0190c56)))) (q (q (q (ReplayFast.packedGroup 6 0x1174943403b8842109c77a83dd1de5003e1ed841d07d5000602f8000801b1ac429e40018002343c2b48d16800300040068ca28003342c21580eb00a23194017803b185e003c26c8001256a31ea007c00118f6065c0cf800f189a1f448ac80430926342201dc00118f600bc01d80530ffa015c0cf8c4d007e229a02bc00118f604140178041007616142c181dd0eae1d043818847010a00fc626405380761d7c00781dc80a3000463d80510332067c64888e9189900fe01f8d07000231ec27c84fd24e63422028cd0b01d610ac01f8d07000231ec02884c9125e13e427e8d0924e6425c62684790ab2014c81787570d69014e0008c7b25324af46488481185d0146075842b007e341c0008c7b007607743ab87c9008634241fb8455208611e412890968087160c2c084fd081100fe2c1857f008600fc687842700ad00fe0288d0b00a60144685800118f600fc63281050086160c2bf805d09ba4c4402d83ee80bb000402e8c7a80a3160c2bf8043007e319426e8b34807f010c01d8c190b0615fc0b7803f1a2610a41f683ef08aa13240308ca319de0144685845d01d630bc099913102562394011801d06160c6c13480b524f232d444d80770d62087c66440618afe160c021803f1a2610a41f784c907da11542728461185d00fe01f8d0b00a315cc68b403f80a234242bf8583008600fc1f784c907da11540b7800118f6117461784e522ce328c64892b30332313406292cc80a315fc2c18043007e0fbc264816f18321444095403f80c2109420e8d0b1a12014401f8ca280a3000463d805100bb06640cf8c9126523132028c051189a24b4677405182de063466d844300c616142c080fb185e2f0c66482a708160852021c00118f61ef43e3902f0e7e003465180430836109c2128429083a343c6858d131a12014466d805d18ca018c07a80fb189a30bc0cf887f257a0a84153847904423322031c1d519dd01760008c7b006e0c2c19a8cee80a3010c2148d13084a342c2138d0f0f8e1cfc0008c7b007606340b7877518c9010e0068ca300a2343c02180e901d6336c685833f19dd010e02e8c6500661f1c0288d0f000231ec020803b00c6010c66d8229046208b46778cc91a2632d4466831b17c9010e0008c7b008200ec3e3803300c608940288d0f00ba31940b787bf03f2342c0218c4d1032110c6899411045e332465a82b922dd010e0288d0f00ba31940b787c10e461ef43e4803301be342402180f9185e021496340df8b06160423d840680bb1f1c39f800118f600ec3ba400f800231ec020803b0332067c0d08c91189a340c18c8cdb01d2018c1148231045a3324689800f196901460068ca30f8e1cfc0008c7b00a2319408284db26950146028816d19dd014601987bd0f8e0034651805119220f9c02e80df185e02442938933059e01a461a92a504ca2f7a06fc0330f7a1f1c0068ca300a2017464887c10e461efc3ac803b01c6149c1f3831d059e07740418197068501768b38c9080a31d040008c7b008200ec2c28583028a066408484f909fa1c0c68480830116021c6268c2f092603bc8ac80d303a6340c0a18cc905723da466d8d1301d208c403140438f8e000463d8041007610d4471822500c603b466d819319dd00fe21284291a16344c19d8cee801b15c468b4001801a05940008d070b0206f460f85ef22521ca46848c6509f2343c2108b9b25260142006c0011a0e00cc2c285831946010c0cb805d18ca073c0e881c5189a340c648803f01ba022c083800d0e0a1cac1c9926e80bb010c0cb8ca30002341c60c85830b0215fc08591f909f2143c0e781d1038a301c28c851f1a1e31346818c911a12109c06e808b17361f2c3dd87bf0e5a0fbc9378413253e13241508cdb19923cfc09a878480af135c1f740439946010c2f78c650002341c01d842709b601443df87c70fee1cfc29792a709f23f4464840438e52343a000c0430e5200046858d0f0856017402185ef00ae13e44dd8cee80bb010c8398cee8087017466d81bd0085014e2ba8ca2800300042b38d0e800310e406f800101fe014c0b38cee80a7328c0328fd301ea32440298c4c8087010c65140ff81be328c02e8cdb0087074402140c187ba122423491b70b4607a424186088003017466d80df194603fc0008d13048a33ba000c225085e045c0cb80e90076000462681cd00870f2c6814001808616142c082a7042a1db43b887070e5a000406040ff844a01ec03b80df194610e402e8cdb0b0a160c7e9814b02a217bc648801d020613e4632802f19de0a3c4678d13199210bc021817f11de3134045870281bf10e402e8cdb007616142c1816511be002407f82251922057489490bf0bde13e400e810318ca00bc677828f119e344c664842f008605fc62680df01163dca0bfc58509161ddc684415d80123244112805d19b616142c081bb0372340c62680df055205fc3968771042a045e664823719dd017e2b68d1680bb5084677405798ca343c9408c9080a7066c05c40518b0615fc26d83ee80770144651815918f60574632810b19de0584687805f02aa30642c185810afe47e401d916b09f213242738d0925a6341a028c05f00ba160c2bf8051001231ec0ab8c6519de4d240d184c90ed61f1c0e4405199de32440ce8c65066e055c63d815f1a1e041c02b805300a2017460c85850b06) (ReplayFast.packedGroup 6 0x49bc32b82a104363a92030c00b009a03dc6b68005001a392c06c80fd000603c46d7802d00ba3be4215805f08f211ec77a90971de62d843959027258d017e0218e27034a042494c872d0e8a4cb413f823104523bd477d8f691d490136026805d8ad6002a026cef90856010c713815b001a392c005816b008201346b6802d08be039c96187230e4e1fe438b87e7044a128c032805d099214bc29a84fd0b9e3bd421b8efa80bb3be42158d6d01ce117c24b800d1c964b0c39387e7093e11e40218e270e461d14084800500ba065c13f8ef5212e3bcc23b84d71429017602e8e4a80a70a4416180530005017600580431c4e466c05c801d034a4f446d7404d801a392c00580431c4e346c026813927920174005919b004a00142ac81bf098a36bc23d8ef5082244e4769404d800a002c77c842b001a392c0b584c9009a0f4c098802500c2017c91e8ed280c34c34005404d899200140058ef908560034725816b0086389c68d804d02622f2c012801d019e02d41fa845500be2d446d781a5089e19a45268ef480bf010c71381970ab2071c20892fe809b132424b80050016010c7138ef902b60034020804d00be15640df81731b5e13f40708ef52026425c9a78ef31df6116c2c68e9b06363b4a02fce4b0086389c68d805d96a236bc0d280b8809b19bc180804d06c50036006800b036e4c32006c00b2692215c1e9800500f2036407e80f101ee000c6d78d6d005a117c2b584c90086389c0208ef902b610ac2278ef5202610542088479001a2b1a002c00b0ad6010c7138ef902b613e4005804100be35b4016805d0ade3bdc21580e7176a14bc76987f70ff60014813800300c208b4725881b1d35017600584c92692392c02f8d6d005a010c7138ef902b601040318197034a069c6d78ef100ba15bc2a880611dee449c148872301ce0b0c00180530e2d018e0218e27001613249a48e4b0212017c6b68ef909f201bc3a1902700c3021c2b78ef708be039c053405f9df2002c0b580f700be018403184c9269204e48578dd30aaa0fca031c06109f2002c0218e27038e1fd47258103036e4482030c0431c4e346c0cb8b511b5e1204141405f8016017621580338ade3bda006c23104523bec2d18ea48017003426480431c4e39dc0ac8041007e002c6b6803309ce159c77986a91dee10945f090dd0eb21f840ee849f0946066405b847905c6017c72540339cee00fc0218e2702b23be42bd849700664ca4725819920564bac27c84fd08c23bd402bc0711de500ce0218e271cee056468c80011b5e02dc476808503ba1d5c3ac902f204e030c97980a5088e18ec23182490e36402c23e842109fa24ba005ce77007e003426480431c4e0564020800b1dee15ec0b784e70a7214dc779842508b6015c7258199208600cc23c83d907b6306a02bc00b1dee00342bd84e71de6116c29b853902de39dc01f84c90086389c0ac804100660f641ed8ef5082215642404033884a0fac4af87bf044a1f8403284a301f20b8c001400b9cee00fc00684c90086389c0ac8d1b0ace3be4019902b1c962e1404889c3016e4b7c22a8ef30a46109c00587f48067159c77c80fb001a010c71384f909fa3bd4038848708663bcc2088033084e404c1e980571c963dac76940579cee00fc0218e2702b201040cc92dd044a019c769400d8086389c73b81590082003477c80571c96066401f902b03ba13e427e87590eba3bd481387bf0af601c42198ef3084e135c40a92711ada089476980fb00cd015e6ec8ed2801b05bc73b800d1de6300c725843b007e010c71392d72055003668d805d0ace3bdc22d842500660f9c73b803f02de010c71381590082346c0998c03025600940118e4b259a00340cc8efb07623bd48218231045611ec02b405f82c63ada02ec50d0255003621a800d23d5016e9678ed280af36bc75b89551d49015622f8d6c807f038c01f8d6c80a708a475240439da6010c0de8b3b00ee3d92021ce7700863b4c5e48ef102ce0f2c9238eb680a305842f5852e80873b4c2aa84f90a1e147c77a8ef90842010c6f18ef909b240f408190708087042c28c85211a3639dc02184f90a1e3be428f8ef508423b4c09a84c90bde065c497404381d6038c06e8ef71ada4b8c6d7403f9a3603ac07480dd1dee3adc6d792b3091e18942338285090a0ad49214031807e0144018403f8ace3bdc216841f1df63bd428592ce8063389c02181751bc600c421d80530ad639dc01f85550aa20154112822d00ca3adc07980b70171015673b8e2702ae010496e80b7226e40da029c56b1c9613e473b803f2055014621d816925b1010e21d8ed302ea14f201fc0eb001f159c77b40059dee35b40b880fd0f86001477d8927051e077c77a8ef31df2117426b800e800b1f0c77b8d6d01ce020412080051d3600fc77c911b1676389a002cd6d1dee0204120804300a60012021c7250e5e3bdc6b680e7010205c477a805108763bcc22e92c30085014677a824100a2378c029c31b2109014677c872f1dee35b4073802d02e2057c3988be91d4a078c7c28ef100a6010e725804300a1014e392872f1ada01547fd8269276a36ba028ce73032e06cc95e8dae808711e423d93011b5d00163e1872501ce378c21a84311df23bcc9dc815f08ba20bc0f280a9000a09a49388f7f04563a9201fc41b086a10ec77a8ef307b6)) (q (ReplayFast.packedGroup 6 0x13f450b822d08ee4b4474a40f595ea38147368d4d1ce200b4135921f0de903c670b81a11d5503be2a980910dee07f42ad8115013a02e2076ce391c0a39b47358e831ce213f43b240cd91f22d8a04ecbef1c8e33747354091804e0cda01cd14105a1009e078855b01de0c0437b8dcf07a61bfc364856d0aae1bbc2a986f3023602747428b1d031e447c04880cd004e24c416885d5046a0bd403c8411017203b495184eb08ee034c01c80f3978e067c48640eda26e1d22013c027017103362f7892b0e91009e1778026813b1bbc1d583d30d92046c2a985570ada1bdc6e78261013a0d6413290b1019a0bbc01485d107be4dbc303802701d903c637b8dcf01de156c07882ef0aae154c8228fd10172009e013874e81e31bdc6e782610c864e6a077c55b0dee0c041b281fd1b9e0f4c36480b901de155c85840ef85de11043438127004e3aaa076c6ff0dc61e3404f928e81d711b44e140e7a70a1fc486940d381c228d42a48a1280fb3ccc03a8137003a02d491d8f4d19b210f436392010af6405c7d48467094a19840478367087e01f406981ef01ce156c14c86fb0881039e02d82fb06a2132a03ecf331aba01f409b802507f604443638937010a210c18b8f111e2e3c5426b8f2e81c701f489c89be80bb01744cf40e19432028c52d40df846e08cc19040d9848223aa063c037066d03161e48a408187281c3be8a0a81830e744fa40bb8716001205bcb8f073a1bc2058c1ef17320e644fd40af858e02a615281ee814f06a40a440a5a3724202050c5f5059502562778087897e485a042cc27244a29d2040c721141101fe5aa8a2480e310b4015406fa2564b24310809480cf10145d440638afe1a3417c933880c313645cf405d935201844d7805d0aae267202ec06300c226bc23c855b00ce1ab402e406787c622c202ec061135e018c00a855b134a24244d689ab0b8602e402e844b08f201844d786cd0242060408f84971332016c1d580cd00ca1bdc1b08e85186a0d9c237847680cb3f14018406380c2154c4d74061934a018433f89aa80c326a44d286e91355017e0238a6480bb017c530805d1212297a02eca5b14ba268c030805d05c2081452b406194b6017c530862d17fd017e52d8047134501761b38379268e297a00bc3d3123a18941e990a700ba097400b812d0651017631290a7052e0a6c10080af016201a40ca405b93c2015e02a89e50d32015c4e986e510de205c4ef89cd0ef2276a02bc05513ca277c02b89cf00b6278c02389950c46096c1c1867713b6278433382db21f5016e4ef805513ca18ac4ec860f00b615244e889db0aa2275c35193d7132621c402e83e71fd6265413789e080bb01544f289df13b215444eb93d710e2411c351862b0c1e016c4c9854913a2276c02b89cf2362277431f8ba10b31016e33e89e080af305402ac9cd13c2276402b80b900aa273c1d382fd0aa6275c0a084b709a501564ef86e300a9015e0cb82a280ab276c4f289e10b86015402b88c10d5a0cdc2e98eee80ab01744f0805500b6218a02ec9e103de015e02b883700b7205c0f840578c1a27842e18eea80ab27844f28261076e015433f86ff13c6027c870856913aa0d9c499835c80ab276c4ef89e107ce4634823885303e1014e51180a314ed01362d8934f0b5500fe34880370d8e2f2c01f8439019d010e01b843d0af500fe01b81311e6600942608ad280772b3405d80f70af500de9e48381275a38f401b803b0bbe266a01dd3c907a638f401b80a10ab20e042ab80b903221f7460880b9024613cc0bd80c7133100de1e993c907021b1c5058a5b006e1fcc2ad855313ea090c0c880bd23a205ca01bca5b275a00ce50f8545148100c61778027000500665108a1f13360064512402783de09c4139400f95ae02e2005c6a50015003623a88fa80170ea43504005800a002c01f8e76801700140058daf01c200ca005cd1b001606fc5a8400b800a35b40738032800b002c77c80051bc6003426c800b1df2010c71380051bc604140ab8d1b207a04944b0842b084e10bc210803b0e6a065c77b8ef31df63bd423487410912051c0608ea506563bc4769835b067602da006c00b1df2010c71380051bc604140ab804109f213f477a800d024a1cec007907724e2015c77b400f801e39dc11290c71da5003e00680431c4e00146f1810524ea075c0058ef90086389c27e8ef5032e02dc0cc81a10926392c7788053208900360058ef9000a13646f1400b8086389c0028de3020a055c68c80010ad639dc01f800b001a49d40ee84c90eae1d643a08737108e2f5c01b84f909661a3c17c91ad1da61e2c9678311045e3bea006c00d001e002c2b58e77007e010c71380051bc604140ab842d1df649d40ee84c90eae1d0442384f900b50036005856b1cee00fc0218e27000a378c0ab802f00824b72005c56b1cee00fc0218e27000a378c0ab802f008202dc0cc81a11c963bc400583191dee000c00680270e2e3f9403f8ed30fc61cec26484dd02ea00dc779830b087600c419a8e9b1df608f43018a8100a9009e2b58e770086389c0cc8e4b00163bdc05b841f084a3bd43d78ef2801b08a41168ea512ca3a6a005c043265202da002c00b006600140068e4b009a036400580fd000603c46d780f71ada00b402e8ef90856017c23c807908f63bd420880270086389c0d2807700c2) (ReplayFast.packedGroup 6 0xfc453a40d7810a3bba067d2790af503065308a5714b627c40608a5c813f000401b409185de0d32046ca25008e266a036c85702390006000806c8017053453a4001800229d4005814c80c703645e2405781462882005c0011c7a278453a800b27fa004636089f700b22c4c52e8a6714860be443784b50e65002e0008e3d13c229d4315802706ce0e0c4fb8059116e22ec58980b708a2283417c917710e2002c1d9890b0b161ea45dd82d305ca0b8c3ed820b017205640f7861b048e17c43c392dd1466126c23f4001800238f419b808d00ae4de433293fd00221a64360802714ca290452d89f50fe615fc25a839d04b62cb442780630f42149c294820b0b66021460b8a4f184616ba046c0011c7a00444ef4001802200044d44011800202440468397002102360488027011a015c71e8623072e27cc83e85c321f60b5412b8b028123015c013809126f2023c71e833726f219ec33386650cc24ff4311862b19b2096c9d3923b071e43ec90189f310de027c40b91af0a4e03140678a87182e0f145258c2315f9033e2d98c27018a19042d48c23182d03061ce877c81230004060405780ae1b5c83f8e3d00021e4202bc6d5004e015c0468397019e02442f3811913d9033e9f580578daa000402b8a0b0cee26a202bc6d50002015c33b80c1932e0e74008405793ce0e743be8a0680231df44d24001808e03a40008367070200444fa869900ae0114532829d0f163c74851401180b627d49e581ef00221e3c14e8a6480230e7434c87b510de00447ce82d31f3218da000c0e9008e09a4013800107a641fc48c930b266a17d406080d703964c2c48c8a650cfe0e3c0bc869913ea0f1488690db10da303c2178fbf0b96033c54f8ab1121e2ad2067d30b071e44344378799054227d42cb891902f21a6452788af019d035e26a86b10d262012067c141238214ac14640c1818203a4000930b071e011c89a8a6c818303a4000930b071e011c34c8c011f92035c437400181d2011c34c86c1066e000406080ed019e174c077837527963b3476885d9076a27d417c80f112ba256455f8c010c623f242df9177013e2eec43782df02b6050440b8ddd0d6d03c617c8375008e1a6436091350ea2133c25883e709a22f54478891681df2ccc89a8b3881db19fc3418b32819f011c19b8027019e03b49e581ee81db09a41778699163e2c144838acf1206397c31c82ad1d5621c44378875013e08341e28783102e1ee40cb900326260f5406e842f16ed033e023800101d21a6436382610c8227d406786670d221b4c1ae83630c120ed40bc8445003e03b45458b31214612d440040ed8d321b041ba82f91bba21bc9ff40018afe00041ba8b32819f011c0749335019e007c50f854514b5033e02380e913ea4cd44788f2d0bf617d436080cf01da13b4258910d10de1e044ef40ed83ee0e1410b85b0819f1a6433686b1019e0d740fb83b5221a21bc3cc8817262616cc2d6820b28060cc45978141151503a602380270fe5035e532808510a901be9648c5300dd013e0278a4281ab2a6c12a8aaa809b009c380402382a2054c03d80250046086c02640d1905a249201ac64321c600d2066c60509b2033205dc75b0175033626b8de6813f0e745c840919c7a016a013c6ff01a2009c048409d8d3e0bf433e836d09f62a9435d87970f662134199832d0e960f3c1e89313045203a42a9894f2369024653a89f514ee13ec2a98a4e804f034406686e3013e009c37f86c901ae156c0768391013a03541e98553017a03bc760809102e503be61c829881ab034407683910dfe009c19b871307120352076c6ff13f2035c068855b0aa60db4307929110ba0a642ab839506da03b45a08339168503b60c289f081af156c37f80d114f60db406b867b21c2217479e8a5d06da27dc1c890cf02f602e206bc027019a03443648553017a29744fb8a51072202e40bd8090813b0db433e90e110ce1ee442e8f3d10c61e6434a809c81a3156c01380d1141902460a0809081a3009c4f3802701a2282a06ac6f71d99034605c8553004e05cc06880270aae27fc503836b0ef22824425863d0d5a1e543f282aa81a3009c75f40cd8dc6027c0138a0101a2156c371809f0dfe1b2406689f5151e2d34307867d06da1b44157885d160e3cf43218a3b06da0e540c2817b1ffa2cfc85d8549048e2b6c11c8a14819b0344371809f0dfe1e241c882fd0d3e19f41b684fb154a1aec3cb87b3109a224c1978333079e0f44989823101d210bc38c8ca515aa250a04ec391049d025e1818f7d03fe0c8411b8bc48123064437b8df880f30bf41d384b710b241d425b93da80eb1854532402d86da0e5419c84b709ee21742f240278ae2009c04886f70ab601d401680b880eb1bdc04880751cd6009c6cc85530ab63f4470281ab054501d62a9855b0ad2024403a80791fa205da03cc0270dee154c2ad809126de03cc15140758ab6024437b80270aa64a3407980b8805b2c3c0938e47033636aa013c0910dee1b8c01385690ada156c2ab855318ce20e482280d701aa3e8c04e8ad1004201e493e809f18422d1c06680ec804f4b0404885690aa603bc2ab932700ea4a3403b80790ada319c0b182610dee190c04b855b1596009c151802d163a004a016caf523ca087c2f680f501e2211401683cb1c3d00b60d08d651db23b54016845f04d6))) (q (q (ReplayFast.packedGroup 6 0xd601a8c2881ef009c2a9819701da00e40c840f594b6082403640d982823892054c6f90073155c013866d015207f42ad80d901de0c1c01c40efa6022b7a01cc2610c861ab401c8f9681b302a42ad866d03fa098432185570d5a44dc993830723f60b42054c6af004e156c336855701b202a415180a79202029a054c0a90ab61af2054c55b004e19b42ab80d90d5a02a4183822281db029c894892281b303bc8228364807b00f40768004816b019c1bb805b06ce02d406580d914d629f453c89fb178a1a7c47340a581ea0f4c0338a6b0c2a29f433e84d5268227ec1449313014a214c1f3904726c607b438e827d12a62e2207aca6b14fa28942388a110196096c26a8dd306fe29cc2c981ed04fa0094580913705263cda079c2110c6a061a078c1b51b9d03be13090b081c303841bb807281a7011c04040018002034a076c001188d03a60008a8880a7000402940e180021c4a06bc00112b503560008b5a819f000422c40cd80022eca063c0010bc503060008b188177000454240b580022bca059c001162d027e00082be812b000445f409380022de2047c00114f5021e0008b96810b000452f4081800226b203ec00113f101ee0008a5280e70004507406f800228d2036c00114ed019e0008a7e80c700045b6406180022da202fc001158901760008bea80ab0004534404f80022f8a026c00117b10116000875a808700042a98aaf0a8e2aca01fc081152100f6000838c8077408c893857a806f4ca4980857a80670004026402580c60a52010c00118262704504401f800202ea00ec8250c9e164200cc05d1335004e1dc90b4801b28dc539840314a9002e77684d91bc100060058001006e003400986211f5247dc2ab855b0aa615bc6e88a9525e200f403782870bba0f8406b4013801a15ac006800b00322a54000803700262f742ab83ff00bd00662ad800a8027003400080370016156c036400d801600043638013001a00644788f91084617d401d401980260034000800b0d8e154c2ab80190bea188c012803a8033003400585570026013c2ad80b90aa600cc02192b300021b1c00c8093016a1bec31e8021003a11042e9808507fa4e4c066401981f6033a006c0130002002c01b80551f5247dc006836700fa155c2ad85530172007c2ad80b90aa6015401f857b002a296c5328019149d00fe2b3846b00c1004e000800b002600cc31090171f5247dc330855b163a430474885ff0df900ce005803f0066000401b803f2476002c2bd85572756017a01fc001006e002c47892950d2225342ab857b06aa2c54039803f2311004e000804300260114478869109e213bc043857a808b004c0218001001601149d585670aae017a00fca3b144e007c5008a39148605ec25b844b05f61a741a7405f80c2013e52080a3142901160098001001615ec019c5530aae009600a803301c1004e00091f700261d842bd401380022f9c8fb86210086002c01b8013004a156c2a98150804b000400580250ab6003a012c001202e1984310800b0d8e156c5f682c11209004e19b85670aa6156c0bb81530ace154c2558497004a004c1fd8e91211e111460b8085144e28e41628a3e8087000401b800b2402010c2ad80b9008a3ea48fb8c09026e007496d8950808b002c00080370aae010c21e80450016000401b855b0172010c9008137003a4b6c56b404581da00fa00cc57f0d1a152c4fa401181aa27d2005c019008a027c02d800b002229d2005c09f01820114005807b00b600047d490170c42179c0478383006205f402f400b80f6027c033800b003201140608001018e001402d800d01660c3c74c8aed1dca013c34c8094818f027c19b40b3818e3782005c0190016027c0008bdd0085025667e830d061e4e5474c884d15da4ec435c407b8032011404f801f0129019e00c8045013e01ec033809580b6280451e8a43113222741b781f280cf03042a2807b008a027c033805b13fa22445108895256207ca03dc367013e0064006804501821b0c1c1801f096a01ec02d899b143628840fa857f0d3221844f4407b818200642a2801e803300047c88623252a027c00c8386808b027c0008045129a132a022c09f09960066005809f0002132447880ef1c1202ca005c09f00321a4426580c100321a44022801f0a8a01ec0058a2080f7030400c8691008a007c2a2807b14364ac450f407b8182011400c8691003e027c02d8001094a24f402fc05f00f626743e68a3080f71a6425a86c30dca4ac443784cd13e9002e000893d0015011600c808f013e006434884cb00f6125c0228a431132227402d8397234e07ca022c0010182027c00c80450c461b7c1b38691099619ec02d82fb096a0e5c58993be80f71a4451e808f13b6179c5334045813e000406080190d222d7424b807b0a8a125c03d81b1008a29d45b885e7164901160d8806701d2025200cc04500021b643119017018203c400f8545003103c604f8001047d03a61cb8067234e27843888ae4812b4ac45b9407b942a291c074807b16422e0c5bf87cd15c101ee1cb8457134a469c574406180c22b9c78740458002405c4788045012a13c2022c8f100021b6431186dd202e027c900803f0ade01ec58a816d15de1564246867121822b5c022405f80be2692077c00111e247dc2bd806d80024a5416b806d035d03b60b7835e81d3) (ReplayFast.packedGroup 6 0x1b2c1a08269078a025c00382d305d20c647c282bd178a0a04145808926f6036c097810d0226017401380b50d2e216c01b881300921eac3009185005e259c038400784b60dfc7428021002225a41e2838f0602374c365800700762d441618045004a00b4100849321f2461499e86b3009500ee4b48dd3000e3f4405c8021007625a46e980071fa20dfc010800304b63a1400883c501720c043208f6301be013487c88490c8e159c270404d86fe00848fe800312d202e4002801104b63a141c78dd306161b2c1a082690af603ac2fb826d005a3aa401382ed094e121c42487ad163a05541fc8231025223da003c25b06fe3a14010801112d20f1405c83011ba60f4c3658aa10a0e001c022803b09aa479c7b180e321190116994857a805b17dc016403b8ba6309c424402d8146015c50d877d1449007e00f8033012207ba00fc0b900660ed400f401d85c2004c82f88650d0a00742f491d680370b8487b8002802300cc026801103dd00568f090b506120bc2008c0330042154c00a82a101521b2c1a0855b0aae00ec151801106160f4c1d583010e7a00c4051826906fe374c04b80050236406c263818f186a020c01387ad0e4a02ac1368d591a861af400d402780260df2008c2a30aae00842a980150542156c01d8337002236b405f806e802300441c780212686016a011c21300f90086036802d008a29e4030819713ea02a436585570042009c2a980f5149e019451880af03de18940a0863d004602fc027404580c201b44fa8a65008a1a1400990f480c3018451885590171018605c855b08f201b42aa8a790c6e293c7d5801310da1c2c82f8a64809b02a47e2403f80f6050403e403797fa372a01ac0130009003e021852d02a2003a014c0350052018a01ac0b914fa0134033839b0cfa0dfc00b8fd514f100a65418b4e802f00dc4d1401380860ddc1bc836d06ce016c065803900c200cc00b8a610042004c2ab803f0aa627c405c8099145615e4524401780c20ddc021805b06f200e41b680cb06ce005c53589390c4a00a200bc54900ea018401983790072010c00b86250069005e2a4807500c200cc0218017006b2894109803f26da03d200bc36706f200e41bb804300b6025c2a3807500c21b3c1b680cb0052291c4fd80a514aa00d40f78b0b002e02e429380e6806b01844fd807300e900a604b8dd307a61b2c05480130aa60eac08d8207163a131c0348c35005200d40808e6480eb018401983770086016c1bc80390b3629f45338625015200fc53a820713ee089c31e8a6e80c3010c1bb805b06f200e46e7838f00f20184371804306ee016c1bc80391b9e01d41e2836726b20e3c2a4854700fe020400b8a1b0efa03d2040cdcf071e031200bcdcf1ba61b2c00b407fa6b2373c6e986cb0b36005c521406196261b8c021837700b60de401c8dcf00ea0f1405c838f1ba605e436786cb0a4e01e42a390a304b221bc3f6881700c2434c5fd406180c227bc25b896c80f3295c52e877d14b501d61bc803906ee010c4b4805a80e74db453c40178c4a0c1400b820105660bac044819480c3084c5ce89ea80bf076409e81ac80bb183c30680548053189485381830051013e04d8d8880870134016808f0086013c037808500ba154c0b9405d889600441c7855b017241d4401879900fa0bf448a404f8aae013601680d6808b183c03a402d80860114026804500861c3c02780450cfa010c2a9855b02e602e427d89eb005a27c2027c045009e155c661404f808a010c026c36d072e078402182e713e90116021836d008a29f453a805910da1c2c82f8a66808b156c05c80430aae29d4519818514b9010e02280731416283433e804321c201340b988630d3a205c50385c312e901360398a0b141a19f4022804321c2217478e89ff17a2154c5084045808a15440b940459416155c5088a0d0d324f5c57c8a0680870db44ff8043016e030c05d40438086016c0658367008a025c02683d30d9200442a9817306d6282431e8f5b0ab628141de854714021304035404d809e028c026836d13f9013e026855700fe15244f8855d14090136029855701ad010e18580e0807f02a446040399346020401bc5470a920062010c3b70023009c0538905007219842ad85530d92004426480bd004229d44fa813b1c5600dc0a0805d013a2e1a01bc13b0992017c04e8a9a8043009c05389050cc2154c2ab900d0022156c36480bd002a462415180f7006e0d4c2b7816b0ba639cc24e891f034e137a008c027014e241401c855b201a154c2ab8021008600fc54680cf00220dac4c64011802229d2010c027014e241401c86970ab640342a9855701ee01e400a80370166031c0688021019a01342dd804e80430084030808725f6024a030c17b1c9e394c1d3852900c1034606a8a3a816702cc0748a3b152e114c5a984b301da03cc5ac8bf505fa0342079ca3b25f60eb2076ca0925f62e32074c0e927ba28242dd8547103903a60bd8e4f074e151c5a48b4b167e209c5a2407981661a5c53a89f501d2435c5ab80ed04aa01e45de40ed8a8e2e02053c55b014e009c80685530aae053c0f78a3114da293c07989f4815f02e45188a6d149e03cc0f740a78ab6029c0a7404380862a9a053c0270aa600542ab81970076403405380ed060e1af411180ae81db009c2a980150aae065c01d819101d9)) (q (ReplayFast.packedGroup 5 0x20943518095001600fc42881db079a0d1c19885c50055000e0098043006600d40048355002a0dfc0188039001a0b8400185d50576003a00ac0430022005400f80b900b645ec43187991391002601980130086004400a803501720024180811506ae016c4fd826309290026009801f0172008c02d917b10c621743cc8f1d22160022011c013008602e40198dcf006200e4006826105c20d9400185d5220e008c4504027808600cc85a904b0061007e00980430022295400ac0330029005e02d810f041d004e009802f004a15240218001008e009a009c033000e010c0008011135e29f400b80250066004c01a82e10a8629cc26a8028802f00bc02180010022009400f8a7d135e27ec33e80171fb629cc2a384d50191007e0218197000200940198017003e00c49ba83670b4a0532017c04300020044091402d8002010a013c0190a8e268a012c0430022019c00080d28047447c0868324802b005401a401b80b6442c03e4007800e010a00bc043000200cc01e4009801202e44fd885f13dd00560218047021e016c1bf8016801b006c00b400b80fa002405c801313f60e8c0f089f6801300440214007807a00060038341066e004400481970066000405883af039607040e881d31c9239d47128dad0212176c04580dd1fcd00060048007066e004401985590aaa016c1da81890042028c0058001001a014c0878a24801b19043658625002a01ac10181ea801700240038337002200cc2ac80210aaa016c00580018002189420b8ee7001a009c3418c2723790006051800100a6015c50e836b142d002e00183b504b62e8c0df821c801300cc05c8011000e0cdc02d86cb005a07bc0048b9d0aa2008c04f84731c4a036401f813f14a90026008802d03de001c19b80b90d9615940048b511ad60094724802f1c4a01040cc81a7021239d41d7856b0ade42f416182911dda3ba46f0800b12ae039483b402f89f24804394851f1bc23bb47738107015900963658007066e00442b2800916a2479481b816300ee2fc406080ee801313e405c8dad001239d45c9819b24021ca428f8e491bc2002c2bd8eed1dce2c744898025084235ac22a8050801315ac2b78eed1dd210ac0048e49034a4a0471292011bc10026776800910ae38946f0800b0b3d00b6150839f078a0eba013c10f011d009659e809e800f00cc1bf800701e20094a178e7302d6216a012c37f000a374c12d8e85000e03c49788025152a02e418086cb0ade00842ee802709be2fcc5e2810d0786466c85e88ab01423d2c4db8013007d009e1388002804b2cec0e1885a800f25a405c837f00420014008825b1d0a0e3c1808dd30616) (ReplayFast.packedGroup 3 0x21008600cc0018005076a00040184005804a00140218011005a048c2a4808d000e26bc00e8a6a800b010c0088033004a00140f780311b9e005a002c005004e0d9c01280030026010c00886cb271205e40048dcf00b63074087885d14aa29843ff8549144a2e748d5844b146d002602180250022048c2a4818b000f011c2a38018800b010c0198301000d000e00980430022000c033805910de1e6405c807b0036004c02183410022000c0338047061600cc069837f000a0df43d580b900f6016443987550746374c0bc805f00aa0174437879910e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28120 : (runProg 6 (evenMask 217) (s28120,get4 s28120 0) p28120).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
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
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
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
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h14 h28 h32 h46 h64 h78 h91 h96 h109 h111 h112 h114 h120 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s28120 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3735,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z901,(R (R Z4816 u14 14) u78 78),Z901,Z901⟩,⟨Z1765,(R (R Z5853 u114 114) u120 120),Z1765,Z1765⟩,⟨(R u117 Z2745 117),Z7189,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z3984 u14 14) u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1103,Z4904,Z1103,Z1103⟩,⟨(R Z2003 u47 47),Z6210,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2949 57),(R Z7467 u64 64),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4290 u114 114),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1268 121),(R Z5191 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2210 u47 47),(R (R Z6531 u28 28) u64 64),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R Z7796 u64 64),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z4741 u14 14) u78 78),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1533,(R Z5547 u120 120),Z1533,Z1533⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6905,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3789,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z968 u91 91),(R (R (R Z4846 u14 14) u78 78) u124 124),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1827 4),Z5962,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2787 117),(R Z7242 u28 28),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z225,(R (R (R Z4018 u14 14) u78 78) u109 109),Z225,Z225⟩,⟨Z1129,Z5002,Z1129,Z1129⟩,⟨(R Z2055 u48 48),(R Z6306 u28 28),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z3010 57),(R Z7586 u28 28),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z456,(R Z4398 u114 114),Z456,Z456⟩,⟨Z1336,Z5330,Z1336,Z1336⟩,⟨(R u111 Z2234 111),Z6582,(R u111 Z2234 111),(R u111 Z2234 111)⟩,Z3373⟩,⟨⟨Z711,(R (R Z4759 u14 14) u78 78),Z711,Z711⟩,⟨(R u32 Z1562 32),(R (R Z5681 u109 109) u114 114),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2645,(R Z6945 u64 64),Z2645,Z2645⟩,Z3591⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3835,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1013 68),(R (R (R Z4864 u14 14) u78 78) u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1863 68),Z6038,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2845 117),(R Z7332 u28 28),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z302,(R (R Z4042 u14 14) u78 78),Z302,Z302⟩,⟨Z1169,(R (R Z5044 u114 114) u124 124),Z1169,Z1169⟩,⟨(R u121 Z2119 121),Z6394,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7665,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z512,(R Z4566 u114 114),Z512,Z512⟩,⟨Z1447,(R Z5455 u91 91),Z1447,Z1447⟩,⟨(R u46 Z2304 46),Z6725,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3422⟩,⟨⟨(R u111 Z741 111),(R (R (R Z4778 u14 14) u78 78) u114 114),(R u111 Z741 111),(R u111 Z741 111)⟩,⟨(R (R Z1602 u91 91) u96 96),Z5759,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2675,Z7053,Z2675,Z2675⟩,Z3635⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3875,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1064 117),(R (R (R Z4882 u14 14) u78 78) u109 109),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u46 Z1942 46),Z6118,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u121 Z2930 121),Z7426,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4182,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u32 Z1197 32),Z5105,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2166,Z6470,Z2166,Z2166⟩,⟨(R Z3209 u110 110),(R Z7707 u28 28),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4686 u114 114),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1497,(R Z5501 u91 91),Z1497,Z1497⟩,⟨(R u111 Z2446 111),Z6827,(R u111 Z2446 111),(R u111 Z2446 111)⟩,Z3488⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4796 u14 14) u78 78) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1698 65),(R Z5785 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2722 53),(R (R Z7127 u28 28) u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3743,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z916 u114 114),(R (R Z4821 u14 14) u78 78),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1789,(R (R Z5859 u114 114) u120 120),Z1789,Z1789⟩,⟨(R u117 Z2752 117),Z7194,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z182 1),(R (R (R Z3991 u14 14) u78 78) u91 91),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1113,(R Z4944 u109 109),Z1113,Z1113⟩,⟨Z2009,Z6234,Z2009,Z2009⟩,⟨(R u57 Z2953 57),Z7477,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4302 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),(R (R Z5218 u91 91) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2219,Z6541,Z2219,Z2219⟩,⟨Z3325,Z7806,Z3325,Z3325⟩⟩,⟨⟨Z637,(R (R Z4746 u14 14) u78 78),Z637,Z637⟩,⟨(R (R Z1549 u78 78) u96 96),Z5557,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6916 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3803,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z976 4),(R (R Z4850 u14 14) u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1834 4),Z5978,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2807 53),Z7263,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z251,(R (R (R Z4028 u14 14) u78 78) u114 114),Z251,Z251⟩,⟨Z1137,Z5016,Z1137,Z1137⟩,⟨(R u112 Z2065 112),Z6322,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u57 Z3014 57),(R Z7633 u28 28),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z466 u14 14),Z4418,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1340,(R Z5378 u120 120),Z1340,Z1340⟩,⟨Z2245,(R Z6626 u64 64),Z2245,Z2245⟩,Z3382⟩,⟨⟨Z719,(R (R (R Z4764 u14 14) u78 78) u120 120),Z719,Z719⟩,⟨Z1566,(R (R Z5695 u114 114) u124 124),Z1566,Z1566⟩,⟨Z2660,(R Z6981 u64 64),Z2660,Z2660⟩,Z3596⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3854,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1027 53),(R (R (R Z4868 u14 14) u78 78) u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1879 53),Z6054,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2880 u64 64),(R (R Z7352 u28 28) u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z321,(R (R Z4047 u14 14) u78 78),Z321,Z321⟩,⟨Z1177,(R Z5054 u124 124),Z1177,Z1177⟩,⟨Z2136,Z6409,Z2136,Z2136⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7681 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z532,(R Z4578 u124 124),Z532,Z532⟩,⟨Z1469,(R Z5468 u91 91),Z1469,Z1469⟩,⟨(R u46 Z2356 46),Z6773,(R u46 Z2356 46),(R u46 Z2356 46)⟩,Z3428⟩,⟨⟨(R u111 Z746 111),(R (R Z4782 u14 14) u78 78),(R u111 Z746 111),(R u111 Z746 111)⟩,⟨(R u32 Z1609 32),(R Z5766 u109 109),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2680,Z7080,Z2680,Z2680⟩,Z3642⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3880,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1076,(R (R (R Z4892 u14 14) u78 78) u114 114),Z1076,Z1076⟩,⟨Z1962,Z6142,Z1962,Z1962⟩,⟨(R u121 Z2936 121),(R Z7433 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4230 u114 114),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1209,(R Z5154 u124 124),Z1209,Z1209⟩,⟨Z2178,(R Z6490 u64 64),Z2178,Z2178⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7722 u28 28) u64 64),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4714 u120 120),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1501 32),(R (R Z5506 u91 91) u124 124),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u112 (R u111 Z2486 111) 112),(R Z6837 u28 28),(R u112 (R u111 Z2486 111) 112),(R u112 (R u111 Z2486 111) 112)⟩,Z3495⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4801 u14 14) u78 78) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1729,(R Z5794 u109 109),Z1729,Z1729⟩,⟨(R u53 Z2729 53),(R Z7151 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z935,(R (R Z4825 u14 14) u78 78),Z935,Z935⟩,⟨Z1813,(R Z5865 u120 120),Z1813,Z1813⟩,⟨(R u53 Z2756 53),(R Z7201 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4001 u14 14) u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1117,(R Z4961 u91 91),Z1117,Z1117⟩,⟨(R u111 Z2014 111),Z6253,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u121 Z2978 121),Z7502,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4330 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1310 u28 28),(R Z5277 u109 109),(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨Z2223,Z6550,Z2223,Z2223⟩,⟨Z3341,(R Z7817 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z4750 u14 14) u78 78),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u32 Z1554 32),(R Z5565 u109 109),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2581,Z6923,Z2581,Z2581⟩,Z3568⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3823,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z989 4),(R (R (R Z4855 u14 14) u78 78) u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1848 68),Z5990,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2817 53),Z7272,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z270,(R (R (R Z4034 u14 14) u78 78) u120 120),Z270,Z270⟩,⟨Z1155,(R Z5025 u120 120),Z1155,Z1155⟩,⟨Z2083,Z6350,Z2083,Z2083⟩,⟨(R u121 Z3039 121),(R Z7641 u28 28),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z487 u78 78),Z4506,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1366 u28 28),(R (R Z5393 u109 109) u120 120),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2266,(R Z6650 u64 64),Z2266,Z2266⟩,Z3388⟩,⟨⟨Z732,(R (R Z4768 u14 14) u78 78),Z732,Z732⟩,⟨Z1571,(R Z5714 u124 124),Z1571,Z1571⟩,⟨Z2665,(R Z7008 u64 64),Z2665,Z2665⟩,Z3614⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3861,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u53 Z1039 53),(R (R (R Z4873 u14 14) u78 78) u124 124),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u117 Z1907 117),Z6074,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2885 u64 64),(R Z7387 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z329,Z4122,Z329,Z329⟩,⟨Z1181,Z5063,Z1181,Z1181⟩,⟨(R u46 Z2141 46),Z6426,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R Z3180 u64 64),(R Z7695 u28 28),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4610 u124 124),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1473,(R (R Z5473 u91 91) u109 109),Z1473,Z1473⟩,⟨(R u112 (R u111 Z2432 111) 112),Z6787,(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,Z3446⟩,⟨⟨(R u111 Z750 111),(R (R Z4787 u14 14) u78 78),(R u111 Z750 111),(R u111 Z750 111)⟩,⟨(R (R u32 (R Z1629 u28 28) 32) u64 64),(R Z5777 u114 114),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R u32 (R Z1629 u28 28) 32) u64 64)⟩,⟨Z2689,Z7108,Z2689,Z2689⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3884,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1088,(R (R Z4896 u14 14) u78 78),Z1088,Z1088⟩,⟨(R Z1972 u110 110),(R Z6166 u64 64),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2941 121),(R Z7439 u28 28),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4246,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5168 u109 109) u120 120),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R Z2185 u110 110),(R Z6494 u28 28),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3244,(R Z7740 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R u68 Z589 68),Z4730,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1507,(R Z5528 u120 120),Z1507,Z1507⟩,⟨(R u112 (R u111 Z2490 111) 112),(R Z6873 u64 64),(R u112 (R u111 Z2490 111) 112),(R u112 (R u111 Z2490 111) 112)⟩,Z3501⟩,⟨⟨Z877,(R (R (R (R Z4805 u14 14) u78 78) u91 91) u109 109),Z877,Z877⟩,⟨Z1738,(R (R Z5827 u109 109) u114 114),Z1738,Z1738⟩,⟨(R u53 Z2735 53),(R Z7172 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3780,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z956,(R (R (R Z4841 u14 14) u78 78) u109 109),Z956,Z956⟩,⟨Z1817,Z5914,Z1817,Z1817⟩,⟨(R u53 Z2760 53),Z7229,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4009 u14 14) u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1125,Z4969,Z1125,Z1125⟩,⟨Z2033,Z6286,Z2033,Z2033⟩,⟨(R u57 Z3000 57),(R (R Z7521 u28 28) u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4358 u91 91) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1326,(R Z5309 u120 120),Z1326,Z1326⟩,⟨(R u111 Z2228 111),(R Z6567 u64 64),(R u111 Z2228 111),(R u111 Z2228 111)⟩,Z3355⟩,⟨⟨Z706,(R (R Z4754 u14 14) u78 78),Z706,Z706⟩,⟨(R u32 Z1558 32),(R Z5666 u114 114),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2623,(R Z6935 u28 28),Z2623,Z2623⟩,Z3575⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3829,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1006 68),(R (R Z4859 u14 14) u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1857 68),Z6010,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2821 53),(R Z7296 u28 28),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z279 u78 78),(R (R (R Z4038 u14 14) u78 78) u124 124),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1161,(R Z5034 u109 109),Z1161,Z1161⟩,⟨(R u57 Z2100 57),Z6366,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3075 u28 28) u64 64),Z7652,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4542 u124 124),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5408 u120 120),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R u112 Z2279 112),Z6682,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3415⟩,⟨⟨Z736,(R (R Z4773 u14 14) u78 78),Z736,Z736⟩,⟨Z1595,(R Z5750 u124 124),Z1595,Z1595⟩,⟨Z2670,Z7038,Z2670,Z2670⟩,Z3619⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3866,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1056 117),(R (R (R Z4878 u14 14) u78 78) u109 109),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u46 Z1933 46),Z6102,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u57 Z2922 57),(R Z7410 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z334,(R Z4166 u114 114),Z334,Z334⟩,⟨(R u32 Z1187 32),(R Z5084 u120 120),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u46 Z2149 46),(R Z6451 u28 28),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R Z3205 u110 110),(R Z7700 u28 28),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4677 u114 114) u120 120),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1481,(R (R (R Z5485 u91 91) u109 109) u124 124),Z1481,Z1481⟩,⟨(R u112 (R u111 Z2436 111) 112),(R Z6817 u64 64),(R u112 (R u111 Z2436 111) 112),(R u112 (R u111 Z2436 111) 112)⟩,Z3470⟩,⟨⟨(R u32 Z764 32),(R (R (R Z4791 u14 14) u78 78) u109 109),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨Z1659,Z5781,Z1659,Z1659⟩,⟨(R (R Z2716 u114 114) u124 124),(R Z7119 u28 28),(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,Z3683⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z3975 u14 14) u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1098,(R (R (R Z4900 u14 14) u78 78) u120 120),Z1098,Z1098⟩,⟨Z1977,Z6182,Z1977,Z1977⟩,⟨(R u121 Z2945 121),Z7459,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4266,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u57 Z1239 57),(R Z5183 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2189,(R Z6514 u28 28),Z2189,Z2189⟩,⟨(R u111 Z3256 111),(R Z7762 u64 64),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨Z599,(R (R (R Z4736 u14 14) u78 78) u91 91),Z599,Z599⟩,⟨(R u32 Z1515 32),Z5540,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u112 Z2500 112),Z6886,(R u112 Z2500 112),(R u112 Z2500 112)⟩,Z3527⟩,⟨⟨Z887,(R (R (R Z4811 u14 14) u78 78) u91 91),Z887,Z887⟩,⟨(R Z1761 u114 114),(R (R Z5834 u109 109) u120 120),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u117 Z2740 117),Z7179,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3737,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z913 u114 114),(R (R Z4817 u14 14) u78 78),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1782,(R Z5855 u114 114),Z1782,Z1782⟩,⟨(R u117 Z2747 117),Z7190,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z175,(R (R Z3986 u14 14) u78 78),Z175,Z175⟩,⟨Z1104,(R Z4913 u109 109),Z1104,Z1104⟩,⟨Z2004,Z6214,Z2004,Z2004⟩,⟨(R u57 Z2950 57),Z7468,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z387,(R Z4297 u120 120),Z387,Z387⟩,⟨(R u121 Z1270 121),(R Z5193 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2212 u47 47),Z6533,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3317,Z7797,Z3317,Z3317⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z4742 u14 14) u78 78),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1535,(R Z5548 u124 124),Z1535,Z1535⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6906 u28 28),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3791,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z969 u91 91),(R (R Z4847 u14 14) u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1828 4),Z5966,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2788 117),(R Z7243 u28 28),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z228,(R (R (R Z4020 u14 14) u78 78) u109 109),Z228,Z228⟩,⟨Z1130,(R Z5009 u124 124),Z1130,Z1130⟩,⟨(R Z2056 u48 48),Z6309,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z3011 57),(R (R Z7587 u28 28) u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4406 u120 120),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1337,(R Z5357 u114 114),Z1337,Z1337⟩,⟨Z2235,Z6594,Z2235,Z2235⟩,Z3375⟩,⟨⟨Z713,(R (R (R Z4760 u14 14) u78 78) u109 109),Z713,Z713⟩,⟨(R u32 Z1563 32),(R Z5686 u109 109),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2649,(R Z6970 u64 64),Z2649,Z2649⟩,Z3593⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3837,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1015 68),(R (R (R Z4865 u14 14) u78 78) u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1864 68),Z6042,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2847 117),Z7334,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z303,(R (R Z4044 u14 14) u78 78),Z303,Z303⟩,⟨Z1172,(R Z5048 u124 124),Z1172,Z1172⟩,⟨(R u121 Z2123 121),(R Z6398 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7666 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z514,(R Z4573 u120 120),Z514,Z514⟩,⟨Z1450,(R (R Z5456 u91 91) u109 109),Z1450,Z1450⟩,⟨(R Z2321 u47 47),(R Z6730 u64 64),(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3424⟩,⟨⟨Z743,(R (R Z4779 u14 14) u78 78),Z743,Z743⟩,⟨(R Z1603 u96 96),(R Z5763 u109 109),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2677,Z7070,Z2677,Z2677⟩,Z3637⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3876,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1065 117),(R (R (R Z4889 u14 14) u78 78) u114 114),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u46 Z1944 46),(R Z6126 u28 28),(R u46 Z1944 46),(R u46 Z1944 46)⟩,⟨(R u121 Z2932 121),Z7428,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z345 4),Z4190,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u32 Z1200 32),(R Z5134 u120 120),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2171,Z6474,Z2171,Z2171⟩,⟨Z3211,(R Z7710 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u68 Z574 68),(R Z4690 u114 114),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1498,(R Z5502 u91 91),Z1498,Z1498⟩,⟨(R u111 Z2447 111),(R Z6828 u64 64),(R u111 Z2447 111),(R u111 Z2447 111)⟩,Z3489⟩,⟨⟨(R u65 Z840 65),(R (R Z4797 u14 14) u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),(R Z5786 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2723 53),(R Z7136 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3745,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z917,(R (R (R Z4822 u14 14) u78 78) u120 120),Z917,Z917⟩,⟨Z1790,(R (R Z5860 u114 114) u124 124),Z1790,Z1790⟩,⟨Z2753,Z7196,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z186 1),(R (R (R Z3992 u14 14) u78 78) u91 91),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1114,(R Z4948 u120 120),Z1114,Z1114⟩,⟨Z2010,Z6238,Z2010,Z2010⟩,⟨(R u57 Z2954 57),(R Z7478 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4306,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1288,(R Z5221 u91 91),Z1288,Z1288⟩,⟨(R u111 Z2220 111),Z6545,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z3331,(R Z7807 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z639,(R (R (R Z4747 u14 14) u78 78) u120 120),Z639,Z639⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5562 u109 109) u120 120),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6917,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3563⟩⟩,⟨⟨⟨Z35,Z3806,Z35,Z35⟩,⟨(R u4 Z980 4),(R (R (R Z4851 u14 14) u78 78) u109 109),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1836 4),Z5982,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2808 53),(R Z7264 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z253 u14 14),(R (R Z4031 u14 14) u78 78),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1146,(R Z5017 u120 120),Z1146,Z1146⟩,⟨(R u112 Z2067 112),Z6326,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z3015 57),(R Z7634 u28 28),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z470,(R Z4490 u114 114),Z470,Z470⟩,⟨Z1358,(R Z5379 u124 124),Z1358,Z1358⟩,⟨Z2252,Z6630,Z2252,Z2252⟩,Z3384⟩,⟨⟨Z722,(R (R (R Z4765 u14 14) u78 78) u124 124),Z722,Z722⟩,⟨Z1567,(R Z5698 u120 120),Z1567,Z1567⟩,⟨Z2661,(R Z6983 u28 28),Z2661,Z2661⟩,Z3601⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3858,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1032 53),(R (R (R Z4870 u14 14) u78 78) u114 114),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1885 53),(R Z6058 u28 28),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2881 u64 64),(R Z7361 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z322,(R (R Z4048 u14 14) u78 78),Z322,Z322⟩,⟨Z1178,(R Z5055 u124 124),Z1178,Z1178⟩,⟨(R u46 Z2137 46),Z6410,(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7687 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z540 u91 91),Z4582,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1470,(R (R Z5470 u91 91) u124 124),Z1470,Z1470⟩,⟨(R u46 Z2365 46),Z6781,(R u46 Z2365 46),(R u46 Z2365 46)⟩,Z3430⟩,⟨⟨(R u111 Z747 111),(R (R Z4783 u14 14) u78 78),(R u111 Z747 111),(R u111 Z747 111)⟩,⟨(R u32 Z1614 32),(R Z5774 u114 114),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2681,(R Z7081 u64 64),Z2681,Z2681⟩,Z3644⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3881,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1081,(R (R (R Z4893 u14 14) u78 78) u114 114),Z1081,Z1081⟩,⟨Z1963,Z6146,Z1963,Z1963⟩,⟨(R u121 Z2937 121),(R Z7435 u28 28),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z352 4),Z4234,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1211,Z5156,Z1211,Z1211⟩,⟨Z2182,(R Z6491 u64 64),Z2182,Z2182⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7725 u28 28),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4718 u120 120),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1502 32),(R (R Z5507 u91 91) u124 124),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u112 (R u111 Z2487 111) 112),(R (R Z6838 u28 28) u64 64),(R u112 (R u111 Z2487 111) 112),(R u112 (R u111 Z2487 111) 112)⟩,Z3496⟩,⟨⟨Z859,(R (R (R Z4802 u14 14) u78 78) u91 91),Z859,Z859⟩,⟨Z1734,(R Z5812 u120 120),Z1734,Z1734⟩,⟨(R u53 Z2731 53),(R Z7162 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3775,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z938,(R (R Z4838 u14 14) u78 78),Z938,Z938⟩,⟨Z1814,(R Z5866 u124 124),Z1814,Z1814⟩,⟨(R u53 Z2757 53),Z7220,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4002 u14 14) u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1118,(R Z4964 u91 91),Z1118,Z1118⟩,⟨(R u111 Z2021 111),Z6266,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u121 Z2979 121),(R Z7511 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4338 u91 91) u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1311 u28 28),Z5283,(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨Z2224,Z6561,Z2224,Z2224⟩,⟨Z3351,Z7821,Z3351,Z3351⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4751 u14 14) u78 78),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u32 Z1555 32),(R Z5582 u120 120),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2582,Z6924,Z2582,Z2582⟩,Z3570⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3826,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z999 68),(R (R (R Z4856 u14 14) u78 78) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1851 68),Z5994,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2818 53),(R Z7282 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z275 u78 78),(R (R (R Z4035 u14 14) u78 78) u120 120),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1157,Z5027,Z1157,Z1157⟩,⟨(R u57 Z2086 57),(R Z6358 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3050 u91 91) u124 124),(R (R Z7642 u28 28) u64 64),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R Z488 u78 78),Z4510,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1367,(R (R Z5404 u114 114) u120 120),Z1367,Z1367⟩,⟨(R Z2267 u48 48),Z6654,(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3390⟩,⟨⟨Z733,(R (R (R Z4769 u14 14) u78 78) u91 91),Z733,Z733⟩,⟨Z1572,Z5715,Z1572,Z1572⟩,⟨Z2666,(R Z7026 u64 64),Z2666,Z2666⟩,Z3615⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3862,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u53 Z1041 53),(R (R Z4874 u14 14) u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1919 u109 109),Z6078,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z2917 57),(R Z7391 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z330,Z4126,Z330,Z330⟩,⟨Z1182,Z5071,Z1182,Z1182⟩,⟨(R u46 Z2143 46),Z6430,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3195,(R (R Z7696 u28 28) u64 64),Z3195,Z3195⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4634 u109 109) u120 120),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1474,(R Z5479 u91 91),Z1474,Z1474⟩,⟨(R u112 (R u111 Z2433 111) 112),(R Z6792 u64 64),(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,Z3460⟩,⟨⟨(R u111 Z751 111),(R (R Z4788 u14 14) u78 78),(R u111 Z751 111),(R u111 Z751 111)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5778 u114 114),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R (R (R Z2713 u114 114) u120 120) u124 124),Z7109,(R (R (R Z2713 u114 114) u120 120) u124 124),(R (R (R Z2713 u114 114) u120 120) u124 124)⟩,Z3671⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3885,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1090,(R (R Z4897 u14 14) u78 78),Z1090,Z1090⟩,⟨(R Z1974 u110 110),Z6170,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2942 121),(R Z7442 u28 28),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4250,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5171 u109 109),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2186,(R Z6497 u28 28),Z2186,Z2186⟩,⟨(R u111 Z3245 111),(R Z7747 u64 64),(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4733 u14 14) u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1509,(R Z5529 u124 124),Z1509,Z1509⟩,⟨(R u112 Z2497 112),(R Z6883 u64 64),(R u112 Z2497 112),(R u112 Z2497 112)⟩,Z3503⟩,⟨⟨Z879,(R (R (R (R Z4807 u14 14) u78 78) u91 91) u114 114),Z879,Z879⟩,⟨Z1743,(R (R Z5828 u109 109) u120 120),Z1743,Z1743⟩,⟨(R u53 Z2736 53),Z7173,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3784,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z964 u91 91),(R (R (R Z4843 u14 14) u78 78) u114 114),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1818,Z5947,Z1818,Z1818⟩,⟨(R u53 Z2761 53),Z7232,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4010 u14 14) u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1126,(R Z4975 u120 120),Z1126,Z1126⟩,⟨Z2036,Z6294,Z2036,Z2036⟩,⟨(R u57 Z3001 57),(R Z7530 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4362 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1328,(R Z5310 u124 124),Z1328,Z1328⟩,⟨Z2230,(R Z6568 u64 64),Z2230,Z2230⟩,Z3357⟩,⟨⟨Z707,(R (R Z4756 u14 14) u78 78),Z707,Z707⟩,⟨(R u32 Z1559 32),(R Z5668 u120 120),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2634,Z6937,Z2634,Z2634⟩,Z3577⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3830,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1008 68),(R (R (R Z4860 u14 14) u78 78) u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1859 68),Z6022,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2822 53),Z7298,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z280 u78 78),(R (R (R Z4039 u14 14) u78 78) u124 124),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1163,(R Z5035 u109 109),Z1163,Z1163⟩,⟨(R u57 Z2102 57),Z6374,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3077 u28 28) u64 64),Z7655,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z493,Z4546,Z493,Z493⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5416 u124 124),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u112 Z2281 112),(R Z6686 u64 64),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3417⟩,⟨⟨Z737,(R (R Z4774 u14 14) u78 78),Z737,Z737⟩,⟨Z1599,(R Z5753 u109 109),Z1599,Z1599⟩,⟨Z2671,(R Z7042 u28 28),Z2671,Z2671⟩,Z3620⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3868,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1058 117),(R (R (R (R Z4879 u14 14) u78 78) u109 109) u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u46 Z1935 46),Z6106,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u57 Z2927 57),(R Z7422 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4173 u120 120),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u32 Z1190 32),(R Z5092 u91 91),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2151,Z6453,Z2151,Z2151⟩,⟨Z3206,(R Z7703 u28 28),Z3206,Z3206⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4678 u114 114) u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1485,(R (R Z5486 u91 91) u109 109),Z1485,Z1485⟩,⟨(R u112 (R u111 Z2437 111) 112),(R Z6818 u28 28),(R u112 (R u111 Z2437 111) 112),(R u112 (R u111 Z2437 111) 112)⟩,Z3471⟩,⟨⟨(R u32 Z766 32),(R (R (R Z4793 u14 14) u78 78) u114 114),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R u1 Z1663 1),Z5782,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z7120 u28 28),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,Z3684⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z3976 u14 14) u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1099,(R (R (R Z4901 u14 14) u78 78) u124 124),Z1099,Z1099⟩,⟨Z1984,Z6193,Z1984,Z1984⟩,⟨Z2946,(R Z7460 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z373 68),Z4272,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u57 Z1242 57),(R Z5184 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2193,(R Z6526 u28 28),Z2193,Z2193⟩,⟨(R u111 Z3257 111),(R Z7768 u64 64),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨Z615,(R (R Z4737 u14 14) u78 78),Z615,Z615⟩,⟨Z1518,Z5542,Z1518,Z1518⟩,⟨(R u112 (R Z2506 u110 110) 112),(R Z6900 u64 64),(R u112 (R Z2506 u110 110) 112),(R u112 (R Z2506 u110 110) 112)⟩,Z3528⟩,⟨⟨Z888,(R (R (R Z4812 u14 14) u78 78) u91 91),Z888,Z888⟩,⟨(R Z1762 u114 114),(R (R Z5835 u109 109) u124 124),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u117 Z2741 117),Z7180,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3739,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z914 u114 114),(R (R (R Z4818 u14 14) u78 78) u109 109),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1787,(R Z5856 u114 114),Z1787,Z1787⟩,⟨(R u117 Z2748 117),(R Z7191 u28 28),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z3988 u14 14) u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1105,Z4935,Z1105,Z1105⟩,⟨Z2007,Z6226,Z2007,Z2007⟩,⟨(R u57 Z2951 57),Z7469,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4298 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1271 121),(R Z5204 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2215 u47 47),Z6534,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3319,Z7801,Z3319,Z3319⟩⟩,⟨⟨(R Z622 u14 14),(R (R (R Z4743 u14 14) u78 78) u109 109),(R Z622 u14 14),(R Z622 u14 14)⟩,⟨Z1544,(R Z5551 u109 109),Z1544,Z1544⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6908,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3800,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z970,(R (R Z4848 u14 14) u78 78),Z970,Z970⟩,⟨(R u4 Z1831 4),Z5970,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2789 117),(R (R Z7247 u28 28) u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z249 u14 14),(R (R (R Z4026 u14 14) u78 78) u114 114),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1134,Z5010,Z1134,Z1134⟩,⟨(R u112 Z2058 112),Z6310,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 Z3012 57),(R Z7596 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4410 u124 124),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1338,(R Z5359 u120 120),Z1338,Z1338⟩,⟨Z2239,Z6606,Z2239,Z2239⟩,Z3376⟩,⟨⟨Z716,(R (R (R Z4762 u14 14) u78 78) u114 114),Z716,Z716⟩,⟨Z1564,(R Z5693 u114 114),Z1564,Z1564⟩,⟨Z2658,Z6973,Z2658,Z2658⟩,Z3594⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3840,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1016 68),(R (R Z4866 u14 14) u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1871,Z6046,Z1871,Z1871⟩,⟨(R u117 Z2848 117),(R Z7342 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z304,(R (R Z4045 u14 14) u78 78),Z304,Z304⟩,⟨Z1175,(R Z5052 u120 120),Z1175,Z1175⟩,⟨(R u121 Z2125 121),Z6402,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7672 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z515,(R Z4574 u120 120),Z515,Z515⟩,⟨Z1453,(R Z5464 u91 91),Z1453,Z1453⟩,⟨(R u46 Z2353 46),Z6742,(R u46 Z2353 46),(R u46 Z2353 46)⟩,Z3425⟩,⟨⟨(R u111 Z744 111),(R (R (R Z4780 u14 14) u78 78) u120 120),(R u111 Z744 111),(R u111 Z744 111)⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5764 u109 109) u120 120),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2678,(R Z7071 u28 28),Z2678,Z2678⟩,Z3639⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3877,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1067 117),(R (R (R (R Z4890 u14 14) u78 78) u114 114) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1947,Z6129,Z1947,Z1947⟩,⟨(R u121 Z2933 121),Z7429,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4206,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u32 Z1202 32),(R Z5135 u124 124),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2176,Z6486,Z2176,Z2176⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7711 u28 28) u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4692 u114 114),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1499,(R (R Z5504 u91 91) u120 120),Z1499,Z1499⟩,⟨(R u111 (R Z2453 u109 109) 111),(R Z6830 u28 28),(R u111 (R Z2453 u109 109) 111),(R u111 (R Z2453 u109 109) 111)⟩,Z3491⟩,⟨⟨(R u65 Z843 65),(R (R Z4798 u14 14) u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1703 65),(R Z5787 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2725 53),Z7140,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3749,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z922,(R (R (R Z4823 u14 14) u78 78) u124 124),Z922,Z922⟩,⟨Z1805,(R (R Z5861 u114 114) u124 124),Z1805,Z1805⟩,⟨(R u53 Z2754 53),Z7197,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u1 Z192 1),(R (R Z3994 u14 14) u78 78),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1115,(R Z4955 u91 91),Z1115,Z1115⟩,⟨(R u111 Z2012 111),Z6246,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u57 Z2955 57),(R Z7488 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4310,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1294,(R Z5274 u124 124),Z1294,Z1294⟩,⟨(R u111 Z2221 111),Z6546,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨Z3337,Z7810,Z3337,Z3337⟩⟩,⟨⟨(R Z646 u78 78),(R (R (R Z4748 u14 14) u78 78) u124 124),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5563 u109 109) u124 124),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2576,Z6920,Z2576,Z2576⟩,Z3564⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3808,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z982 4),(R (R (R Z4853 u14 14) u78 78) u114 114),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1837 4),(R Z5986 u28 28),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2809 53),Z7265,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z4032 u14 14) u78 78),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1151,Z5019,Z1151,Z1151⟩,⟨(R u112 Z2071 112),Z6330,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 Z3036 121),(R Z7635 u28 28),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z476,(R Z4498 u120 120),Z476,Z476⟩,⟨(R Z1363 u28 28),Z5381,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2258,Z6634,Z2258,Z2258⟩,Z3385⟩,⟨⟨(R Z728 u47 47),(R (R Z4766 u14 14) u78 78),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨Z1568,(R Z5699 u124 124),Z1568,Z1568⟩,⟨Z2662,(R (R Z6991 u28 28) u64 64),Z2662,Z2662⟩,Z3602⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3859,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1033 53),(R (R Z4871 u14 14) u78 78),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u117 Z1900 117),Z6061,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2883 u64 64),Z7368,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z327,Z4082,Z327,Z327⟩,⟨Z1179,Z5056,Z1179,Z1179⟩,⟨Z2138,Z6414,Z2138,Z2138⟩,⟨Z3158,(R Z7688 u28 28),Z3158,Z3158⟩⟩,⟨⟨Z541,Z4586,Z541,Z541⟩,⟨Z1471,(R Z5471 u91 91),Z1471,Z1471⟩,⟨(R (R u46 (R Z2370 u14 14) 46) u48 48),(R Z6782 u28 28),(R (R u46 (R Z2370 u14 14) 46) u48 48),(R (R u46 (R Z2370 u14 14) 46) u48 48)⟩,Z3441⟩,⟨⟨Z748,(R (R (R Z4784 u14 14) u78 78) u91 91),Z748,Z748⟩,⟨(R u32 Z1620 32),(R (R Z5775 u114 114) u120 120),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2683,(R Z7084 u28 28),Z2683,Z2683⟩,Z3645⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3882,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1084,(R (R (R Z4894 u14 14) u78 78) u120 120),Z1084,Z1084⟩,⟨Z1966,Z6150,Z1966,Z1966⟩,⟨(R u121 Z2938 121),(R Z7437 u28 28),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4238 u120 120),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1229 u96 96),(R Z5157 u109 109),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2183 u110 110),(R Z6492 u64 64),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R Z3237 u47 47),(R (R Z7726 u28 28) u64 64),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4722 u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1504 32),(R Z5508 u91 91),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u112 (R u111 Z2488 111) 112),(R Z6847 u64 64),(R u112 (R u111 Z2488 111) 112),(R u112 (R u111 Z2488 111) 112)⟩,Z3498⟩,⟨⟨Z864,(R (R (R Z4803 u14 14) u78 78) u91 91),Z864,Z864⟩,⟨Z1735,(R Z5814 u124 124),Z1735,Z1735⟩,⟨(R u53 Z2732 53),Z7165,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3776,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z940,(R (R Z4839 u14 14) u78 78),Z940,Z940⟩,⟨Z1815,(R Z5867 u124 124),Z1815,Z1815⟩,⟨(R u53 Z2758 53),(R Z7226 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4003 u14 14) u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1123,(R Z4965 u91 91),Z1123,Z1123⟩,⟨Z2026,Z6270,Z2026,Z2026⟩,⟨(R u121 Z2982 121),(R Z7513 u28 28),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4346 u91 91) u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1317,(R Z5291 u109 109),Z1317,Z1317⟩,⟨Z2225,Z6562,Z2225,Z2225⟩,⟨Z3352,(R Z7832 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4752 u14 14) u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u32 Z1556 32),(R Z5583 u120 120),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2585,(R Z6931 u64 64),Z2585,Z2585⟩,Z3572⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3827,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1002 68),(R (R Z4857 u14 14) u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1853 68),Z6002,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2819 53),(R Z7292 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z276 u78 78),(R (R (R Z4036 u14 14) u78 78) u120 120),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1158,(R (R Z5032 u109 109) u120 120),Z1158,Z1158⟩,⟨(R u57 Z2089 57),Z6361,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3073 u64 64),Z7647,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z490,(R Z4530 u114 114),Z490,Z490⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5405 u114 114) u124 124),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R Z2268 u48 48),Z6666,(R Z2268 u48 48),(R Z2268 u48 48)⟩,Z3412⟩,⟨⟨Z734,(R (R Z4770 u14 14) u78 78),Z734,Z734⟩,⟨Z1593,(R (R Z5729 u109 109) u124 124),Z1593,Z1593⟩,⟨Z2667,(R Z7036 u64 64),Z2667,Z2667⟩,Z3616⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3863,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u53 Z1043 53),(R (R Z4875 u14 14) u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1924,Z6082,Z1924,Z1924⟩,⟨(R u57 Z2918 57),(R Z7397 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z332,(R Z4130 u91 91),Z332,Z332⟩,⟨(R u32 Z1184 32),Z5076,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2145,Z6442,Z2145,Z2145⟩,⟨Z3197,(R Z7698 u28 28),Z3197,Z3197⟩⟩,⟨⟨Z546,(R (R Z4638 u109 109) u124 124),Z546,Z546⟩,⟨Z1476,(R (R Z5483 u91 91) u109 109),Z1476,Z1476⟩,⟨(R u112 (R u111 Z2434 111) 112),Z6800,(R u112 (R u111 Z2434 111) 112),(R u112 (R u111 Z2434 111) 112)⟩,Z3465⟩,⟨⟨Z752,(R (R Z4789 u14 14) u78 78),Z752,Z752⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z5779 u120 120),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨(R (R (R Z2714 u114 114) u120 120) u124 124),(R Z7117 u64 64),(R (R (R Z2714 u114 114) u120 120) u124 124),(R (R (R Z2714 u114 114) u120 120) u124 124)⟩,Z3680⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3886,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1093,(R (R (R (R Z4898 u14 14) u78 78) u120 120) u124 124),Z1093,Z1093⟩,⟨(R Z1975 u110 110),Z6174,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2943 121),(R (R Z7443 u28 28) u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4254 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z5179 u114 114) u120 120),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R Z2187 u110 110),(R Z6498 u28 28),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3246,(R Z7753 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4734 u14 14) u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1511 32),Z5532,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u112 Z2498 112),Z6884,(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3505⟩,⟨⟨Z882,(R (R (R (R Z4809 u14 14) u78 78) u91 91) u120 120),Z882,Z882⟩,⟨Z1749,(R (R Z5829 u109 109) u124 124),Z1749,Z1749⟩,⟨(R u117 Z2737 117),Z7176,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3786,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z966,(R (R Z4844 u14 14) u78 78),Z966,Z966⟩,⟨(R u4 Z1822 4),Z5954,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2762 53),(R Z7237 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4011 u14 14) u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1127,Z4977,Z1127,Z1127⟩,⟨Z2042,Z6298,Z2042,Z2042⟩,⟨(R u57 Z3002 57),(R Z7567 u28 28),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z436,(R Z4366 u91 91),Z436,Z436⟩,⟨Z1330,Z5312,Z1330,Z1330⟩,⟨(R u111 Z2232 111),Z6574,(R u111 Z2232 111),(R u111 Z2232 111)⟩,Z3359⟩,⟨⟨Z708,(R (R Z4757 u14 14) u78 78),Z708,Z708⟩,⟨(R u32 Z1560 32),(R Z5669 u124 124),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2635,Z6938,Z2635,Z2635⟩,Z3579⟩⟩,⟨⟨⟨Z88,Z3831,Z88,Z88⟩,⟨(R u68 Z1010 68),(R (R (R Z4862 u14 14) u78 78) u114 114),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1860 68),Z6030,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2843 117),Z7299,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z281,(R (R (R Z4040 u14 14) u78 78) u124 124),Z281,Z281⟩,⟨Z1164,(R Z5042 u114 114),Z1164,Z1164⟩,⟨(R u121 Z2112 121),Z6378,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z7659 u64 64),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z500,Z4554,Z500,Z500⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z5417,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R Z2292 u124 124),(R Z6710 u64 64),(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3418⟩,⟨⟨(R u111 Z738 111),(R (R Z4775 u14 14) u78 78),(R u111 Z738 111),(R u111 Z738 111)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5757 u120 120),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2672,Z7047,Z2672,Z2672⟩,Z3632⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3873,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1059 117),(R (R (R (R Z4880 u14 14) u78 78) u109 109) u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1937,Z6110,Z1937,Z1937⟩,⟨(R u57 Z2928 57),(R Z7423 u28 28),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4174 u120 120),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u32 Z1191 32),(R (R Z5098 u91 91) u120 120),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u46 Z2154 46),Z6457,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R Z3207 u110 110),(R (R Z7704 u28 28) u64 64),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4679 u114 114) u120 120),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1495,(R (R Z5487 u91 91) u109 109),Z1495,Z1495⟩,⟨(R u111 Z2444 111),Z6821,(R u111 Z2444 111),(R u111 Z2444 111)⟩,Z3472⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R (R Z4794 u14 14) u78 78),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R u65 Z1689 65),(R (R Z5783 u120 120) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2718 u114 114) u120 120) u124 124),(R Z7123 u28 28),(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R (R Z2718 u114 114) u120 120) u124 124)⟩,Z3686⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z3980 u14 14) u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1100,(R (R (R Z4902 u14 14) u78 78) u124 124),Z1100,Z1100⟩,⟨(R Z1998 u47 47),Z6194,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2947 57),Z7462,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4274,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u57 Z1248 57),(R Z5188 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2198,(R (R Z6529 u28 28) u64 64),Z2198,Z2198⟩,⟨Z3259,(R Z7781 u64 64),Z3259,Z3259⟩⟩,⟨⟨Z618,(R (R Z4739 u14 14) u78 78),Z618,Z618⟩,⟨(R Z1525 u14 14),(R Z5543 u109 109),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨Z2507,Z6901,Z2507,Z2507⟩,Z3530⟩,⟨⟨Z892,(R (R Z4814 u14 14) u78 78),Z892,Z892⟩,⟨(R Z1763 u114 114),(R (R Z5836 u109 109) u124 124),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u117 Z2742 117),Z7186,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3741,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z915 u114 114),(R (R (R Z4820 u14 14) u78 78) u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1788,(R (R Z5858 u114 114) u120 120),Z1788,Z1788⟩,⟨(R u117 Z2751 117),Z7193,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z180 1),(R (R (R Z3990 u14 14) u78 78) u91 91),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1110,Z4936,Z1110,Z1110⟩,⟨(R u111 Z2008 111),(R Z6230 u64 64),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u57 Z2952 57),Z7474,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4299 u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),(R Z5212 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u111 Z2216 111),Z6537,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨Z3323,(R Z7802 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R Z623 u14 14),(R (R (R Z4745 u14 14) u78 78) u114 114),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5555 u120 120),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6909,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3801,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z973 4),(R (R Z4849 u14 14) u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1833 4),Z5974,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2806,(R Z7256 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R Z250 u14 14),(R (R (R Z4027 u14 14) u78 78) u114 114),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1135,Z5012,Z1135,Z1135⟩,⟨(R u112 Z2061 112),Z6314,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 Z3013 57),(R Z7604 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z464,Z4414,Z464,Z464⟩,⟨Z1339,(R Z5376 u114 114),Z1339,Z1339⟩,⟨Z2242,Z6622,Z2242,Z2242⟩,Z3380⟩,⟨⟨Z717,(R (R Z4763 u14 14) u78 78),Z717,Z717⟩,⟨Z1565,(R (R Z5694 u114 114) u120 120),Z1565,Z1565⟩,⟨Z2659,Z6976,Z2659,Z2659⟩,Z3595⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3841,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1023,(R (R Z4867 u14 14) u78 78),Z1023,Z1023⟩,⟨(R u53 Z1874 53),Z6050,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2878,(R Z7344 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z310,(R (R Z4046 u14 14) u78 78),Z310,Z310⟩,⟨Z1176,(R Z5053 u120 120),Z1176,Z1176⟩,⟨(R Z2131 u109 109),(R Z6406 u28 28),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7677 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z517,(R Z4575 u120 120),Z517,Z517⟩,⟨Z1464,(R (R Z5465 u91 91) u109 109),Z1464,Z1464⟩,⟨(R u46 Z2354 46),(R Z6763 u64 64),(R u46 Z2354 46),(R u46 Z2354 46)⟩,Z3427⟩,⟨⟨Z745,(R (R (R Z4781 u14 14) u78 78) u124 124),Z745,Z745⟩,⟨(R u32 Z1608 32),(R (R Z5765 u109 109) u124 124),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2679,Z7076,Z2679,Z2679⟩,Z3641⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3879,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1069 117),(R (R (R (R Z4891 u14 14) u78 78) u114 114) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1954,Z6130,Z1954,Z1954⟩,⟨(R u121 Z2934 121),Z7432,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4210,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1205,Z5137,Z1205,Z1205⟩,⟨Z2177,(R Z6489 u64 64),Z2177,Z2177⟩,⟨(R Z3233 u64 64),(R (R Z7717 u28 28) u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),Z4702,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1500,(R (R Z5505 u91 91) u120 120),Z1500,Z1500⟩,⟨(R u112 (R u111 Z2485 111) 112),(R Z6831 u28 28),(R u112 (R u111 Z2485 111) 112),(R u112 (R u111 Z2485 111) 112)⟩,Z3493⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4799 u14 14) u78 78) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1712,(R (R Z5793 u109 109) u124 124),Z1712,Z1712⟩,⟨(R u53 Z2726 53),Z7150,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z928,(R (R Z4824 u14 14) u78 78),Z928,Z928⟩,⟨Z1808,(R Z5864 u120 120),Z1808,Z1808⟩,⟨(R u53 Z2755 53),Z7200,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z3996 u14 14) u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1116,(R Z4956 u91 91),Z1116,Z1116⟩,⟨Z2013,(R Z6250 u28 28),Z2013,Z2013⟩,⟨(R u57 Z2956 57),Z7495,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4314 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1305,Z5275,Z1305,Z1305⟩,⟨(R u111 Z2222 111),Z6549,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3339,(R Z7811 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4749 u14 14) u78 78),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1553,(R Z5564 u109 109),Z1553,Z1553⟩,⟨Z2577,(R Z6921 u28 28),Z2577,Z2577⟩,Z3566⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3809,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z986 4),(R (R Z4854 u14 14) u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1838 4),Z5989,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2810 53),Z7266,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z264,(R (R (R Z4033 u14 14) u78 78) u120 120),Z264,Z264⟩,⟨Z1153,(R Z5021 u109 109),Z1153,Z1153⟩,⟨(R Z2079 u120 120),Z6342,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z3037 121),(R Z7637 u28 28),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z482,(R Z4502 u124 124),Z482,Z482⟩,⟨(R Z1364 u28 28),(R Z5386 u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2264 u48 48),Z6646,(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3386⟩,⟨⟨(R Z730 u47 47),(R (R Z4767 u14 14) u78 78),(R Z730 u47 47),(R Z730 u47 47)⟩,⟨Z1570,(R (R Z5702 u120 120) u124 124),Z1570,Z1570⟩,⟨Z2663,(R Z7000 u64 64),Z2663,Z2663⟩,Z3613⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3860,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u53 Z1038 53),(R (R (R Z4872 u14 14) u78 78) u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1903 117),Z6062,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2884 u64 64),(R Z7369 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z328,(R Z4110 u124 124),Z328,Z328⟩,⟨Z1180,Z5057,Z1180,Z1180⟩,⟨Z2140,Z6422,Z2140,Z2140⟩,⟨(R u46 Z3177 46),(R Z7689 u28 28),(R u46 Z3177 46),(R u46 Z3177 46)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4605 u120 120),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1472,(R Z5472 u91 91),Z1472,Z1472⟩,⟨(R (R u46 (R Z2374 u14 14) 46) u48 48),Z6785,(R (R u46 (R Z2374 u14 14) 46) u48 48),(R (R u46 (R Z2374 u14 14) 46) u48 48)⟩,Z3445⟩,⟨⟨(R u111 Z749 111),(R (R Z4785 u14 14) u78 78),(R u111 Z749 111),(R u111 Z749 111)⟩,⟨(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R Z5776 u114 114) u124 124),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R u32 (R Z1628 u28 28) 32) u64 64)⟩,⟨Z2684,(R Z7107 u28 28),Z2684,Z2684⟩,Z3647⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3883,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1087,(R (R (R Z4895 u14 14) u78 78) u124 124),Z1087,Z1087⟩,⟨(R Z1971 u110 110),Z6162,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2939 121),(R Z7438 u28 28),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4242 u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R Z1230 u96 96) u120 120),Z5163,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R Z2184 u110 110),(R Z6493 u28 28),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u111 Z3243 111),(R (R Z7732 u28 28) u64 64),(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4726 u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1505,(R Z5526 u114 114),Z1505,Z1505⟩,⟨(R u112 (R u111 Z2489 111) 112),(R Z6862 u64 64),(R u112 (R u111 Z2489 111) 112),(R u112 (R u111 Z2489 111) 112)⟩,Z3500⟩,⟨⟨Z873,(R (R (R Z4804 u14 14) u78 78) u91 91),Z873,Z873⟩,⟨Z1736,(R (R Z5823 u109 109) u114 114),Z1736,Z1736⟩,⟨(R u53 Z2734 53),(R Z7166 u64 64),(R u53 Z2734 53),(R u53 Z2734 53)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3778,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z950,(R (R Z4840 u14 14) u78 78),Z950,Z950⟩,⟨Z1816,(R (R Z5869 u120 120) u124 124),Z1816,Z1816⟩,⟨(R u53 Z2759 53),(R Z7227 u28 28),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4008 u14 14) u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1124,Z4968,Z1124,Z1124⟩,⟨Z2030,Z6274,Z2030,Z2030⟩,⟨Z2999,(R Z7514 u28 28),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4354 u91 91) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1320,(R Z5308 u120 120),Z1320,Z1320⟩,⟨(R u111 Z2226 111),(R Z6565 u64 64),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3353,(R Z7848 u64 64),Z3353,Z3353⟩⟩,⟨⟨Z705,(R (R (R Z4753 u14 14) u78 78) u91 91),Z705,Z705⟩,⟨(R u32 Z1557 32),(R Z5584 u124 124),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2613,Z6934,Z2613,Z2613⟩,Z3574⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3828,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1004 68),(R (R Z4858 u14 14) u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1854 68),Z6006,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2820 53),Z7295,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z277,(R (R (R Z4037 u14 14) u78 78) u124 124),Z277,Z277⟩,⟨Z1160,(R (R Z5033 u109 109) u124 124),Z1160,Z1160⟩,⟨(R u57 Z2095 57),Z6362,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z7651 u64 64),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4538 u120 120),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5407 u114 114),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R u112 Z2269 112),(R Z6670 u64 64),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3413⟩,⟨⟨(R u111 Z735 111),(R (R Z4772 u14 14) u78 78),(R u111 Z735 111),(R u111 Z735 111)⟩,⟨Z1594,(R Z5748 u120 120),Z1594,Z1594⟩,⟨Z2668,Z7037,Z2668,Z2668⟩,Z3617⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3864,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1053 117),(R (R (R (R Z4877 u14 14) u78 78) u109 109) u114 114),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1928,Z6094,Z1928,Z1928⟩,⟨(R u57 Z2920 57),(R Z7400 u28 28),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z333,Z4134,Z333,Z333⟩,⟨Z1186,(R Z5080 u109 109),Z1186,Z1186⟩,⟨(R u46 Z2147 46),(R Z6450 u28 28),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3199,(R Z7699 u28 28),Z3199,Z3199⟩⟩,⟨⟨(R u4 Z548 4),(R Z4674 u114 114),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1479,(R (R (R Z5484 u91 91) u109 109) u120 120),Z1479,Z1479⟩,⟨(R u112 (R u111 Z2435 111) 112),(R Z6805 u64 64),(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,Z3469⟩,⟨⟨Z758,(R (R Z4790 u14 14) u78 78),Z758,Z758⟩,⟨(R (R u32 (R Z1632 u28 28) 32) u64 64),(R Z5780 u124 124),(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R u32 (R Z1632 u28 28) 32) u64 64)⟩,⟨(R (R Z2715 u114 114) u120 120),(R Z7118 u28 28),(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩,Z3682⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z3973 u14 14) u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1097,(R (R (R Z4899 u14 14) u78 78) u120 120),Z1097,Z1097⟩,⟨(R Z1976 u110 110),Z6178,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2944 121),(R Z7452 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4258,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1235,(R Z5182 u114 114),Z1235,Z1235⟩,⟨(R Z2188 u110 110),(R Z6510 u28 28),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u111 Z3247 111),(R Z7758 u64 64),(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨Z595,(R (R Z4735 u14 14) u78 78),Z595,Z595⟩,⟨(R u32 Z1513 32),(R Z5534 u109 109),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u112 Z2499 112),Z6885,(R u112 Z2499 112),(R u112 Z2499 112)⟩,Z3506⟩,⟨⟨Z885,(R (R (R (R Z4810 u14 14) u78 78) u91 91) u124 124),Z885,Z885⟩,⟨Z1760,(R (R Z5833 u109 109) u120 120),Z1760,Z1760⟩,⟨(R u117 Z2738 117),(R Z7177 u28 28),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3787,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z967 u91 91),(R (R (R Z4845 u14 14) u78 78) u120 120),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1825 4),Z5958,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2763 53),(R Z7239 u28 28),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4016 u14 14) u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1128,(R Z4998 u120 120),Z1128,Z1128⟩,⟨(R Z2052 u48 48),Z6302,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z3003 57),(R Z7577 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z440,Z4382,Z440,Z440⟩,⟨Z1335,(R (R Z5323 u91 91) u120 120),Z1335,Z1335⟩,⟨(R u111 Z2233 111),Z6578,(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3372⟩,⟨⟨Z710,(R (R Z4758 u14 14) u78 78),Z710,Z710⟩,⟨(R u32 Z1561 32),Z5679,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2639,Z6940,Z2639,Z2639⟩,Z3589⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3833,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1012 68),(R (R Z4863 u14 14) u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1862 68),Z6034,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2844 117),(R Z7306 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z301,(R (R Z4041 u14 14) u78 78),Z301,Z301⟩,⟨Z1165,(R (R Z5043 u114 114) u120 120),Z1165,Z1165⟩,⟨(R u121 Z2117 121),Z6382,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7661,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z505,(R Z4558 u109 109),Z505,Z505⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5454 u91 91),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u46 Z2302 46),Z6716,(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3420⟩,⟨⟨(R u111 Z740 111),(R (R (R Z4776 u14 14) u78 78) u109 109),(R u111 Z740 111),(R u111 Z740 111)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5758 u124 124),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2674,(R Z7052 u64 64),Z2674,Z2674⟩,Z3633⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3874,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1062 117),(R (R (R Z4881 u14 14) u78 78) u109 109),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u46 Z1939 46),Z6114,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u57 Z2929 57),Z7425,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4178 u124 124),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u32 Z1196 32),(R Z5101 u91 91),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2164,Z6466,Z2164,Z2164⟩,⟨(R Z3208 u110 110),(R Z7706 u28 28),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4682 u114 114) u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1496,(R (R (R Z5495 u91 91) u114 114) u120 120),Z1496,Z1496⟩,⟨(R u111 Z2445 111),Z6823,(R u111 Z2445 111),(R u111 Z2445 111)⟩,Z3475⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R (R Z4795 u14 14) u78 78) u120 120),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u65 Z1694 65),(R Z5784 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2721 53),(R Z7126 u28 28),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3689⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z3982 u14 14) u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1102,(R (R Z4903 u14 14) u78 78),Z1102,Z1102⟩,⟨(R Z2001 u47 47),Z6206,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2948 57),Z7466,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4282 u109 109),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u57 Z1250 57),(R Z5189 u120 120),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2199,(R (R Z6530 u28 28) u64 64),Z2199,Z2199⟩,⟨(R u112 Z3293 112),(R Z7786 u64 64),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨Z619,(R (R Z4740 u14 14) u78 78),Z619,Z619⟩,⟨Z1531,(R Z5545 u114 114),Z1531,Z1531⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6902,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3531⟩,⟨⟨Z895,(R (R Z4815 u14 14) u78 78),Z895,Z895⟩,⟨(R Z1764 u114 114),(R Z5837 u109 109),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u117 Z2744 117),(R Z7187 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3733⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28120 ok28120)
