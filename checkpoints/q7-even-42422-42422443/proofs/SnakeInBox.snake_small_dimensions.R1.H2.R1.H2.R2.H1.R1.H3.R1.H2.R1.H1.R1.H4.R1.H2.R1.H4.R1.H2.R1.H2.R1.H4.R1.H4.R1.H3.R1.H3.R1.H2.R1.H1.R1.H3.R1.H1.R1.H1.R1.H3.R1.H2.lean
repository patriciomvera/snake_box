import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s20295 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 11543167020) (lf 90117) (lf 90117)) (node (lf 1035923583082487942) (lf 936852085981806604) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14564352149) (lf 140751448539196) (lf 14564352149) (lf 14564352149)) (lf 3326229)) (node (node (lf 1646761) (lf 12080332852) (lf 1646761) (lf 1646761)) (node (lf 34637904994343) (lf 936833394820726804) (lf 34637904994343) (lf 34637904994343)) (lf 140202699579551) (lf 3408225)) (node (node (lf 14161240211) (lf 737358) (lf 14161240211) (lf 14161240211)) (node (lf 34638441930791) (lf 1153022669743390742) (lf 34638441930791) (lf 34638441930791)) (lf 7315497005) (lf 94566926385196)) (node (node (lf 846764701211852940) (lf 8322285658) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 945866985711370435) (lf 1153018272636338212) (lf 945866985711370435) (lf 945866985711370435)) (lf 141303956054201) (lf 17046757502))) (node (node (node (lf 1204363) (lf 963864885774172204) (lf 1204363) (lf 1204363)) (node (lf 15637749927) (lf 1153002877996924942) (lf 15637749927) (lf 15637749927)) (node (lf 122610110881991) (lf 140753059315816) (lf 122610110881991) (lf 122610110881991)) (lf 3260711)) (node (node (lf 7453250302387237781643) (lf 98963563479092) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959783715651726) (lf 6789194534027151147028) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 15839592644) (lf 3375473)) (node (node (lf 711652314142883974) (lf 16643981402) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 136901614280873) (lf 8560036932408750424090) (lf 136901614280873) (lf 136901614280873)) (lf 1657386792662171752) (lf 12080021511)) (node (node (lf 122608365592731) (lf 140754334023716) (lf 122608365592731) (lf 122608365592731)) (node (lf 1646665) (lf 8560081975002093977638) (lf 1646665) (lf 1646665)) (lf 1711436586065690684) (lf 1117010364258517078))) (node (node (node (lf 188423) (lf 11677728814) (lf 188423) (lf 188423)) (node (lf 12550774955) (lf 1153011674090078222) (lf 12550774955) (lf 12550774955)) (lf 66526963769431) (lf 3277117)) (node (node (lf 6420178585566483398790) (lf 117654187327542) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 97318457376912) (lf 936853186030321684) (lf 97318457376912) (lf 97318457376912)) (lf 66528037642313) (lf 3391869)) (node (node (lf 10268893333) (lf 17046683772) (lf 10268893333) (lf 10268893333)) (node (lf 9224227824150619963546) (lf 8191102054232423186464) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 8121131061) (lf 1116994970222804999)) (node (node (lf 10805829777) (lf 936826797213990924) (lf 10805829777) (lf 10805829777)) (node (lf 5302231115) (lf 6936804530807277813808) (lf 5302231115) (lf 5302231115)) (lf 9445881521099733975230) (lf 1144050653250650119))) (node (node (node (lf 598041) (lf 1035923578652672046) (lf 598041) (lf 598041)) (node (lf 97318390292621) (lf 936856484162600974) (lf 97318390292621) (lf 97318390292621)) (lf 12765696389844703002698) (lf 3490127)) (node (node (lf 11879456909) (lf 102262098214970) (lf 11879456909) (lf 11879456909)) (node (lf 33538661720085) (lf 6789122477532624715798) (lf 33538661720085) (lf 33538661720085)) (lf 109412288176133264657432618) (lf 1294343)) (node (node (lf 102815008776339) (lf 8322236494) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638576148527) (lf 1153029267484344352) (lf 34638576148527) (lf 34638576148527)) (lf 17114783975) (lf 1106016)) (node (node (lf 11611185315) (lf 6125039685380314759180) (lf 11611185315) (lf 11611185315)) (node (lf 14027391120) (lf 936853188446240824) (lf 14027391120) (lf 14027391120)) (lf 3227913) (lf 17046945918)))) (node (node (node (node (lf 548871) (lf 11543347244) (lf 548871) (lf 548871)) (node (lf 3288670247) (lf 936857583540027404) (lf 3288670247) (lf 3288670247)) (node (lf 1777813) (lf 1153040264614051902) (lf 1777813) (lf 1777813)) (lf 3293463)) (node (node (lf 1812045835) (lf 136351522422836) (lf 1812045835) (lf 1812045835)) (node (lf 34637770711055) (lf 6789122476433113088020) (lf 34637770711055) (lf 34637770711055)) (lf 17047478430) (lf 3359079)) (node (node (lf 1243022085866012676) (lf 16643981390) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 93696104730989123407855654) (lf 1153025968278323222) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 8523751535) (lf 11677319175)) (node (node (lf 122606352326811) (lf 139646433460314) (lf 122606352326811) (lf 122606352326811)) (node (lf 1614019) (lf 1153024869706203172) (lf 1614019) (lf 1614019)) (lf 1153058410315055288) (lf 136348368306252))) (node (node (node (lf 1597587) (lf 810743597954924590) (lf 1597587) (lf 1597587)) (node (lf 12416589993) (lf 8559964868217642598414) (lf 12416589993) (lf 12416589993)) (lf 135804250415255) (lf 3424565)) (node (node (lf 9887797105876965343236) (lf 639030) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 62125695688749) (lf 936845489448812564) (lf 62125695688749) (lf 62125695688749)) (lf 1892455) (lf 3482023)) (node (node (lf 963857191810515078) (lf 917600) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 136351858458776) (lf 8560117997202043240474) (lf 136351858458776) (lf 136351858458776)) (lf 958563) (lf 1116991671687872519)) (node (node (lf 122608365592719) (lf 140754334122032) (lf 122608365592719) (lf 122608365592719)) (node (lf 7047028805) (lf 1153022670817132582) (lf 7047028805) (lf 7047028805)) (lf 14093884496544902398014) (lf 9060483162))) (node (node (node (lf 1237127) (lf 11677958190) (lf 1237127) (lf 1237127)) (node (lf 11745452171) (lf 6936768483318561112078) (lf 11745452171) (lf 11745452171)) (lf 12691900403601495359512) (lf 3195205)) (node (node (lf 1187857) (lf 8322285622) (lf 1187857) (lf 1187857)) (node (lf 3959857203) (lf 972891878654148628) (lf 3959857203) (lf 3959857203)) (lf 16712016073) (lf 3506557)) (node (node (lf 12416393365) (lf 7516930124) (lf 12416393365) (lf 12416393365)) (node (lf 33539064504365) (lf 936845490254118944) (lf 33539064504365) (lf 33539064504365)) (lf 8121147495) (lf 1105996)) (node (node (lf 12013838499) (lf 6051198665889813790732) (lf 12013838499) (lf 12013838499)) (node (lf 42336231399437) (lf 936852088397725744) (lf 42336231399437) (lf 42336231399437)) (lf 17249059064) (lf 12080889908))) (node (node (node (lf 1253511) (lf 95665833902126) (lf 1253511) (lf 1253511)) (node (lf 130304812916909) (lf 972891878251495438) (lf 130304812916909) (lf 130304812916909)) (lf 104576584825607806998102042) (lf 3211609)) (node (node (lf 14027202705) (lf 1116994970223067194) (lf 14027202705) (lf 14027202705)) (node (lf 93091568007182266614972436) (lf 936838892513165334) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 1941675) (lf 10604290138)) (node (node (lf 10403094669) (lf 139646433230926) (lf 10403094669) (lf 10403094669)) (node (lf 105015911243935) (lf 1044949473497514016) (lf 105015911243935) (lf 105015911243935)) (lf 66527500640313) (lf 1089648)) (node (node (lf 12148121765) (lf 1153009474932572172) (lf 12148121765) (lf 12148121765)) (node (lf 1728595) (lf 999913478834339896) (lf 1728595) (lf 1728595)) (lf 3244301) (lf 117658348109910)))) (node (node (node (node (lf 286739) (lf 11543511084) (lf 286739) (lf 286739)) (node (lf 3825541157) (lf 140751448145932) (lf 3825541157) (lf 3825541157)) (node (lf 1761367) (lf 140751448604740) (lf 1761367) (lf 1761367)) (lf 3211553)) (node (node (lf 2885804043) (lf 98962489573428) (lf 2885804043) (lf 2885804043)) (node (lf 105015240155279) (lf 1153009475469443092) (lf 105015240155279) (lf 105015240155279)) (lf 1585320401457315872) (lf 3539303)) (node (node (lf 12147925139) (lf 14362083414) (lf 12147925139) (lf 12147925139)) (node (lf 1515577) (lf 1044949472826425366) (lf 1515577) (lf 1515577)) (lf 7449927759) (lf 963865986829303854)) (node (node (lf 105014166282383) (lf 114358739558414) (lf 105014166282383) (lf 105014166282383)) (node (lf 98530627489893313900199942) (lf 999913477492162596) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1040507) (lf 8926216270))) (node (node (node (lf 172037) (lf 95663551856686) (lf 172037) (lf 172037)) (node (lf 1400875) (lf 1153006176531857422) (lf 1400875) (lf 1400875)) (lf 9076798002144061571270) (lf 3227961)) (node (node (lf 774698310208405636) (lf 15435874358) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 62125695672337) (lf 6936804515414115024916) (lf 62125695672337) (lf 62125695672337)) (lf 135805324288167) (lf 3252619)) (node (node (lf 3825410071) (lf 15435956326) (lf 3825410071) (lf 3825410071)) (node (lf 1531963) (lf 1044949473094860826) (lf 1531963) (lf 1531963)) (lf 111830139851395718072385586) (lf 117656670355510)) (node (node (lf 8191210140627843104910) (lf 1044938474623098940) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 14564270279) (lf 1153025969352065062) (lf 14564270279) (lf 14564270279)) (lf 141304358953151) (lf 139647037456474))) (node (node (node (lf 204807) (lf 95663552053294) (lf 204807) (lf 204807)) (node (lf 26941055131661) (lf 8560117990604973473806) (lf 26941055131661) (lf 26941055131661)) (lf 16711885015) (lf 3342661)) (node (node (lf 2214731789) (lf 117660227125306) (lf 2214731789) (lf 2214731789)) (node (lf 12148170899) (lf 8560262109091584475156) (lf 12148170899) (lf 12148170899)) (lf 893027) (lf 3408255)) (node (node (lf 7969822190145161576596) (lf 136347764326476) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1423171021246464044) (lf 8560118000500578123808) (lf 1423171021246464044) (lf 1423171021246464044)) (lf 8523800663) (lf 14362001415)) (node (node (lf 801734203301724323) (lf 7231790286609372577804) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 1495254455082893324) (lf 936857585955946544) (lf 1495254455082893324) (lf 1495254455082893324)) (lf 2105592) (lf 1294414))) (node (node (node (lf 1253509) (lf 98962086740020) (lf 1253509) (lf 1253509)) (node (lf 8707709976289488486564) (lf 1153043559927758862) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 69825498701915) (lf 3359067)) (node (node (lf 1812111379) (lf 14362001484) (lf 1812111379) (lf 1812111379)) (node (lf 103915996995749) (lf 6789194535126662774806) (lf 103915996995749) (lf 103915996995749)) (lf 1663147) (lf 136350046134392)) (node (node (lf 12684894357) (lf 1117010363385856086) (lf 12684894357) (lf 12684894357)) (node (lf 105015844126878) (lf 8560289137286418513952) (lf 105015844126878) (lf 105015844126878)) (lf 141303956300009) (lf 16643981319)) (node (node (lf 56628540137507) (lf 936839991353720844) (lf 56628540137507) (lf 56628540137507)) (node (lf 6107586579) (lf 1153043562746331192) (lf 6107586579) (lf 6107586579)) (lf 3211535) (lf 139648580960346)))) (node (node (node (node (lf 1335429) (lf 139649520484396) (lf 1335429) (lf 1335429)) (node (lf 7046897705) (lf 6124985643284297842702) (lf 7046897705) (lf 7046897705)) (node (lf 52232641372183) (lf 999917878491463768) (lf 52232641372183) (lf 52232641372183)) (lf 3227941)) (node (node (lf 10403045515) (lf 963869283820683316) (lf 10403045515) (lf 10403045515)) (node (lf 131404458745999) (lf 6494001592850987663380) (lf 131404458745999) (lf 131404458745999)) (lf 15906709701) (lf 3359083)) (node (node (lf 10256632912558071889926) (lf 14362312790) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 11511025036863824265240) (lf 1153049058022850582) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 7449731119) (lf 1116988374160179246)) (node (node (lf 105014032031895) (lf 140754333892628) (lf 105014032031895) (lf 105014032031895)) (node (lf 1035937878814244998) (lf 1153049058962374692) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 2056379) (lf 117656670388310))) (node (node (node (lf 1220741) (lf 11677564974) (lf 1220741) (lf 1220741)) (node (lf 3154468899) (lf 8560009904213916385294) (lf 3154468899) (lf 3154468899)) (lf 9076798002144061472918) (lf 3391803)) (node (node (lf 81605370723237347941498886) (lf 17046683702) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 797232803100295312) (lf 1153022669609173012) (lf 797232803100295312) (lf 797232803100295312)) (lf 1108016365787996326) (lf 3449251)) (node (node (lf 5972893717) (lf 1015920) (lf 5972893717) (lf 5972893717)) (node (lf 105016045559987) (lf 936838893184253984) (lf 105016045559987) (lf 105016045559987)) (lf 2056371) (lf 12483338298)) (node (node (lf 1297089471455625232) (lf 17181925584) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 15638012101) (lf 140751448358950) (lf 15638012101) (lf 15638012101)) (lf 140204310257855) (lf 139647037456480))) (node (node (node (lf 204817) (lf 963865983809404974) (lf 204817) (lf 204817)) (node (lf 33538393350157) (lf 1153024868229808142) (lf 33538393350157) (lf 33538393350157)) (lf 16711884953) (lf 3359055)) (node (node (lf 10805715087) (lf 12483166266) (lf 10805715087) (lf 10805715087)) (node (lf 1482805) (lf 1153049057888632852) (lf 1482805) (lf 1482805)) (lf 909387) (lf 3539327)) (node (node (lf 1270046982567772170) (lf 117656066375758) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 12685107373) (lf 936853186835628064) (lf 12685107373) (lf 12685107373)) (lf 7986667575) (lf 1106010)) (node (node (lf 10773096719422698307588) (lf 7231799293808627335180) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12322920480632667160590) (lf 140751448440880) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 3416479) (lf 15436333158))) (node (node (node (lf 1384593) (lf 837768494254080052) (lf 1384593) (lf 1384593)) (node (lf 8707709976289488437388) (lf 6789077440436839301140) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 52232909938767) (lf 3490139)) (node (node (lf 10403111059) (lf 16643981388) (lf 10403111059) (lf 10403111059)) (node (lf 846777897163571348) (lf 7969786155846221561878) (lf 846777897163571348) (lf 846777897163571348)) (lf 7584194637) (lf 94566926090284)) (node (node (lf 1548449) (lf 117656066457686) (lf 1548449) (lf 1548449)) (node (lf 4765294659) (lf 6789194542823244169252) (lf 4765294659) (lf 4765294659)) (lf 136905775456441) (lf 1106044)) (node (node (lf 127005338427555) (lf 7231952416195958210572) (lf 127005338427555) (lf 127005338427555)) (node (lf 14430134467) (lf 936857586761252924) (lf 14430134467) (lf 14430134467)) (lf 3195157) (lf 95669054717996))))) (node (node (node (node (node (lf 90119) (lf 1144008871808253996) (lf 90119) (lf 90119)) (node (lf 1035923583015338118) (lf 1153024868095590412) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1728709) (lf 1153043563014766652) (lf 1728709) (lf 1728709)) (lf 3162391)) (node (node (lf 7379454317793767374980) (lf 12080382004) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 26941189316623) (lf 8559982885914686996500) (lf 26941189316623) (lf 26941189316623)) (lf 17047478486) (lf 3473761)) (node (node (lf 7748434236364146507923) (lf 786510) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638441930775) (lf 936852086652895254) (lf 34638441930775) (lf 34638441930775)) (lf 1941677) (lf 1116987274514333740)) (node (node (lf 88521357615255) (lf 139646433230938) (lf 88521357615255) (lf 88521357615255)) (node (lf 1613893) (lf 936849888569131044) (lf 1613893) (lf 1613893)) (lf 136904835801273) (lf 8926117964))) (node (node (node (lf 1335435) (lf 810743594062610478) (lf 1335435) (lf 1335435)) (node (lf 11879653541) (lf 5903633721598635327502) (lf 11879653541) (lf 11879653541)) (lf 135804653084887) (lf 3457327)) (node (node (lf 1155085) (lf 1035926878664048692) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715618958) (lf 6936768486617095995412) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 15839592612) (lf 3408241)) (node (node (lf 7895918115861830975622) (lf 1015898) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 136901614280857) (lf 936845489851465754) (lf 136901614280857) (lf 136901614280857)) (lf 13577312605488510992432) (lf 98964972601396)) (node (node (lf 105014031999119) (lf 114360350171174) (lf 105014031999119) (lf 105014031999119)) (node (lf 4899528773) (lf 1153018272770555942) (lf 4899528773) (lf 4899528773)) (lf 2089087) (lf 117656804884566))) (node (node (node (lf 319495) (lf 126455514972206) (lf 319495) (lf 319495)) (node (lf 11611234443) (lf 936839991487938574) (lf 11611234443) (lf 11611234443)) (lf 53332287348761) (lf 3309885)) (node (node (lf 711647915559436422) (lf 117656066375734) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 97318323159184) (lf 8560145015501272629268) (lf 97318323159184) (lf 97318323159184)) (lf 66528037642281) (lf 3416479)) (node (node (lf 10805780631) (lf 1035945568885194828) (lf 10805780631) (lf 10805780631)) (node (lf 9224218816401005428890) (lf 8560036935707285307424) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 8389566517) (lf 622597)) (node (node (lf 88521290481808) (lf 1152999579327774732) (lf 88521290481808) (lf 88521290481808)) (node (lf 6107537483) (lf 7231952435987167510576) (lf 6107537483) (lf 6107537483)) (lf 9445881521099197104318) (lf 139647037456508))) (node (node (node (lf 598057) (lf 1116988373153300526) (lf 598057) (lf 598057)) (node (lf 103915728511141) (lf 1153029266276384782) (lf 103915728511141) (lf 103915728511141)) (lf 12765696389844703002650) (lf 3408215)) (node (node (lf 14026940557) (lf 102262903521338) (lf 14026940557) (lf 14026940557)) (node (lf 64324987297813) (lf 936836693489877014) (lf 64324987297813) (lf 64324987297813)) (lf 1958125) (lf 1294471)) (node (node (lf 102815008776331) (lf 139646433181774) (lf 102815008776331) (lf 102815008776331)) (node (lf 69823216705591) (lf 1153030366995988512) (lf 69823216705591) (lf 69823216705591)) (lf 17114783959) (lf 15436128358)) (node (node (lf 12148056227) (lf 6493974566855176880140) (lf 12148056227) (lf 12148056227)) (node (lf 1712272) (lf 8560145035292481929272) (lf 1712272) (lf 1712272)) (lf 3260681) (lf 10603937870)))) (node (node (node (node (lf 155659) (lf 11543363628) (lf 155659) (lf 155659)) (node (lf 3825541159) (lf 972891878117277708) (lf 3825541159) (lf 3825541159)) (node (lf 14564237461) (lf 1153043563148984382) (lf 14564237461) (lf 14564237461)) (lf 3162395)) (node (node (lf 2885787659) (lf 12080611380) (lf 2885787659) (lf 2885787659)) (node (lf 91277957943850287122169894) (lf 7231844334202947633172) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 53332690018337) (lf 3424615)) (node (node (lf 1243022086067363844) (lf 1015886) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 93696104730989123407855638) (lf 936856484699471894) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7584211023) (lf 11678048302)) (node (node (lf 88521357582479) (lf 1144050653250650224) (lf 88521357582479) (lf 88521357582479)) (node (lf 1646789) (lf 936853187104063524) (lf 1646789) (lf 1646789)) (lf 1121531562716496056) (lf 8926494796))) (node (node (node (lf 1597603) (lf 11677384750) (lf 1597603) (lf 1597603)) (node (lf 15637815465) (lf 1153003977508569102) (lf 15637815465) (lf 15637815465)) (lf 118211661586583) (lf 3424567)) (node (node (lf 9731940491) (lf 14362001462) (lf 9731940491) (lf 9731940491)) (node (lf 62125695688745) (lf 7969786154746709934100) (lf 62125695688745) (lf 62125695688745)) (lf 108203214782563847118798918) (lf 3391859)) (node (node (lf 1253401) (lf 16643981408) (lf 1253401) (lf 1253401)) (node (lf 1116994424494424216) (lf 1153022670011826202) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 958547) (lf 1089590)) (node (node (lf 7010483411371519295630) (lf 1130531062167699512) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 7047159881) (lf 936852087726637094) (lf 7047159881) (lf 7047159881)) (lf 14093884496544365527102) (lf 8926396506))) (node (node (node (lf 1368199) (lf 139649654702126) (lf 1368199) (lf 1368199)) (node (lf 12550758563) (lf 936845489046159374) (lf 12550758563) (lf 12550758563)) (lf 103972048137830297584074776) (lf 3227973)) (node (node (lf 1140973581) (lf 139646433361974) (lf 1140973581) (lf 1140973581)) (node (lf 3959873587) (lf 999913476418420756) (lf 3959873587) (lf 3959873587)) (lf 16712016041) (lf 3539325)) (node (node (lf 12416458905) (lf 136347495645260) (lf 12416458905) (lf 12416458905)) (node (lf 68723570860085) (lf 8560081971703559094304) (lf 68723570860085) (lf 68723570860085)) (lf 8121147479) (lf 1089614)) (node (node (lf 11476983971) (lf 6124985642184786214924) (lf 11476983971) (lf 11476983971)) (node (lf 1495254455082893380) (lf 1153024870511509552) (lf 1495254455082893380) (lf 1495254455082893380)) (lf 17249059064) (lf 1294390))) (node (node (node (lf 1384583) (lf 1035923580129165358) (lf 1384583) (lf 1384583)) (node (lf 130304007577741) (lf 1044949472289554446) (lf 130304007577741) (lf 130304007577741)) (lf 1826911) (lf 3227993)) (node (node (lf 7674638256168252850316) (lf 102262903619642) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 103916265447603) (lf 936839992024809494) (lf 103916265447603) (lf 103916265447603)) (lf 1958091) (lf 10604290144)) (node (node (lf 1269909) (lf 117654187360342) (lf 1269909) (lf 1269909)) (node (lf 140200551866543) (lf 140751448309792) (lf 140200551866543) (lf 140200551866543)) (lf 13872496543863466164312) (lf 917511)) (node (node (lf 6641602578041397330052) (lf 7231862344203410636812) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 6107619411) (lf 1044949475108126776) (lf 6107619411) (lf 6107619411)) (lf 3260685) (lf 117658348159062)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11543642156) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046766629) (lf 1153043559793541132) (lf 7046766629) (lf 7046766629)) (node (lf 48934106587159) (lf 999913479773864006) (lf 48934106587159) (lf 48934106587159)) (lf 3244321)) (node (node (lf 9597722763) (lf 98963563315252) (lf 9597722763) (lf 9597722763)) (node (lf 131403519221903) (lf 6493992585651732906004) (lf 131403519221903) (lf 131403519221903)) (lf 193520556769312) (lf 3211625)) (node (node (lf 1253525) (lf 126458199326806) (lf 1253525) (lf 1253525)) (node (lf 66524279136309) (lf 140751448227862) (lf 66524279136309) (lf 66524279136309)) (lf 7449927727) (lf 95666572050478)) (node (node (lf 122606352326799) (lf 140754333843470) (lf 122606352326799) (lf 122606352326799)) (node (lf 127008023060679) (lf 1044949473765949476) (lf 127008023060679) (lf 127008023060679)) (lf 1007707) (lf 8926265422))) (node (node (node (lf 303109) (lf 95663954509870) (lf 303109) (lf 303109)) (node (lf 3154485291) (lf 6125039686479826386958) (lf 3154485291) (lf 3154485291)) (lf 8191327264458147414166) (lf 3277113)) (node (node (lf 1171471) (lf 917558) (lf 1171471) (lf 1171471)) (node (lf 11215841098488869093392) (lf 936849887495389204) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 128108608413863) (lf 3375481)) (node (node (lf 5972893719) (lf 15436054630) (lf 5972893719) (lf 5972893719)) (node (lf 34638710399003) (lf 140751448260634) (lf 34638710399003) (lf 34638710399003)) (lf 2023635) (lf 8926265398)) (node (node (lf 8191210140077751713934) (lf 122059750137950) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15638012103) (lf 1153030367398641702) (lf 15638012103) (lf 15638012103)) (lf 141304358887647) (lf 8926396512))) (node (node (node (lf 335879) (lf 95663954706478) (lf 335879) (lf 335879)) (node (lf 24741897609229) (lf 1153022669206519822) (lf 24741897609229) (lf 24741897609229)) (lf 14564384921) (lf 3260743)) (node (node (lf 3288473613) (lf 12482986042) (lf 3288473613) (lf 3288473613)) (node (lf 12550824099) (lf 1153040261795479572) (lf 12550824099) (lf 12550824099)) (lf 893003) (lf 3441023)) (node (node (lf 1269787) (lf 117653784674382) (lf 1269787) (lf 1269787)) (node (lf 1423205656064114732) (lf 1153022670414479392) (lf 1423205656064114732) (lf 1423205656064114732)) (lf 8523800631) (lf 14362402902)) (node (node (lf 1351717) (lf 936830095748923404) (lf 1351717) (lf 1351717)) (node (lf 1495254455082844172) (lf 972891880533196848) (lf 1495254455082844172) (lf 1495254455082844172)) (lf 3195139) (lf 14362591318))) (node (node (node (lf 1384581) (lf 1035926877187260468) (lf 1384581) (lf 1384581)) (node (lf 8707655931444491223180) (lf 1153049057485979662) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 53332690001999) (lf 3391835)) (node (node (lf 1812127763) (lf 737356) (lf 1812127763) (lf 1812127763)) (node (lf 103916265447589) (lf 6936768487716607623190) (lf 103916265447589) (lf 103916265447589)) (lf 1126030764565676202) (lf 11543814188)) (node (node (lf 1319061) (lf 117656066408534) (lf 1319061) (lf 1319061)) (node (lf 139650796044462) (lf 1153043561135718432) (lf 139650796044462) (lf 139650796044462)) (lf 141303956299993) (lf 1015813)) (node (node (lf 56628540203047) (lf 8560036924712169029644) (lf 56628540203047) (lf 56628540203047)) (node (lf 1761491) (lf 1153049060304551992) (lf 1761491) (lf 1761491)) (lf 3244303) (lf 139648580960352)))) (node (node (node (node (lf 1138823) (lf 94565516804140) (lf 1138823) (lf 1138823)) (node (lf 11342766245) (lf 6493920524759159963662) (lf 11342766245) (lf 11342766245)) (node (lf 103367511432038939215151174) (lf 1044953874765250648) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3260709)) (node (node (lf 13624270987) (lf 963869284625989684) (lf 13624270987) (lf 13624270987)) (node (lf 7010555477762724118670) (lf 6936723450620822208532) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 15906709669) (lf 3391851)) (node (node (lf 10256777027746147745798) (lf 139652339056726) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 94300641405253634983526424) (lf 936836693758312474) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 17114718439) (lf 98965106638900)) (node (node (lf 122606218076311) (lf 140754333941786) (lf 122606218076311) (lf 122606218076311)) (node (lf 8486466154191170060422) (lf 6789194543922755797030) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1711436586065756268) (lf 117656804606038))) (node (node (node (lf 1351813) (lf 11677581358) (lf 1351813) (lf 1351813)) (node (lf 3959808043) (lf 1153009475066789902) (lf 3959808043) (lf 3959808043)) (lf 9076798001593970114710) (lf 3440955)) (node (node (lf 96216999387275) (lf 117653516156982) (lf 96216999387275) (lf 96216999387275)) (node (lf 97318457409704) (lf 7010609506107596963860) (lf 97318457409704) (lf 97318457409704)) (lf 1108016365720617126) (lf 3187075)) (node (node (lf 3825475609) (lf 17046683760) (lf 3825475609) (lf 3825475609)) (node (lf 105015911276699) (lf 8560027928508030550048) (lf 105015911276699) (lf 105015911276699)) (lf 1728691) (lf 12482723847)) (node (node (lf 1297089471455625232) (lf 140754334498910) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14564335817) (lf 1153040263003439142) (lf 14564335817) (lf 14564335817)) (lf 140203773386943) (lf 126452897808486))) (node (node (node (lf 335889) (lf 963865984212058158) (lf 335889) (lf 335889)) (node (lf 33538124849165) (lf 936853185627668494) (lf 33538124849165) (lf 33538124849165)) (lf 1117012018962432152) (lf 3408207)) (node (node (lf 11879456911) (lf 136351925076026) (lf 11879456911) (lf 11879456911)) (node (lf 33538930286629) (lf 936833394954944534) (lf 33538930286629) (lf 33538930286629)) (lf 909355) (lf 95668115922990)) (node (node (lf 1270064574753816586) (lf 1144031961552699470) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 12685058221) (lf 8560145022098342395936) (lf 12685058221) (lf 12685058221)) (lf 17114800375) (lf 786437)) (node (node (lf 10773132748219717271556) (lf 936831195260567564) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 12322920488879339945998) (lf 936852088934596664) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 3514795) (lf 1294448))) (node (node (node (lf 1646737) (lf 12080218164) (lf 1646737) (lf 1646737)) (node (lf 1433647) (lf 936831195797438484) (lf 1433647) (lf 1433647)) (lf 69825364451415) (lf 3539291)) (node (node (lf 12013723795) (lf 1015884) (lf 12013723795) (lf 12013723795)) (node (lf 828761849185206420) (lf 8560081966206000955414) (lf 828761849185206420) (lf 828761849185206420)) (lf 7584194605) (lf 963864887183458348)) (node (node (lf 1220749) (lf 1144031961552781398) (lf 1220749) (lf 1220749)) (node (lf 13356277955) (lf 6936768495413189017636) (lf 13356277955) (lf 13356277955)) (lf 136905775325369) (lf 17046683653)) (node (node (lf 783718705347707014) (lf 936849886958518284) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14430134419) (lf 972891881338503228) (lf 14430134419) (lf 14430134419)) (lf 3227925) (lf 9371729710346070769708))))) (node (node (node (node (node (lf 155655) (lf 102266124582956) (lf 155655) (lf 155655)) (node (lf 1384489) (lf 936853185493450764) (lf 1384489) (lf 1384489)) (node (lf 1728661) (lf 1153030369009254462) (lf 1728661) (lf 1728661)) (lf 3211543)) (node (node (lf 1138699) (lf 126455917625396) (lf 1138699) (lf 1138699)) (node (lf 34637904994319) (lf 6125039689778361270292) (lf 34637904994319) (lf 34637904994319)) (lf 14967029918) (lf 3490145)) (node (node (lf 1243006692703223812) (lf 15435874382) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 31339772698647) (lf 8560136009401529499670) (lf 31339772698647) (lf 31339772698647)) (lf 1957999) (lf 94566926483500)) (node (node (lf 88521357615247) (lf 139646433362010) (lf 88521357615247) (lf 88521357615247)) (node (lf 1459205866317692932) (lf 8560118002699601379364) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 1153058410315186392) (lf 8926396492))) (node (node (node (lf 1597579) (lf 98967723868206) (lf 1597579) (lf 1597579)) (node (lf 12416524453) (lf 6493929531958414721038) (lf 12416524453) (lf 12416524453)) (lf 122610110881943) (lf 3211569)) (node (node (lf 42334217707533) (lf 12482723894) (lf 42334217707533) (lf 42334217707533)) (node (lf 8781505959233624260750) (lf 7010555462912068419604) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 15570862244) (lf 3441009)) (node (node (lf 963853893275631750) (lf 17046683738) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101716906541208) (lf 1153018271965249562) (lf 101716906541208) (lf 101716906541208)) (lf 1657386792662171696) (lf 98965106819124)) (node (node (lf 122606218043535) (lf 114361021259824) (lf 122606218043535) (lf 122606218043535)) (node (lf 5973286983) (lf 936849888703348774) (lf 5973286983) (lf 5973286983)) (lf 14093884496544902529118) (lf 1144031962157006934))) (node (node (node (lf 581639) (lf 11677859886) (lf 581639) (lf 581639)) (node (lf 11745452195) (lf 8560036925811680657422) (lf 11745452195) (lf 11745452195)) (lf 66526963769369) (lf 3350935)) (node (node (lf 783705509597364358) (lf 7516930102) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1466419) (lf 1153025968144105492) (lf 1466419) (lf 1466419)) (lf 13282196222757367775272) (lf 3441021)) (node (node (lf 12416393367) (lf 1117010363385823308) (lf 12416393367) (lf 12416393367)) (node (lf 9224227823600260169882) (lf 6789194540624220913696) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 2023543) (lf 1089612)) (node (node (lf 2617548835) (lf 5534689831825006821388) (lf 2617548835) (lf 2617548835)) (node (lf 6107553867) (lf 936849889374437424) (lf 6107553867) (lf 6107553867)) (lf 9408965512754617893054) (lf 11544018988))) (node (node (node (lf 79791760605869320014184452) (lf 95665833852974) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318390243469) (lf 936857583674245134) (lf 97318390243469) (lf 97318390243469)) (lf 12765696389844702937114) (lf 3424599)) (node (node (lf 11879587985) (lf 963872582355566650) (lf 11879587985) (lf 11879587985)) (node (lf 93091568025198314593337380) (lf 7969714098252183502870) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 2056429) (lf 10604290124)) (node (node (lf 837756402512576650) (lf 7516979278) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 69823216705583) (lf 972891879459455008) (lf 69823216705583) (lf 69823216705583)) (lf 16577781975) (lf 15436144742)) (node (node (lf 99517413531813) (lf 936836692818788364) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027391120) (lf 1153025970560024632) (lf 14027391120) (lf 14027391120)) (lf 3293449) (lf 10603987022)))) (node (node (node (node (lf 286731) (lf 117659287601196) (lf 286731) (lf 286731)) (node (lf 7046766631) (lf 999913475881549836) (lf 7046766631) (lf 7046766631)) (node (lf 1613973) (lf 1153049060707205182) (lf 1613973) (lf 1613973)) (lf 3277083)) (node (node (lf 5033271307) (lf 139650057355316) (lf 5033271307) (lf 5033271307)) (node (lf 97318524510351) (lf 936836693355659284) (lf 97318524510351) (lf 97318524510351)) (lf 193520556818520) (lf 3457383)) (node (node (lf 12147925139) (lf 17046683726) (lf 12147925139) (lf 12147925139)) (node (lf 93696104703966975552176150) (lf 972891878788366358) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 7584210991) (lf 95666437718062)) (node (node (lf 105014166282391) (lf 1144050653250683000) (lf 105014166282391) (lf 105014166282391)) (node (lf 1630279) (lf 1153025969217847332) (lf 1630279) (lf 1630279)) (lf 1153058409375531192) (lf 139647037456460))) (node (node (node (lf 7158066364012550996100) (lf 95662746550318) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637881001) (lf 6493947546356924235790) (lf 15637881001) (lf 15637881001)) (lf 122609976533143) (lf 3522871)) (node (node (lf 11610988683) (lf 737334) (lf 11610988683) (lf 11610988683)) (node (lf 62125695688721) (lf 8560081965106489327636) (lf 62125695688721) (lf 62125695688721)) (lf 108203214782563297027211302) (lf 3424627)) (node (node (lf 1677910037) (lf 1015904) (lf 1677910037) (lf 1677910037)) (node (lf 136351858360472) (lf 8560145018799807512602) (lf 136351858360472) (lf 136351858360472)) (lf 974931) (lf 1105974)) (node (node (lf 8191075032088930599054) (lf 140749837197368) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13490512069) (lf 936853187238281254) (lf 13490512069) (lf 13490512069)) (lf 115457101795695841518534718) (lf 9060614234))) (node (node (node (lf 1630343) (lf 95663954690094) (lf 1630343) (lf 1630343)) (node (lf 12550758539) (lf 1153018271159943182) (lf 12550758539) (lf 12550758539)) (lf 12691900407449987383320) (lf 3260741)) (node (node (lf 2214731791) (lf 12482871354) (lf 2214731791) (lf 2214731791)) (node (lf 12550840499) (lf 1044949472692207636) (lf 12550840499) (lf 12550840499)) (lf 1117020816129196200) (lf 3359103)) (node (node (lf 14563942553) (lf 8322285644) (lf 14563942553) (lf 14563942553)) (node (lf 68723570860077) (lf 1153018272367902752) (lf 68723570860077) (lf 68723570860077)) (lf 8121147447) (lf 1105998)) (node (node (lf 12013854883) (lf 6493920523659648335884) (lf 12013854883) (lf 12013854883)) (node (lf 1495237412451287052) (lf 1153025970023153712) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 2105598) (lf 12483543098))) (node (node (node (lf 1646727) (lf 98961281433652) (lf 1646727) (lf 1646727)) (node (lf 103915460010125) (lf 140751448162318) (lf 103915460010125) (lf 103915460010125)) (lf 53332690034775) (lf 3277145)) (node (node (lf 1204243) (lf 102262903668794) (lf 1204243) (lf 1204243)) (node (lf 101716973740197) (lf 8560036930209727168534) (lf 101716973740197) (lf 101716973740197)) (lf 1958059) (lf 126454441500774)) (node (node (lf 1269901) (lf 1035945568885227606) (lf 1269901) (lf 1269901)) (node (lf 140200551866527) (lf 8560262115688654241824) (lf 140200551866527) (lf 140200551866527)) (lf 13872496543863466164280) (lf 1106032)) (node (node (lf 1368103) (lf 936838891842076684) (lf 1368103) (lf 1368103)) (node (lf 5839151123) (lf 140751448506424) (lf 5839151123) (lf 5839151123)) (lf 3293453) (lf 1144031963700510806)))) (node (node (node (node (lf 1138821) (lf 136350985551916) (lf 1138821) (lf 1138821)) (node (lf 3825606697) (lf 1153049057351761932) (lf 3825606697) (lf 3825606697)) (node (lf 52232775720983) (lf 1044949476047650886) (lf 52232775720983) (lf 52232775720983)) (lf 3277089)) (node (node (lf 11476770955) (lf 98964368638004) (lf 11476770955) (lf 11476770955)) (node (lf 105015105872015) (lf 936838892378947604) (lf 105015105872015) (lf 105015105872015)) (lf 843875) (lf 3260777)) (node (node (lf 1482901) (lf 14362214486) (lf 1482901) (lf 1482901)) (node (lf 66524279136297) (lf 8560262110191096102934) (lf 66524279136297) (lf 66524279136297)) (lf 8523735119) (lf 1035923580867362862)) (node (node (lf 122608365609119) (lf 1130491477332590612) (lf 122608365609119) (lf 122608365609119)) (node (lf 127008023044291) (lf 140751448342564) (lf 127008023044291) (lf 127008023044291)) (lf 1007675) (lf 136348368306254))) (node (node (node (lf 565253) (lf 95665833558062) (lf 565253) (lf 565253)) (node (lf 3959791659) (lf 6493974567954688507918) (lf 3959791659) (lf 3959791659)) (lf 9076798002144061571222) (lf 3309881)) (node (node (lf 9961448974183116652550) (lf 16643981366) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 97318524526761) (lf 7969822183543728963604) (lf 97318524526761) (lf 97318524526761)) (lf 135805189808295) (lf 3408249)) (node (node (lf 2214797333) (lf 139653412798566) (lf 2214797333) (lf 2214797333)) (node (lf 94905178124558541550665770) (lf 1153049058291286042) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 2023603) (lf 8926396470)) (node (node (lf 1318945) (lf 17181573219) (lf 1318945) (lf 1318945)) (node (lf 14027399365) (lf 999913477626380326) (lf 14027399365) (lf 14027399365)) (lf 141304358887615) (lf 136347495694343))) (node (node (node (lf 598023) (lf 1035923578652573742) (lf 598023) (lf 598023)) (node (lf 33538393350181) (lf 936852086116024334) (lf 33538393350181) (lf 33538393350181)) (lf 136903762043033) (lf 3375437)) (node (node (lf 3288604689) (lf 12483035194) (lf 3288604689) (lf 3288604689)) (node (lf 12550824083) (lf 8560289130689348747284) (lf 12550824083) (lf 12550824083)) (lf 892971) (lf 3473791)) (node (node (lf 50031738707987) (lf 117654187327566) (lf 50031738707987) (lf 50031738707987)) (node (lf 103916399665325) (lf 936852087323983904) (lf 103916399665325) (lf 103916399665325)) (lf 7986798679) (lf 1089626)) (node (node (lf 29140078338083) (lf 8559955859918876213260) (lf 29140078338083) (lf 29140078338083)) (node (lf 52232104501263) (lf 999913478297468976) (lf 52232104501263) (lf 52232104501263)) (lf 3227907) (lf 1294426))) (node (node (node (lf 1646725) (lf 98963563135028) (lf 1646725) (lf 1646725)) (node (lf 8707709976289488486540) (lf 5903633724897170210836) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 69825498701911) (lf 3440987)) (node (node (lf 5570256915) (lf 786508) (lf 5570256915) (lf 5570256915)) (node (lf 103916265447573) (lf 7231916392896497319958) (lf 103916265447573) (lf 103916265447573)) (lf 1941613) (lf 11543085063)) (node (node (lf 12684894349) (lf 1144031961552732246) (lf 12684894349) (lf 12684894349)) (node (lf 139650796044446) (lf 1153049058693939232) (lf 139650796044446) (lf 139650796044446)) (lf 141303956299961) (lf 1089660)) (node (node (lf 88858040197222780681601030) (lf 936845488911941644) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1728707) (lf 936853188714676284) (lf 1728707) (lf 1728707)) (lf 3260687) (lf 783720896786710572)))) (node (node (node (node (lf 1204359) (lf 1116987273641558060) (lf 1204359) (lf 1204359)) (node (lf 11879653543) (lf 936830095883141134) (lf 11879653543) (lf 11879653543)) (node (lf 103367511432038939215151126) (lf 140751985573976) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3309861)) (node (node (lf 11476885643) (lf 98962489688116) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959783715651750) (lf 936839991890591764) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15637979301) (lf 3457387)) (node (node (lf 118208171548823) (lf 786522) (lf 118208171548823) (lf 118208171548823)) (node (lf 11511308765289750265880) (lf 8560009910810986151962) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 16040911023) (lf 12080021509)) (node (node (lf 105014032031887) (lf 140754333990944) (lf 105014032031887) (lf 105014032031887)) (node (lf 1035945575462789254) (lf 6936768496512700645414) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 14020088513050675347516) (lf 117656670437462))) (node (node (node (lf 1613957) (lf 117659421818926) (lf 1613957) (lf 1613957)) (node (lf 11745468587) (lf 6493992582353198022670) (lf 11745468587) (lf 11745468587)) (lf 1777753) (lf 3473723)) (node (node (lf 96217938927759) (lf 6040436790) (lf 96217938927759) (lf 96217938927759)) (node (lf 797232803100295312) (lf 936852086518677524) (lf 797232803100295312) (lf 797232803100295312)) (lf 1908841) (lf 3219847)) (node (node (lf 5972959257) (lf 16644014200) (lf 5972959257) (lf 5972959257)) (node (lf 9224227824150620029098) (lf 7231871362397781671968) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 137455463973042) (lf 12483354682)) (node (node (lf 1297089471455625232) (lf 5903597691702104670220) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 15638077641) (lf 1153043561538371622) (lf 15638077641) (lf 15638077641)) (lf 9445881521099734106334) (lf 1117019159478976519))) (node (node (node (lf 598033) (lf 963865986091106350) (lf 598033) (lf 598033)) (node (lf 97318390292645) (lf 8560145012202737745934) (lf 97318390292645) (lf 97318390292645)) (lf 52232909905947) (lf 3440975)) (node (node (lf 14026940559) (lf 12483264570) (lf 14026940559) (lf 14026940559)) (node (lf 33538930286613) (lf 6125039690877872898070) (lf 33538930286613) (lf 33538930286613)) (lf 811083) (lf 10604306486)) (node (node (lf 10671579275) (lf 6443188302) (lf 10671579275) (lf 10671579275)) (node (lf 103916332548268) (lf 1153025968949411872) (lf 103916332548268) (lf 103916332548268)) (lf 16712130791) (lf 1089632)) (node (node (lf 10773132750418941878276) (lf 8559964867118130970636) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 100949364644899552838074382) (lf 8560136028093227171896) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 3383707) (lf 16644292728))) (node (node (node (lf 1384601) (lf 12080234548) (lf 1384601) (lf 1384601)) (node (lf 26941189349415) (lf 7969669061156398088212) (lf 26941189349415) (lf 26941189349415)) (lf 69825364451407) (lf 3318163)) (node (node (lf 14161207443) (lf 17046683724) (lf 14161207443) (lf 14161207443)) (node (lf 846776247694688404) (lf 936849887629606934) (lf 846776247694688404) (lf 846776247694688404)) (lf 8389501005) (lf 94566926204972)) (node (node (lf 1548437) (lf 1144031961552912470) (lf 1548437) (lf 1548437)) (node (lf 13624713411) (lf 936845490522554404) (lf 13624713411) (lf 13624713411)) (lf 141303956185305) (lf 17046741118)) (node (node (lf 8486285992611741450374) (lf 8560117989505461846028) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1777875) (lf 999913479102775356) (lf 1777875) (lf 1777875)) (lf 3277077) (lf 98967589650476))))) (node (node (node (node (node (lf 286727) (lf 9371783753541599313964) (lf 286727) (lf 286727)) (node (lf 2751782949) (lf 936856484028383244) (lf 2751782949) (lf 2751782949)) (node (lf 1777861) (lf 140751448555582) (lf 1777861) (lf 1777861)) (lf 3277079)) (node (node (lf 1006739467) (lf 12080513076) (lf 1006739467) (lf 1006739467)) (node (lf 34637770743823) (lf 6493974571253223391252) (lf 34637770743823) (lf 34637770743823)) (lf 139652943757470) (lf 3514795)) (node (node (lf 10182836929063844724740) (lf 917582) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638307581975) (lf 936853186164539414) (lf 34638307581975) (lf 34638307581975)) (lf 7584211047) (lf 11678031918)) (node (node (lf 105014166282395) (lf 136347764326490) (lf 105014166282395) (lf 105014166282395)) (node (lf 13490495683) (lf 936852087592419364) (lf 13490495683) (lf 13490495683)) (lf 1153058410315186360) (lf 9060614220))) (node (node (node (lf 1335443) (lf 810743595673223214) (lf 1335443) (lf 1335443)) (node (lf 15637749925) (lf 936831195394785294) (lf 15637749925) (lf 15637749925)) (lf 119311441649815) (lf 3260721)) (node (node (lf 9887652990688889487364) (lf 622646) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1450033) (lf 7231916391796985692180) (lf 1450033) (lf 1450033)) (lf 15839297700) (lf 3457393)) (node (node (lf 963857191877664902) (lf 15435874400) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 136351858458792) (lf 936849887898042394) (lf 136351858458792) (lf 136351858458792)) (lf 974965) (lf 1116991672560844852)) (node (node (lf 122608365592727) (lf 114361021456432) (lf 122608365592727) (lf 122608365592727)) (node (lf 7047028807) (lf 8560118003799113007142) (lf 7047028807) (lf 7047028807)) (lf 14093884496544902529086) (lf 8926265434))) (node (node (node (lf 1171591) (lf 136351119769646) (lf 1171591) (lf 1171591)) (node (lf 12550791339) (lf 1153012773601722382) (lf 12550791339) (lf 12550791339)) (lf 12691792317210438467608) (lf 3547567)) (node (node (lf 783713206178758790) (lf 8322236470) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3691421747) (lf 936856484565254164) (lf 3691421747) (lf 3691421747)) (lf 16712016103) (lf 3473789)) (node (node (lf 14563877015) (lf 117656066375756) (lf 14563877015) (lf 14563877015)) (node (lf 1548349) (lf 7231916398394055458848) (lf 1548349) (lf 1548349)) (lf 8523817079) (lf 622599)) (node (node (lf 11208532131) (lf 5903624713299868942348) (lf 11208532131) (lf 11208532131)) (node (lf 13624688778) (lf 8560118009296671146032) (lf 13624688778) (lf 13624688778)) (lf 17249059064) (lf 11678236718))) (node (node (node (lf 1187975) (lf 1035923578652721198) (lf 1187975) (lf 1187975)) (node (lf 130304007577765) (lf 1153030365788028942) (lf 130304007577765) (lf 130304007577765)) (lf 12765696388194831515674) (lf 3490135)) (node (node (lf 14027071633) (lf 963872583160873018) (lf 14027071633) (lf 14027071633)) (node (lf 93091568025198314593337364) (lf 8560009908611962896406) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1941707) (lf 10604290126)) (node (node (lf 1319067) (lf 8322285646) (lf 1319067) (lf 1319067)) (node (lf 69823216672815) (lf 999913477223727136) (lf 69823216672815) (lf 69823216672815)) (lf 2039929) (lf 917509)) (node (node (lf 11611218085) (lf 8560009903114404757516) (lf 11611218085) (lf 11611218085)) (node (lf 14027391120) (lf 936856486981173304) (lf 14027391120) (lf 14027391120)) (lf 3195149) (lf 139648580960334)))) (node (node (node (node (lf 548875) (lf 11543461932) (lf 548875) (lf 548875)) (node (lf 3288670245) (lf 1044949472155336716) (lf 3288670245) (lf 3288670245)) (node (lf 118761350267028) (lf 972891881875374148) (lf 118761350267028) (lf 118761350267028)) (lf 3178785)) (node (node (lf 1812062219) (lf 963869282075770932) (lf 1812062219) (lf 1812062219)) (node (lf 97318524477583) (lf 8560009907512451268628) (lf 97318524477583) (lf 97318524477583)) (lf 193520556818464) (lf 3506535)) (node (node (lf 1220755) (lf 14362034262) (lf 1220755) (lf 1220755)) (node (lf 93696104730988573316399126) (lf 999913476552638486) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 8523735143) (lf 95666571952174)) (node (node (lf 122606352326807) (lf 140754333827084) (lf 122606352326807) (lf 122606352326807)) (node (lf 56630687948871) (lf 936856485638996004) (lf 56630687948871) (lf 56630687948871)) (lf 1024123) (lf 117656670355534))) (node (node (node (lf 106501) (lf 963865983540707374) (lf 106501) (lf 106501)) (node (lf 8560118009301034123428) (lf 936833394418073614) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 135804116066455) (lf 3178809)) (node (node (lf 11611021453) (lf 786486) (lf 11611021453) (lf 11611021453)) (node (lf 62125695672361) (lf 1153018271562596372) (lf 62125695672361) (lf 62125695672361)) (lf 131407277777063) (lf 3506547)) (node (node (lf 2214797335) (lf 17046683744) (lf 2214797335) (lf 2214797335)) (node (lf 1116994424494424216) (lf 972891879056801818) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 811091) (lf 8926101558)) (node (node (lf 8191210140627843104918) (lf 140754334187576) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14027399367) (lf 8560145025396877279270) (lf 14027399367) (lf 14027399367)) (lf 141304358953183) (lf 136348368306266))) (node (node (node (lf 139271) (lf 963865983540903982) (lf 139271) (lf 139271)) (node (lf 1417261) (lf 936849887092736014) (lf 1417261) (lf 1417261)) (lf 14564384969) (lf 3293509)) (node (node (lf 3288473615) (lf 12482887738) (lf 3288473615) (lf 3288473615)) (node (lf 12148170915) (lf 140751448211476) (lf 12148170915) (lf 12148170915)) (lf 909421) (lf 3383707)) (node (node (lf 14564139161) (lf 139646433361996) (lf 14564139161) (lf 14564139161)) (node (lf 68723570810925) (lf 936849888300695584) (lf 68723570810925) (lf 68723570810925)) (lf 8523800679) (lf 14362386518)) (node (node (lf 12013887651) (lf 6789068428839538032652) (lf 12013887651) (lf 12013887651)) (node (lf 12249124496039062568972) (lf 936856486444302384) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 17249059064) (lf 1294412))) (node (node (node (lf 1187973) (lf 963869282075590708) (lf 1187973) (lf 1187973)) (node (lf 6936768500368374268044) (lf 1153040261392826382) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 53332690034767) (lf 3342681)) (node (node (lf 1543675923) (lf 639052) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740181) (lf 1153012774138593302) (lf 101716973740181) (lf 101716973740181)) (lf 2056395) (lf 10604290160)) (node (node (lf 1548443) (lf 117655261102166) (lf 1548443) (lf 1548443)) (node (lf 140200551768223) (lf 1153040262600785952) (lf 140200551768223) (lf 140200551768223)) (lf 13872496543863466033208) (lf 16644087928)) (node (node (lf 30239724199971) (lf 1153011673955860492) (lf 30239724199971) (lf 30239724199971)) (node (lf 6107586627) (lf 1153040264211398712) (lf 6107586627) (lf 6107586627)) (lf 3162383) (lf 10603987034)))) (node (node (node (node (lf 1204357) (lf 11543740460) (lf 1204357) (lf 1204357)) (node (lf 7046832169) (lf 5903624714399380570126) (lf 7046832169) (lf 7046832169)) (node (lf 48934106488855) (lf 140751448621126) (lf 48934106488855) (lf 48934106488855)) (lf 3195173)) (node (node (lf 13624254603) (lf 963869282344288308) (lf 13624254603) (lf 13624254603)) (node (lf 131403384938639) (lf 8560027921910960783380) (lf 131403384938639) (lf 131403384938639)) (lf 811075) (lf 3309929)) (node (node (lf 1237015) (lf 136353804124246) (lf 1237015) (lf 1237015)) (node (lf 66524279136281) (lf 1153043560464629782) (lf 66524279136281) (lf 66524279136281)) (lf 8523735087) (lf 95666572230702)) (node (node (lf 87421577519247) (lf 1130531059751780372) (lf 87421577519247) (lf 87421577519247)) (node (lf 963880284776317062) (lf 1153043561404153892) (lf 963880284776317062) (lf 963880284776317062)) (lf 2089211) (lf 136347495546887))) (node (node (node (lf 1155205) (lf 102266258800686) (lf 1155205) (lf 1155205)) (node (lf 3020251147) (lf 936836692953006094) (lf 3020251147) (lf 3020251147)) (lf 9076770979996205891734) (lf 3359035)) (node (node (lf 9961593089371192508422) (lf 1015862) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 97318524526737) (lf 8560117993903508357140) (lf 97318524526737) (lf 97318524526737)) (lf 1108016365787996358) (lf 3424633)) (node (node (lf 3825410069) (lf 16643981424) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124557991190806554) (lf 6125057710773940551712) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 2056403) (lf 136347495350279)) (node (node (lf 158331889188880) (lf 17181573243) (lf 158331889188880) (lf 158331889188880)) (node (lf 14564270277) (lf 1044949473900167206) (lf 14564270277) (lf 14564270277)) (lf 141304358756543) (lf 8926494816))) (node (node (node (lf 335877) (lf 95665833754670) (lf 335877) (lf 335877)) (node (lf 26941055082509) (lf 8560136005003482988558) (lf 26941055082509) (lf 26941055082509)) (lf 16711885001) (lf 3457357)) (node (node (lf 9731956877) (lf 126456320278586) (lf 9731956877) (lf 9731956877)) (node (lf 837768498751226002) (lf 1153043560330412052) (lf 837768498751226002) (lf 837768498751226002)) (lf 909411) (lf 3506559)) (node (node (lf 50031738707979) (lf 117655261069390) (lf 50031738707979) (lf 50031738707979)) (node (lf 12685107381) (lf 8560136014899087638560) (lf 12685107381) (lf 12685107381)) (lf 7986798647) (lf 737287)) (node (node (lf 88253503491431971867082756) (lf 1153002877862707212) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12322920488879339946054) (lf 1044949474571255856) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 3260675) (lf 1294432))) (node (node (node (lf 1253521) (lf 102266661453876) (lf 1253521) (lf 1253521)) (node (lf 8707709974640019669132) (lf 6493929535256949604372) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 69825498701903) (lf 3473755)) (node (node (lf 10134659219) (lf 917580) (lf 10134659219) (lf 10134659219)) (node (lf 846777897163571364) (lf 936845489583030294) (lf 846777897163571364) (lf 846777897163571364)) (lf 8389533805) (lf 11543830572)) (node (node (lf 1319053) (lf 117655261151318) (lf 1319053) (lf 1319053)) (node (lf 139650795946142) (lf 936839992964333604) (lf 139650795946142) (lf 139650795946142)) (lf 136905775456473) (lf 1015815)) (node (node (lf 96218610196643) (lf 1153018271025725452) (lf 96218610196643) (lf 96218610196643)) (node (lf 1728659) (lf 936856487249608764) (lf 1728659) (lf 1728659)) (lf 3178773) (lf 6862972516317008347180)))) (node (node (node (node (lf 1335431) (lf 94566322110508) (lf 1335431) (lf 1335431)) (node (lf 12416524455) (lf 8559955861018387841038) (lf 12416524455) (lf 12416524455)) (node (lf 103367511432038389123694614) (lf 140752388227166) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3162407)) (node (node (lf 13624369291) (lf 98964368736308) (lf 13624369291) (lf 13624369291)) (node (lf 8781442908838841073806) (lf 8560036929110215540756) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 15906414757) (lf 3285391)) (node (node (lf 118208171532435) (lf 917594) (lf 118208171532435) (lf 118208171532435)) (node (lf 11511308765289616048152) (lf 1153009475872096282) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 17114718383) (lf 12080685108)) (node (node (lf 122606218076303) (lf 114360215953444) (lf 122606218076303) (lf 122606218076303)) (node (lf 1035945575395639430) (lf 936845490656772134) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1711436586065756220) (lf 117656804786262))) (node (node (node (lf 122887) (lf 11677679662) (lf 122887) (lf 122887)) (node (lf 11611234467) (lf 936838891976294414) (lf 11611234467) (lf 11611234467)) (lf 53332287348809) (lf 3522875)) (node (node (lf 96217938911371) (lf 117653784674358) (lf 96217938911371) (lf 96217938911371)) (node (lf 97318457409680) (lf 8560136008302017871892) (lf 97318457409680) (lf 97318457409680)) (lf 66528037642343) (lf 3375485)) (node (node (lf 5973155865) (lf 139654620758136) (lf 5973155865) (lf 5973155865)) (node (lf 9224227824150620029082) (lf 7305658338692754096160) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 8389599349) (lf 102263507779642)) (node (node (lf 10805829785) (lf 6493893502061884063756) (lf 10805829785) (lf 10805829785)) (node (lf 15638143177) (lf 1153049059096592422) (lf 15638143177) (lf 15638143177)) (lf 9445881521099734106302) (lf 8926494832))) (node (node (node (lf 335897) (lf 95663954804782) (lf 335897) (lf 335897)) (node (lf 103915728511147) (lf 1153025967741452302) (lf 103915728511147) (lf 103915728511147)) (lf 50033349713947) (lf 3457359)) (node (node (lf 10805715085) (lf 139650460008506) (lf 10805715085) (lf 10805715085)) (node (lf 31339638464533) (lf 6493974572352735019030) (lf 31339638464533) (lf 31339638464533)) (lf 614443) (lf 1294341)) (node (node (lf 12550660251) (lf 7516930126) (lf 12550660251) (lf 12550660251)) (node (lf 1564735) (lf 936856485370560544) (lf 1564735) (lf 1564735)) (lf 16712130775) (lf 786439)) (node (node (lf 99517413499043) (lf 936833394283855884) (lf 99517413499043) (lf 99517413499043)) (node (lf 1712328) (lf 1153024871048380472) (lf 1712328) (lf 1712328)) (lf 3211529) (lf 1294460))) (node (node (node (lf 1646745) (lf 117659824472116) (lf 1646745) (lf 1646745)) (node (lf 26941189349391) (lf 8559964871516177481748) (lf 26941189349391) (lf 26941189349391)) (lf 69825364418639) (lf 3375457)) (node (node (lf 12013756563) (lf 14362001486) (lf 12013756563) (lf 12013756563)) (node (lf 846777897163456660) (lf 8560117995003019984918) (lf 846777897163456660) (lf 846777897163456660)) (lf 8389500973) (lf 94566926254124)) (node (node (lf 1548429) (lf 7516979290) (lf 1548429) (lf 1548429)) (node (lf 14161600707) (lf 8560081973902582349860) (lf 14161600707) (lf 14161600707)) (lf 141303956185273) (lf 17046683655)) (node (node (lf 1035920284480454790) (lf 1153022669072302092) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14564352197) (lf 1044949475376562236) (lf 14564352197) (lf 14564352197)) (lf 3293461) (lf 837764092583657516))))))
set_option maxRecDepth 524288 in
private def p20295 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1aec30f45318d5e14c2032c5e500c9175e2ef80648027175c00945d58baa004a2e9c5d300250cd62ca8334866f165419b459b8b1e166a2d0c58f0b4130a62c78c288b5b16442d644658b261192234c59308d111862c9846088cf164c2334cd580923352615c5991855331e2cc8cc6995f147c6574ca98b2e32a2642c04b190931b610d8c6c98d301346344ca78092329a649c5151925318e2cc8c6298bb088462e41fb809607ea0fec04b03f907fe02581fe8407012c101439b809a0e6a1cfc04d073d0e660268398872f01341cb439d809a0e722e0c5970b8116fe2cb85be8b87165c2e145bd8b2e16f22e2c5970b8908060258200868b16641a240c5808e0312063c047018d048e0248122824b01240924129809204a2093c049024d030602380c08187011c06140b1806e02c2090c049024107ae01d81ea867b166419e433f8b320cfa1a0c59906810d0e2cc8342986b163c61a4ce98b1e33a24c4c58f131127be12c825513dd33c606a8b4e99df026c2794ced92722124154881699d70934125853d07f20fec0164ce98b2616544754cdf8946161c1128cde9313164c2c8898899cf01342194ce587820f6a52fca5f05062ec2671c55f08a21622670c3f3081d337e2c28587029e0c9265fc4030a791b0665f86c08b3b163c2ce459f8b1e167a618c23b1861197e354865e99bb11ec2d24cdb85ae14f266cc59504760d8419a463d807200ec166835705f9188e311863c92eb25d40324ccf8cfe1232345c68b0d7219724d4c451086126864d489a104ae263a650c4711941178635885e100c91b0e0a28082889706ec667844a8c071aec30146ab8d861aac2984cd799ae20141a587fc99af0d341a788768bc7178c032497b8506105c38845f98d7a17e24bac5e70bbd25ae30981bc92d303bc08d495b9376165c4b5895592aa11b4237847112b525564aa896908f225ea4aac47b08fa25524b5c59712ea260c4aec95d08fe25aa4bac59712a6258e4ba847312c5254e23a847712a533560a3812099a71b4c315c6b90c551ab635c86ad0a6119ae358866a99a3183c2f7c6bb0bdd333e33586b10c25333666688dc8bcf1af42f34ccd86c622da2f1c5e3020a1a7c2fe4c6b889a0194635866c8c3300fc0178087019602d40ed85f30d621862665c14f0105332607381c300fe0f92663c15f18570d646154c9f8b2e147c64f4c3f8b2e158428d85be8d0b16541b186848ce3123c61f8670995b03940e1469b995a16fa332c6b90cc9138628584e10d360f5a330c6870cc118fe323863e8d1b1aa43464c7989c231e431e4c778b2a0d8c63b4cc58c6e1afa661c3eb08da1182660c081058532fe36186808cb31afc367865898ff125463f450f8a9e143c2d24cbd871e12aa65dc229065d32e61dc8082996f0564307860b8d76182a65ac615196731ac0324cb18c2618c635886308d371a6c361865a8c6b19f431a441d87d61072657c59906d6170a656c535067932ae28485a48d3b1a742704ca98ac616f22ecc5d90d8132262c983c309fa32222eec24709e5118e2c9867308c619c42d285dd0a4e1afc2cd4c958d9e19c2231c59308ca118c26c8c948b5716442d546cd8d02123a342c5530b5119ce2c786cd0da217742ec86bf0ce632a22edc5db0d0932a6232846309a614ac2cd4ca781f204a2652c3590575328627f8ca10b4931ce1fa83f700590afe2cc836d0b890aee15f8079057510e62cc836d18e507de0fb82a4886710e429984328b4f145c2c8855306ce169a651c5910a9e143c2d344ad892a12b2650cc6f0b41327e1b585be8d33177434c84e08cf3176c33c4c9d89fa326e23e85911932166c35f85dd0ce21b3461c4c9988fa0f1428a85910a4e14ac2d283e308c1325e361867287c70f8c3394c958a5a1692649c55108fe169232bc6a90cad32462918c8f8d821b0c3514c8d984e1a82645c3c30b22322636885d90ce61b342ee86bf0b3614ac2304c878b22169a642c1cd0405320e12382a098df31bc3664c818d721a2a194c32909c131fe1c784ac98fb03841604c7b89c219dc63cc6a90d3931de165833498eb135426f852504fe0f6a2d2c5910b49195623083d10ce21b3c32a4c7382be0d12638c67118df1b3c35f46238d52188a636c04b03f614746234c6b8d3e178a634c37b0731319e2fc86bd0c21319606881b680af016c02b8089014d318e166833c98c314d429d8430968b31845a282191695318610a821716a1317e5b283ab16d1317625983b318a1316e10e821b04e12d7e5b483a916bd2cde59b8b43040e2cea59bc20d04262cda62cc209042e2d0a628c04b18a1315e025821f010531561b8851f06e9314e10a831898a307fc015839a989f0ebc1f24c4d8b2e158429e4c4b865a01fc26646178d7a185a621c04b1885311e10d8c469893052c0e14c478096071c0ff4c4596d215fc5b54c4383fe006404146378d9e18da620c5910596154c19b8c330b4d30fe367867e87c7176436843df87be01ec1f14c3d87820f4261dc1af052206b261cc5910a2a0f142d2852d08c130de613867e986b150c27f834f0b3930ce36886398d8618e2618c2c9066930be1dc84cc985b164433886730bba176435f86d10b36133c2d24c2b84820d02194c6c30d350c9e194807d064d30a629f84fd0b39309e36786cc984b11cc1e0838f07ad308e03b807d0585) (ReplayFast.packedGroup 6 0x16121d7c04514ce122c5368a71075e36c42168029024a01dc6274447808a299c027805100aa0494208842d084e06dc5388a6f0c26122c33584469c37071c0f5441b87d6106a70cc2d304960cf270bc4bb1a2e12da70ac4a7044e1282709c049008e06ca708c553190d383e2b28e0d87e614f267ec55107d61362612ccfd1849382e69085a49c130fac63846af892a1aba703c31317dd31c62cd8c710d9d344e2a584410b36344c2b54687892a12fc2b686870d5d38163638e038cde148266ec55119b925ae2f0896a9c03140c13a4dab897a1482121c23f048636aa6ffc63f0db2321a312c0d30566029c2f386249bfb321c26d83349bf7159425b4df9871e324c23f86d51bef197c1eb4df58d9e37ce33c86c90b4137c628484f90a4137be11a83349a5f14ec6f18d2f068509c60f4850304e137b66138c869bd7142423886a90b490436168810d05f1355e2a1834b0b3932362818d568d233234290462d8d2218b41874de98aee14f26f3c1450af603f609280fb81fa03ec29e4de581de041a6f1c2d304960d0a6f0c1071bbf0c646eec6350bfd376e28184a28657051410f832a9bb3180c08c4dd781a200bc02080ef0bc537560a580d91971374e1de83e69b770efc6dd4dd18a3617126e7c4cd1b9b01f422d4dcb8b0a0cb26e4c0e907cd371e03b845a9b8b038c1f24d7f80fa35fa1d9c3b30739370e28f836f0b851916322860090b3053422d484f909e11b42398850909f2164237884e992313dc6484dc1874e17826dfc08105810ffe1ff853c9b6b04b407781050be602da6cfc0d71b3d17ce2fd85f281ff03fc29e469581de04122f6c0ef0d29075e10d81fa80bb018402e806303ae18742ff85ed0017041c00580a6801b018402e800d002236d26dec427024936ee2c184cc9b73160c1954db78bd2029a6dac0a71b0204126d9c0f1020936c621683968d2b1a546d7c6051b5b17e408245f18bce17c26c5c1071b16046a6d5c2d1005936a604380b89b4f017403182590565030e04980d7018530ce6438c3306693246648859a9b4b03946244cb9807a32e26d1ccd71116368640b834911b9367e04980b09a6b11ec69a441b8a961104236841a9b3b31cc2074d9b899e321a6ccc0cf019a2d226cbc08f016d365603b832c9b2707140eb4d9189fe168269bc5991a6d363e12083409b1b041c6c5c5f90c091a6e1b5869a9b13084c6594d878a7e167a6c2c33f068214d427685be9b07029c6c0c5eb0bf935fe03b82c09afb091c1a24d7b996619b42244d7989fa1682091c0f9024535961238d651a0535de1208359067935d636b86c90b5616a426785270b3535ce27683449ae30d2c34b481b89fa206a6b7c1e905f935b61ab8d549ad7045417c4d6984460b026b3c52b19411a6e1238c9f0d3614d46b2c16f0689358e2cd8c6f0b5133ae675834289bb13742304d61868a05bc19e4d5f8ab617026aec4ff0b35262e2a9854d1315356e0f482fe9ab313f42ce4cfd89fa33f26abc1e90945206e27f881a9aab0b3419f46738ce616a235cc5190d71354e08a840e9aa309341a04d4f8252329c07d833e996b32d40db4d4d8a7e32826a5c147024d352610f82008d37147c123869a9a8f01ec0e14d4582960cb26a1c6790d9232826a0c07707cd34fe16682f89a17342c2e24d0f86b2343a69ec1e91a77140c2534d3984820cf269bc2cd0a7934d62a3853f09b134ce36885d90b3534c61258d2f849a31ca696c0dd07cd30b62b0851b0b791366616846109a613642cd8c6f0b4934ae340867f0bb2309c2cd84cf0b4934a6613846109b21692693c585096e10f41c6841a9a4b12f42c24d23897a0e3425b4d2198de167268fc1c903d534761bd83968ccf328461886c88a63199c2984d1b8a3615841d883bf096d346612480bb0541345e11081fa8d67325c23046878d0e1aca68ac6790a61030604c80c09a27176435a4d1181f205140904d0f84820d0a686c3570685342e27683409a13308c683c2290649341615082a3048a07fa681c2470679340667e8464818f02640634cff9612105c6044cfd98e2167267dc4ff0b3933e604c80c299ef147c67ac55b0b7933ce1e186889987147c6544cbd8a3e170a650c4fd0b35322e29f8c7589fa3094620cc710b3530e632f86769863176c2464c2587d625a61e184608d9f0f1423046bd888215aa35dc22b0999197632e866508351ae6119867c89c30f0427046b78a3231d232ac5930ca91ac62c78ca08d5f155465e469b8b2e1a6a354c4f719151a9e23e8c388d3f0d8c620469d8a22309234bc59518611a5602089688d13164c66141f7848a07da255c4950955076601981d883b700cc0ed41d78066075a1c2c0350709029e01780a6815300bc054411b8082046a08cc0410231041e0188106816b00fc05a40b9807e02e205bc03f016d07d602181f4821700c408541dd80660772084c031021104160188104872301141c845a98b2216a2343c6cf0d11004e34f80128c9b1a7c32646218d3e188230dc69f0c3517ae34f85ea8ca71a7c34a46278d3e189a2fac69f0be9192e34f86528bab1ac42ea46478d62192a2fdc6b10bf518b6323862c8ccf1a1c333467d8d521a72337c6a90d4d194635c86b68c531ae431446458c8a1942324c6450cdd190e33e86968c3f19f4321461d8cfa18722e9c6bd0ba5179635e86488bbf)) (q (ReplayFast.packedGroup 6 0xac66d42458492091401640bd817a03aa303c0130c0d0f1e1e384f29ce7142c2904e5d984639ca0fcc2cf03f108fe28d8561097107e611f8e5c83a309140fc81d09cff03fc0b24e7d81c202c20b4c16904ed39ee280867c9cf30df41e34e778a1614926cac0791b2939d61b58247068135f61b58d7c9ce708a41964e71898e39be2ae84b89cc30da473041d3897a074c2514395809a0e540164e6d843e07f2074c0e9058533566308cd5087539ae0af83409cd3036c1614e15894e38540f54e67848e0da41a246b399ba0fac23d86b30da1399634c86a09cc712f42914e61848e318a72fc4db190d39760ef81d09bdf0b346874d0187863402690cd21190d35c66ab8cc51ae10d2616483491bdd394e189854d0ad933ae2cc8cea813f13bc04f4d3389ee34ca2d6c4f70b5919a609c86688f8301ac3e04c5d826a31726fac46f1be9378609b8de089c313e42704655878619526ffc5531bfd17861d285e09baf04bc6eb4df98a2a37e26ddc22d1b75373e1df8dce866b0b2c19a4e118a363842719c1371cb936b61108dac8e83081c3a04dd5845a37526f1c5611bc519ae070866a8223053471940178222005a6dcc22d1b711abe28886ae9b53032c6d4481b89ee206a027c03f009d113606b844c9ba315846e84c6d838e31b2634c3ad18d137fe1b18dff18ed0cd611a8363066938462b08e16813f03fc04f81649a6734cc7084c3385a2394a2d6cd211c21119631f86cb0b3d06fe0e081bf01050f8e23283e30b59135626784d51865378e2408dd0999708a4665466b8446099416145e182660de420b83850cd611221a1cde30686091c0fd4027804e049214bc0410266178202ec249052e33ba006c00d00b9397616f810a9cb70a0c4ae4e598c4e185272bc0e30161395604f809d09e5394e167802c83af071c0eb4e5189fa0f0c1e54e4f8a3e0dbc2df4e4d87820f2a725cc8f0a49371e2998588854701ec6e3429b854613b414d4e4981b233e23cbc4f71aad1a7e11d869e8d2b03bc3cb4101825a1a5207fc10101fd391e04380cb015139161d880829c8704bc6d94d9d875232d213cc57301f509be31a831e803b09bc2748278802f008400e8017004e36726d6c4af099919a62248dad0cd136e60a78db89c83053c1964e3f877e116a71ec14103d510be21781b69c7738d40834daf829a070a3cbc12d1b5e1e5a71cc087019602da71bc0ef020a38d62fc8611036d38ce1dd845a9b8301146e04e31802e00740414e2f83920b5a716c0150036020a715c2ed0a79389e0cd8e269bbb37740854e2980ee01e417583249b67010465a4097826a36ca04ac095012e13ca713c4250245386e10d8e1a9c4b184c0db45e38062178a060c19d0181048e0a381229c470fcc21d4e2187760f9a149c36f03f50a36146829309e51dc6105877080cb019431a83189bcf00cc0998041075636226dec0f919a9364e1ce839f00f600940624d47829a34766a3885899a7081c0e281da99470fcc228840e8bdb04b42f64c5d8372319c0824c51875a34724aec08f01691f060238067054a0b023dec8d506c622ba3dac12d0f2f03bc08c477186020c623a0c2e11b251cde65985690e5318cc18f466d81a2194e04480a6896b064c15244a98952175a005c5e10bae17a42fc800a895317e4085444d81260312225c60702350cbe03f8081065d111e0658cb2885f3764307442b825e046a1dec5e7014d0ebe1da8dc48657168c4aa895c85df08b4192407d877a372202ac5090a8e321a027c041009e28aa029c4e309d20a82027c993008a010c5338a4700fa12cc25a804f0b0a161c2138de6809f264c0218a47008a299c03e84b501f6013c07b8a6e809f013c0218a470656294c4c9804514ce01f425a80fb096629cc254805500a615a426286530cda0bbc1d781248737073416b41bb9c36050628184a080fb010c523804514ce264c03e81ff004e07342158c51024903de0a38dbc80fb010c5238c4714820114533808100fa03dc5378427073600a409240f78086291c10f8a53044229cc03e804f087a15a42c6872905be0b6c5108a5901ee05c42238a3a809f010c523804514ce045c4c98141089610b4213842b14de0b140e682cd009e07fc1018221043e330c5398a530ad21cdc3a087c10f7a154c1b1830f19a6328a027c04514ce112c0218a47084e29bc2168a71028212cc6168a73009e087c52985690f2e1f0423b87b4809f01145338043148e12cc539844b084e29bc0a0804f147610bc0dd444b8086291c0228a67089a112c0a2814718a2294c53784b30ad229ca225ce210086291c0228a671326112a226c1410ee10ebe02880550286051c51d8a6f075e11320a0ce2105b2010c523804514ce001402889930ace050451081070c0219241778c5d089605140a3858c85df0114533805100aa1044213844914dd050607b8141024a10ac1778ce29c4304540228a6707620eb403f840f1c3f0fcc1fb81248cd71934336444b824a00a407d84b5073510be0218a47028601145338993085607340ff866b065910ae215842f0a7906ee52985690ee1013e0228a67132610bc215853d082229bc1d78043148e00140278051096619ac539844b0ad2294c19582d905de28840dd86110bf2041a225c04f00a201542254c5180fe01f46284e1d843e07fa6d8c0f702820492335c4b3096a) (q (ReplayFast.packedGroup 6 0x8dc48640f587c62234163860511fa13f4486853f014a237c2a68413068e0d642ce88190d8a18a417281d501ea08de237892e81eb13f42ce86c70b1e1dfc3bd8d0109ba03d429783ef002608dc6cd850b1275004e009860d02b1104e05288df0fc20fb6123815f1d210f8e47e890d014a237c1ab83e307da39843f043ed859a0d5c1e084fd0a7e163c425837710321ae424a852f126a350c3c0877d0d9e119c23c815319d6246a1f1c8fd0a7e1b1c65043779aee0ddc687431586ae045469f430d87d611e436742e788f23092165cc670215029608d80a50db214fc42582e70596206427f834d07c61672173c361023614fc232888c8597046c3be878104870d6c08a8d3d0d3e35bc1c4824283b303bc2f141d3878619f2052c11b05961654198854d0ace029436c853f0b92074c193860505d226b45ef835d049e223448d893b0f2e1b14314862b0ca21ab417282e70c0e15bc1f6841302720414261830d03b217fa0e9c6d90a7e029408d891b127613dc63c8819069a167435f8c95125e23f46798924814b046c19885670db2172405283270c0a0ba45ef835d02360ba4302853f05961534446893b0f2e140c36286290ca20b940e9856c85d30d2c44640a58db20fcc29f811b0a9a045463c82e910361b1c36286c90cae19442ed8819125e1dec3bf88fd124a39447438383014a103c21e856f0ad6124c1d4831498f3046c11e877d0f021a7a63bc47119f9253e2b18ea88ee7011c6ea46d98236250234fc50306b6045469e81e904ee35bc1c480ad18651a2611d8c79061118ee1b087c68c0b0c4c44645d38ac23a8225cc5bd18aa170222fc1cb0405117664b8688888b1a0424643e3998a0c221a4c5970ac614f421d8c61028e0cde07d81208623221c41282a90ff90c3e189882486130b2c66c42e98b36328427b894e83e303bc6c541ef89f239da0aac90108e2240a08dc3630a9a046c643851500aa241a08dc3630a9a0b2c08d86d902aa14fc407845d1011055608d8c77069614fc31d83630a9a0b2c0aa831102ae07bc22e887a83df18ec2a68c7706960554188888102af04546ad41558a7e1b442ec86d30ca215b425e8c8d194221ea08dc92d1246046c48c86d1192e33cc47d411b925a0ba408a892308e21b4431c8c970daa18ec1b182cb02360c4417f81e9102e08d419b88fb12d2117c49c411b8da2248c17481150ee6159c2d185cb08e21044165854d06c61b4c315830f192e1944198830b02aa046c1b9884911f62b1434f896901de055c29583ef03dd05563688c970da619442b7852b12d223ea08dc6d30c560d8c165854d061207b418586d112461dcc2388411061e18e464b8651088a23ec1f1896902ae055429583ef023615b430284bd0ba612e40f8893285d3159c2d185cb12461044193888b0da218e436986510c5618a41b1854d059616541898541069226b435683f105d112d60ca84b49cbf14bc4b4445f8a12117a72cc4f90a49394e2848520903f034465a460989f2207a174c54d0626394c18583090ade04cc08d820d0c1218142fc810503b20ba2695cd2b0919380672c81b69bf711c46b1430f8086010418743cf8a423a4c1e744d189fa3a3222ec4fd1ac63284268845d0d7e309c31b8dfa8db30d3463b46078a82394a0f7c54d06120c2c2b781ef0266181a18ac317062a32d222fc52f08be137e2ca823509f619f226dc0d519690f8e19b84db09be0f8a31dc34718ee1b6431d89619c02222a36cc3471cbe31dc11a83351bfe18fc28a86d912c21a1231dc34706c60b2c2a6863b0ca218ac31483130a82394c17382e506160c2410681d90bfe04020ecc1c503b13b0e220848c92c311c44b04e5f868e31dc4964e0186b6205a63bc54d0a7e135230ec47112d1076630e81d88d5711dc24644d585960d8c26a859d0d5631da25cc5650a3a12e212ec25d04ce13ca6fdce5f066d1a7e28b869e9a4309047004c7789aa3482355c6bf09b618dc63b46978a3a37ea268c6ab09a2135c34b859a8b5b14242d644bb872a12ea760c34109da3a9a75fc4f70b353af6024804703553aee1e08d238a42348c1eb44dd8d8a1afc3568c9509b93ae607d81289d6f05140924d338a1234ca73dc23b0d3109c611e82709b370f0473d46ab8b1e1aac35686d10d8a366a75ac5471955148e15485228d3314641e086989d170f147454eb389da09d26cdcd9b0b353ac622681b08fd711ec3f5446586961192757c5d1187d3ab672a81809cb7033c72d4eab839214f26fec5630a7937b62e885c099d7159467547e5984e015234bcded0d7d18ee31d86d31bf91196232869687f71fcc3f7847d0fc90fe610e82b8848b10d4219853707f60fe402682448bbb165c28f85dc9b7f01ec6df4ea989021702753c56309020afa122c24509e53a9616683571a053a8e0d585b703593636077812d1b19340e1b58d029d43146c25b46078c0e046a74ac5630a3e3a52341c66f0d053a7e24085c49d2b120474a4e9d807a00ec2534e9b86da35b2218c56308613a661b68cc69d2f147c74ac36f0b890dde0af83769adb057c6b646438c861312686c2cd1a193a4e25e838309413a461b483409d1f14d42c54e8d878219f2745c5190cf93a26025804d09753a1e1e183d099a333440dc4d8d9b1a0462742c0f1020d3a0e63381b89d0303c40ac4549897e15242b640298052) (ReplayFast.packedGroup 6 0x1afc32f866f0a4a148425e86f107b226441c686990ba609f40fe8a428de313e4129801900e609fc141869903f6268a375c5431d7d119e1f584668dd32f2c4fb825b17011a4612987070de60aa412987070ec61ce4395828b84760a2a291c5230ef913d6337803b007a3a7425284f51cc5148e29187748b4f0cd402a452384a61a4429186bf184e1c342d3872e8a471a443b484f70a123afc2a186e90daa19bc129803b007a1c3439184a51a7a12f429186f88dd300f401c86910ed23afc29f87891946149c3758caa8d231da427b85a300de00dc01d803d00ea0f9c37885c7172a284437486c71a9a32842d0869104b634f438146e98ed200f401d850909ee1ba2378c75d0ed214243788435007200f4651874e8de313dc01d803d0daa1ba63378ef70a411b962a884751c151a4629f85430e4d18e612987068ad732ac19acc6f1d7d094e19a8253007a00e465186e500761cc425284bd0e6a3bd428486910dd10cd63b486f10dca00f4129803919461dd42b586e50da218e42ec8335186a1c7c31e87388de31b942848253007a00e4651803b094e140c37d86f90a5a1bf20ecc04103b11bae375879d08e21e62375c47508f61e9a374c4350e6515ae3a58c930e9d14b61e186b287e31aac61b83f0879314b465542538dd21b942d1859100de00dc01d803d00ea0f243c484a70b8e13d4281893707ce094c38143c98dd21b942d1806f006e00ec01e80750792129c2e387b70a061ecc1f3853f0ad61bfa1e4c6e50dd2168c0378037007600f403a84a70b8e13d428183e707921e2c37c87850a7e15ae2848e8d19210f262c88037007600f4375856b0f7e094e2848a11172a30444da85210792094c732456b8a8e00e401e853f1a9a1b1435f8651192a15ac35e843d081e0fa41f9861d0f311bae38287011a9a142470246e9807600f477b46e788ee0fc2372c77d0eaa00ec01e86e507e61b9c3d087950f5e0c3433b866f094a129c25e84f51ce624da373c7750dca0fcc37387930f1e1e442368c8b0f051b9e37285330dce11ac74b86e90dd51b9e3ba86e507d200f429f803b094a129c25e84f50b3631c46ad87aa8dcb1dd43aa8071007200f403a840f087a116c74a86f10dce1bac29f86e90cce1b923aac039007a328c3aa46718ce233ca3aac03b007a1d3c3aa874b0ed21dd427b830d0cee19bc7398ef7897a129277ac4f51d393bce1f58df49de30fac27b8df49a2713dc2d046e988de1ba255ac13b156917c629f8d128473021c06585f1047110ee1cc843a9ddf08f41614eed8096011c27884eb0549313e06e8c4e9ccf058416a8e66888f00bc01f84469dd70a0c159442f825e10ba62ec0f118b93ba61d38cb29d073a0c08540c181b60302773c0f10bc53b961168cb899a333444ae41f1825a07c2771c47707f5254e2f580a683b304b40ec432b92a60caa2f8c5f1014d3b2e3018eca9dc30a1441b462182620c1476a831d0c4218ca76fc0cf050a257230bc0d5036d076e04480d3014d041e30886170bf204dc10882df020e00440ed4dc1842e3702060c29101813b660788ed89dbb032c11c4edb8316070a76cc135020d3b5e12780a69dab082c18281f49c0304ec06a8e0105653b4e023804b05493b3611081fe816b3b3405a4ed1810e1892767c95d1d9b17bc765c60f036d32c665881b69d8f01fc040832485eb3b1c49d414982920bd249fc013127d3b260c88c489d8f212c15488189d8b0344754c135036d3a8627b8c9a9d2720fc154880e9d232f64746cb9504ae284273fc4510b090bd617a83249cf71a7434586ae9a6b0fac69a4e499c0a3282722ca6d07aa305a701c46f1bb311146b3cc970bb2359c4b443f18a2a0fc26eac51b0ac23a224f8c9f113f6087c0fd4d8b9b1611d423d897e9b1725dc238896e9b030124026843a99ab14d466a44a39ce2140c26381d7094518b60268e44895b18b4256428b8a260a2a63fcc950a5e1b3a1eec3c5061a30e41ee43d38aaa31fa1e6c3d309a60f320deccb1037933f667e86be866b0d3419a462389ee1672145c361061207cc311828a85a713dc6b8424b85a6092c1a242f985fa0be41128d44993f327c15d4c7f8a2231fa6bac47b0aa213624b1c15f1a1917564aa896280a317ec2ea8051020d22f6236847311791dfe240877e98b7316c1004d5b991e39ca35ec54b0d79350e2ca8e7a8027004c45c43f981b60a3c1fc4185830a392269fc4bd071a174a680c3651a01231e475811b118d34a66ec862f18a534061b388a499fb309c2d34ceb992a34a266cccb1063131e61198328863718d418d4c418a12380a5efc553116926b628485aa903735fc656479781e204d471d44d58aa613523bfc5d118591b6628a847d0b49124e1e284928d3f05cc207462989fa14b42938c4112d118366448d750b5219e4296861c8c0f395473f460581ca0b0a2b6cd810201130e04c81648927145435944658a121aca21ac4750aa232aa209c4f7091a1b042cd43f18a8e16920e7c1cf05ad0fbe1f9845108690f8e295859a85cb156c2e24239810e02d211bc1270242157c07d41d586b20fb207ac0e10585004e4a080131249024661a88188027243407a884b0a320f8c44682c70c0a159c19388fd0a7e163c3bf877b014a237c2a687e102be07542e58d4d135a2cac36384dd0cbe13441f883ef04723394048801283ab)))) (q (q (ReplayFast.packedGroup 6 0x112c30e8475066a252465086c50d7e309c2d284d70d5a0b1c4624335866a10d230ec5430896243a293c43904aa0fcc1f489110a4e2274448852d0a122282293c5431aea247223dc4c70e7d10e630e83f30872149c12a891d0ec223d4457847b19121a1446a83570679187621c83f31221149e2a98551118110e612a83f307d210e429385530aa222ec65086bf192a187445f46b388e218a221cc2550872247c29d84050d661d8e1ad8d6e8d670fa42388ceb0d7e14cc47b84fd191216842d2850f068e141435988d9067a3a243b246b38d0a0d34400443984aa101429d83e909ee1acc2388ceb1bd61afc2d083471ade10e4404834d11991ace08d82550d660ff4299876307e610d448747638a1213dc36a866f0b9a36ac2c246b387e60fa449b86b30ebb149c2a884d912e11ace4908deb11f1136623884d918ee18a44a2425587e60fa429d82550eba1acc47d475d88ea11c44b9473f8b9a1612359c3e90a760fcc12a86b30cf2187449146b387e61b5c48c85510b521694287850512660d7c299853b1d1233343868d6084ab25e44c0894d0aa21d8c1e1875d0cf21b5c35985a90a2e0d7c4348d651999046e12a83e90a760fcc39f876302361b4436b8c970bb63b0c3ae476388ea11ec4c0475d930225a44a6411b8a8e1d744c0847b19ba16a428b835f10d23594476811b11911d762a384750b4a16a428b835f0eba21946b288c68ebb151c23a844119d6333a39fc973128e25e430e86790dae1cfc3a7835f0a2e21746b288e70236230a12ac3f304aa243c48e853f0a8e110423a8d2a84ab14fc69a83f30a8e0fa4225891082b3095416d87fc80a303cc0978333196e06da004c2570cd9001e0448158800b00240038005000601446db42f785ee0b3c0fd4755805e034c659474f8a8e11c42d243f188ee0fc239cc50b0e711d2e680882b06c620da3a2c8f7055220e23a0c55d1a4d1cfe23886d70b521b5c2a98471135a22ca120c095016105a61aa8def04820b346b7850303d205a239cc48d0d0614820e9c59303a51cd6182842e879b00bc01a83cc87c30ed41f04733844a0c92398c38d08fd1cbe09883031a511cae466834b10f51c9e07981588e471d04170861b0bfa1a4232ec201040602040158398837f15541c7851108f20f141f5865d07ad005600a81be8c5b00543164243802a090a25dc0150975091600a8244872b00541ca471f802a30ca386c0151a611c1e00a8d2e8e0b00546394703802a315a016c0150059020e00a80828e03082410a8ba48dff096412a89ec8dfb280c12b8b888df7165c6fe46f982be0db4760467384023524110858c887323ec3e780150ce623f43a48d310a7610e2339c8f307e623c423683e90e921544225854319d621ec35f833d068e0d542d084ff10110cf600a8d310a7634bc19e815306be19ca379c5330a6e3ae20fec51f0a3607f208cc13102311bc62368e0880a300c402846ef819e3baa217c0f3085d1886105862087bb11e41ee46c38a763352306c4710c191a662d18ee28d2703647644691825a3792345c0cd12b916461f9859089bb164c26e44d18b1e1342325c5931d1518f602587c0889711c426c441989f23932007c12d01de1064007844a8c731f7c3e6834d0f8917d667e8ca08b23013402484510abe10da291c417183114066798c390d39056e180882a811f023c06685f70bf217bc30586111b2e056c23781b889eb036462444c594160e9450441db84b2076a1fdcee307f611bc3f84391819a334205bc137020e3192007c5f50c9602dc007839086f30de41d1838489570344508447f87e6157c4d44469871e106a1e7c4ab0d160f5a171c7d30fb6142c3e783c109f20b8c3f0859108fe37e464987d90daa1b4432b865f0cde325c15e83db03de14841d380cf042e17242b3855d07b2138c28e87c70d6e0aa433e84c50a5e1a4c1e787d50bce194c23442e38fb61f4c27a82e30fad13d63e986770fae33cc3ea42e388e613e432f82e30d3a1f621ecc50b0cde197c75d42e38cbe19bc7398d3f057b0f0428583d6850f157c73f427d99e611b464a867f1d85094e0a2823680eb0664688407380663622038c2d105f901be123829c807b00540418ccb0456161a01dc01500921b0a01bc3030f69006627184ed04ed005600c8739002a00f469e80370de500e61848cc5185100de77a8775069a00dc3ba834d0c721dd43b7853f0ed2167428682a909ea1b1a01bc019007600f425284c70d221da200cc63d002b1d143a5863904fa01bc129807300e20af403a83e1002a031438f803700720aa437882570032270201cc501046601bc129807300e20af428c83c100ea0f8438f80390076269c5548b7d134a0b8c17083291b361a8c36385250b3a1efa13ec0710e0209f4382401984a600e401b80190076274c4f689f505be0a0c4f8407187b21c7c037807507c2005412980c500e200e403986f1050e287416f8325149d0a1e1ec87bf09fa1c7c2a1858f00de01d41f086ef0a460a1414386f90d321afc2cd46f984a601bc03982c11349148e3df84fd0a461c7c6b88e990e7d1bc63df84fd0e3e150c2c7851900de01d41f08523002a094c062803b133e28fc3778ca10d8e1afc2688d43050e1cfc1b68b8a87b31dd413ec4f90e3e163c2a1859b09f214641e0806f00ea0f84291801504a6031400c80730d8e) (ReplayFast.packedGroup 6 0x1c1498cc916662854044862504b22ffa003c0a5166a001c50a42b3842a2afc4ea8a1f04b23b420bac131042a045416c8167024e04042fb85ff0c1618d43d0831f0ace3abc0ba412795862a0c079872e80a700440298179022a0c54093813705b2042c2fe86270062085417f818303ae2c1413d8295145200fc0678cb31b4e05dc4ee4127932e1eac53f4053842a0044029813705b2042c2ff8635063e05e409341758ace02942e48a15166a022474041278ace045417f8183188e3abc2b387b480a7012c1538115132e29fc56181430f6e287c142818302ea275411c8257152e086c62381d705e2014c70784a10716005409341838286012c08682ff0242049410d8c4703ae070434b8393010500460c18011174e045455b81010bee17bc16c82a704161e9c5f185df17e60c541b8827b06ea045455b81010bfa189c2d8817917ba0acc0e1814d0b161742159c0c901be0acc12c89fc8bbf061c0c88b291cb629420fac0890ad900460c18011020217fc31a80ef02620a9c10582d91bc20c7c1828bbf031b159c2e84011822a2a7c0c182a704160b640c68011158504662e48ad880230c1409882d9063218bc2ef8603062a045408c801101e607d4541827b030e0dc20c6c3050262063418c47a7860e36320c6c62f0bbe0a0476a80110e5d060e18a811503062adc53f8143022a2a7c4cb82a70f6e287c141863b1586063409381210f820dd231dc35f06020a6c41541838f4e0c5415382d90f662bfc5d387af05020d7c3db8a510536033c41b863b03062ca4078895d0be604223dbc14301b23b6a3d9c7a7054e082c16c8137021617dc2ff85ef0c6a0c7c2b387b30f6e1efc2e88b188f7f159c3df81430b2e2ebc3f1818b0306297472d8b2c8f6f165c1808aed02861edc3f1c12702421f062b182d11c191ede0c58183148a3b7c59047b38ace0c543e083010f661edc1ba47c18b9e2efa3d3c2a704160c5416c87a70f421eba3dfc18d1992174461047b7831a1ed62e78b188f67173c60647af93562f8c57f87ab828606341ba81270242158c07d47a7854e082c16c835f0f422bfc5d38281028626ac415829b031608dc5f945fb8bd217ec08447a1826e377c08542378242049c11b82d107ee1bec2e7479d951e076457345ed88b610442f647998762109c0a3845a8f2b011465a47918f2226e23c9c9930472263a3c8c5970b991546237847712490fee2a883fb0fcd1e3e1328e7c8c8b010c01f8a328417082c322821704122e9a322c20b173608345e3420b8416086410a8ba08c3f19141bc43519d0a0ccc2ff861f06a115be0b08189062f3544016430b862e0c2c099856e8dfb2a145a08b3f0dfa2cf23c5c25b14791e2662481c3029a16222b6c56d014d1e1609b85e282b32acc55e8a9502b22aa2374c55b0dd2120428d839c8dfb0e8c007c3d5001d1ba62de81950b7d16a67488bd9142229b42d48c068a531ba44f786fc8a3313fc119858f078a1464294867d0cee1b1c367852b1ab914a6297852918e1196628583c507ae196475f47838d4a39ca3bec38909491dd66168c3f03420dc211ac509046a0d346ff43298b260f0c29286a3192e397c194400f8196003a3b7c3b51b9104fe09c813d027e2a2204ec099013a0a82005c03100151da61cb8c5107ea103a1b3c41701de19a217bc46f183d008e0eb822105ed0086011802086cb0d941b3475d839a07fa39fcdc7081d0d9e1b388068e0f120c383472581b6020a386c0d301aa033c4f2819313811ace4e980d315511a1634286b30fe51c1e70981b3035e0364041402180420b5a37fc04b0442020a34cc6ff0d311b06286850b0a0e2152359c7eb0fdd06f610c813b037a0c7a356c55f07dd1a665c3825714011a1634287f108da1fb2342c47508e21fa2310c25b047118765368edd1421149e5da8be91722149c587451789d2138c76943678fee0d9c3ff436586ca145a2eac035006600bc4f545a9850a08e2195c9550655154634c84710fc50cae19585d51305153e33b8cf28a4f0714310451790060d843fd436586ca0d8c3fa44d989a614ac23044d58a860d2c26a44d7891e1b042d0447b98d210c216ac0770649058616a8161067d11565ed8bf506022eaa225cabb15620c0454d4439862615342b743e987d207ea202c38708ae103a1f4c21f0442161a19ac55f046e11542c542f980fe3502174c17905f10b26113822d05f5046e1ad8d6a8123046c497811b11fa046c1648091066a0fa416c8543124a237c174846d18490fa619a80910592046c202853b124a237c4468255068e0d346b788188123046c048894084ab13f46f98cf28123046c3c082550592046c29d870d124a23f467986790d921f840af89631a1e0244446433d82f2059c383433582362502164c3f30236246a12ac92f02370fcc12a84390a4e046c1648551111e1acc44b42c9823610e444083f304aa10e4293811b08e20cd46f582c911310cd61f48ceb0d7e1c9444984f70b420d1c19e872a8593095429384710872046c29d852d1bd6322428b85a906be20a46b288790d0a21d208dc2550a4e046c4c483f30a760fa42a183350eba13644b8894b08ea13f46508d630d8a1afc1af8c270b4a135c28b86ad10c60b246b288e8866b0954293898907fa0fcc29983e9066a153c2a8844b08e218a423d8942889711ec4b643358a86)) (q (ReplayFast.packedGroup 6 0x34c006444b819e034c4de400d96762b9c4f3820f04ae00340ec4447874e0762217ce97018910b609780351b390ebe2c085d087272b9c5ab8a3913ce033c12c838b810e15b20f8cb7116da2b9c20a81f086931c7c01681c705f90cd617285d0863304e40968ae4859704bc09e8a7c852b07e40568704850738b472b4007822a0b64003828302ce05dc0bc8d6b0a7601dc5598b2713f62f6c07885fb03b50a0e00383df022a2acc16c8b4f026a042c2fc861119e206da13cc59704f20492137c13505963b120dec0451dd1049e40882a91081029609a8e82802304e4001c3ab0216002c2fe800312a5001e0038217022a0b640528137021617f42ff85eb0c6a00440b3817702f235ac29d8077024e065e5088c0103b62cca008c0a5026e0b6408585ff0c6a0044003821707be049c5b5418d84f2060a0bac3a903b1049e2e88567063d03de07c8124814b00440038217022a0b64052816702ee05e46b5810d0a6a14ec03b8abd159e274c54081db0ba217a42b381830c6229ec098831e80ef039c03b40a5842e0b645468a91132a17442e685670ab6162c22b840707fa38846e28a8b0a7a03744e383a905a2285c0c18a750262111c394407787ce0f84141405387561cda008c2d901aa04ec02982d9000e01dc18a835b068e04540bf821701aa004409d81b70c2603dc318873b0eee1bd437087570e8e0c6418f80a5055209543848e950ea101de09d80d5036a001c10b811505b235ac17f853b00ee05d4093818105662a0407987350e5e06dc54e8ac10c1e075c2f7827b052a257450e4175821607642ff84c104dd049e020813b01aa045416c816d036e03de09d82170c261854318831f0ace13042e8875513ad01de6b5853b027603540da811505b201dc0c082b3024e29ec07b8ada824f04546b5853b036a0604159813b05b201fc5998acf01ef03c471d407f821a35ac29a81830ba101de09d80d505b2014c08a80f702ea35ac29d8539022a0bfc086831503320d24090833500fe01dc1f38165159e171c09385b51ca903de0038217022a03dc0bac3df14f503de1538d6b0a72045417f810d0276035416c816d01ee06f40cb81b70c2618c40ba831f031a2b120bac17505020a1450c41bd8252048419a82f90ba22b3a0bac13b01aa06dc70086130c620c643b8844b04b2272a07bc0490a7614d46368c4703ae12dc04e80f70e3e0dec6a9401182761d7c0de875b098225aa003c00700222d4406a8115156e046609a82d900a500460088131042a001c08a82d902322a3c08085ff0c6a0c7c2b385d116e9046606a8131023203bc71d411981aa04c410a81b70c2618c418f8567071500e613d82951472033c4ae4011842a001c16c8011026e042c2ff85f90c6a184418f85670ba2185c5ba4011800e004410a8315022a0b6453f8a8f01aa04ec01c8119153e05bc541839102ea2b0a1c5c5d115b105d608a817501aa0dc41ba827b07160e4c56883fd0df6352a1c9c48b15aa16dc56c4391827632c43b84039822a2a3c09d821506b60d1c16c82f1152e05bc541817f13aa002404482570bd218944b08805100220243188039063d046608a800714fe004418a82fb02de04545418a8f027603544cb821505b2311c0eb8e0f02fe27540448119072233646324119932e1bcc29e8c4d0aba04621c8c27b0276319405a8613143e18c414a81a5063e3744009438b8ebe1d6c1c8896b143e0e846968acc82eb03540d18175143d0d260cc8ca68023001c08a82d900222d4455b80d500cb04d4029ce3502150046003811505b208540088053026201941a487a102020c142fc8b430c22185a1a4ca9f151e2a0c18280d5085d019610a811505b205b403287a102020c142fc8b4313e6184476240658262010410a8a9f151e2afc4ea830501aa09640178c5300ca18cc1d08627159a1bbc1f380dd143d014e0038d6b0a7614d4086811500a606041598c210ba2162c22c8451024a2c42159cdc5075e0a0e1dd840e830b0c043d041838b161164228812482eb0a0c76740538022001c10a82d900a604dc08585ff0bf218d4308831f0ace05b42e88a1507be31945b541279b7a127c6a940a9869204a41ef8b1080a7043408a8a7f00a6048403f807707ce2b32029ca9f054e06640cb8ac3050218ea008c007042a35ac1678535022a0bfc086831505b2086c6368c4703ae12dc13d80110262014c3d081010bfe18d418f85670ba2004c2df8293185a0a5423580a90302049c06a80cf1471049e07781d90742371471d8b6a8153085409881010bfa17ac31385f70bde0104674838d02da05940428a1501a61d542b680a91b4e09444d88a5709c236a2029c13104f6045416c8a8f01aa014c0b6812715060a547678a1e80a72afc13d821513aa096470040119ad6045417f8c6d0a6a311c10d8215059e043418a82d9002204dc3d0810b0bfe18d418f8567096e004c2e885bf052630b458c842d0251004e2a680a50026237446988d51bd62332008c1d704f631b429a8c47096e012c29d8539022a29fc07b8d5306f61c7c24f805d012a0aca003c011000e05e408a8ab717ba060c0bb8aff13fa0964069856d010e022452881851651001e0bc8053002204546b582ff188e05dc0ba811503ae09ec10d8177052a0acc08085ff0c6a17dc30580ef059e04c410a82d90f420c7c2b381670ba2) (q (ReplayFast.packedGroup 6 0x2f47278157056618e460040bd854e02dc00083bf022a0bfc1138d6b0a6a133428e8e89093a126c0ab82cf021a0c5425e842d017a06040a68859002a070c1ba80d91a320a8438f839509e20e0205ec007054e02dc00083bf022a0bfc1138d6b0a6a133428e8e890936055c29c831502ce181c05e845b07e20be460040bd88a6020c1ef80bc87e310f4195848307e20964509442d8a6a147474482cf0a72043421e82a71b3e090404a82a30e3e0e541c084f105420d7c21683f1927e204440583f1102910b627d893f0a12310436a80550b5624ac490846f121102de0038001022a02dc2c4873f0a6a127417d40b7800e0c5405b853b07e635ac1a3835b0122127c1f985331c9e0a6624284b8830b37540f18704816f000408a8d530706127417f834706b60eb408a8001000e0c546a9849d05fe0d6c0bf817902de02dc17d85351c9e1f141ef8e8c816f126424e82ff068e0bec1dc838305b20eb405b84ed09d636b428e8c69099a01ac10283890e3e028405f8299091231841958bf115ae302c0c28bbc816f127417d8539077202dc0ed84cd052f01ac0d341db8a6a3a240d3c3890e3d02de1538249052e0f7c02e82a101d60dd437f8151023a069c1958bf116e6284c56b80b7172d001e00081db0002002c00342b19caa1c12003c00706b60d1c00085cd0b2e0ac417885d10ae214f41f9842d093f049c676849f1012203c12a880c893f0aa43a2883f04aa20f2216c00705620bc42e68597000217442b8853d068e0a9c1fa83f7082a147c2cb842d008e11ee24d81e3052e00b2216c3f305360dbc1a84415898e311a158c00706b60d1c000811505f614ec6a983830ba20eb426582b0875b33b427b85a10d8e195c1d688091ca2203a1d6c2a90e8a394441f42b1822a0bec29d85d10002354c2e685970a3e0ac21c9c1371bba0c7a1a8c7d70f9e1f7c3e982550fa90ac625e82a7098e12641c4875d052e1c7c2c882af8eca1d843a487531cf61d3214bc24919de0a7a12bc18102a205940cd8e9683b715fc2e8419783be1c12099c0cf146d00e6055871e802313346ea8082800b002c00240078002001c005c57d0ba1001e0008005822a000e17f8d6b0a7612746a94001854e045416c800707be002c0008b3300222b3c50880f101a604242fe85eb032e194c1798e908003002c00083df000e045416c8039002205e40ee83af0ba2159c0018005020217f42f5813317f6282c0ed8b2e826704042fe80ef025a010410b83ab0cd207643aa8415019228343868c48800b010410b82a70d662a0455e89d31592076c01783ab026625d2001c21714f6276c00180d3000907762e685970ba2156c19083af0296077407d8d53024204940e0818f01f211fa0eec14b1c3d03e602683ad010500e600583df000e045416c8b31159a03c408485fd0bd6004450780d303b6194c5ff825705e62e4a008c1770001002e0b38000800b2c3400889da8007276c12c8b0280030f7c0018b6b00022ccc16c8115007100061ef800316d6000400382a7022a0b640b68c21042e2b3c09a810b0bfa186c00282f3172a3a440ee4005822a2b3c09a8a11042e035416c8c01080e096460880050752002a006ca7b158e010421640098eba311c17e400380020ebc003400187be001c08a82d90002000c0048b6b001a0bcc0b78b3301f2085c5678a11162630741d58dd6801b2dac6108217159e30741d582b08013000c00083df000e045416c82af03020bcc175800918be0e4c2fd800d151d002616c80d506a2085c14b8135021617f42f5800903b20eac1d485c9181d00264ed8ae900122b6a14bc21701aa2a044e98ac914f62a5401783ab052e17a40044351959a177c2fe85eb1662283c0048b92855f001c2e6800300020f7c08a816f055e317c1a88393842e2b8c4f28a8d01a607621a8c2d90bf62a3c1c9879d093e011c04c8c5905da311c0e3870518990abe16c8075042e0abc15883ab04de282a158c135021617f401880d503b232cc58189db04b20012157c21701aa274c56482cb14f600bc1d58db280eb2b341378a0e800700041ef8007054e045416c805116d6035403a818116660bcc07c8217159e284460e8e91026a000a07cca1515b23b642fe85eb00122e6203ac3df000e00040288b6b01aa045416c816f00ea085c5678a111802307409a8259000501d600383df000201445b5811505b228541378ad880a3051408a85cd0b2e01440c082eb0ba2156c07d8e0d024901460a280f700ea03e41f981211aa6066c6f1847a80030f7c08a82d902da00045b58b33007303543cb8ace800305b41ef8007022a0b6401c821702fe1734157800115c6317c5468b6516aa2c6c096810103b21804158864906a22d642db85d116ce159c20a844880030b6406a806501aa165c10b8a81157a2b2453d83ab1c8600d40198001158e2a5402884031c5616c456042af8b9a165c157403982da0f7c003811502fe17342cb8039055f01240a2860f07e6158c6a986fb01f604842408431075a0dec38f80ab0e0608fc63440398bf60b6456685df0bee17bc3098b5718be2c7418c879d041e31641578b3b06a2075c01c8b5a8c27177c2fc86110bf63aa2307c145024a0b442e480168987067c261434980960d222fdc0d516d1177e085869102722c522e4c5cd0ba215d42cb8cbe896f085c65a449f93ce) (ReplayFast.packedGroup 6 0x7a400e400180e20044000805d0b0615e41168007022a02242d880a1081e328c048833d0992005414c40a1800e004402e80890b6201c40bb80010af208b415381150772100c3b9849d1a6e005403b83710b51022603881790022000402e85830af2001c15381150112103c00b85370a760fd404882fd1c9e1e240338012811301c40bc8011000201742c18579045a001c08a83b90806127417e85390112164400a8253013610da044c08901421e24073842c814307041f0842c80e301c42018d3d0002004400384bd016e33b427b80a1068e0bcc0bf85a10d8e0f7c3378e7305910286008805d016e16c4038853b0646000411682a7022a0bf426481e301061c14055818107be028205bc071016e004402e83f3000215e40038088816f0244038409581c60a0a038c011000201742c185790646354c0388597197e0b4404a809b086210dc240812081370ee41bd84c707310256000801100ba15e42c18d53022a01c42cb8cbf059e0bac1dc8323045a001c25e82a7012a0f7c3b48e1107120abc04182430e3e026c05b40a1813203aa04dc5b1013502562bc80899c9e02ea038c001002201742bc85831aa634dc08a8007011201c42c88095013606040a9824306e60a9c24e812719da0bd429484f70a120d945ae8c090916118c407409b802201741918001045a160c6a983b901060454055849d034e0bf204ac05d00e216440038011000215e42c18d53011234dc08a822d054e127417e80950302131c1c4875d01350256008805d0646000411685831aa60ee42c880830156069a038c0070022017400085790b06354c0448d37022a0c8c11682a7012a0dcc03880a1093a0072050cd53022a0acc0b680af1dca3af42438685183d01c61b983b907060a9c24e83ad05fa01c4167812507d202840b6852906ca2e345628b090e462ec2050c3730e0e16f2044c2a7022a0b6417982eb02fe05bc65f8999133a263c4d0899b01aa3b640448d82812b15e42c18d53064608b415382711a6e0a9c08a849d05fa02540c08529098e0e243ae86f701371c7c0ae809906ea0a6a04ac115093a01c409282fd0a72126469b82a702da367c263875d07120a6c2108c55090606b202ec05d0a7604541748001002208b4625805d01220fcc0038001012a0d1c1ad849f185a0fcc2998e4f09090256048851b0a76045417e8185093614dc04a8eac80bb0004008822d1a8a0004008822d054e045402e80a1077e36ec0a7809b0a6a0b4417582cf05da07ec203845b094e138c1ef8e17097618b405580b781d602640c0409b8142004404d8000814301740008011045a001c08a8d530706127461784990712028429c82eb059a0cb403482430c1e146c3ba84210301028617e834706b60eb202ec001002208b4720805c8137053c1df845b1b76383c1ef879080bb0004008822d022a354c1dc8c2f0a3a126402e853905d6076c2e48eac80bb354c000801107720e2424c822d185e127400382a7022a0bf413781d106ae05fc0b78d95045a026c6a983b9022a00ec08180a100b9026e034832c80bb08b41dc803b0a3a00b4124837509120a8414e809b09620174122895a81430454081851d045a0cb4034802d049202fc050829f09de12c429e4011816e0ff400840138a3e105423d4011817a05e405b80070002045416c80110026159c2bb82971bd20b3c1f485aa802702f4003835b002233b427b8347000202dc1df8315022a05fc2d086c70cde33b427b84bd1ce60d1c009826f05e20f7c164c2a71d22202a137c2c9189a1332009c2d9002508d63a2880883ff0aa4423401399da0bd41b9874b046a2f94562853f042a16b43d04011800e07fc0088ce3002602ee2428cf680270454008800719c60b642b381ff09d500460ff80bd06b6000405b8315000e004c29a82f1080e05fc0b7860f0972004403c8dd3054e3a443e240118a6a0efc26684a707e2139c274826f0142121405d8453002109be16782d10e3e0e041ca84848027000405b83bf062a001c08a82c9099a313400985fa83ff02f41ad8001016e0c54003811505b205fc2ef845919c615dc1378de91c9e0b4409282f10ace09ec0ff80790442374c29341ff85a2049417882cf1c9e159c13d84c703fe0f7c29345df8bbe14d4727860f846a004e49f80130a8e22bc45b88ad1bd6229a11ac93f127a205446d82351169177e1df82d90592133462685df04df26644ce826f131d17ee1df82c9099a313416c82970bbf383c22d82f90859149e241832b0a4d1086120809500ce1c7a14bc999084226ba0edc1db052e30ba0edc51d03b5172629a8539099a0e2428e83f1012a1c7a2dec4870d0a18e460145b18e160aa437b44eb890e1a145f8842115ad02f600084eb0046001c05e8567022a0b642d5c3df17da2b3c380839289d7001c05e8ce31ad614d427585719c9e147c24285bc89d7001c05e8ce307be10b6241832b183d108610a839287e3147474440bd800202dc08a82ff044e35ac1678539077e0c5400384cd02ae126c05e83f1185a146c708877508420a8c42c824103010fc60ab8007017a0c5417a837307be1d2c60340bd822a0bfc0008227016e0efc24d8157099a35ac29a8539087a0c5400384bd0a3a02f46168e4f08d6181c1f8818100ee30042168811102e202c27b8738885b096450843f19ad614d408a8315000e))))) (q (q (q (ReplayFast.packedGroup 6 0x18c03a805301760bcc0c085cd0b2e17442ba853d07e6100c2bf822900f6027c15d82c103be019c382815d00b9027e08a818107ee0fd42e685971d4a147c060809f054a18f41a4818302ba02a204fc51f0b2e0dbc04f825d015318e455e407b822a018c03a81c500a602ec17981810b9a165c2e8857500b614f41fb832307e6049420183f50afe159c11482d900f60aec1608dbf03ae093c0ef8067072e1c140c180850b6602a409a810b0bfa17ac05384c51412276c1b38a0a8153071462f8319017a02a203dc11500c601d40e2805301760bcc0c085cd0b2e17442ba805b0a7a0fdc19183f3024a100c1fa857f0ace08a4752851f027e01ec16c8135021617dc2f780c10a3e09ec2e98009054a16dc1b78165010a02e45308a2714d2178453240b99dba02e450483d5141904fe060851f038a0fcc1fa859718be04fc03dc04d03060b0c03d83968307099c0ef82b0827f0c6428f82d90ba6002432282a501d216dc05e40c189d2128205ec1f1041a278451986fd15b902ee03185cd0b2e014c2e885750a7a100c2bf84a481530764074803f144501d60bf866b05f9018e02985d10afe15d42e68229022a0b4417582cd05da046c0c080631cd2030426180190b89018e02985d10afe018c64682ba80c7045402d80530ba215fc17582ed0a76354c3b782290236018c13d89d3157a28743108a9480c7014c11485d10afe016c29d8d5302361dbc0e2805105da0b3c16c806303f6019409f40638b9a09ec02982290ba215fc02d853b1aa6046c3b781c500a20bac08a818105da0b442ba856705b232341c482c300ce1c7c0ae80a9017a04d408585f70c0217bc324807500c602ec224841118a101d609a810b0bee17bc0ab80bb075601d205ec1c50632042c2fe80bd16c902a613d81c505b2174c21b8009090a04fc0c18063034e02a460d83671829069e109820d16ed060e09a810b0bee17bc2fe803102ae131476e8a6b037a29920abc1d901d200fc513413f98be2cdc322831901d1046e64680f480a70454029817904e2055c30240fb819629b2074c0310951014e02d811500a61dbc6e4840f010214ec08d80e880a704540c1805b05b203ec09f82711ad60bfc0c0853b1aa612740d384ab051a013c1488ad31572275c56c831b005e014a146c539008e036c73480990582099c38f837d05190a4616c811500b6060c07d813f1ad614ec6a982ff093a069c09a80310956013c60e8bed1842014e10c8052834f2dbc5488b5316ea08642b48392827f03ec08a818305b20d6c0b782bb027e0fe41488b6b09562fb45dc8391180d04fe15d827b05b22ccc5b58a6d159e3b642f9868a81f7016c08a85d10b9a156c2c5800300b617442e6855b0b1608ac08a818306b60aec1618e6904f6032407d8ac9151a287409f81a681f7016c2e885cd0ab6162c115835b0586032415d851f184639a40b7859705b203ec13d807f021617dc2f780651636257451b40fb81f60c5416582e4863704fc55a43158b2e0dbc11b42cb8b2e08dc2408124830705fc33582fe80ff04dc09a812d15c1016e1ef831500b60ebc08c405b80020c545ec831500fe05e46b58535021a05dc2038001022a0b642e8800b0ace060c02d82af95522f5c5e78bc505962bda02dc05b055e1aca18ac07f02f2101c08a80e504e234f4161407f880e34f403f42f1959e2844589838b14d90b8e01a8e4284f30ea40178db2830b011c392407f80fe0ebc0c2811980022f6203fc185000201fc0058bd8816338b4058407f830a000408a807f03a22d2408c8aa8837317dc2f7868b164501fe0c28001022a0b640b68d9f01562d2403f8aaf0f2e2cca03fc115000206140bf816d1b3e2d2418a82d90b9a01fc75181b90c722a8a0dcc0ab00c9061617182c3030a06e42c18d948373061417182c3075e26e40dc857b1b2906e620383fd0a7a0bb4252418585c603d408a82790586032473482bb080e0b646b5810d0a6a061400581b885d3393c28f8606830b06140dccacf00ca2daa0c2c27b0ba2060c0dc8a8d02b60ba40c28a1c85d3056c4e789d1138a275410c8035075236ca0dcc18300ca06e2165c21902e906e65af8b6915c606e45a7427985c604540b78e6918460b2c567834704f10b2e16180c91cd203d415d827b05b20b2c1748b1f01e204242fb85ef12ba28ea174c135021617dc2f7861c85970d1c7348c2304f317442e6845104f20b2a171c4070456088c25242cb8b9a0b267518350855f0e4c5e2429d98420e9c60b40b797ae2bdc5e980b717a10a5e0658a4a837308640ec405f819600fc14181b90bfa017c0318bd700e62df2141c101021604e457c4271844608a417f41b98bfa00bc06581b884df0c842c541b995ee04b40dc4245819628720f1c0cb145d07465a480d113e902260448a350196278a0e2c1c513ca032c51b41c581a203344e041b997ae06f45e841a793a6061604380b482b704ec0978a7881c7033453640ab9b32292a050c0a1155a2aac4e68a7715260b2c1d5802f01a2010405540bd988a2b8c6f38b38817729a476e8a0a816f0eac1b340ab842631aa050c1350216319c0504095876a0252003ca9915262a944e68a1b000e07141038618814306e4044c0d1019a26fa038ca9915422a94003815a80bb0b8c3e840118bfe0c1418d400795320a2450d4001854e01c4000835b02ee) (ReplayFast.packedGroup 6 0x15f42b3859700020ff46e2800900a214f2029c1c91c7900ee5eb8bc9043200ea028cb4515c62a3408085f70c06014401d8b5480a309b41ae803706722d62004cb45151a002459c403b85ba0e4a01cc2110011004e09d80128047335c445401395d22a544f68b8f1726010407780d1075208642f1400985be0e4a002c5730afa165c00083fd080e001425240078b2e14f42ee81cf09e500161118eab1c79000e025821d0105000600180050f6e0f7c002803b0002045416c8aa91692001c0e88064800f011c1218d9e80070f7c00385cd07be00ec000811515521744004800501b2156c2b380470076016c000800306460c8427a86930106064c1d083ef1d2e37446c98bd315ee0d9c5e8400380b605e400140098ba2165c2ad82d9000200ec02d8115000a00240e88aa9050617e43088ea916910026023811502fe035c0498d9f00120c8c190808300260fd41fb83490529004e08a853d080a1c7a004c1151ad60bfc0a8858b0a76079465c8d52800b0f7c002800780760462002c00502f2016c08a85cd000e01240a181dd1ad6043417f85350a7604842e8858b1aa607041138cb8800f0f7c01d8001022a2aa400285d100b605e4001857f000200ec2ad8597000e292c16c80010076016c14185fd0bd617dc2f7800502ee005c0098e9b19d227d471c8e47010e3b7428583c103de13e405389a518f21a8a003c001007600140bb801702ce05e429e800905da26fc5128a2d000e07d200bc29713e9004e002817702f200ec0008c4900ce032419e89f500a6021c76b400986420c8c002817902ee00ec02d800105b2354c69b853d05da007402981c101f2017c4fa4003822a156c001858a800b0f7c00240078f162922002c00100762f6402d8115000a103c04883f307ea14ec00b8001007602ac16c85d1000e15fc1908323024a002417e80230302004c1a481d718da02742db805c8047049416c816d1d46004c1a18349015a014a009c0ab17a62aa45eb8b9f075604e410681568013001c02d8005002e045420783f30ba20c8c0928091068e05bc16440078ba2016c08a8005081e0244299853b007600046b5858b05f605fc0b78415081e14ec29985d10b160bec1f983f50a6e005c05582d9000e012400980990b6e04940958aa916922c8c5258bd5021603c4047400780b20a6c038807f00f50016000803b17b200ec00280eb0806016c08a85d10b9a156c2cb853d1a6e0b4416780630302001c004857f0772088476684b300461bfc12b8151007212bc04e40398b6e0a4c03a40098ab63a3c137832301f2174c004400780c6174408a809f0076000402d8403000a018c01c81150b9a165c2e8855b0a7a159c07582d91d1e09bc19180511c5603e405b8006807304542e685d10b6e00e404fc57f093a0bfa01cc1150b2e156c29e856705b23a3c0288e2b1692028401c8bd280c7100c2e685970ba2156c29e82cf00760014075800100b6045416c816f05d63a3c1dc806304421bfc0fd812b04f62d245548a4b0372042a031c2d9022a000401d84030ba217342ad85970a7a0bac03180ab053602660388065169101ee08585f90c2227d46328b4880eb1b0c09440638b9a16dc02d803b000202ac08a82d900bb2d245e98aa917aa122c05240598b6e3a8c3eb8bd3169200e62458bd4800b05b40bf840300b604542e885cd0b2e156c29e8d37000a0c84191857f007201742e980630012016202ec5d100b605fc2e6855b000a0c8c20185970a7a0b440b6805d03560b2c0d8405d880617342cb85d10ab614f402d817f000a0c841918039046e017201cc04d0071017621b805c80c70c8c19082d10b6e0dc40d680491d6e11fc01cc0f906f600e202cc5d10b9a156c201803b000205fc69b829b0a3e0dbc14f823d00a718e45e44005800a162a01dc0530452016c08a803b02ce03940a58da50c0a0b041ef8059008e06140c580bf051e07e43828d53070e00b438f810280b3014c114803b0c0a0394160823d04f6093c6d2816702ee05e402d811505b2018c207853b0a66024417e8e4f0a3e0dbc0ef81dd0c7a1c14042807b0472016450e856d144d016602c824503c6042c5138a5500ea296a03dc9db140228144e989df0d2201d619985f70c161c9a031c053045200ec30280e5058208f413d824f1b4a052c0bb817900b6100c07c8063013201d424e849904ed01d603a807a813308a46a282290c0a0394160827b049e157c2ad832b090629c411c8a1280f71e4c29e40758a6a372a031c1150ba217342bf851f0ba60dbc00482a480770f7c08a803b00c61d8c15d406380ea00ec031805300b604544dc807b081e14cc1f98571012101ee201853d0af2026203ac05300f6018c02d807503d2397203dc03b00c6014c02d811505fa0d6c72e8075850e16142ad842c807700ec03180530452016c08a85390a6a14ec1758d53030201d404c8323013e01ec12980f70336026c23f409f85760b040338242813308a472e832d00d2090a03dc5390a6a0b3403d809b0a7614d421b842c80f7126417440758b0a323472e403b80c6014c114805b022a038407a8c7d00ea02b4130826b0a7214d429d8d53056601ec1dc81db00760c8c07c84371cf210b428f84f280f708a408d406380a608a408a85d10b9a15d42cb80630a7a01d405d82f303020f7c03d80471cd202640cb407b822a)) (q (ReplayFast.packedGroup 6 0x2e40d280db04e60204192807100a102e607e81aa816b066409140a7885e06b2050c10b00c5027e70c8161062d02760a380f68103071c0fe407f81023732030c22b030901760a780ba80a322b445888af114e22a428088aa8073138c7594009801201fa01bc543111100d61d8839c802f35fc6df845a801708ac734400583fe2052001c3af015600140a6800300c2070c06f80d901ce032403c8cad0ae6159c01b80b501ae002c2cb800108120ff4203853d1a3e056400b805d006a00e40284099869e2022031cb7b17820b7c5514061800a05340018d1c806f00140a680b501e9005600a887d110a21fc0df8880802b005407480c0802b027c04e85430d92176c00a885310be216c173884c802b213c2484003800a05340708481016a000c68d8dd5047e174c00a821b18a21292003c34f1001000e002814d01c2120405a85b30b5e16dc0c981890382002c2cb80f90ba2115c1f280e50006001c0388c43006e0cfc1f68c84806f311c025843d0002018415081f704921c14014802d01da043c0ac8093021202842fb8cd70c062c0c5ed803717e901866238203039a0ffc25240078902115c1ce8193031210f400080611cea0a6c68282a103ee001c02584f10492102c08780b880c3115c0c4800100c20cfc1258341190a13a40318d1f00d638541c4856e80c700040b980a680c310f40008173000f018c030800719ae0ccc04c4007957a1a545814003800a002c07085b70b6612040a680f90ba2039422b81c107ca16bc0c9843d0002000c15d82c3054a01ac11181f709d213c41248705000e043c038809310e621b443881bf10dd042e66b8da081cb115c0c9818908d607040a68001068e05c41ae824b01ca091c08582a081cb07041f281b50576080c05280e5024e135c67640a7857608bc00a85b1014e1c6a07cc005029a038424080b50b5e070474c80f90ba1042e00184b481f300042cb80f8820701c445888ad115606fc45440f988ae05046ed81e103ce0ffc71882d681d313dc04e8d710d92235446888d30bb611b424840e18ba215cc22b84510afa165c00080e10a36174c15f839706fe00a2070c0050ba2115c070857308a215f400580d701f205dc1ce81c107ca3a5c000810303220db4204840701d2335c6768017802e0aba081c5c509da39ac74b81c10b2e00041fe81670a7a06cc01080c481f317442be80f5880e0502074cabd17f22ffc5818bfd14aa28041d3800e81cb01c457b8695155103862e885731d2e00142be81c105760b041118dda81af05e400240c19216246449981bf124502f641d82a91015002e00585970ba215cc0c640bb865e116a05cc02d0e0a0e0205bc6830a4902d62be8e3e815b04d409d8ab2804f051c71f845b01020edc0138e3c815711442e840a984a209fc11c4005800a174204bcea918ce025a049c0a901262af416f8b868153024c16e82db1529029e5548bc505be2df2052c4f709f61822002c0050ae6051c228859701f9028644a88a3113e06fc44d409f90ae217443581bf10c902762a186228133235c47388e3037e23aa049cb8315660b845ed40918446098c68f853c811f098c15d4087811e021a03fc07f14ea04c45444075984601d2047c0d503a1021e0e880d313c901ee0188033005e272203ac2a31982116a039c7c705521f12038c07117c22c1c1828bac80e301c457e830115d501c618183071749018e540869515b501865608695160d017e06b8093085e030a002c0050ba1014e06a80aa807f147c682403b826602aa009ccd719d90036765842a801304d40ad4005800215f42c08005080e003401a8457001200fc009805e806b085c107821500762e12009c5730b0211442be8567006a018402983a907460f7c22b84510ace00045f58c15002601e40318b930072102456640639c7a00ac1cb4013809a116422b8567010610245888acd020200e42ff80130c6a086c18e8305176d014e03883df00a6018a032c08718ca02d430882a90779014e08085f90c223aa201ac00100a60b8c1ef800115fa00d43a3875f0eee1d44390854319421afc64a8cf30ead00d609d8035196618cc18f840914f63b9c16e8adb02de2c0a029c59700a60194038c3df161501960178e4280c71024563405393f22764098804103b2274450384011c4214f403c8cb500a6175202fc4070afa017c1ef8b5e80bf15f42c08009001a115c01f800500be0f7c571405f968a07641ef8409151900fe06480d501a60f944f2400d8812101c00480050b02115c2be800100b200345508bc315e22f1c03f8101075201042fe81d900e600ec5bc400d88ae00140048059080e16042be8001001a017c1578e2101ba05bc031813b007e2ab453b89cd04f22a9a01fc13b00ca2bec57a8a2515e60ea401f82dd01d1019609d8e3680c72a1c5a38adf02ea2d2a02fc57d0b02115c02c845103020d1c1578e2101ba0b2202cc0c907ce0742006c03b001900260bd8008807708140dd820a801b084410c8b7e801300142c084570afa159c2038009007600346e28ab2801b016410a80d51b8a003456640599b8a2aa201dc03b00b203546e2805d97ce2bf45f583a9042e076202ccdc5178900ee01d821501aa0e4c16e817f1b8a2ffc581817517ed01465748b9302ea2e3a01dc17f1b8a00ea004c58108ae00246e28b4e801300142b9858108ae) (q (ReplayFast.packedGroup 6 0x3c2b18e95129e004c1b68083004605bc010402381b603140d18025087500862e8803d084e05e40d6400f80b205bc0bc800108a21744006800f001a114c2278185044608140308451000232ec0be817f00f6003401181af18760082011c427053a0202007c45307e6113c01180531b020084007836906b9016e214848900b60cda041c8a9120a233c145883a8103305c5b580ad008a12ac65a407f8ac6170202cc00d07763722021c4f71c96344a010cca506e500360bc800c8023297c1408285148d00360b780ab02fe00440064013890230b2008c07f08a210242148799080e010c0088b4d163e2d8c5488b5313d22d840788045026e085406983a30bc5004603f83bf0812016400980210021004e03f8429028e101c02183bf00921024009405988122c945578059012d010e6dc82f305d6129c2728e0c80270f7c0758083044e004c021400d88220f7c0438b1316d60034599405b80b626ea03fc3df02fe01fc2288799015605f40bc808116d501fe0bf80ab02de05e4043807e81030a7456781350062021c6108bd9042e1e5460b407f96d610445998b13001b04bc079800c80eb016c56b85ed162d019627b8e7280bb14441e7405b87f61f5a029c423085206b2028c92f120611f448e4043959e2fb45ca81071d5100ee2408ca8804f158c74f4023835610940d8402181ba388200bc55102aa2432008cb6b159e009c599400f856e0ad404140098812000c011802100a2004400b8003004600840288009089a003c02183df007602d406b401180220082028cdc31a95010e65e8d4b013a3ac201fc3bf0d75008601f800902da003c010800301860304071403f87be000c01180090ab6017c616803500421f4401ece45183d008600180231b860024226800f0041009e06a80968043008c004816d0359003e0bb80098006008c0078009185a101c6e780e0801f0024060800f004e00840048003054633e406c400f8042352c0018023185a00246e78003004630b401a800e804f00840048d46802b00542e040218012000c0118dc3002e0024060800300420274013808716d62b3c09a81b70c2217e40808b12804300840c080278006008c6e18009185a044403f8dcf002e21641008d4514222b3c1d0816704162ccc5ec80f11772034c021878517d900860b780090006008c1ef81791b86005c06c40158b8614d46b9400f853a2c4c5088acf182e307c0078a6c8027014c04440118ab6165c0a380fc8013016c0088023000600546af80b5001233dc063855b0b2e03fc616803507fa14f419d8165010a0f7c0e28c1f14da2b3c5898c1707aa36d2008c167002900262ad8023000633d42cb801501fe357c05a83df08ae116427684e3185a00d41af8cf70ace10f41b6819d030e07141fe816f0a7a38bc1cd82d70032007c15d80eb0026020c10280090b0602ba004c2bb07be071400480650021005602d85970046000c2ad83fd0a7a005401081811abe0ce42ad82988043008c0018cf5002a13b4271855b0b2e05e41fe853d080e11646d78cad00f209d468f84a6802b165c01180030ab60ff429e8459185a357c1b680fd004200540c080a700f20324714875d07be020200ac4590ab6008c0018cf51abe0db422b84ed09c630b41af8cf7087a06d40e08179007a004e13a83df002a004c5ec4023804e05ac013816d090a009c0c480230182067c0e28003034230fc02d807f1c4e10f402e82f1049e01d401f805080c7033406889c280470f7c013816d0045014610081028047014424240118142008c5518bc100c62bcc5ce8b7b042238cc09b801080a3156c04880270b2e000c07f8e4f07fa101c6f4815f00a20aec69d8d3d1c5d014601380910ab6165c1fe815f08b2067c0c483bf01d6016c02840e789ee150c37840e580f20c92048c55b0006165c2c383fd080e024201fcc3f007d02ee0e581fa80a70354225403b80a600ea03bc307060a2f92014cb0915de0c045804027804e01dc23580ba804f01dc01480030182101c204805b01ca060401381a901c5009e0018c3f1b9e009a072c0770052000c0608407081205340bb818f032638fc0708bd9142203ec0724077890a115c204802900ee06046e2855b0006393c226800301c72dac5998acf01c6025a06fc811069e220a03bc40902ee0ff403b84590052000c06f8daf195a03246a58bd901cb30045898a1116662b3c12c81f481bf10241fe807702ee115c2ad84070052000c0e0818f032606543748e4f1b0a2c4c6088c1714222b3c06f83a301f6076410282c0804f05042528d9f004e06aa01ec03d00d60b0206fca6d166630046038bd906663b8205dc0bb0fb9024629e8141094a0bb41128d1e8053102406f8029080e0ff42cb805b01c2373c2b080911a7601d2070c14100e9037e0018029018205e40bf80d9810e035e5998b6b012e2b3a060c3bb05f2116a05dc7d30faa1f7c64587ce80cb28440328a6c81730e8c65a408181022daa057cb13159e0a740ec408196262ccc5dc873517d900a6242805b005202041b6835c810300a42ad80030b7e138c02d835d0496101c70a40299d3200a402d845908ae156c2cb83fd080e0504028c4cb010638c400f8cda80533a6402d83df08b2156c2cb81c1015e0ff402881a90b7603ac29e8021005209a412f83c680a301e41ef80030b2e16fc61f84e309da) (ReplayFast.packedGroup 6 0x1c2a050c7190e1e357c2358dd50e2a253c38880d50e2501d637187790e7a08ec28684f706be253c3a9875900ea12543a6858f014103be035806d0ace133425f8c2080970d7c2cb80670096011c035829b1dda145c28f8eef09e50336033806b198e0ae2024c049162501a60258bb88007173437180030b6e3754235806900d6120406683250e9a00043dd87ad0f3e03561c78511078a0c346fb8676819b1cb4025804900e1030e16380d680eb37543b240038e9a1d64001846f0ec1000e03a80c3019a3064001804d00921e7c2b18e22819b01d4061804d009210f42198752818701340248b0f0822030c00485231825030e3b08dd50f7614043c340758e9a030c06680d501de01d43b040ef809a012423c8b0f07d61ee405c86770cae1e3427e8c8b1c9a380c2f08c1281ab030c066874d01aa1ee43d28139087a380c3c640d5818603343a680d51d421e7a06ac0c30e9a04e4024847d161e01a40368591081217b456540cd8e9a035406687a281ab124c3e140c3818603362c885ca81871ea43a6804d00921ec4195879b161e324c36b8c130bb6105c35540b988de1b3a058c2bb05ea0512045c513011502562ac80d6800b001415d81448117155c0f984ac80fb057c0d7406390fe22ac189891680af21f4066888a809f102408980c30b1100d601a83b30b0900ce23886770daa0f24230401f8a3e32bc1b583348037006c52c8179003e270c00d8a590276294c0248a2b00d201ac51d808b025e06dc3088325029217e416c86911441007e00d817f14b1006e00d8a3b02ee007a018cced0289007e00d8a3b02e6270c09d8a530096291c0248a2b00d228840188a41003e1ccc510804914560b6434885fd0096291c0188a410276294c176812d003628ec1a3804d14ce01ac0278d6f093a29cc10683a70eaa18140a2403184b61c8a00fca63009228ac09680ef009a299c30f81048037012c523801b0066290401889c300c6007c5108057012a08341048a7300fa051204ac04d14ce298c1d180491bae28aa02bc04b148e1274539820d0129007e035801f03d6093c0248a2b025e015c2068a6280af01345338147005e013c1bc85e50c8e175c2f48057029500c600d8033148201ac00f81eb0096291c13281450412035408d8049145604bc0268a67009e00c404a80b914c502560268a67009228ac24e844714e500ce0248a2b0096291c034806b0066298c058817b14421c8c127809514d902c60198a630096291c0248a2b1386096c391840d144100ce0258a47040e00cc0248a2b025e0134533804f074602c44e1806304b6175c39185e7144219b40a5c16b146102c6058811b82f62882058c04b148e0124515806900ce01ac03680b08037012c5238049145601a4033806b00da0454510811b00c603540a2801b148202c6391824f0161006e00d878e82370b640248a2b022a288434885fd0c9a00c4097804d14ce012c523811b14e6052c520849d06f2298a0a5c2d9009228ac08a8a210d2217f430d804b19a6291a0a3c3a3074a298c2058a6e8277012c024813b0e5901f603e8a6c828b0f7c5ec40cd90f6221c28584fd07861c74390888308de359c6ec865b0d021a8c15e83db091e39cc72c83a7019a04f425b41438aa637ea0a0cecd1c3a162a09fc51f0b7d04ee5238305145502be2c780ae8273012467341378b2a1a2209ac0cd07b504ce2af8e0c82630d2c440412b8fca1a8202ec55500b904a627b8e52824f1abc430409f9c32027a055c0ab1019022e051808a82471534185411989f20ca2074c53f01d100a60148303023104863e487dd06261f2a03bcbb100ee2c2205dc221017504760068008813f027c0b1802c823708340de4119860e2ea207cc0f910f5044649e888b062622da008c011179a2e8c1448a4c820324ac0808882821f151c5ef410d87e610da07bcbfb01ee2ff2002c005126d042e415830f108d042608e832480a31a645e44017802e0142083c5431a65040e11381ea82030c4c45740ff88de196207ec46f0a3103ee46d8313114903e647c8313114d014e029890881ef122c5aa40f5994631a423f40f38d5a174203cc07905a903c6236867081db143c49840b7816e123a075cc8109a61e0a074c4bf1d7e323c03240e58d7a17c435a84d308b9038e25e838d0ba6235a070c4bd00c90376263877c81b324c40f9884481af0fac23684dc81a7150421c40cb8a8e14fc2b540c99d26247a063c6a90c5232aa061c2ef0b0903062638740816b22044568313124102ce29f8ebe815f13fc35c409188f2164c2888090815b36446c38d79103902ae154883c814f051407e4091871e12541f586cf07ba028433b80b304621a3404882a4813b027433b40a1878a31ec186409d89f20f6202ec38f00b902460f683d2811f049c494408d88f22592045c063019628ea044cec705f203941f34085844a07aa041c08d011619f2040c21f017501ee6bf8d0680eb326463b406191020d3c407405b925a23541a5888280b3174464f405391520c4c43e403f86c622ca011c36d129d00862d084d90b3d004e64c859f0d7e325461386a6801f1ef4497400d80b20034212845108a6113c2e88b130bda05f4567400d88a21744006800f198630b404782bb007e376a007c00f08a217442298451089e05f402d8074801f114400685d107e6113c02c82a7068e)))) (q (q (ReplayFast.packedGroup 6 0x39c44438e611c3208140fd4027803602344948027126e24544948939123e241c46c830d0cf21b2447b815509fa09542638d5702a2323402b4027923e009c48a8907007200ac18640399272247c64588930696037a015c9390a7e19e464a86c90cfe357476180471041009e48f893911ca012c470401b922a1734494891f00ce24e41f588f71ace18a46448c8b0cc624dc49d852d00361414060401d86b203ba00ccdd1003201fc0a4816b01e9006602481b100563a54013844d0032012401581b11d2a06bc08f807f007a37442cb844d02920aec099847f08a203d462781151b4638bc07b801c8033006406d8038805701240d881af00ba156c02f802a80bb17446e1844d005500f60148d0a805736c40c040118022056447f802b00122452015c01102b2245400881590ab6244448c84f7121e039435180e10b0900460088159001210f40158907037e247a015cc3f02b200440048930802300442ad8589006a05642df84ed09c604fc61f85970ce6029c06b802b028a0a0401e402b8b0a16241168c7d057601ec69e81e90806044c13b4011806a05642ad813f187e364c1cf839d076600ac2c68e6d1b7e004201ac1590ab6357c235813f187e056c004803510ce214c1c780cd0d5e1a3c33082bd109900d601a855b027e05640ad80091abe11ac61f8585097a210c02e80eb0d5d00d62ad813f00ca05640ad8009187e165c01a85890296029c06bccff180901960ac815b0012156c2df850509da357c235813f187e057427b806510a2033429086a30bb2035c375834718c6209a066c4bd0199019669284f700ca1a943518c8101ca049a0aec86b10ae21941e28d2500b9056e2ad813f108905666af84810091055e27f8ef30a3220ba0aac915120e24a4498891f0a0223da0a8c34d1025008633d86cb0041051e2e8804508820012055c001015503be40d80ee81cb325c2ec83e30171001e41a80071045038e02b888081bf03946c340c3986a150c2ac80c281af325c2ec8020813b14bc04e4019803200e2069c51b187e15fc737407781be24b2028c08f00ee33b40648255046900a607185610ab61514014892b00a214fc3eb8e9b0202249c48181511251014649680298052035c29a87cb01a6057c6be8051116d035e0148e990f95034e45e80e280530124014855b002b0db40af85d1002902b62e880048053051c2dc85af08d614d46b280490a6a35dc07185610ab615140af8e9b067e0d14193834708be02b401486c5022e199432880d70882034c20e888081af2224163854301ae24820a3c04902be05542dc8535067e156c0a3893c82ab01242ad836d198e174400f8030828f158449988b701c60d5c4458541058e248c4858593028d038e2b0855b0ac614d40718913122e14fc0aa880d02ae20f4681834719f61b14328835700c6152448a41578ac605542ad827b0089055629a8359029b053402440e38ac62462022c5d10089012e1f580b90cea1994025841b08d2038a076c72b11f50236076897f011a25da0a8c50b0d0d014641588a9115a1464400401d803a0f7c0288810815f0f1461a86c70d7e31fc057414f9d7e1b1c337865f09ee11bc63886b70a5e192a097c5cd0061011615d812e80830114020841e829b0db469c414b919e20ec1b088a88293172c2b18dec828f0fac2a584950a6211a2095c5090256148209dc2bb0192051209cc4f70b361b242ed86c70cde11cc73b8e730826123c10b83ab0886136a00cc51f1ad20062097c077028904b600088808237147c64140d981b222ca089c2eb0a79041673b8dc11ce503fe425882b0aa6321c28a883a81d3057c02440cf9d360122036c36d00931f6c03687df0faa1b8436f87d701d21b1c35f86c90cbe19bc64a85db0fa213dc1e2850b08de019473b830d07b60f5c246848f042e033c1d3804881d304143ef406d8fbe046c36386bf0cde01b43eb87d10a7e1f5407f806501d20e3425e8112823702cc3ef406d8fc21f54613806d1d69044e2e987d8820b1bac00087c881df05dc69040ed81da257c236895681db11cc237896e8163171c05840e58d9211b42208c3081ab0aac1568cb2819b156c2c24031857600c2055c35d1b4602c201fc8d9007e24ea03bc0ab122900a6014807681630f7c60040a98a12142c48640a18476189204fc677013b0f0428584f90cae197c337867d07a233940548e7681230aec302821d0969000e0b0800280eb1734058406d88e21f5a034c8dd00da01a446d855b00ea236427e851f013e11ac2db88d3119e0244186809d11ad027e03488db0ab63a5c3e6406991aa01a4467404f822a013a03ac06d0f9a0dbc61f88d711aa234c28088ce80d314fc220806880db234474a87cc80d7150c29f8889000224da034c4730ccd019e6c5898508da25f2026c4ed0b6a318a025c53f01c9012609e8d7a8007000c04f40478006090a016c003005900f65778bb3082e2eea00dc475086a03b2001c067000601b41f240038ef2000c3c0876d09ee1d6464d874c80071d34001804b180e1db4023804d007a012403486e3009a305c023801b00ce01ac240836f00120b040a2897b1839012e3b680a100960d7c03a8dd50dda1b740f9806880eb01d466380cd0b620512050c35f009601d406a80a10db503561af804b00ea1c5c6ea80ef0e2901d677685170bb9012e3b6804b00ea) (q (ReplayFast.packedGroup 6 0x542e8855b125a33cc33b865f002613e4424890b003a147c015402f802622dc2ac892d0a1a0fac1e184f919e603c433b8675192a195432b866f0cca19fc01783cb0a421494020848d07520aac221881e804f22dc67480270092004c018836f006a24f413e892c80630f7c0098857061a26d404f402780260f7c46e823b0a1a0f0c27c89b5026e074c000854f00b50056024801519d2120474a856311ba21246f6823b006100561ef8e9511ba24b44248595047600540138031925a242c1ef84810026248c23789b30e62138200ac90b090216d417b8922802723ec0248013002a1d0c3a388f510f6150c00d88ef00623a5409c88f08063004c00d84f7002a000c076887b0a86167435f8637119a20e418488a6802723f400d8049006e0d7c0198d6d198e00c40094037800223ec27b88f511e621ec45385430285004e47d88f3002623ba019c8a7119a23ec00a84d510f500c643d809911f500b603b802d1b46001400d402d9b460fb402440058006173c005812f027601d40028471019500ae285865f0cde348a014c4f701ca11bc22240278ba200ea011c0d113fd007e1a580e2803b2464499890b0d3a23ea005c1690016006a00cc0070091002e001893f0032002c00f801d1a6622d200fc01d0032002c2d340198032000c4a0401991f600642848359003e008c2a3835f190e1b543378e590cae13e4095800301620f3401285090a8e321c36986510c5613042a08331049e0d4c320800306ee21243bb88b7058a048c06a402583aa0122011c003131a261c4a8892b0a120f0c27c80330cae19bc7438e5901460a9c690401f91162224001801d01661afc6138055111900761af8019998e012200ac0010035004649288d309aa22b2004c111001602d408080090216014c0a7801a801304440088121016a002c00180090b3e1afc64a8e9500c60c340294011927e044405a80f9193a014a005c53f006d00260888057069603ea003c0071ada20fc001884b00362124412815f000e30ac3fc834f0a1220ac2a986b11081001e001801b06be212407f86d10bb2000437588248007001c00e836b00060d6434d8247003e147c0038c230092024474a8e670012057c0928ea280130dac34d85d10092091c00f80070036000c08e819f001634346be8d091d1d001e024800706da000c1a383df02be3a640bc817f02fa0054043805116462d2404b8aa8800f006c1b68003023a3a640af824b1d3600a428f869b004e01bc73385d1017e386c01680dd0281000e06780490046000c1f683df1c32006400d8e9902be1be40038d8506820cfc00485d11d1e02ec08180711b62024c412400380460fb4193801100f2000c01280190052166400d80c51d32057c37c80a500ee0d0442780a701023a8c06981b50d82123c05b868119da08d46b380c88047386400c8599004603a473a8d8f068201ec04284e909da093403c8089048203145e48a010d3208e452a40239c32006c1ef802301d239d46c28d8f057617445e484551a2e39d46c7803d067e01cc24080091d1d008e00c804902be39d46c7803d105a20cc41a8831100211ac2408156803b008c15d4019803209ec0158e99003900ae00c81b5003600ac154827b011e33b427b880f1016008623780e50d99006603680290062171400d802b0552008413d8019011e33b4407880b09ee053c29585431bea0c441a3804c803300c401c8e9906b200646a74031807200ac024801b055209ec240819b00620d1c74c801b011e33b4407880d1de2202a018c01b1b1e35540184039807201f40244039803600ac154827b0092120474d8e990063023c676880f101a202c07387fc805700ac024836d00363a6c74c815f049600c437c84811d4e378c08e84e309da0d146308c691c2900c601889111106240c408891d08f202ba018c03111fe22a44058901018621f2018c4f71cee1a8c2ec80e5101e30d4440402b803614340248e99125a242c491881708de08cc08c88fa80430084036801080430084011ce9900910086015801b0046002413d80ad00420514154808f0622051c1938e07100100ae011827b0056006c0568045004200c40a284f70a7e023c05e86f1027500ae16683550299008e0118048804f0dac08d40218052016200dc9070036012401380210056247c49c892901fa204a00ac4811d4e005428d80f502fa1be2015ce951089008600d8049004e3a54422801b0092009c0158347123e24e449489071d3222cc23788d9004218fc184402b9d2a00ac3bf851b094500ae015803f022e0d7c240859700721744099847f058a0e34459808b126100e62408e95123e00ec27184ed1252241c06c8c5b007100fe2408e950ac6247c35680f31c461dfc32e8929120e036401cc46f177900ae1f984810ac6378c00c8ded08a211fc634869e804f009c49b8039127624e429f802b194223da015c91f0d7e309c36c8965123e1d3c267802a807324dc2a3898b1195009e00d802712760fcc2af8d371252247c49c803f0c1a23da013c01b08a2009c2af8ce10b9a013a013c01b004e1734671402b923e24e464d8906804f006c02484510abe1734143822d0212026c086401b8092247c49c892900360234013836d0ed61d9c48a8907061a19dc64a86570cfe23dc0aa84fd18ea09547018c3d091e146c7578543068e10fc22180d1196a) (ReplayFast.packedGroup 4 0x150c1e1858f11720b1c00585cd0039002e00585350a8a15742af8d0f126a246c0a9849507d63454233401d802a22342a1800b0a06337c25e84c7126a141c00a84f71c91005e10b83c1002a13dc32b841907a20ea400b8495092e26d41c285d10c9e159c32140178782142c27b858f09be134404180a0802b005c4a080151232009c4964015925a005400b894108e2248a00ac0171282142400a85a50aa622da00ac6d5002a007400b89410cde00a200ac015002f168c00b4015927a250449680210daa19bc00a80299be2004a00ac029082224f425f8015126500a649689191282009e21a86d1192e009c00940218dce242a00ac9191216142c2b285d1127a004c27c83c1125a0f7c4da89b7002a250423b86e70daa197c337802b0cfa1adc28e8848803b005425e85cd050d00560018014802f000c00e4007802e02a427b800719360f14072802100521dec32d86a3027a04d41eb81051c49001e00b8031121900160008049000e14340af80030b9a001427b8033198e343c009835f058a183445c888d0a861bac7248095097a0a1c48d4033800601d42388031818e004a017c8770a8620dc0a788ce80230044440401d803a2502013c91919e6248a00ec923002a0074013847908da259a013c97908de256200ec0151232004c01780270786))) (q (ReplayFast.packedGroup 3 0x4003800b00121424009801509ee003c09685430019003e00a80c7078611942388910801b2474372890e801300040058009002a344c363866f002a001c2e68287097a04a2005c007000a004c00a8061069e031c2388882801300040248015000e142400285d100d602ac0af8d5d021e002419386bf1656309c2d2800b005a02c2005c5d1001a05e40be817f17de2d4c55c802309163172002c005000f249400a8007125d001600280150002004400a80050002004c0638471110622bc0078106800b05a40128015001600642a18881000a220a00cc015002600644568005115d00662fa80188017004c4928015111a) (q (ReplayFast.packedGroup 2 0x540038001000a000c0048069005d002600a8013000e000400280030b1e007c12a8d130d8e1afc64a8049001223fc74a883b02960b4c43e4009817211bc04e4007800200140018013002a13dc09688d30262150c480850b07be167472486c7002e010a002c015000e00140098009101e031c23888108013) (ReplayFast.packedGroup 1 0x36001400080150006007c00480070026012444189030a86356417386bf122218dc74a8841061222ba001c009000a000c46a40098026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20295 : (runProg 6 (evenMask 217) (s20295,get4 s20295 0) p20295).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h40 h64 h78 h91 h96 h103 h106 h110 h112 h114 h120
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u106 (R u78 Z2381 78) 106) 110)
  have u102 := (R u110 (R u106 (R u78 Z2392 78) 106) 110)
  have u126 := (R u110 (R u106 (R u78 Z2393 78) 106) 110)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s20295 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5089 u32 32) u91 91) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z968 u91 91),(R Z6842 u40 40),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u106 Z2166 106),(R (R Z7758 u40 40) u64 64),(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3420⟩,⟨⟨(R u68 Z173 68),(R (R (R Z5344 u32 32) u96 96) u109 109),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1134,(R Z7062 u40 40),Z1134,Z1134⟩,Z2446,Z3759⟩,⟨⟨(R u65 Z431 65),(R (R (R (R Z5600 u32 32) u96 96) u103 103) u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1346,(R Z7247 u64 64),Z1346,Z1346⟩,(R u53 Z2763 53),(R Z4174 u120 120)⟩,⟨⟨(R u78 Z699 78),(R (R (R Z5821 u109 109) u112 112) u126 126),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z1706 u113 113),(R Z7511 u64 64),(R Z1706 u113 113),(R Z1706 u113 113)⟩,Z3097,(R (R Z4468 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5161 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1006 68),(R Z6900 u64 64),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2220,(R (R Z7842 u40 40) u64 64),Z2220,Z2220⟩,Z3503⟩,⟨⟨Z225,(R (R Z5399 u112 112) u120 120),Z225,Z225⟩,⟨Z1179,Z7107,Z1179,Z1179⟩,(R (R u114 (R Z2607 u113 113) 114) u122 122),Z3826⟩,⟨⟨(R Z540 u91 91),(R (R (R Z5629 u32 32) u96 96) u109 109),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1435,Z7330,Z1435,Z1435⟩,(R (R Z2880 u40 40) u64 64),(R (R Z4263 u32 32) u96 96)⟩,⟨⟨Z747,(R Z6400 u64 64),Z747,Z747⟩,⟨Z1818,Z7576,Z1818,Z1818⟩,(R (R Z3182 u46 46) u64 64),Z4610⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z5240 u32 32) u96 96) u112 112),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1058 117),(R Z6958 u64 64),(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2248,Z3602⟩,⟨⟨Z328,(R (R Z5474 u91 91) u112 112),Z328,Z328⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z7139 u40 40),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,Z2683,Z3874⟩,⟨⟨(R u68 Z574 68),(R (R (R Z5652 u32 32) u96 96) u126 126),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1497,Z7420,Z1497,Z1497⟩,(R u57 Z2950 57),Z4411⟩,⟨⟨(R u78 Z786 78),(R Z6725 u40 40),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u53 Z1874 53),Z7633,(R u53 Z1874 53),(R u53 Z1874 53)⟩,Z3260,Z4727⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z5287 u109 109),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1105,(R Z7010 u40 40),Z1105,Z1105⟩,(R Z2316 u46 46),Z3686⟩,⟨⟨(R u68 Z372 68),(R (R Z5538 u103 103) u120 120),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1305,Z7191,Z1305,Z1305⟩,(R u53 Z2736 53),(R (R (R Z4071 u15 15) u32 32) u96 96)⟩,⟨⟨Z637,(R (R (R Z5730 u103 103) u109 109) u126 126),Z637,Z637⟩,⟨Z1564,(R Z7467 u64 64),Z1564,Z1564⟩,(R u121 Z3036 121),(R (R (R Z4444 u32 32) u96 96) u112 112)⟩,⟨⟨(R u114 Z897 114),Z6780,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R (R (R Z2079 u102 102) u103 103) u120 120),(R Z7699 u40 40),(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z2079 u102 102) u103 103) u120 120)⟩,Z3353,(R (R (R Z4990 u15 15) u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z5115 u32 32) u96 96) u102 102),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z976 4),(R Z6863 u40 40),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u110 (R u106 Z2175 106) 110),(R Z7790 u64 64),(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,Z3428⟩,⟨⟨(R u1 Z180 1),(R (R Z5349 u32 32) u96 96),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1146,Z7071,Z1146,Z1146⟩,(R (R (R Z2451 u103 103) u109 109) u112 112),Z3784⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R (R (R Z5605 u32 32) u96 96) u103 103),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨Z1363,(R Z7264 u64 64),Z1363,Z1363⟩,(R u53 Z2808 53),(R (R Z4203 u32 32) u96 96)⟩,⟨⟨Z735,(R (R Z5837 u109 109) u126 126),Z735,Z735⟩,⟨(R u114 (R u106 Z1746 106) 114),(R Z7530 u64 64),(R u114 (R u106 Z1746 106) 114),(R u114 (R u106 Z1746 106) 114)⟩,(R Z3101 u122 122),(R Z4502 u102 102)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5204 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1013 68),Z6915,(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2225,Z3566⟩,⟨⟨(R Z250 u14 14),(R (R (R (R Z5432 u32 32) u91 91) u96 96) u103 103),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1186,(R Z7112 u40 40),Z1186,Z1186⟩,Z2613,Z3830⟩,⟨⟨(R Z545 u91 91),(R (R (R (R Z5634 u32 32) u96 96) u112 112) u120 120),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R (R Z1443 u91 91) u96 96),Z7351,(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,(R u57 Z2916 57),Z4303⟩,⟨⟨Z751,(R Z6492 u64 64),Z751,Z751⟩,⟨(R u4 Z1834 4),(R Z7587 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R Z3234 u64 64),(R (R Z4624 u109 109) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z5245 u32 32) u96 96) u126 126),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1065 117),Z6972,(R u117 Z1065 117),(R u117 Z1065 117)⟩,(R Z2266 u42 42),Z3633⟩,⟨⟨Z334,(R (R (R Z5492 u91 91) u112 112) u126 126),Z334,Z334⟩,⟨(R u57 Z1242 57),(R Z7158 u40 40),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u114 Z2706 114),Z3878⟩,⟨⟨(R u68 Z586 68),(R (R (R Z5683 u102 102) u109 109) u120 120),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1505,(R Z7428 u40 40),Z1505,Z1505⟩,(R u57 Z3001 57),(R (R (R Z4424 u32 32) u96 96) u102 102)⟩,⟨⟨(R u65 Z845 65),Z6734,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1931,(R Z7646 u40 40),Z1931,Z1931⟩,(R (R (R Z3312 u96 96) u120 120) u126 126),(R (R (R Z4939 u15 15) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5296 u112 112) u126 126),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1117,(R Z7022 u40 40),Z1117,Z1117⟩,Z2321,Z3726⟩,⟨⟨(R u68 Z379 68),(R Z5563 u109 109),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1312,(R Z7209 u40 40),Z1312,Z1312⟩,(R u117 Z2741 117),(R (R Z4090 u15 15) u109 109)⟩,⟨⟨(R u78 Z683 78),(R (R Z5737 u103 103) u112 112),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1593,(R Z7477 u40 40),Z1593,Z1593⟩,Z3072,(R (R (R Z4454 u32 32) u96 96) u120 120)⟩,⟨⟨(R u114 Z908 114),(R Z6792 u64 64),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z2083,(R Z7720 u40 40),Z2083,Z2083⟩,Z3375,(R (R Z5021 u15 15) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5120 u32 32) u96 96) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z984 4),(R (R Z6873 u40 40) u64 64),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2189,(R (R Z7807 u40 40) u64 64),Z2189,Z2189⟩,Z3470⟩,⟨⟨(R u1 Z187 1),(R (R Z5356 u102 102) u112 112),(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1163,(R Z7081 u64 64),Z1163,Z1163⟩,(R (R Z2479 u40 40) u64 64),Z3792⟩,⟨⟨(R u106 Z476 106),(R (R (R Z5618 u32 32) u96 96) u112 112),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1394,(R Z7281 u40 40),Z1394,Z1394⟩,(R u53 Z2818 53),Z4220⟩,⟨⟨Z739,(R Z6077 u40 40),Z739,Z739⟩,⟨Z1787,(R Z7554 u40 40),Z1787,Z1787⟩,(R u57 (R u53 Z3116 53) 57),(R (R Z4522 u103 103) u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5214 u91 91) u109 109),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1023,(R Z6931 u64 64),Z1023,Z1023⟩,Z2236,Z3583⟩,⟨⟨(R Z277 u102 102),(R (R (R Z5438 u32 32) u91 91) u96 96),(R Z277 u102 102),(R Z277 u102 102)⟩,⟨Z1198,Z7118,Z1198,Z1198⟩,Z2648,Z3854⟩,⟨⟨(R u4 Z554 4),(R (R (R Z5643 u32 32) u96 96) u120 120),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1447,(R Z7386 u40 40),Z1447,Z1447⟩,(R u57 Z2929 57),(R Z4334 u91 91)⟩,⟨⟨Z755,Z6561,Z755,Z755⟩,⟨(R u68 Z1853 68),(R Z7604 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z3244,(R Z4648 u109 109)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z5260 u103 103) u109 109),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1079,Z6990,Z1079,Z1079⟩,(R u106 Z2271 106),Z3641⟩,⟨⟨(R u4 Z345 4),(R (R Z5512 u32 32) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1271 121),Z7165,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u53 Z2722 53),Z3882⟩,⟨⟨Z595,(R (R Z5705 u102 102) u126 126),Z595,Z595⟩,⟨(R (R Z1521 u14 14) u32 32),Z7442,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,(R u57 Z3011 57),(R (R Z4435 u32 32) u96 96)⟩,⟨⟨(R Z859 u113 113),Z6740,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z7667 u40 40),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,(R (R (R (R Z3316 u96 96) u112 112) u120 120) u126 126),(R (R (R (R Z4980 u15 15) u32 32) u96 96) u103 103)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5319 u91 91) u109 109),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1124,(R Z7035 u64 64),Z1124,Z1124⟩,Z2404,Z3733⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5589 u32 32) u96 96) u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1319,Z7227,Z1319,Z1319⟩,(R u117 Z2751 117),(R Z4110 u15 15)⟩,⟨⟨(R u78 Z690 78),(R Z5793 u109 109),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R (R Z1600 u91 91) u96 96),Z7486,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,Z3083,(R (R Z4459 u32 32) u96 96)⟩,⟨⟨Z932,(R Z6812 u40 40),Z932,Z932⟩,⟨(R u57 Z2102 57),(R Z7731 u64 64),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3384,(R (R Z5035 u15 15) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5126 u32 32) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z990 4),Z6888,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2207,(R Z7834 u40 40),Z2207,Z2207⟩,Z3491⟩,⟨⟨(R u65 Z212 65),(R Z5386 u120 120),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1175,Z7095,Z1175,Z1175⟩,(R u114 Z2598 114),Z3801⟩,⟨⟨(R Z514 u15 15),(R (R (R Z5623 u32 32) u96 96) u126 126),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R Z1415 u32 32),(R Z7292 u64 64),(R Z1415 u32 32),(R Z1415 u32 32)⟩,(R u53 Z2822 53),Z4244⟩,⟨⟨Z743,(R Z6168 u64 64),Z743,Z743⟩,⟨(R Z1814 u103 103),(R Z7566 u64 64),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u121 (R u117 Z3149 117) 121),(R Z4590 u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z5235 u32 32) u96 96) u102 102),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1036 53),Z6944,(R u53 Z1036 53),(R u53 Z1036 53)⟩,Z2240,Z3591⟩,⟨⟨Z304,(R (R (R Z5442 u32 32) u91 91) u96 96),Z304,Z304⟩,⟨(R Z1229 u96 96),(R Z7127 u64 64),(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R Z2661 u113 113),Z3861⟩,⟨⟨(R u4 Z561 4),(R (R (R (R Z5648 u32 32) u96 96) u120 120) u126 126),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1474,(R Z7405 u40 40),Z1474,Z1474⟩,(R u121 Z2941 121),(R (R Z4370 u32 32) u96 96)⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z6672 u40 40) u64 64),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u68 Z1860 68),(R (R Z7622 u40 40) u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z3256,(R Z4672 u112 112)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z5277 u109 109),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1090,(R Z7000 u64 64),Z1090,Z1090⟩,(R u106 Z2284 106),Z3680⟩,⟨⟨(R u68 Z365 68),(R (R (R Z5517 u32 32) u96 96) u120 120),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1288,(R Z7172 u64 64),Z1288,Z1288⟩,(R u53 Z2728 53),Z3886⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z5723 u103 103) u126 126),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u78 Z1534 78),(R Z7455 u40 40),(R u78 Z1534 78),(R u78 Z1534 78)⟩,(R u57 Z3015 57),(R (R (R Z4440 u32 32) u96 96) u109 109)⟩,⟨⟨(R Z887 u50 50),Z6756,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R Z2000 u40 40),(R (R Z7677 u40 40) u64 64),(R Z2000 u40 40),(R Z2000 u40 40)⟩,Z3331,(R (R (R Z4986 u15 15) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5336 u120 120),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1128,Z7042,Z1128,Z1128⟩,Z2412,Z3739⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5595 u32 32) u96 96) u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1337 u122 122),Z7233,(R Z1337 u122 122),(R Z1337 u122 122)⟩,(R u53 Z2756 53),(R Z4142 u102 102)⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R (R Z5800 u112 112) u126 126),(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨(R u1 Z1663 1),Z7501,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z3087,(R (R (R Z4464 u32 32) u96 96) u126 126)⟩,⟨⟨Z956,Z6831,Z956,Z956⟩,⟨(R u121 Z2123 121),(R Z7748 u40 40),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3413,(R (R Z5060 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5101 u91 91),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z969 u91 91),(R Z6847 u64 64),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u110 (R u106 Z2167 106) 110),(R Z7767 u64 64),(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,Z3422⟩,⟨⟨(R u68 Z174 68),(R (R (R Z5345 u32 32) u96 96) u112 112),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1135,Z7066,Z1135,Z1135⟩,(R (R (R Z2448 u103 103) u109 109) u112 112),Z3761⟩,⟨⟨Z436,(R (R (R (R Z5601 u32 32) u96 96) u103 103) u112 112),Z436,Z436⟩,⟨Z1347,(R Z7251 u40 40),Z1347,Z1347⟩,(R u117 (R u114 Z2786 114) 117),Z4178⟩,⟨⟨Z732,(R (R Z5822 u109 109) u112 112),Z732,Z732⟩,⟨Z1712,(R Z7516 u40 40),Z1712,Z1712⟩,Z3098,(R (R Z4470 u102 102) u103 103)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5193 u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1008 68),Z6902,(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2221,Z3540⟩,⟨⟨Z228,(R Z5410 u126 126),Z228,Z228⟩,⟨Z1180,Z7108,Z1180,Z1180⟩,(R (R u114 (R Z2608 u113 113) 114) u122 122),Z3827⟩,⟨⟨Z541,(R (R (R (R Z5630 u32 32) u96 96) u109 109) u126 126),Z541,Z541⟩,⟨Z1436,(R Z7337 u40 40),Z1436,Z1436⟩,(R Z2881 u64 64),(R Z4266 u102 102)⟩,⟨⟨Z748,(R Z6425 u40 40),Z748,Z748⟩,⟨(R u4 Z1822 4),(R Z7577 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z3211,(R Z4616 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5242 u32 32) u96 96),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1059 117),(R Z6965 u40 40),(R u117 Z1059 117),(R u117 Z1059 117)⟩,Z2249,Z3603⟩,⟨⟨(R Z329 u103 103),(R (R Z5479 u91 91) u126 126),(R Z329 u103 103),(R Z329 u103 103)⟩,⟨(R (R Z1234 u96 96) u120 120),Z7143,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,Z2684,Z3875⟩,⟨⟨(R u68 Z577 68),(R Z5675 u102 102),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1498,Z7421,Z1498,Z1498⟩,(R u57 Z2953 57),(R (R (R Z4421 u32 32) u96 96) u102 102)⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z6730 u64 64),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u53 Z1879 53),Z7635,(R u53 Z1879 53),(R u53 Z1879 53)⟩,Z3261,(R Z4732 u126 126)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z5289 u109 109),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1113,(R Z7015 u64 64),Z1113,Z1113⟩,(R Z2318 u46 46),Z3718⟩,⟨⟨(R u68 Z373 68),(R (R Z5540 u103 103) u126 126),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1308,(R Z7196 u40 40),Z1308,Z1308⟩,(R u117 Z2737 117),(R (R (R Z4072 u15 15) u32 32) u96 96)⟩,⟨⟨Z639,(R (R Z5731 u103 103) u109 109),Z639,Z639⟩,⟨Z1566,(R Z7473 u64 64),Z1566,Z1566⟩,(R u121 Z3037 121),(R (R Z4450 u32 32) u96 96)⟩,⟨⟨(R u114 Z899 114),Z6781,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R (R (R (R Z2080 u102 102) u103 103) u112 112) u120 120),Z7703,(R (R (R (R Z2080 u102 102) u103 103) u112 112) u120 120),(R (R (R (R Z2080 u102 102) u103 103) u112 112) u120 120)⟩,Z3355,(R (R (R Z5004 u15 15) u103 103) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5116 u32 32) u96 96) u103 103),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z978 4),(R Z6869 u40 40),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u106 Z2177 106),(R Z7795 u64 64),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3441⟩,⟨⟨(R u1 Z181 1),(R (R (R Z5350 u32 32) u96 96) u126 126),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1151,Z7074,Z1151,Z1151⟩,Z2461,Z3787⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R (R (R Z5606 u32 32) u96 96) u103 103) u126 126),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1364,(R Z7266 u40 40),Z1364,Z1364⟩,(R u53 Z2809 53),(R (R Z4204 u32 32) u96 96)⟩,⟨⟨Z736,(R Z5870 u120 120),Z736,Z736⟩,⟨(R u114 (R u106 Z1752 106) 114),(R Z7533 u40 40),(R u114 (R u106 Z1752 106) 114),(R u114 (R u106 Z1752 106) 114)⟩,(R Z3102 u122 122),(R (R Z4506 u102 102) u126 126)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5209 u32 32) u91 91) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1015 68),(R Z6916 u64 64),(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2230,Z3575⟩,⟨⟨(R u78 Z256 78),(R (R (R Z5434 u32 32) u91 91) u96 96),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1189,Z7113,Z1189,Z1189⟩,Z2634,Z3835⟩,⟨⟨Z546,(R (R (R Z5635 u32 32) u96 96) u112 112),Z546,Z546⟩,⟨(R Z1444 u91 91),(R Z7352 u64 64),(R Z1444 u91 91),(R Z1444 u91 91)⟩,(R u57 Z2917 57),(R (R (R Z4318 u32 32) u91 91) u96 96)⟩,⟨⟨Z752,Z6528,Z752,Z752⟩,⟨(R u4 Z1838 4),(R Z7591 u40 40),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R Z3235 u64 64),(R (R Z4634 u109 109) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5246 u32 32) u96 96),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1067 117),(R Z6976 u40 40),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2267,Z3635⟩,⟨⟨(R u4 Z335 4),(R (R Z5505 u91 91) u120 120),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1248 57),(R Z7160 u40 40),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u114 Z2707 114),Z3879⟩,⟨⟨(R u68 Z589 68),(R (R Z5684 u102 102) u109 109),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1507,Z7432,Z1507,Z1507⟩,(R u57 Z3002 57),(R (R (R Z4426 u32 32) u96 96) u103 103)⟩,⟨⟨(R u65 Z849 65),Z6735,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1945 u40 40) u46 46),(R Z7651 u64 64),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,(R (R (R Z3313 u96 96) u112 112) u126 126),(R (R (R (R Z4953 u15 15) u32 32) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5305 u126 126),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1118,(R Z7025 u40 40),Z1118,Z1118⟩,Z2401,Z3727⟩,⟨⟨Z384,(R (R Z5564 u109 109) u126 126),Z384,Z384⟩,⟨Z1315,(R Z7221 u40 40),Z1315,Z1315⟩,(R u117 Z2744 117),(R (R Z4094 u15 15) u112 112)⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R (R Z5789 u109 109) u112 112),(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨Z1594,(R (R Z7478 u40 40) u64 64),Z1594,Z1594⟩,(R Z3073 u64 64),(R (R (R Z4455 u32 32) u96 96) u120 120)⟩,⟨⟨Z911,Z6798,Z911,Z911⟩,⟨(R u57 Z2095 57),(R Z7721 u40 40),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3376,(R (R Z5022 u15 15) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5123 u32 32) u96 96) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z986 4),(R Z6882 u64 64),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2193,(R Z7820 u40 40),Z2193,Z2193⟩,Z3471⟩,⟨⟨(R u65 Z202 65),(R (R Z5359 u102 102) u120 120),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1165,Z7083,Z1165,Z1165⟩,(R (R (R Z2480 u40 40) u46 46) u64 64),Z3794⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R (R Z5620 u32 32) u96 96),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨Z1398,(R (R Z7282 u40 40) u64 64),Z1398,Z1398⟩,(R u53 Z2819 53),(R Z4224 u109 109)⟩,⟨⟨Z740,(R Z6100 u64 64),Z740,Z740⟩,⟨Z1799,(R Z7555 u40 40),Z1799,Z1799⟩,(R u57 (R u53 Z3122 53) 57),(R (R Z4526 u103 103) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5215 u91 91) u112 112),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1027 53),Z6933,(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2237,Z3585⟩,⟨⟨Z281,(R (R (R (R Z5439 u32 32) u91 91) u96 96) u120 120),Z281,Z281⟩,⟨(R Z1203 u32 32),(R Z7122 u40 40),(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2649,Z3858⟩,⟨⟨(R u4 Z555 4),(R (R (R Z5645 u32 32) u96 96) u126 126),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1450,(R (R Z7387 u40 40) u64 64),Z1450,Z1450⟩,(R u121 Z2937 121),(R (R Z4342 u91 91) u112 112)⟩,⟨⟨Z757,(R Z6661 u40 40),Z757,Z757⟩,⟨(R u68 Z1854 68),(R Z7617 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z3245,(R (R Z4658 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z5261 u103 103) u112 112),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1082,(R Z6991 u64 64),Z1082,Z1082⟩,(R u106 Z2272 106),Z3647⟩,⟨⟨(R u4 Z346 4),(R (R (R Z5513 u32 32) u96 96) u109 109),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1279 121),(R Z7166 u64 64),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u53 Z2724 53),Z3883⟩,⟨⟨Z599,(R (R Z5717 u103 103) u109 109),Z599,Z599⟩,⟨(R (R Z1524 u14 14) u32 32),(R Z7443 u64 64),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,(R u57 Z3012 57),(R (R Z4436 u32 32) u96 96)⟩,⟨⟨Z864,(R Z6742 u40 40),Z864,Z864⟩,⟨(R (R Z1950 u40 40) u46 46),(R Z7673 u40 40),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,Z3319,(R (R (R Z4982 u15 15) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5322 u91 91),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1125,(R Z7036 u64 64),Z1125,Z1125⟩,Z2406,Z3735⟩,⟨⟨(R u1 Z398 1),(R (R (R (R Z5590 u32 32) u96 96) u102 102) u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1325,Z7228,Z1325,Z1325⟩,(R u117 (R Z2752 u113 113) 117),(R (R Z4138 u32 32) u96 96)⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R (R Z5794 u109 109) u126 126),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z7487 u64 64),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,Z3084,(R (R (R Z4461 u32 32) u96 96) u126 126)⟩,⟨⟨Z935,Z6816,Z935,Z935⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z7732 u64 64),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,Z3385,(R (R Z5041 u15 15) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5134 u102 102) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z999 68),Z6889,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2210,(R Z7835 u40 40),Z2210,Z2210⟩,Z3493⟩,⟨⟨(R u65 Z214 65),(R Z5388 u126 126),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1176,Z7097,Z1176,Z1176⟩,(R u114 Z2599 114),Z3803⟩,⟨⟨(R Z515 u15 15),(R (R Z5624 u32 32) u96 96),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1418,(R Z7301 u40 40),Z1418,Z1418⟩,(R u117 Z2843 117),(R Z4256 u91 91)⟩,⟨⟨Z744,(R Z6292 u64 64),Z744,Z744⟩,⟨Z1815,Z7567,Z1815,Z1815⟩,(R (R Z3179 u46 46) u64 64),(R Z4592 u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z5236 u32 32) u96 96) u103 103),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1038 53),(R Z6945 u64 64),(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2241,Z3593⟩,⟨⟨Z310,(R (R Z5445 u91 91) u102 102),Z310,Z310⟩,⟨(R (R Z1230 u96 96) u120 120),Z7128,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,(R Z2665 u113 113),Z3866⟩,⟨⟨(R u4 Z563 4),(R (R (R Z5649 u32 32) u96 96) u120 120),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1485,Z7409,Z1485,Z1485⟩,(R u121 Z2944 121),(R (R Z4371 u32 32) u96 96)⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z6708 u64 64),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u68 Z1862 68),(R Z7626 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,Z3257,(R Z4696 u120 120)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z5278 u112 112),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1093,(R Z7003 u40 40),Z1093,Z1093⟩,(R Z2293 u112 112),Z3682⟩,⟨⟨(R u68 Z366 68),(R (R Z5518 u32 32) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1299,(R Z7182 u40 40),Z1299,Z1299⟩,(R u53 Z2729 53),(R Z4056 u15 15)⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z5724 u103 103),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u78 Z1543 78),Z7459,(R u78 Z1543 78),(R u78 Z1543 78)⟩,(R u121 Z3026 121),(R (R (R Z4441 u32 32) u96 96) u112 112)⟩,⟨⟨(R Z888 u50 50),(R Z6758 u40 40),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R Z2001 u40 40),(R Z7691 u40 40),(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z3337,(R (R (R (R Z4987 u15 15) u32 32) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z5340 u32 32) u96 96) u102 102),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1129,(R Z7047 u40 40),Z1129,Z1129⟩,Z2413,Z3741⟩,⟨⟨(R u65 Z427 65),(R (R (R (R Z5596 u32 32) u96 96) u102 102) u126 126),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1338 u122 122),Z7236,(R Z1338 u122 122),(R Z1338 u122 122)⟩,(R u53 Z2757 53),Z4154⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R Z5801 u112 112),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨(R u65 Z1689 65),Z7502,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z3088,(R (R Z4465 u32 32) u96 96)⟩,⟨⟨(R Z964 u91 91),(R Z6833 u40 40),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u121 Z2125 121),(R Z7754 u40 40),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3415,Z5072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5102 u32 32) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z970,(R Z6850 u40 40),Z970,Z970⟩,⟨(R u110 (R u106 Z2169 106) 110),(R Z7781 u64 64),(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,Z3424⟩,⟨⟨Z175,(R (R Z5347 u32 32) u96 96),Z175,Z175⟩,⟨Z1137,Z7069,Z1137,Z1137⟩,(R (R (R Z2449 u103 103) u109 109) u112 112),Z3762⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R (R Z5603 u32 32) u96 96) u103 103),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1349,Z7255,Z1349,Z1349⟩,Z2806,(R Z4182 u126 126)⟩,⟨⟨Z733,(R (R Z5834 u109 109) u120 120),Z733,Z733⟩,⟨(R (R Z1736 u42 42) u50 50),Z7520,(R (R Z1736 u42 42) u50 50),(R (R Z1736 u42 42) u50 50)⟩,(R Z3099 u122 122),(R (R Z4498 u102 102) u120 120)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5195 u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1010 68),Z6905,(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2222,Z3546⟩,⟨⟨Z244,(R (R (R Z5418 u32 32) u91 91) u96 96),Z244,Z244⟩,⟨Z1181,Z7109,Z1181,Z1181⟩,(R (R u114 (R Z2610 u113 113) 114) u122 122),Z3828⟩,⟨⟨(R Z543 u91 91),(R (R (R Z5631 u32 32) u96 96) u109 109),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z7342 u64 64),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,(R (R Z2883 u40 40) u64 64),(R Z4268 u102 102)⟩,⟨⟨Z749,(R Z6469 u40 40),Z749,Z749⟩,⟨(R u4 Z1827 4),(R Z7582 u40 40),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R Z3232 u64 64),Z4620⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z5243 u32 32) u96 96) u120 120),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1062 117),Z6969,(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2261,Z3613⟩,⟨⟨(R Z330 u103 103),(R (R (R Z5484 u91 91) u109 109) u120 120),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1235,(R Z7144 u64 64),Z1235,Z1235⟩,(R Z2690 u50 50),Z3876⟩,⟨⟨(R u68 Z580 68),(R Z5677 u102 102),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1499,Z7423,Z1499,Z1499⟩,Z2999,(R (R (R Z4422 u32 32) u96 96) u102 102)⟩,⟨⟨(R u1 Z814 1),Z6731,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u53 Z1885 53),(R Z7637 u40 40),(R u53 Z1885 53),(R u53 Z1885 53)⟩,Z3263,(R (R (R Z4908 u15 15) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5290 u109 109) u126 126),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1114,(R Z7016 u40 40),Z1114,Z1114⟩,(R Z2319 u46 46),Z3719⟩,⟨⟨(R u68 Z377 68),(R Z5555 u120 120),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1310,Z7197,Z1310,Z1310⟩,(R u117 Z2739 117),(R (R Z4074 u15 15) u102 102)⟩,⟨⟨(R Z651 u109 109),(R (R (R Z5734 u103 103) u112 112) u120 120),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1568,(R Z7474 u40 40),Z1568,Z1568⟩,(R u121 Z3039 121),(R (R Z4452 u32 32) u96 96)⟩,⟨⟨Z901,(R Z6787 u40 40),Z901,Z901⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),(R Z7704 u64 64),(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩,Z3357,(R (R (R Z5005 u15 15) u103 103) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5118 u32 32) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z980 4),(R Z6871 u40 40),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u110 (R u106 Z2180 106) 110),(R Z7796 u64 64),(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,Z3446⟩,⟨⟨(R u1 Z182 1),(R (R Z5351 u32 32) u96 96),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1158,(R Z7076 u40 40),Z1158,Z1158⟩,(R (R (R Z2475 u40 40) u46 46) u64 64),Z3789⟩,⟨⟨(R u78 Z472 78),(R (R (R Z5607 u32 32) u96 96) u103 103),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1365,(R Z7278 u40 40),Z1365,Z1365⟩,(R u53 Z2810 53),(R Z4206 u102 102)⟩,⟨⟨Z737,(R Z5872 u126 126),Z737,Z737⟩,⟨Z1765,(R Z7538 u64 64),Z1765,Z1765⟩,(R Z3104 u122 122),(R Z4512 u102 102)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5211 u91 91) u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1016 68),Z6920,(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2233,Z3579⟩,⟨⟨(R u78 Z262 78),(R (R (R (R Z5435 u32 32) u91 91) u96 96) u109 109),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1192,Z7116,Z1192,Z1192⟩,Z2639,Z3837⟩,⟨⟨(R u4 Z548 4),(R (R (R (R Z5636 u32 32) u96 96) u112 112) u126 126),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1445 u91 91) u96 96),Z7368,(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,(R u57 Z2921 57),(R (R (R Z4320 u32 32) u91 91) u96 96)⟩,⟨⟨Z753,(R Z6529 u64 64),Z753,Z753⟩,⟨(R u68 Z1848 68),(R Z7599 u40 40),(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z3237,(R (R Z4636 u109 109) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5251 u102 102) u112 112),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1069 117),(R Z6981 u64 64),(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R Z2268 u42 42),Z3637⟩,⟨⟨(R u4 Z339 4),(R (R (R Z5509 u32 32) u96 96) u102 102),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1268 121),(R Z7161 u40 40),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R Z2717 u120 120),Z3880⟩,⟨⟨(R u68 Z590 68),(R (R (R Z5691 u102 102) u112 112) u126 126),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1509,(R Z7433 u64 64),Z1509,Z1509⟩,(R u57 Z3003 57),(R (R (R Z4428 u32 32) u96 96) u103 103)⟩,⟨⟨(R u65 Z851 65),Z6736,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1946 u40 40) u46 46),(R Z7659 u64 64),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,(R (R (R (R Z3314 u96 96) u112 112) u120 120) u126 126),(R (R (R Z4966 u15 15) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z5316 u91 91) u103 103),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1119,(R (R Z7026 u40 40) u64 64),Z1119,Z1119⟩,Z2402,Z3729⟩,⟨⟨Z387,(R (R Z5570 u112 112) u126 126),Z387,Z387⟩,⟨Z1316,Z7225,Z1316,Z1316⟩,(R u117 Z2745 117),(R Z4104 u15 15)⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R Z5791 u109 109),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨Z1595,Z7481,Z1595,Z1595⟩,(R Z3074 u64 64),(R (R (R Z4456 u32 32) u96 96) u120 120)⟩,⟨⟨Z917,(R Z6800 u40 40),Z917,Z917⟩,⟨(R u57 Z2099 57),(R (R Z7722 u40 40) u64 64),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3378,(R Z5028 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5124 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z987 4),(R Z6883 u64 64),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2196,(R Z7821 u40 40),Z2196,Z2196⟩,Z3472⟩,⟨⟨(R u65 Z207 65),(R (R Z5371 u103 103) u126 126),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1172,(R Z7089 u40 40),Z1172,Z1172⟩,(R u57 (R u53 Z2518 53) 57),Z3797⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R (R (R Z5621 u32 32) u96 96) u120 120),(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨Z1403,Z7285,Z1403,Z1403⟩,(R u53 Z2820 53),Z4236⟩,⟨⟨Z741,Z6112,Z741,Z741⟩,⟨Z1805,(R (R Z7556 u40 40) u64 64),Z1805,Z1805⟩,(R u57 (R u53 Z3123 53) 57),(R Z4542 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5220 u91 91) u126 126),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1032 53),Z6934,(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2238,Z3586⟩,⟨⟨(R Z302 u15 15),(R (R (R Z5440 u32 32) u91 91) u96 96),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1209,Z7123,Z1209,Z1209⟩,Z2659,Z3859⟩,⟨⟨(R u4 Z557 4),(R (R Z5646 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1469,(R Z7397 u64 64),Z1469,Z1469⟩,(R u121 Z2938 121),(R (R Z4354 u91 91) u120 120)⟩,⟨⟨Z758,(R (R Z6669 u40 40) u64 64),Z758,Z758⟩,⟨(R u68 Z1857 68),(R Z7620 u40 40),(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z3246,(R Z4663 u112 112)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z5263 u103 103),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1087,(R Z6995 u40 40),Z1087,Z1087⟩,Z2278,Z3671⟩,⟨⟨(R u4 Z351 4),(R (R (R Z5514 u32 32) u96 96) u112 112),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1280 121),Z7170,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u53 Z2725 53),Z3884⟩,⟨⟨Z618,(R (R Z5718 u103 103) u112 112),Z618,Z618⟩,⟨Z1531,(R Z7447 u40 40),Z1531,Z1531⟩,(R u57 Z3013 57),(R (R (R Z4438 u32 32) u96 96) u109 109)⟩,⟨⟨Z869,Z6746,Z869,Z869⟩,⟨Z1995,(R Z7675 u40 40),Z1995,Z1995⟩,Z3321,(R (R (R (R Z4983 u15 15) u32 32) u96 96) u109 109)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z5323 u91 91) u120 120),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1126,Z7038,Z1126,Z1126⟩,Z2407,Z3737⟩,⟨⟨(R u1 Z405 1),(R (R (R (R Z5591 u32 32) u96 96) u102 102) u112 112),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1326,Z7230,Z1326,Z1326⟩,Z2753,(R (R Z4139 u32 32) u96 96)⟩,⟨⟨(R u78 Z692 78),(R Z5795 u109 109),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z7488 u64 64),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,Z3085,(R (R (R Z4462 u32 32) u96 96) u126 126)⟩,⟨⟨Z938,(R Z6823 u40 40),Z938,Z938⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7735 u40 40),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3386,(R Z5058 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5135 u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1002 68),(R Z6895 u40 40),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2212,(R (R Z7836 u40 40) u64 64),Z2212,Z2212⟩,Z3495⟩,⟨⟨(R u65 Z218 65),(R (R Z5390 u109 109) u112 112),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1177,(R Z7101 u40 40),Z1177,Z1177⟩,(R u114 Z2602 114),Z3806⟩,⟨⟨Z526,(R (R (R (R Z5625 u32 32) u96 96) u109 109) u112 112),Z526,Z526⟩,⟨(R Z1419 u32 32),Z7305,(R Z1419 u32 32),(R Z1419 u32 32)⟩,(R u117 Z2845 117),(R (R Z4261 u32 32) u96 96)⟩,⟨⟨Z745,(R Z6348 u64 64),Z745,Z745⟩,⟨(R Z1816 u103 103),Z7568,(R Z1816 u103 103),(R Z1816 u103 103)⟩,(R Z3180 u64 64),(R Z4594 u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5238 u32 32) u96 96),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1053 117),Z6947,(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2242,Z3594⟩,⟨⟨Z315,(R (R (R Z5456 u91 91) u103 103) u109 109),Z315,Z315⟩,⟨(R Z1231 u120 120),(R Z7131 u40 40),(R Z1231 u120 120),(R Z1231 u120 120)⟩,Z2666,Z3868⟩,⟨⟨(R u4 Z564 4),(R (R (R Z5650 u32 32) u96 96) u126 126),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1495,Z7415,Z1495,Z1495⟩,(R (R u121 (R Z2945 u113 113) 121) u122 122),(R (R Z4372 u32 32) u96 96)⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z6716,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u68 Z1863 68),(R Z7631 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z3258,Z4699⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z5283 u126 126),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1103,Z7007,Z1103,Z1103⟩,Z2308,Z3683⟩,⟨⟨(R u68 Z367 68),(R (R (R Z5519 u32 32) u96 96) u126 126),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1300,Z7189,Z1300,Z1300⟩,(R u53 Z2731 53),(R (R Z4064 u15 15) u91 91)⟩,⟨⟨(R u78 Z627 78),(R (R (R Z5725 u103 103) u109 109) u112 112),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R (R Z1548 u96 96) u126 126),(R Z7460 u64 64),(R (R Z1548 u96 96) u126 126),(R (R Z1548 u96 96) u126 126)⟩,(R u121 Z3027 121),(R (R (R Z4442 u32 32) u96 96) u112 112)⟩,⟨⟨(R Z890 u50 50),Z6762,(R Z890 u50 50),(R Z890 u50 50)⟩,⟨Z2003,Z7695,Z2003,Z2003⟩,Z3341,(R (R (R Z4988 u15 15) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z5341 u32 32) u96 96) u103 103),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1130,Z7048,Z1130,Z1130⟩,Z2415,Z3756⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5597 u32 32) u96 96) u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1339 u122 122),(R Z7242 u40 40),(R Z1339 u122 122),(R Z1339 u122 122)⟩,(R u53 Z2761 53),(R Z4158 u109 109)⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R Z5813 u120 120),(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨(R u65 Z1692 65),(R Z7506 u40 40),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z3095,(R (R Z4466 u32 32) u96 96)⟩,⟨⟨Z966,Z6837,Z966,Z966⟩,⟨(R u110 (R u106 Z2163 106) 110),(R Z7756 u40 40),(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,Z3417,(R (R Z5075 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z5114,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z973 4),(R Z6857 u40 40),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u110 (R u106 Z2173 106) 110),(R (R Z7786 u40 40) u64 64),(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,Z3427⟩,⟨⟨(R u1 Z176 1),(R (R (R Z5348 u32 32) u96 96) u120 120),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1143,Z7070,Z1143,Z1143⟩,(R (R Z2450 u109 109) u112 112),Z3763⟩,⟨⟨(R Z464 u42 42),(R (R (R (R Z5604 u32 32) u96 96) u103 103) u120 120),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1358,(R Z7259 u40 40),Z1358,Z1358⟩,(R u53 Z2807 53),(R (R Z4202 u32 32) u96 96)⟩,⟨⟨Z734,(R (R Z5835 u109 109) u126 126),Z734,Z734⟩,⟨(R u106 Z1740 106),(R Z7525 u40 40),(R u106 Z1740 106),(R u106 Z1740 106)⟩,(R Z3100 u122 122),(R (R Z4500 u102 102) u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5197 u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1012 68),(R Z6911 u40 40),(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2224,Z3548⟩,⟨⟨(R Z249 u14 14),(R (R (R (R Z5431 u32 32) u91 91) u96 96) u102 102),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1182,Z7110,Z1182,Z1182⟩,(R (R u114 (R Z2611 u113 113) 114) u122 122),Z3829⟩,⟨⟨(R Z544 u91 91),(R (R (R Z5633 u32 32) u96 96) u112 112),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R (R Z1442 u91 91) u96 96),(R Z7347 u40 40),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,(R u57 Z2914 57),Z4302⟩,⟨⟨Z750,(R Z6471 u40 40),Z750,Z750⟩,⟨(R u4 Z1828 4),Z7586,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R Z3233 u64 64),(R (R Z4622 u109 109) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5244 u32 32) u96 96),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1064 117),(R Z6970 u64 64),(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R Z2264 u42 42),Z3620⟩,⟨⟨(R Z333 u103 103),(R (R (R Z5486 u91 91) u109 109) u126 126),(R Z333 u103 103),(R Z333 u103 103)⟩,⟨(R u57 Z1239 57),(R Z7146 u40 40),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u114 Z2694 114),Z3877⟩,⟨⟨(R u68 Z581 68),(R (R Z5678 u102 102) u126 126),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1500,Z7426,Z1500,Z1500⟩,(R u57 Z3000 57),(R (R (R Z4423 u32 32) u96 96) u102 102)⟩,⟨⟨(R u65 Z840 65),Z6733,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1919 u102 102) u103 103) u109 109),Z7641,(R (R (R Z1919 u102 102) u103 103) u109 109),(R (R (R Z1919 u102 102) u103 103) u109 109)⟩,(R (R (R Z3311 u112 112) u120 120) u126 126),(R (R (R Z4924 u15 15) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5293 u112 112),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1115,(R Z7021 u64 64),Z1115,Z1115⟩,(R Z2320 u46 46),Z3722⟩,⟨⟨(R u68 Z378 68),(R Z5557 u126 126),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1311,Z7200,Z1311,Z1311⟩,(R u117 Z2740 117),(R (R Z4078 u15 15) u103 103)⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R (R (R Z5736 u103 103) u112 112) u126 126),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨Z1571,(R Z7476 u40 40),Z1571,Z1571⟩,Z3052,(R (R (R Z4453 u32 32) u96 96) u120 120)⟩,⟨⟨(R u114 Z903 114),Z6791,(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R (R (R Z2082 u102 102) u112 112) u120 120),(R Z7706 u40 40),(R (R (R Z2082 u102 102) u112 112) u120 120),(R (R (R Z2082 u102 102) u112 112) u120 120)⟩,Z3373,(R (R Z5011 u15 15) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z5119 u32 32) u96 96) u109 109),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z982 4),(R Z6872 u40 40),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z7803 u40 40),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,Z3469⟩,⟨⟨(R u1 Z186 1),(R Z5354 u102 102),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1161,Z7080,Z1161,Z1161⟩,(R (R (R Z2478 u40 40) u46 46) u64 64),Z3791⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R (R (R Z5617 u32 32) u96 96) u109 109),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1367,(R Z7280 u40 40),Z1367,Z1367⟩,(R u53 Z2817 53),(R Z4212 u103 103)⟩,⟨⟨Z738,(R Z6028 u64 64),Z738,Z738⟩,⟨Z1782,(R Z7540 u40 40),Z1782,Z1782⟩,(R u57 (R u53 Z3110 53) 57),(R Z4518 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5213 u91 91),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1018,(R Z6926 u40 40),Z1018,Z1018⟩,Z2235,Z3581⟩,⟨⟨(R u78 Z268 78),(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1195,(R Z7117 u64 64),Z1195,Z1195⟩,Z2646,Z3840⟩,⟨⟨(R u4 Z551 4),(R (R (R Z5637 u32 32) u96 96) u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1446 u96 96),(R Z7383 u40 40),(R Z1446 u96 96),(R Z1446 u96 96)⟩,(R u57 Z2926 57),(R (R Z4322 u91 91) u102 102)⟩,⟨⟨Z754,(R Z6532 u64 64),Z754,Z754⟩,⟨(R u68 Z1851 68),Z7603,(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z3243,(R Z4638 u109 109)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z5259 u103 103),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1076,(R Z6986 u40 40),Z1076,Z1076⟩,(R u106 Z2270 106),Z3639⟩,⟨⟨(R u4 Z340 4),(R (R (R Z5510 u32 32) u96 96) u103 103),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1270 121),(R (R Z7162 u40 40) u64 64),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u53 Z2721 53),Z3881⟩,⟨⟨(R u68 Z592 68),(R (R Z5704 u102 102) u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1518,(R Z7438 u40 40),Z1518,Z1518⟩,(R u57 Z3010 57),(R (R Z4434 u32 32) u96 96)⟩,⟨⟨(R u65 Z854 65),Z6737,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1947 u40 40),(R Z7661 u40 40),(R Z1947 u40 40),(R Z1947 u40 40)⟩,(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R (R Z4979 u15 15) u32 32) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5318 u91 91),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1123,(R Z7030 u64 64),Z1123,Z1123⟩,Z2403,Z3732⟩,⟨⟨(R u1 Z389 1),(R (R (R (R Z5587 u32 32) u96 96) u102 102) u103 103),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1317,(R Z7226 u64 64),Z1317,Z1317⟩,(R u117 Z2749 117),(R (R Z4106 u15 15) u120 120)⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R (R Z5792 u109 109) u120 120),(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨Z1599,(R Z7482 u64 64),Z1599,Z1599⟩,(R Z3075 u64 64),(R (R Z4458 u32 32) u96 96)⟩,⟨⟨Z928,(R Z6805 u64 64),Z928,Z928⟩,⟨(R u57 Z2100 57),(R Z7726 u64 64),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3382,(R (R (R Z5029 u15 15) u109 109) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5125 u32 32) u96 96) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z989 4),Z6886,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2198,(R (R Z7822 u40 40) u64 64),Z2198,Z2198⟩,Z3489⟩,⟨⟨(R u65 Z208 65),(R Z5382 u109 109),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1174,Z7093,Z1174,Z1174⟩,(R u57 (R u53 Z2524 53) 57),Z3799⟩,⟨⟨Z493,(R (R Z5622 u32 32) u96 96),Z493,Z493⟩,⟨Z1404,(R Z7291 u64 64),Z1404,Z1404⟩,(R u53 Z2821 53),(R Z4240 u120 120)⟩,⟨⟨Z742,Z6164,Z742,Z742⟩,⟨(R Z1813 u103 103),(R Z7565 u64 64),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u121 (R u117 Z3142 117) 121),(R Z4543 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5222 u32 32) u96 96),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1033 53),(R Z6940 u40 40),(R u53 Z1033 53),(R u53 Z1033 53)⟩,Z2239,Z3589⟩,⟨⟨(R Z303 u15 15),(R (R (R (R Z5441 u32 32) u91 91) u96 96) u126 126),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1211,Z7126,Z1211,Z1211⟩,(R Z2660 u113 113),Z3860⟩,⟨⟨(R u4 Z560 4),(R (R (R Z5647 u32 32) u96 96) u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1473,Z7398,Z1473,Z1473⟩,(R u121 Z2940 121),(R Z4359 u91 91)⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R Z6671 u40 40) u64 64),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u68 Z1859 68),(R Z7621 u40 40),(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z3247,(R (R Z4666 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u4 Z150 4),(R (R Z5266 u103 103) u126 126),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1088,Z6999,Z1088,Z1088⟩,(R u106 Z2282 106),Z3675⟩,⟨⟨(R u68 Z361 68),(R (R Z5516 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1282 u91 91),(R Z7171 u64 64),(R Z1282 u91 91),(R Z1282 u91 91)⟩,(R u53 Z2726 53),Z3885⟩,⟨⟨Z619,(R (R Z5721 u103 103) u120 120),Z619,Z619⟩,⟨(R u78 Z1532 78),Z7451,(R u78 Z1532 78),(R u78 Z1532 78)⟩,(R u57 Z3014 57),(R (R (R Z4439 u32 32) u96 96) u109 109)⟩,⟨⟨Z885,(R Z6747 u64 64),Z885,Z885⟩,⟨(R Z1998 u40 40),(R Z7676 u40 40),(R Z1998 u40 40),(R Z1998 u40 40)⟩,Z3323,(R (R (R (R Z4984 u15 15) u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5327 u32 32) u96 96),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1127,Z7041,Z1127,Z1127⟩,Z2409,Z3738⟩,⟨⟨(R u65 Z415 65),(R (R (R (R Z5594 u32 32) u96 96) u102 102) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1336 u122 122),(R Z7232 u40 40),(R Z1336 u122 122),(R Z1336 u122 122)⟩,(R u53 Z2755 53),(R (R Z4140 u32 32) u96 96)⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R (R Z5798 u112 112) u120 120),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z7495 u40 40),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,Z3086,(R (R (R Z4463 u32 32) u96 96) u126 126)⟩,⟨⟨Z944,(R Z6828 u64 64),Z944,Z944⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7742 u40 40),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3412,Z5059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5136 u102 102) u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1004 68),Z6899,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2215,(R (R Z7841 u40 40) u64 64),Z2215,Z2215⟩,Z3498⟩,⟨⟨(R u65 Z219 65),(R (R Z5395 u109 109) u126 126),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1178,Z7105,Z1178,Z1178⟩,(R u114 Z2605 114),Z3823⟩,⟨⟨Z532,(R (R (R (R Z5628 u32 32) u96 96) u109 109) u120 120),Z532,Z532⟩,⟨(R Z1420 u32 32),(R Z7306 u64 64),(R Z1420 u32 32),(R Z1420 u32 32)⟩,(R u117 Z2847 117),(R (R Z4262 u32 32) u96 96)⟩,⟨⟨Z746,(R Z6377 u40 40),Z746,Z746⟩,⟨(R Z1817 u103 103),(R Z7572 u40 40),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R (R Z3181 u46 46) u64 64),(R Z4608 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z5239 u32 32) u96 96) u109 109),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1056 117),(R Z6953 u40 40),(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2247,Z3596⟩,⟨⟨Z321,(R (R Z5473 u91 91) u109 109),Z321,Z321⟩,⟨(R (R Z1232 u96 96) u120 120),Z7135,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,Z2671,Z3873⟩,⟨⟨(R u4 Z566 4),(R (R Z5651 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1496,Z7416,Z1496,Z1496⟩,(R u57 Z2947 57),(R Z4406 u120 120)⟩,⟨⟨(R u78 Z785 78),Z6719,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u68 Z1864 68),(R Z7632 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z3259,(R (R Z4714 u120 120) u126 126)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z5285 u109 109) u112 112),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1104,(R Z7008 u64 64),Z1104,Z1104⟩,Z2313,Z3684⟩,⟨⟨(R u68 Z371 68),(R (R Z5520 u32 32) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1302,Z7190,Z1302,Z1302⟩,(R u53 Z2735 53),(R (R (R Z4069 u15 15) u32 32) u96 96)⟩,⟨⟨(R u78 Z628 78),(R (R (R Z5728 u103 103) u109 109) u120 120),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1553,(R Z7462 u40 40),Z1553,Z1553⟩,(R u121 Z3028 121),(R (R (R Z4443 u32 32) u96 96) u112 112)⟩,⟨⟨Z895,(R Z6773 u40 40),Z895,Z895⟩,⟨(R (R (R (R Z2077 u102 102) u103 103) u112 112) u120 120),(R Z7696 u64 64),(R (R (R (R Z2077 u102 102) u103 103) u112 112) u120 120),(R (R (R (R Z2077 u102 102) u103 103) u112 112) u120 120)⟩,Z3352,(R (R (R (R Z4989 u15 15) u32 32) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5343 u32 32) u96 96),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1132,Z7051,Z1132,Z1132⟩,Z2418,Z3758⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5599 u32 32) u96 96) u103 103),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1340 u122 122),Z7246,(R Z1340 u122 122),(R Z1340 u122 122)⟩,(R u53 Z2762 53),(R Z4162 u112 112)⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R (R (R Z5819 u109 109) u112 112) u120 120),(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨(R u65 Z1700 65),Z7510,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z3096,(R (R Z4467 u32 32) u96 96)⟩,⟨⟨(R Z967 u91 91),(R Z6838 u64 64),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u106 Z2164 106),(R Z7757 u40 40),(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3418,(R Z5088 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20295 ok20295)
