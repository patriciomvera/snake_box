import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s25769 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 12483338298) (lf 548869) (lf 548869)) (node (lf 103915460059277) (lf 125352379449434) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912724082829) (lf 1153040262198132762) (lf 114912724082829) (lf 114912724082829)) (lf 111830139851395718072385586)) (node (node (lf 7453250302387237781643) (lf 1144039660281905252) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93091568025198314593337364) (lf 1022424877887946778) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 52232775720983) (lf 1153029269363392572) (lf 52232775720983) (lf 52232775720983)) (lf 141304224719069)) (node (node (lf 963857191810515078) (lf 1144009971320422446) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4094124077) (lf 140752723673156) (lf 4094124077) (lf 4094124077)) (lf 1876195) (lf 3309863)) (node (node (lf 8412490009117514285188) (lf 9371873833230728282170) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681115941660810297348) (lf 1153012773601722382) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1859787) (lf 3318163))) (node (node (node (lf 1597603) (lf 737287) (lf 1597603) (lf 1597603)) (node (lf 26941189316623) (lf 1022398488668962828) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232238784583) (lf 7969840207837843128358) (lf 52232238784583) (lf 52232238784583)) (lf 9224480056518695862450)) (node (node (lf 113811198828687) (lf 112161729380396) (lf 113811198828687) (lf 113811198828687)) (node (lf 9002857885867424645268) (lf 1022420480646676518) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 8191327264458147414166) (lf 115457101795695841518534718)) (node (node (lf 837756402512576650) (lf 98964100251700) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 139100905971885) (lf 127558584336488) (lf 139100905971885) (lf 139100905971885)) (lf 9003056068993060733092) (lf 3408183)) (node (node (lf 1035923583082487942) (lf 1135009369001230394) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 118211393167559) (lf 990876590349172756) (lf 118211393167559) (lf 118211393167559)) (lf 15906676941) (lf 3424627))) (node (node (node (lf 1368199) (lf 1144040758250029158) (lf 1368199) (lf 1368199)) (node (lf 7010555477762724118670) (lf 140752723214348) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 131406606491791) (lf 8191201142220318539824) (lf 131406606491791) (lf 131406606491791)) (lf 8523817079)) (node (node (lf 5570224147) (lf 1135001672419835948) (lf 5570224147) (lf 5570224147)) (node (lf 8120639543) (lf 846777891659677752) (lf 8120639543) (lf 8120639543)) (lf 119311374549144) (lf 3416479)) (node (node (lf 105014032031895) (lf 102260621656118) (lf 105014032031895) (lf 105014032031895)) (node (lf 105015911243935) (lf 990874390789013516) (lf 105015911243935) (lf 105015911243935)) (lf 9076843046387410583718) (lf 3522881)) (node (node (lf 15637749927) (lf 13825114190) (lf 15637749927) (lf 15637749927)) (node (lf 5436416069) (lf 1153030366190682132) (lf 5436416069) (lf 5436416069)) (lf 17114718439) (lf 3539325))) (node (node (node (lf 1384601) (lf 12483543098) (lf 1384601) (lf 1384601)) (node (lf 1466419) (lf 124809334915092) (lf 1466419) (lf 1466419)) (node (lf 5704933443) (lf 7674701319752812838968) (lf 5704933443) (lf 5704933443)) (lf 13872496543863466164280)) (node (node (lf 83572884127876) (lf 927837186387722286) (lf 83572884127876) (lf 83572884127876)) (node (lf 94905178115550791936065562) (lf 1022421581634715708) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 69825364451415) (lf 3195157)) (node (node (lf 11476967587) (lf 737334) (lf 11476967587) (lf 11476967587)) (node (lf 1441185969646010416) (lf 990896381021896716) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 892971) (lf 3260753)) (node (node (lf 11611234443) (lf 983124) (lf 11611234443) (lf 11611234443)) (node (lf 8560262142083443769540) (lf 140752253534230) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 17248690353) (lf 11678048302)))) (node (node (node (node (lf 286731) (lf 13825531982) (lf 286731) (lf 286731)) (node (lf 130304812916909) (lf 139653278580836) (lf 130304812916909) (lf 130304812916909)) (node (lf 121510062301381) (lf 6936768495413189017636) (lf 121510062301381) (lf 121510062301381)) (lf 2007251)) (node (node (lf 112711552835723) (lf 95669054717996) (lf 112711552835723) (lf 112711552835723)) (node (lf 103916265447589) (lf 1044959918455324698) (lf 103916265447589) (lf 103916265447589)) (node (lf 122610110882003) (lf 140752253845564) (lf 122610110882003) (lf 122610110882003)) (lf 139104664395965)) (node (node (lf 12416393365) (lf 98962086740020) (lf 12416393365) (lf 12416393365)) (node (lf 8389107771) (lf 1022439174492110918) (lf 8389107771) (lf 8389107771)) (lf 1876069) (lf 3457325)) (node (node (lf 56628540153895) (lf 1144016568389894202) (lf 56628540153895) (lf 56628540153895)) (node (lf 8412634141899923931268) (lf 6936804512115580141582) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1941613) (lf 3506533))) (node (node (node (lf 303109) (lf 15435874309) (lf 303109) (lf 303109)) (node (lf 61026049777679) (lf 1022408384273760268) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364581849158054887438) (lf 6936804530807277813808) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 8121131093)) (node (node (lf 7600842271574581174406) (lf 1135001672419541036) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 34638307680295) (lf 124809335062566) (lf 34638307680295) (lf 34638307680295)) (lf 9076798001593970114710) (lf 141304358756543)) (node (node (lf 102264984453258) (lf 125356405981236) (lf 102264984453258) (lf 102264984453258)) (node (lf 138551150149804) (lf 1044959923018727518) (lf 138551150149804) (lf 138551150149804)) (lf 108203214782563847118798918) (lf 3277113)) (node (node (lf 3288670247) (lf 113263388508236) (lf 3288670247) (lf 3288670247)) (node (lf 127008023044291) (lf 6936768486617095995412) (lf 127008023044291) (lf 127008023044291)) (lf 15906480301) (lf 3408249))) (node (node (node (lf 1188989886728814596) (lf 95668115259438) (lf 1188989886728814596) (lf 1188989886728814596)) (node (lf 8781505959783715618958) (lf 1022424877082640398) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8781650092566125265038) (lf 990896383437815856) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 8523800679)) (node (node (lf 12013707411) (lf 9371756733043346669614) (lf 12013707411) (lf 12013707411)) (node (lf 101716906541208) (lf 1022425979412856888) (lf 101716906541208) (lf 101716906541208)) (lf 12765696389844703002650) (lf 3383707)) (node (node (lf 122608365592731) (lf 112155823800374) (lf 122608365592731) (lf 122608365592731)) (node (lf 139650796044462) (lf 990882087370522636) (lf 139650796044462) (lf 139650796044462)) (lf 66527500755017) (lf 3195205)) (node (node (lf 12416589993) (lf 126457662455886) (lf 12416589993) (lf 12416589993)) (node (lf 7047094345) (lf 1153043560330412052) (lf 7047094345) (lf 7047094345)) (lf 17114718383) (lf 3441023))) (node (node (node (lf 1138699) (lf 13825720398) (lf 1138699) (lf 1138699)) (node (lf 3959873587) (lf 1022420479572934678) (lf 3959873587) (lf 3959873587)) (node (lf 14430134467) (lf 990899682509619256) (lf 14430134467) (lf 14430134467)) (lf 1040507)) (node (node (lf 1237015) (lf 1135002771931168814) (lf 1237015) (lf 1237015)) (node (lf 103916399648923) (lf 1022439173821022268) (lf 103916399648923) (lf 103916399648923)) (lf 122609976598687) (lf 3211543)) (node (node (lf 12013887651) (lf 983094) (lf 12013887651) (lf 12013887651)) (node (lf 97322144410151951708749891) (lf 990910674673270796) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 811083) (lf 3391829)) (node (node (lf 12550758539) (lf 1144040757645852756) (lf 12550758539) (lf 12550758539)) (node (lf 6107553867) (lf 990888685379911706) (lf 6107553867) (lf 6107553867)) (lf 1153052362329948336) (lf 12080021509)))) (node (node (node (node (lf 1204357) (lf 1106004) (lf 1204357) (lf 1204357)) (node (lf 8707709976289488486564) (lf 16912449656) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121509793800333) (lf 140752253648932) (lf 121509793800333) (lf 121509793800333)) (lf 2023635)) (node (node (lf 918828891447050372) (lf 9297969755648862617644) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702591025301) (lf 1022418281489170468) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441649815) (lf 140752253927494) (lf 119311441649815) (lf 119311441649815)) (lf 9445872513900345000124)) (node (node (lf 1269787) (lf 102266661453876) (lf 1269787) (lf 1269787)) (node (lf 499757) (lf 1022439175163199568) (lf 499757) (lf 499757)) (lf 107598678076773038304280612) (lf 3440943)) (node (node (lf 88858040197222780681601030) (lf 126456320278586) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1630279) (lf 1153025967741452302) (lf 1630279) (lf 1630279)) (lf 8389501005) (lf 3359083))) (node (node (node (lf 1351813) (lf 983047) (lf 1351813) (lf 1351813)) (node (lf 91277957943850287122137102) (lf 1022421578413490188) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912858267791) (lf 8560118009296671146032) (lf 114912858267791) (lf 114912858267791)) (lf 8389566517)) (node (node (lf 14026940559) (lf 125355869110316) (lf 14026940559) (lf 14026940559)) (node (lf 93696104730989123407855654) (lf 1022420481317765168) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1549287205854937160) (lf 9445881521099197104318)) (node (node (lf 1812111373) (lf 139650057355316) (lf 1812111373) (lf 1812111373)) (node (lf 8523341883) (lf 5682263784414951669772) (lf 8523341883) (lf 8523341883)) (lf 135805324288199) (lf 3473723)) (node (node (lf 3825541157) (lf 117661435084876) (lf 3825541157) (lf 3825541157)) (node (lf 8486466154191170060422) (lf 990893083023835156) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7449927727) (lf 3187075))) (node (node (node (lf 1646727) (lf 12080889908) (lf 1646727) (lf 1646727)) (node (lf 3288719401) (lf 1022401787740766228) (lf 3288719401) (lf 3288719401)) (node (lf 184723389907016) (lf 140752253747248) (lf 184723389907016) (lf 184723389907016)) (lf 7986798647)) (node (node (lf 14161207443) (lf 95665565122606) (lf 14161207443) (lf 14161207443)) (node (lf 12416516248) (lf 120958627897400) (lf 12416516248) (lf 12416516248)) (lf 16913244364) (lf 3260681)) (node (node (lf 122608365592719) (lf 113257751363638) (lf 122608365592719) (lf 122608365592719)) (node (lf 4228358193) (lf 990888684440387596) (lf 4228358193) (lf 4228358193)) (lf 15638257893) (lf 3227975)) (node (node (lf 3154485291) (lf 1144027563506466894) (lf 3154485291) (lf 3154485291)) (node (lf 14564270279) (lf 6789194535126662774806) (lf 14564270279) (lf 14564270279)) (lf 17248936113) (lf 1294471))) (node (node (node (lf 10403029131) (lf 138549069316180) (lf 10403029131) (lf 10403029131)) (node (lf 12550824099) (lf 1022439171270885398) (lf 12550824099) (lf 12550824099)) (node (lf 48933972254741) (lf 1044956072177893432) (lf 48933972254741) (lf 48933972254741)) (lf 2089211)) (node (node (lf 10256777044238822162438) (lf 1144009971320176686) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 102816351084699) (lf 1022431477373730878) (lf 102816351084699) (lf 102816351084699)) (lf 122609909481630) (lf 3326231)) (node (node (lf 55528894341157) (lf 126451891093558) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624729795) (lf 1153043559793541132) (lf 13624729795) (lf 13624729795)) (lf 109412288176133264657432618) (lf 3277145)) (node (node (lf 90671650296583557193433100) (lf 14362280022) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13893198019) (lf 1153022670011826202) (lf 13893198019) (lf 13893198019)) (lf 958547) (lf 98964099989511)))) (node (node (node (node (lf 1335435) (lf 14362402902) (lf 1335435) (lf 1335435)) (node (lf 8707709976289488437388) (lf 1144039658134372452) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707800064226900869260) (lf 8560081975002093977638) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2056371)) (node (node (lf 1216014781350232070) (lf 1144008871808253996) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 9002857885867424759972) (lf 1044959919126413348) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804653068487) (lf 140752254074968) (lf 135804653068487) (lf 135804653068487)) (lf 14093884496544902529118)) (node (node (lf 50031738707987) (lf 113261777895476) (lf 50031738707987) (lf 50031738707987)) (node (lf 8389107765) (lf 1022439175700070488) (lf 8389107765) (lf 8389107765)) (lf 128108474179749) (lf 3375413)) (node (node (lf 127005338427555) (lf 1026922977675739194) (lf 127005338427555) (lf 127005338427555)) (node (lf 56630687948871) (lf 140752253468686) (lf 56630687948871) (lf 56630687948871)) (lf 2072813) (lf 3285391))) (node (node (node (lf 319495) (lf 125352379449351) (lf 319495) (lf 319495)) (node (lf 105015240155303) (lf 1022435872064864268) (lf 105015240155303) (lf 105015240155303)) (node (lf 122609439694991) (lf 7305757426680649449520) (lf 122609439694991) (lf 122609439694991)) (lf 16980549861)) (node (node (lf 1204243) (lf 139649520484396) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 124809335144496) (lf 1515577) (lf 1515577)) (lf 14564376776) (lf 3162371)) (node (node (lf 499725) (lf 1135006070466347060) (lf 499725) (lf 499725)) (node (lf 34638576148527) (lf 7010429357724455305228) (lf 34638576148527) (lf 34638576148527)) (lf 135805189808295) (lf 3375425)) (node (node (lf 7046897705) (lf 13691191372) (lf 7046897705) (lf 7046897705)) (node (lf 4899528773) (lf 8191201126827155750932) (lf 4899528773) (lf 4899528773)) (lf 1958119) (lf 3416479))) (node (node (node (lf 1646725) (lf 10603888694) (lf 1646725) (lf 1646725)) (node (lf 11879702673) (lf 1022420479438716948) (lf 11879702673) (lf 11879702673)) (node (lf 941365585509941392) (lf 990895284463042616) (lf 941365585509941392) (lf 941365585509941392)) (lf 16577781975)) (node (node (lf 1220629) (lf 102266258800686) (lf 1220629) (lf 1220629)) (node (lf 32439015923739) (lf 1044959920468590648) (lf 32439015923739) (lf 32439015923739)) (lf 16913244364) (lf 3211535)) (node (node (lf 999903581552459918) (lf 138546787287094) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 516145) (lf 7010609501709550452748) (lf 516145) (lf 516145)) (lf 909421) (lf 3457357)) (node (node (lf 3959775243) (lf 8053801044) (lf 3959775243) (lf 3959775243)) (node (lf 15638012101) (lf 1153022669743390742) (lf 15638012101) (lf 15638012101)) (lf 15906513073) (lf 1144008872278605868))) (node (node (node (lf 11476787339) (lf 15436333158) (lf 11476787339) (lf 11476787339)) (node (lf 33538930286613) (lf 1022413882771505178) (lf 33538930286613) (lf 33538930286613)) (node (lf 1761367) (lf 7969849227131725791292) (lf 1761367) (lf 1761367)) (lf 14020088513050675347516)) (node (node (lf 118208171532435) (lf 138550143057966) (lf 118208171532435) (lf 118208171532435)) (node (lf 9224218816401005428890) (lf 1022435875822960708) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 827491) (lf 3227941)) (node (node (lf 99517413499043) (lf 139646433427510) (lf 99517413499043) (lf 99517413499043)) (node (lf 55530505150531) (lf 990882087504740366) (lf 55530505150531) (lf 55530505150531)) (lf 1941675) (lf 3440987)) (node (node (lf 90673421238059478307602444) (lf 15435874394) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535388872717) (lf 1153025968546758682) (lf 44535388872717) (lf 44535388872717)) (lf 974899) (lf 9060679734))))) (node (node (node (node (node (lf 155655) (lf 12482723847) (lf 155655) (lf 155655)) (node (lf 103915728511141) (lf 1144040757645852762) (lf 103915728511141) (lf 103915728511141)) (node (lf 121509793849541) (lf 999920073890840602) (lf 121509793849541) (lf 121509793849541)) (lf 2023669)) (node (node (lf 1155085) (lf 1144040759793533030) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593222676) (lf 1022431474957811738) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 48934106488855) (lf 1153035866433257532) (lf 48934106488855) (lf 48934106488855)) (lf 141304224719037)) (node (node (lf 10268893333) (lf 9372080992216517935150) (lf 10268893333) (lf 10268893333)) (node (lf 499771) (lf 1022431477910601798) (lf 499771) (lf 499771)) (lf 1892579) (lf 3375405)) (node (node (lf 8412526037914533249156) (lf 12482936890) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681115943860034904068) (lf 6936768483318561112078) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 1859755) (lf 3514795))) (node (node (node (lf 7158066364012550996100) (lf 1106010) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026184060967) (lf 1022399588180606988) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535523106831) (lf 8191201136722760400934) (lf 44535523106831) (lf 44535523106831)) (lf 2007157)) (node (node (lf 6420178585566483398790) (lf 927836086876094508) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 34638441930791) (lf 1022421580158320678) (lf 34638441930791) (lf 34638441930791)) (lf 9076798002144061571222) (lf 141304358953183)) (node (node (lf 86871821664394) (lf 117659824472116) (lf 86871821664394) (lf 86871821664394)) (node (lf 103916332548268) (lf 17181671523) (lf 103916332548268) (lf 103916332548268)) (lf 9003074083391570215076) (lf 3424567)) (node (node (lf 1035923583015338118) (lf 1144016568390189114) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127008023060679) (lf 1153006176934510612) (lf 127008023060679) (lf 127008023060679)) (lf 15906676909) (lf 3539315))) (node (node (node (lf 1630343) (lf 1144052852877934716) (lf 1630343) (lf 1630343)) (node (lf 8781505959783715651750) (lf 1022408384407977998) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8781650092566125297862) (lf 8560136023695180660784) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 8121147495)) (node (node (lf 5570256915) (lf 1144008871808794668) (lf 5570256915) (lf 5570256915)) (node (lf 8120639541) (lf 1022420481854636088) (lf 8120639541) (lf 8120639541)) (lf 14564262040) (lf 3449251)) (node (node (lf 122606218076311) (lf 12482723894) (lf 122606218076311) (lf 122606218076311)) (node (lf 140200551866543) (lf 6936669403027247153164) (lf 140200551866543) (lf 140200551866543)) (lf 9076870067985174806694) (lf 3547567)) (node (node (lf 11879653541) (lf 117661569302606) (lf 11879653541) (lf 11879653541)) (node (lf 5973286981) (lf 1153035863748902932) (lf 5973286981) (lf 5973286981)) (lf 16040911055) (lf 3359103))) (node (node (node (lf 1646745) (lf 1144016570537721914) (lf 1646745) (lf 1646745)) (node (lf 3691421747) (lf 1044959918052671508) (lf 3691421747) (lf 3691421747)) (node (lf 5704933395) (lf 7969849224932702535736) (lf 5704933395) (lf 5704933395)) (lf 13872496543863466033208)) (node (node (lf 810731505810817156) (lf 113261375242286) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 94905178124557991190806554) (lf 1022424880169648188) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 69825364451407) (lf 3277077)) (node (node (lf 12013838499) (lf 8053801014) (lf 12013838499) (lf 12013838499)) (node (lf 1597507) (lf 1153025967607234572) (lf 1597507) (lf 1597507)) (lf 909411) (lf 3342673)) (node (node (lf 12550791339) (lf 16912449620) (lf 12550791339) (lf 12550791339)) (node (lf 1663051) (lf 1153012774407028762) (lf 1663051) (lf 1663051)) (lf 1153052362330144976) (lf 1144009971790233646)))) (node (node (node (node (lf 286739) (lf 688133) (lf 286739) (lf 286739)) (node (lf 103915460010125) (lf 15436021862) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724033677) (lf 6936804524210208047140) (lf 114912724033677) (lf 114912724033677)) (lf 2007219)) (node (node (lf 774698310208405636) (lf 9371729710346070769708) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103916265447573) (lf 140752723329050) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610110881991) (lf 990910678028714046) (lf 122610110881991) (lf 122610110881991)) (lf 139104127525053)) (node (node (lf 14563877013) (lf 12080037940) (lf 14563877013) (lf 14563877013)) (node (lf 4094074925) (lf 1044959921408114758) (lf 4094074925) (lf 4094074925)) (lf 64328477483045) (lf 3522861)) (node (node (lf 56628003266595) (lf 117660227125306) (lf 56628003266595) (lf 56628003266595)) (node (lf 1026930679425286276) (lf 1153022669206519822) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 8389501029) (lf 3424615))) (node (node (node (lf 565253) (lf 15436144742) (lf 565253) (lf 565253)) (node (lf 91276186993368266130636814) (lf 1022413881831981068) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 114912858300615) (lf 7010591507102250238000) (lf 114912858300615) (lf 114912858300615)) (lf 8121131061)) (node (node (lf 7600842271574514024582) (lf 1144008871808499756) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 34638307680279) (lf 1044959919260631078) (lf 34638307680279) (lf 34638307680279)) (lf 1777753) (lf 9445881521099734106334)) (node (node (lf 221205) (lf 126455917625396) (lf 221205) (lf 221205)) (node (lf 1564735) (lf 140752723886174) (lf 1564735) (lf 1564735)) (lf 108203214782563847118798886) (lf 3359035)) (node (node (lf 3825541159) (lf 963882476215369804) (lf 3825541159) (lf 3825541159)) (node (lf 127008023109831) (lf 990888684977258516) (lf 127008023109831) (lf 127008023109831)) (lf 1957999) (lf 3424633))) (node (node (node (lf 1187975) (lf 837765198806204462) (lf 1187975) (lf 1187975)) (node (lf 8781505959233624260750) (lf 124809334865934) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8781650092016033906830) (lf 1153025970023153712) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8523800663)) (node (node (lf 14161191059) (lf 837765192095285294) (lf 14161191059) (lf 14161191059)) (node (lf 12416614568) (lf 1022431476971077688) (lf 12416614568) (lf 12416614568)) (lf 12765696389844702937114) (lf 3178761)) (node (node (lf 105014031999119) (lf 112156226453558) (lf 105014031999119) (lf 105014031999119)) (node (lf 139650796044446) (lf 990883186882166796) (lf 139650796044446) (lf 139650796044446)) (lf 66527500754985) (lf 3260741)) (node (node (lf 15637815465) (lf 13825409102) (lf 15637815465) (lf 15637815465)) (node (lf 7047159881) (lf 6936669408524805292054) (lf 7047159881) (lf 7047159881)) (lf 16040714415) (lf 3473791))) (node (node (node (lf 1006739467) (lf 113260301844558) (lf 1006739467) (lf 1006739467)) (node (lf 12550840499) (lf 1022424877619511318) (lf 12550840499) (lf 12550840499)) (node (lf 14430134419) (lf 1153029269094957112) (lf 14430134419) (lf 14430134419)) (lf 1007707)) (node (node (lf 47832446984211) (lf 1144009971320127534) (lf 47832446984211) (lf 47832446984211)) (node (lf 103916399583387) (lf 1044959920737026108) (lf 103916399583387) (lf 103916399583387)) (lf 140202699579551) (lf 3227927)) (node (node (lf 1351717) (lf 16912449590) (lf 1351717) (lf 1351717)) (node (lf 13356277955) (lf 999920072951316492) (lf 13356277955) (lf 13356277955)) (lf 811051) (lf 3424597)) (node (node (lf 1417261) (lf 14362034262) (lf 1417261) (lf 1417261)) (node (lf 13893214411) (lf 1153018271965249562) (lf 13893214411) (lf 13893214411)) (lf 1153052362061512880) (lf 12080685108)))) (node (node (node (node (lf 1138823) (lf 125351037140999) (lf 1138823) (lf 1138823)) (node (lf 8707655931444491223180) (lf 17046683768) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886822541) (lf 6789194543922755797030) (lf 130305886822541) (lf 130305886822541)) (lf 2023603)) (node (node (lf 918828891648401540) (lf 9371756731943835041836) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 103915996881045) (lf 1022420480512458788) (lf 103915996881045) (lf 103915996881045)) (node (lf 122609976631495) (lf 1044956073788506192) (lf 122609976631495) (lf 122609976631495)) (lf 9445872513899808129212)) (node (node (lf 3959644179) (lf 9297996781644673400884) (lf 3959644179) (lf 3959644179)) (node (lf 8389107757) (lf 1044959922079203408) (lf 8389107757) (lf 8389107757)) (lf 107598678076771388835266596) (lf 3457327)) (node (node (lf 88859811084653856798556166) (lf 12483231802) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 43435608825923) (lf 1153029266276384782) (lf 43435608825923) (lf 43435608825923)) (lf 8389500973) (lf 3391851))) (node (node (node (lf 1613957) (lf 1106040) (lf 1613957) (lf 1613957)) (node (lf 97318524510375) (lf 1022424876948422668) (lf 97318524510375) (lf 97318524510375)) (node (lf 122609573945487) (lf 1153022671488221232) (lf 122609573945487) (lf 122609573945487)) (lf 7852564565)) (node (node (lf 11879456909) (lf 126455380754476) (lf 11879456909) (lf 11879456909)) (node (lf 93696104730989123407855638) (lf 1130506872374657072) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 12691900403601495457864) (lf 9408965512754617893054)) (node (node (lf 4093861909) (lf 1026919679140855860) (lf 4093861909) (lf 4093861909)) (node (lf 4228309039) (lf 6493920523659648335884) (lf 4228309039) (lf 4228309039)) (lf 135805324288167) (lf 3506491)) (node (node (lf 7046766629) (lf 13690945612) (lf 7046766629) (lf 7046766629)) (node (lf 8486466157489772093574) (lf 1153022669609173012) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 8523735119) (lf 3219847))) (node (node (node (lf 1187973) (lf 98966650683444) (lf 1187973) (lf 1187973)) (node (lf 1369121227842879528) (lf 1022407285298987028) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14027448525) (lf 7010609525898806263864) (lf 14027448525) (lf 14027448525)) (lf 7986667575)) (node (node (lf 12013756563) (lf 1135002771930923054) (lf 12013756563) (lf 12013756563)) (node (lf 101716906541208) (lf 124809335210040) (lf 101716906541208) (lf 101716906541208)) (lf 1810636) (lf 3293449)) (node (node (lf 855771350710796430) (lf 6040485942) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 516157) (lf 6936804511016068513804) (lf 516157) (lf 516157)) (lf 15638257865) (lf 3260743)) (node (node (lf 3959791659) (lf 14362001492) (lf 3959791659) (lf 3959791659)) (node (lf 15638012103) (lf 6936768487716607623190) (lf 15638012103) (lf 15638012103)) (lf 16040730801) (lf 139648581017726))) (node (node (node (lf 11476770955) (lf 14362591318) (lf 11476770955) (lf 11476770955)) (node (lf 12550824083) (lf 140752723296278) (lf 12550824083) (lf 12550824083)) (node (lf 12544308436063486623812) (lf 140752253812792) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 2056379)) (node (node (lf 1252047979033059334) (lf 125356003328046) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 9224227824150620029098) (lf 124809335259198) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 139652943757470) (lf 3375389)) (node (node (lf 88253503491431971867082756) (lf 1135033558256894006) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161600707) (lf 1153002877996924942) (lf 14161600707) (lf 14161600707)) (lf 1958125) (lf 3342681)) (node (node (lf 90673421238059478307651620) (lf 138552827412566) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13893197963) (lf 990895282449776666) (lf 13893197963) (lf 13893197963)) (lf 1007735) (lf 1144013270325116980)))) (node (node (node (node (lf 1597579) (lf 1026938369496236039) (lf 1597579) (lf 1597579)) (node (lf 1433647) (lf 1135033558257041510) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132620) (lf 6936804525309719674918) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1859795)) (node (node (lf 1216014783430647814) (lf 102266124582956) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 9002857885867424759956) (lf 140752723410980) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804653068439) (lf 140752388325470) (lf 135804653068439) (lf 135804653068439)) (lf 14093884496544902529086)) (node (node (lf 50031738707979) (lf 927840487338524724) (lf 50031738707979) (lf 50031738707979)) (node (lf 103916399665325) (lf 1044959922616074328) (lf 103916399665325) (lf 103916399665325)) (lf 134705543946405) (lf 3424565)) (node (node (lf 783718705347707014) (lf 9371972912422530613306) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 98530627489893313900199942) (lf 1153049057485979662) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1941709) (lf 3482023))) (node (node (node (lf 581639) (lf 1144039658604183652) (lf 581639) (lf 581639)) (node (lf 105015240155279) (lf 124809334849548) (lf 105015240155279) (lf 105015240155279)) (node (lf 131406606491847) (lf 7674692308155511570480) (lf 131406606491847) (lf 131406606491847)) (lf 16980549813)) (node (node (lf 1543675923) (lf 9371972904725949218860) (lf 1543675923) (lf 1543675923)) (node (lf 3825655861) (lf 1022439173015715888) (lf 3825655861) (lf 3825655861)) (lf 119311374549144) (lf 3195139)) (node (node (lf 4093812749) (lf 1144013269855305780) (lf 4093812749) (lf 4093812749)) (node (lf 69823216705591) (lf 990873291277369356) (lf 69823216705591) (lf 69823216705591)) (lf 9076870068535266394310) (lf 3408193)) (node (node (lf 11342766245) (lf 138552156323916) (lf 11342766245) (lf 11342766245)) (node (lf 5436416071) (lf 1153024868632461332) (lf 5436416071) (lf 5436416071)) (lf 2089199) (lf 3441021))) (node (node (node (lf 1253521) (lf 1294390) (lf 1253521) (lf 1253521)) (node (lf 11879686313) (lf 1022424877485293588) (lf 11879686313) (lf 11879686313)) (node (lf 1728595) (lf 8191201146618365050936) (lf 1728595) (lf 1728595)) (lf 139654554501334)) (node (node (lf 5704687637) (lf 9297996778346138517550) (lf 5704687637) (lf 5704687637)) (node (lf 94905178124558541550665770) (lf 140749837197368) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 16913244364) (lf 3244303)) (node (node (lf 999903581552427150) (lf 139646433132598) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 499769) (lf 990895281510252556) (lf 499769) (lf 499769)) (lf 893027) (lf 3490125)) (node (node (lf 11745468587) (lf 138546787336276) (lf 11745468587) (lf 11745468587)) (node (lf 14564335817) (lf 7969840199041750106134) (lf 14564335817) (lf 14564335817)) (lf 17248886993) (lf 1144008872412823596))) (node (node (node (lf 13624270987) (lf 1294456) (lf 13624270987) (lf 13624270987)) (node (lf 31339638464533) (lf 828747000475746330) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232775721043) (lf 990896384243122236) (lf 52232775721043) (lf 52232775721043)) (lf 1711436586065756220)) (node (node (lf 711652314142883974) (lf 139649654702126) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 9224227823600260169882) (lf 124809335308356) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 843875) (lf 3309861)) (node (node (lf 125906229436579) (lf 1144052852273938486) (lf 125906229436579) (lf 125906229436579)) (node (lf 55531042086981) (lf 1153011674090078222) (lf 55531042086981) (lf 55531042086981)) (lf 1958115) (lf 3473755)) (node (node (lf 103915728511147) (lf 983130) (lf 103915728511147) (lf 103915728511147)) (node (lf 12249124497688531386380) (lf 990906277566218266) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 811091) (lf 139646903238710))))) (node (node (node (node (node (lf 548871) (lf 12483354682) (lf 548871) (lf 548871)) (node (lf 97318390243469) (lf 15301804132) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713566560397) (lf 1044956070164627482) (lf 112713566560397) (lf 112713566560397)) (lf 2056437)) (node (node (lf 3020005387) (lf 1144052854421438588) (lf 3020005387) (lf 3020005387)) (node (lf 101716973740197) (lf 1022435873004388378) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232641372183) (lf 990910677894496316) (lf 52232641372183) (lf 52232641372183)) (lf 141304224653501)) (node (node (lf 12416393367) (lf 927840484519755828) (lf 12416393367) (lf 12416393367)) (node (lf 8389107771) (lf 1022435875957178438) (lf 8389107771) (lf 8389107771)) (lf 1859779) (lf 3391789)) (node (node (lf 8412526040113556504708) (lf 102262635135034) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907571876035) (lf 990888684574605326) (lf 125907571876035) (lf 125907571876035)) (lf 1663147) (lf 3424613))) (node (node (node (lf 106501) (lf 15301640197) (lf 106501) (lf 106501)) (node (lf 34637904994319) (lf 1022401787203895308) (lf 34637904994319) (lf 34637904994319)) (node (lf 52232238784527) (lf 990896382766727206) (lf 52232238784527) (lf 52232238784527)) (lf 8389599349)) (node (node (lf 7600770206283894702214) (lf 113261241024556) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 34638441930775) (lf 1022424878693253158) (lf 34638441930775) (lf 34638441930775)) (lf 9076770979996205891734) (lf 141304358953151)) (node (node (lf 102265185853586) (lf 12080332852) (lf 102265185853586) (lf 102265185853586)) (node (lf 138551150198964) (lf 17181728988) (lf 138551150198964) (lf 138551150198964)) (lf 1892455) (lf 3473719)) (node (node (lf 1384489) (lf 9372080998813587701818) (lf 1384489) (lf 1384489)) (node (lf 118211393151171) (lf 1153012774004375572) (lf 118211393151171) (lf 118211393151171)) (lf 16980484301) (lf 3252619))) (node (node (node (lf 598023) (lf 11544018988) (lf 598023) (lf 598023)) (node (lf 8781442908838841073806) (lf 1022418280012775438) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8781587041621250719886) (lf 1153024870511509552) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 8121147479)) (node (node (lf 10134659219) (lf 810743594062610478) (lf 10134659219) (lf 10134659219)) (node (lf 66524279119913) (lf 1022421581366280248) (lf 66524279119913) (lf 66524279119913)) (lf 52232909840411) (lf 3514795)) (node (node (lf 105014032031887) (lf 1035930175722176566) (lf 105014032031887) (lf 105014032031887)) (node (lf 140200551866527) (lf 990876589812301836) (lf 140200551866527) (lf 140200551866527)) (lf 1908841) (lf 3391811)) (node (node (lf 12416524453) (lf 13825163342) (lf 12416524453) (lf 12416524453)) (node (lf 7047028805) (lf 999920073488187412) (lf 7047028805) (lf 7047028805)) (lf 16040911023) (lf 3383707))) (node (node (node (lf 1646761) (lf 13691502668) (lf 1646761) (lf 1646761)) (node (lf 3959857203) (lf 140752723279892) (lf 3959857203) (lf 3959857203)) (node (lf 6107619411) (lf 990896383974686776) (lf 6107619411) (lf 6107619411)) (lf 113643491687329514818043960)) (node (node (lf 98966046916740) (lf 11677630510) (lf 98966046916740) (lf 98966046916740)) (node (lf 105016045559979) (lf 1022435875286089788) (lf 105016045559979) (lf 105016045559979)) (lf 69825364418639) (lf 3326229)) (node (node (lf 11476983971) (lf 15301640246) (lf 11476983971) (lf 11476983971)) (node (lf 4765294659) (lf 990900779068473356) (lf 4765294659) (lf 4765294659)) (lf 909387) (lf 3162451)) (node (node (lf 11745452171) (lf 17046683732) (lf 11745452171) (lf 11745452171)) (node (lf 5302231115) (lf 6789194537325686030362) (lf 5302231115) (lf 5302231115)) (lf 1153052362330144944) (lf 1144009971924451374)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1089620) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739076749) (lf 138553901154406) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510062301325) (lf 990893084097576996) (lf 121510062301325) (lf 121510062301325)) (lf 2056439)) (node (node (lf 918813498284261508) (lf 6862999537914772619308) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 101716973625493) (lf 1022408385884373028) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804653084887) (lf 140752253861950) (lf 135804653084887) (lf 135804653084887)) (lf 9445872513900345131228)) (node (node (lf 14564139161) (lf 1135006070465806388) (lf 14564139161) (lf 14564139161)) (node (lf 499765) (lf 1022435876628267088) (lf 499765) (lf 499765)) (lf 57731139018789) (lf 3359023)) (node (node (lf 56628540137507) (lf 12482986042) (lf 56628540137507) (lf 56628540137507)) (node (lf 1026932878448541828) (lf 8191201123528620867598) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 7315693645) (lf 3457383))) (node (node (node (lf 1155205) (lf 983045) (lf 1155205) (lf 1155205)) (node (lf 91277957943850287122169894) (lf 1022418279878557708) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122609573945543) (lf 7674674293757002055728) (lf 122609573945543) (lf 122609573945543)) (lf 8389566565)) (node (node (lf 9731956877) (lf 117659287601196) (lf 9731956877) (lf 9731956877)) (node (lf 30239992635415) (lf 140752723427366) (lf 30239992635415) (lf 30239992635415)) (lf 66526426882133) (lf 9445881521099734106302)) (node (node (lf 221197) (lf 12080578612) (lf 221197) (lf 221197)) (node (lf 4228341815) (lf 140753059471464) (lf 4228341815) (lf 4228341815)) (lf 108203214782563297027211302) (lf 3391803)) (node (node (lf 7046766631) (lf 13690896460) (lf 7046766631) (lf 7046766631)) (node (lf 7896134315035445444742) (lf 1153018271562596372) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 8523735143) (lf 3449251))) (node (node (node (lf 1253511) (lf 11678236718) (lf 1253511) (lf 1253511)) (node (lf 1450033) (lf 140752723230734) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 999920075367235632) (lf 1712209) (lf 1712209)) (lf 8523800631)) (node (node (lf 10403111059) (lf 95663149203502) (lf 10403111059) (lf 10403111059)) (node (lf 12416614552) (lf 972878681226281016) (lf 12416614552) (lf 12416614552)) (lf 12765696388194831515674) (lf 3211529)) (node (node (lf 122606218043535) (lf 13690830902) (lf 122606218043535) (lf 122606218043535)) (node (lf 139650795946142) (lf 6789194529629104635916) (lf 139650795946142) (lf 139650795946142)) (lf 66527500738633) (lf 3342661)) (node (node (lf 15637881001) (lf 138552290541646) (lf 15637881001) (lf 15637881001)) (node (lf 13490512069) (lf 990876590483390486) (lf 13490512069) (lf 13490512069)) (lf 17248936169) (lf 3506559))) (node (node (node (lf 1812062219) (lf 1294420) (lf 1812062219) (lf 1812062219)) (node (lf 12148170915) (lf 1022425977131155478) (lf 12148170915) (lf 12148170915)) (node (lf 117661905731730) (lf 1153035866164822072) (lf 117661905731730) (lf 117661905731730)) (lf 1007675)) (node (node (lf 1252030384766599174) (lf 117659421818926) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 105015911276715) (lf 140752723607612) (lf 105015911276715) (lf 105015911276715)) (lf 140202699514015) (lf 3277079)) (node (node (lf 29140078338083) (lf 17046683702) (lf 29140078338083) (lf 29140078338083)) (node (lf 13624713411) (lf 1044956069225103372) (lf 13624713411) (lf 13624713411)) (lf 1007659) (lf 3424599)) (node (node (lf 26941055082509) (lf 125358687682646) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980291) (lf 6936804518712649908250) (lf 13758980291) (lf 13758980291)) (lf 1153051262549885104) (lf 12080021511)))) (node (node (node (node (lf 1204359) (lf 8053751815) (lf 1204359) (lf 1204359)) (node (lf 8707709976289488486540) (lf 139654889193596) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306960629901) (lf 6936768496512700645414) (lf 130306960629901) (lf 130306960629901)) (lf 2056419)) (node (node (lf 1171471) (lf 94564040228908) (lf 1171471) (lf 1171471)) (node (lf 134702322458773) (lf 1022424878559035428) (lf 134702322458773) (lf 134702322458773)) (node (lf 122609976631447) (lf 999920078051590232) (lf 122609976631447) (lf 122609976631447)) (lf 9335178535360133824700)) (node (node (lf 6107127827) (lf 9371783757939645825076) (lf 6107127827) (lf 6107127827)) (node (lf 1024061) (lf 140752723771472) (lf 1024061) (lf 1024061)) (lf 134705812644037) (lf 3244337)) (node (node (lf 88859811120682653817520134) (lf 138550948364346) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 56630151028807) (lf 1153030365788028942) (lf 56630151028807) (lf 56630151028807)) (lf 7315497005) (lf 3457387))) (node (node (node (lf 122887) (lf 17046741118) (lf 122887) (lf 122887)) (node (lf 105015240155307) (lf 1022425976460066828) (lf 105015240155307) (lf 105015240155307)) (node (lf 122609439695047) (lf 7010609521500759752752) (lf 122609439695047) (lf 122609439695047)) (lf 7852564533)) (node (node (lf 14026940557) (lf 11543707692) (lf 14026940557) (lf 14026940557)) (node (lf 93696104730989123407757334) (lf 1022421580829409328) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1549304248486510664) (lf 17249067261)) (node (node (lf 172045) (lf 9371972909123995729972) (lf 172045) (lf 172045)) (node (lf 8523341879) (lf 6789068428839538032652) (lf 8523341879) (lf 8523341879)) (lf 128108608413863) (lf 3522875)) (node (node (lf 3825606697) (lf 125358016593996) (lf 3825606697) (lf 3825606697)) (node (lf 8486466157489704943750) (lf 7010609506107596963860) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8523735087) (lf 3375485))) (node (node (node (lf 1253509) (lf 1144013272002838580) (lf 1253509) (lf 1253509)) (node (lf 11879702701) (lf 1022408384810631188) (lf 11879702701) (lf 11879702701)) (node (lf 14027448465) (lf 7674692312553558081592) (lf 14027448465) (lf 14027448465)) (lf 17114783975)) (node (node (lf 14161240211) (lf 1144009971319881774) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 120958628094008) (lf 1531963) (lf 1531963)) (lf 2064605) (lf 3326217)) (node (node (lf 999886538786652302) (lf 688182) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4228325425) (lf 990893082486964236) (lf 4228325425) (lf 4228325425)) (lf 15638241449) (lf 3342663)) (node (node (lf 3959808043) (lf 117655797940308) (lf 3959808043) (lf 3959808043)) (node (lf 14027399365) (lf 7010555464011580047382) (lf 14027399365) (lf 14027399365)) (lf 17248919761) (lf 11543085061))) (node (node (node (lf 13624254603) (lf 1294426) (lf 13624254603) (lf 13624254603)) (node (lf 1482805) (lf 1022407285701640218) (lf 1482805) (lf 1482805)) (node (lf 12544308436063486623764) (lf 1153043562746331192) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 2072701)) (node (node (lf 118207768879251) (lf 126455514972206) (lf 118207768879251) (lf 118207768879251)) (node (lf 9224227824150620029082) (lf 1022425980218163268) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 139652943691934) (lf 3490077)) (node (node (lf 88255274378863047984037892) (lf 1144040757645852726) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8338874188302428700867) (lf 1153003977508569102) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1941731) (lf 3359067)) (node (node (lf 90673421238059478307651596) (lf 139652339056726) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 927853687049044106) (lf 1153024869035114522) (lf 927853687049044106) (lf 927853687049044106)) (lf 974947) (lf 1089590)))) (node (node (node (node (lf 1335443) (lf 117655797940229) (lf 1335443) (lf 1335443)) (node (lf 26941189349415) (lf 1144040757646000230) (lf 26941189349415) (lf 26941189349415)) (node (lf 8707854107422429315212) (lf 7010591501604692099110) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1859763)) (node (node (lf 96217938911371) (lf 837764096744439852) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002839869819446395028) (lf 1022413883576811558) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 135804116066455) (lf 14093884496544902398014)) (node (node (lf 102815008776339) (lf 98962086985780) (lf 102815008776339) (lf 102815008776339)) (node (lf 139100906021045) (lf 140752723837016) (lf 139100906021045) (lf 139100906021045)) (lf 9003074085041039229124) (lf 3522869)) (node (node (lf 8486285992611741450374) (lf 1035930176930496570) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217785703672605851654) (lf 1153003977911222292) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1941677) (lf 3359091))) (node (node (node (lf 1171591) (lf 1144039658134208519) (lf 1171591) (lf 1171591)) (node (lf 131403519221903) (lf 1022439170599796748) (lf 131403519221903) (lf 131403519221903)) (node (lf 122609439662223) (lf 7969840213335401267248) (lf 122609439662223) (lf 122609439662223)) (lf 16443547829)) (node (node (lf 1812111379) (lf 1035922480349102124) (lf 1812111379) (lf 1812111379)) (node (lf 66524279136309) (lf 1044959919931719728) (lf 66524279136309) (lf 66524279136309)) (lf 14564376728) (lf 3227907)) (node (node (lf 1279055281267048460) (lf 9372080995515052818484) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 69823216705583) (lf 8191020978444014092300) (lf 69823216705583) (lf 69823216705583)) (lf 9076870068535266394278) (lf 3440961)) (node (node (lf 11879653543) (lf 139651667968076) (lf 11879653543) (lf 11879653543)) (node (lf 5973286983) (lf 990896381558767636) (lf 5973286983) (lf 5973286983)) (lf 1958095) (lf 3473789))) (node (node (node (lf 1384593) (lf 10604183606) (lf 1384593) (lf 1384593)) (node (lf 11879686289) (lf 1022431474555158548) (lf 11879686289) (lf 11879686289)) (node (lf 5839167571) (lf 8560136028093227171896) (lf 5839167571) (lf 5839167571)) (lf 66527500640313)) (node (node (lf 10182981059645083369476) (lf 9371783754641110941742) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 94905178124558541550665754) (lf 140752723574840) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1826911) (lf 3260687)) (node (node (lf 2617548835) (lf 14362001462) (lf 2617548835) (lf 2617548835)) (node (lf 499761) (lf 8191201122429109239820) (lf 499761) (lf 499761)) (lf 1007725) (lf 3457359)) (node (node (lf 11611234467) (lf 15301640276) (lf 11611234467) (lf 11611234467)) (node (lf 15638077641) (lf 8191201127926667378710) (lf 15638077641) (lf 15638077641)) (lf 17248886961) (lf 95666437537838))) (node (node (node (lf 11476885643) (lf 16912728188) (lf 11476885643) (lf 11476885643)) (node (lf 33538661720085) (lf 1022418280818081818) (lf 33538661720085) (lf 33538661720085)) (node (lf 48934106587159) (lf 990899682778054716) (lf 48934106587159) (lf 48934106587159)) (lf 1711436586065690684)) (node (node (lf 7895918115861830975622) (lf 9371972905825460846638) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548349) (lf 1022439174357893188) (lf 1548349) (lf 1548349)) (lf 811075) (lf 3227943)) (node (node (lf 125906229502117) (lf 112162668904506) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926090784102505085681668) (lf 6936723447322287325198) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1958091) (lf 3490139)) (node (node (lf 97318390292621) (lf 16912449626) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124496039062568972) (lf 1153035864151556122) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 811059) (lf 139647037456438))))) (node (node (node (node (node (lf 155659) (lf 13691314252) (lf 155659) (lf 155659)) (node (lf 103915728511117) (lf 138553766936676) (lf 103915728511117) (lf 103915728511117)) (node (lf 121509793849485) (lf 140752253567002) (lf 121509793849485) (lf 121509793849485)) (lf 2007267)) (node (node (lf 5167751181) (lf 783720898799976492) (lf 5167751181) (lf 5167751181)) (node (lf 103915996995733) (lf 124809334964250) (lf 103915996995733) (lf 103915996995733)) (node (lf 103367511432038939215151174) (lf 999920076172542012) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 141304224522429)) (node (node (lf 14563877015) (lf 98961684086836) (lf 14563877015) (lf 14563877015)) (node (lf 33539064504365) (lf 124809335324742) (lf 33539064504365) (lf 33539064504365)) (lf 1859747) (lf 3440941)) (node (node (lf 1368103) (lf 1135009369000935482) (lf 1368103) (lf 1368103)) (node (lf 918844288368394372) (lf 1153018271159943182) (lf 918844288368394372) (lf 918844288368394372)) (lf 9224444023323630321834) (lf 3457381))) (node (node (node (lf 172037) (lf 15301640199) (lf 172037) (lf 172037)) (node (lf 34637770711055) (lf 1022407284762116108) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232104501263) (lf 140752253665318) (lf 52232104501263) (lf 52232104501263)) (lf 8121131109)) (node (node (lf 7600842263877932630150) (lf 11543412780) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339772698647) (lf 1022425978204897318) (lf 31339772698647) (lf 31339772698647)) (lf 9076798002144061472918) (lf 141304358887647)) (node (node (lf 102265185853578) (lf 98964100300852) (lf 102265185853578) (lf 102265185853578)) (node (lf 138551150198956) (lf 17181925596) (lf 138551150198956) (lf 138551150198956)) (lf 57731273252903) (lf 3522871)) (node (node (lf 2751782949) (lf 927853679062138956) (lf 2751782949) (lf 2751782949)) (node (lf 127007486173379) (lf 6789194534027151147028) (lf 127007486173379) (lf 127007486173379)) (lf 16980484269) (lf 3375481))) (node (node (node (lf 598057) (lf 1144008873956327468) (lf 598057) (lf 598057)) (node (lf 8781505959783715651726) (lf 1022420479036063758) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8781650092566125297806) (lf 7969849220534656024624) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 8121147447)) (node (node (lf 10403094675) (lf 98967723868206) (lf 10403094675) (lf 10403094675)) (node (lf 11511308765289750364200) (lf 1022424879901212728) (lf 11511308765289750364200) (lf 11511308765289750364200)) (lf 12765696389844703002698) (lf 3547567)) (node (node (lf 122606218076303) (lf 1144016568389681206) (lf 122606218076303) (lf 122606218076303)) (node (lf 140200551768223) (lf 1153006176397639692) (lf 140200551768223) (lf 140200551768223)) (lf 66527500755045) (lf 3178821)) (node (node (lf 15637749925) (lf 125358150811726) (lf 15637749925) (lf 15637749925)) (node (lf 5973352521) (lf 140752253517844) (lf 5973352521) (lf 5973352521)) (lf 17114718415) (lf 3408255))) (node (node (node (lf 7379454317793767374980) (lf 112160790216780) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3557187619) (lf 1022418280549646358) (lf 3557187619) (lf 3557187619)) (node (lf 102157552558725185994768402) (lf 1153025970560024632) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 1024123)) (node (node (lf 98966248267908) (lf 95665565368366) (lf 98966248267908) (lf 98966248267908)) (node (lf 105016045559963) (lf 124809335242812) (lf 105016045559963) (lf 105016045559963)) (lf 140202699579599) (lf 3162391)) (node (node (lf 12013854883) (lf 15435874358) (lf 12013854883) (lf 12013854883)) (node (lf 5570617411) (lf 990906276626694156) (lf 5570617411) (lf 5570617411)) (lf 909355) (lf 3375445)) (node (node (lf 12550758563) (lf 1135033558256894036) (lf 12550758563) (lf 12550758563)) (node (lf 6107537483) (lf 6936768489915630878746) (lf 6107537483) (lf 6107537483)) (lf 1071986469257216176) (lf 98961684070407)))) (node (node (node (node (lf 1138821) (lf 688135) (lf 1138821) (lf 1138821)) (node (lf 6936768500368374268044) (lf 139653412798566) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323533) (lf 1044956070835716132) (lf 130306155323533) (lf 130306155323533)) (lf 2023651)) (node (node (lf 7527046280383705464964) (lf 98967589650476) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 134702591025317) (lf 1022413883442593828) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804250415303) (lf 990910678565584966) (lf 135804250415303) (lf 135804250415303)) (lf 9445872513900345131196)) (node (node (lf 972878684850667668) (lf 1144013269854765108) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 8389107765) (lf 124809335406672) (lf 8389107765) (lf 8389107765)) (lf 107598678076773038304280644) (lf 3408175)) (node (node (lf 56628540203047) (lf 125356808634426) (lf 56628540203047) (lf 56628540203047)) (node (lf 1026932878649892996) (lf 990896381156114446) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 7315693613) (lf 3309929))) (node (node (node (lf 1220741) (lf 1089656) (lf 1220741) (lf 1220741)) (node (lf 91277957943850287122169870) (lf 1022420478901846028) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131405666967751) (lf 990893084902883376) (lf 131405666967751) (lf 131405666967751)) (lf 8389566549)) (node (node (lf 11879456911) (lf 11543461932) (lf 11879456911) (lf 11879456911)) (node (lf 34638307581975) (lf 1022418282294476848) (lf 34638307581975) (lf 34638307581975)) (lf 66526426865737) (lf 9445881521099733975230)) (node (node (lf 499739) (lf 138550545711156) (lf 499739) (lf 499739)) (node (lf 4228341807) (lf 990869992742436876) (lf 4228341807) (lf 4228341807)) (lf 131407277777095) (lf 3440955)) (node (node (lf 3288670245) (lf 1135019264605585484) (lf 3288670245) (lf 3288670245)) (node (lf 8486430125394151096454) (lf 6936804515414115024916) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7449927759) (lf 3473785))) (node (node (node (lf 1384583) (lf 1144009973467955246) (lf 1384583) (lf 1384583)) (node (lf 3288719405) (lf 140754333843470) (lf 3288719405) (lf 3288719405)) (node (lf 184723389923400) (lf 1044956071641022512) (lf 184723389923400) (lf 184723389923400)) (lf 7986798679)) (node (node (lf 12013723795) (lf 11677384750) (lf 12013723795) (lf 12013723795)) (node (lf 101716906541208) (lf 972878682836893752) (lf 101716906541208) (lf 101716906541208)) (lf 104576584825607806998102042) (lf 3227913)) (node (node (lf 122608365592727) (lf 13825065014) (lf 122608365592727) (lf 122608365592727)) (node (lf 4228358201) (lf 6936768482219049484300) (lf 4228358201) (lf 4228358201)) (lf 13282196222757233557544) (lf 3162439)) (node (node (lf 1400875) (lf 139651802185806) (lf 1400875) (lf 1400875)) (node (lf 14027399367) (lf 1153006177068728342) (lf 14027399367) (lf 14027399367)) (lf 17248936145) (lf 3539327))) (node (node (node (lf 9597722763) (lf 10604183636) (lf 9597722763) (lf 9597722763)) (node (lf 12148170899) (lf 1022435872735952918) (lf 12148170899) (lf 12148170899)) (node (lf 48933972369429) (lf 1153040264211398712) (lf 48933972369429) (lf 48933972369429)) (lf 2072827)) (node (node (lf 1252047976952643590) (lf 11677679662) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 105015911211163) (lf 1022424880303865918) (lf 105015911211163) (lf 105015911211163)) (lf 139652943757518) (lf 3293463)) (node (node (lf 55528357437477) (lf 1144039658134208566) (lf 55528357437477) (lf 55528357437477)) (node (lf 14161584323) (lf 140752253452300) (lf 14161584323) (lf 14161584323)) (lf 614443) (lf 3178841)) (node (node (lf 33538124849165) (lf 126458199326806) (lf 33538124849165) (lf 33538124849165)) (node (lf 13758980235) (lf 990893083426488346) (lf 13758980235) (lf 13758980235)) (lf 974965) (lf 1026919677798285319)))) (node (node (node (node (lf 1204363) (lf 14362001413) (lf 1204363) (lf 1204363)) (node (lf 8707709974640019669132) (lf 9371981942711529554020) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132676) (lf 990888686185218086) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2056403)) (node (node (lf 1215997189164187654) (lf 11543167020) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 6936804533563976614036) (lf 1022439172210409508) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 118211661586583) (lf 1044956074325377112) (lf 118211661586583) (lf 118211661586583)) (lf 2089087)) (node (node (lf 6107389979) (lf 112162266251316) (lf 6107389979) (lf 6107389979)) (node (lf 4094074925) (lf 124809335472216) (lf 4094074925) (lf 4094074925)) (lf 134705812644005) (lf 3309873)) (node (node (lf 88859811120685952419553286) (lf 139650460008506) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 56630687899719) (lf 1153040261392826382) (lf 56630687899719) (lf 56630687899719)) (lf 1941733) (lf 3539307))) (node (node (node (lf 188423) (lf 17046757502) (lf 188423) (lf 188423)) (node (lf 97318524510351) (lf 1022431474018287628) (lf 97318524510351) (lf 97318524510351)) (node (lf 113813078204559) (lf 7231970450385677025328) (lf 113813078204559) (lf 113813078204559)) (lf 7852433461)) (node (node (lf 14027202705) (lf 138550008840236) (lf 14027202705) (lf 14027202705)) (node (lf 93696104730988573316399126) (lf 1022424879364341808) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 1549304248486494280) (lf 17249059068)) (node (node (lf 499733) (lf 9371981916323250487348) (lf 499733) (lf 499733)) (node (lf 8523341871) (lf 6936642381429482881036) (lf 8523341871) (lf 8523341871)) (lf 131407143297191) (lf 3350935)) (node (node (lf 7046832169) (lf 126457528238156) (lf 7046832169) (lf 7046832169)) (node (lf 1646665) (lf 990895282047123476) (lf 1646665) (lf 1646665)) (lf 7449731119) (lf 3391869))) (node (node (node (lf 1384581) (lf 102265185058870) (lf 1384581) (lf 1384581)) (node (lf 11879702697) (lf 1022418280415428628) (lf 11879702697) (lf 11879702697)) (node (lf 14027432081) (lf 7969840217733447778360) (lf 14027432081) (lf 14027432081)) (lf 17114783959)) (node (node (lf 7748434236364146507923) (lf 837765193840148526) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33539064487963) (lf 1022439173552586808) (lf 33539064487963) (lf 33539064487963)) (lf 16913244364) (lf 3162383)) (node (node (lf 999903581552459926) (lf 8053751862) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 516153) (lf 1153022669072302092) (lf 516153) (lf 516153)) (lf 1049465172316979368) (lf 3440973)) (node (node (lf 3959775267) (lf 737364) (lf 3959775267) (lf 3959775267)) (node (lf 14564270277) (lf 6936804516513626652694) (lf 14564270277) (lf 14564270277)) (lf 17248919729) (lf 11543085063))) (node (node (node (lf 10403045515) (lf 15302115428) (lf 10403045515) (lf 10403045515)) (node (lf 33538930286629) (lf 1022408385213284378) (lf 33538930286629) (lf 33538930286629)) (node (lf 12544308434414017740820) (lf 7674701321951836094524) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 1711436586065756268)) (node (node (lf 118208171548823) (lf 11677925422) (lf 118208171548823) (lf 118208171548823)) (node (lf 9224227824150619963546) (lf 1022431477776384068) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1144036915261587614) (lf 3195173)) (node (node (lf 88255274414894044227608580) (lf 138546787582006) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1613893) (lf 1153006176531857422) (lf 1613893) (lf 1613893)) (lf 1941707) (lf 3391835)) (node (node (lf 90673421238057828838834188) (lf 15301640282) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1679437) (lf 990896381961420826) (lf 1679437) (lf 1679437)) (lf 974931) (lf 1105974)))) (node (node (node (node (lf 1597587) (lf 737285) (lf 1597587) (lf 1597587)) (node (lf 34637904994343) (lf 9372081023002843512934) (lf 34637904994343) (lf 34637904994343)) (node (lf 1695823) (lf 8560118003799113007142) (lf 1695823) (lf 1695823)) (lf 1728691)) (node (node (lf 113810124955787) (lf 9371783753541599313964) (lf 113810124955787) (lf 113810124955787)) (node (lf 9002857884217955877012) (lf 1022418281623388198) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 9076798002144061571270) (lf 14093884496544365527102)) (node (node (lf 102815008776331) (lf 12080283700) (lf 102815008776331) (lf 102815008776331)) (node (lf 139100906021037) (lf 124809469722718) (lf 139100906021037) (lf 139100906021037)) (lf 9003074085041039229092) (lf 3359031)) (node (node (lf 1035920284480454790) (lf 9298194943326812946490) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 98531217821732469624815622) (lf 6936669407425293664276) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16980484325) (lf 3391859))) (node (node (node (lf 1237127) (lf 1144040758115811430) (lf 1237127) (lf 1237127)) (node (lf 105015105904783) (lf 1044959917515800588) (lf 105015105904783) (lf 105015105904783)) (node (lf 131405532684431) (lf 990895283926171696) (lf 131405532684431) (lf 131405532684431)) (lf 2023543)) (node (node (lf 1812127763) (lf 9371981911925203976236) (lf 1812127763) (lf 1812127763)) (node (lf 3825655849) (lf 140752723509296) (lf 3825655849) (lf 3825655849)) (lf 119311374549144) (lf 3260675)) (node (node (lf 87421577519247) (lf 102260219002934) (lf 87421577519247) (lf 87421577519247)) (node (lf 69823216672815) (lf 1153002877862707212) (lf 69823216672815) (lf 69823216672815)) (lf 8781695141208057757862) (lf 3473729)) (node (node (lf 12416524455) (lf 113255738146894) (lf 12416524455) (lf 12416524455)) (node (lf 7047028807) (lf 1153025968144105492) (lf 7047028807) (lf 7047028807)) (lf 1958063) (lf 3506557))) (node (node (node (lf 1646737) (lf 139648580960310) (lf 1646737) (lf 1646737)) (node (lf 797232803100295312) (lf 1022435872601735188) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 6107603027) (lf 1153024871048380472) (lf 6107603027) (lf 6107603027)) (lf 13872496543863466164312)) (node (node (lf 810731505810817156) (lf 112161863598126) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 94905178124558541550600218) (lf 140749837393976) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 52232909938767) (lf 3178773)) (node (node (lf 11208532131) (lf 1035945568885194806) (lf 11208532131) (lf 11208532131)) (node (lf 466993) (lf 1153024868095590412) (lf 466993) (lf 466993)) (lf 893003) (lf 3244369)) (node (node (lf 12550774955) (lf 15435874388) (lf 12550774955) (lf 12550774955)) (node (lf 15638143177) (lf 1153024868766679062) (lf 15638143177) (lf 15638143177)) (lf 15638077617) (lf 11678031918))) (node (node (node (lf 13624369291) (lf 17046945918) (lf 13624369291) (lf 13624369291)) (node (lf 93091568025198314593337380) (lf 1022420479841370138) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 52232775721031) (lf 8191237177614407335996) (lf 52232775721031) (lf 52232775721031)) (lf 14020088513050675347516)) (node (node (lf 963853893275631750) (lf 9371981913024715604014) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4094124085) (lf 1044959921273897028) (lf 4094124085) (lf 4094124085)) (lf 811043) (lf 3260711)) (node (node (lf 6641602578041397330052) (lf 113262180548666) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681079912863791333380) (lf 990883187016384526) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1958059) (lf 3539291)) (node (node (lf 95119232770189) (lf 17046683738) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301387) (lf 990910675612794906) (lf 121510062301387) (lf 121510062301387)) (lf 679987) (lf 12482723845))))))
set_option maxRecDepth 524288 in
private def p25769 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11226dec5bd07d6111a6ddcbc5026a2daa6dcc013002a048a6dbc5bd08a617a233fc6670cfd1cae27d85b10ca2063c29546c98d921caa6dac62d0b1619e633386788e131e6c3844db387d232926a9c39916111c366a9870c983b063c60e4db183aa356a33dc6670cf532b60ea8cac9b5f119427084c88ebb1e6c3ae4dad89c21a625a1c12b026a2d0a33fc67f0e55349e3338d270cf136ae132827e9b53358c6d14da783a60c046ad4da5805a00c412a81db042536361278d8c9b47098c15d82b09b4315fc2f44d9f99e21cc2383c7070c0136763e2870c9b3705c45494d99834e2aaa6cbc23704760bea6cac5bb0d59364e2dc853c9b2313ac3e14d8f99861ce26c6c1d104591e1e3cd87869af719c4339823b06911b3e3d286cf0091113e2278d7b009108e611c819c9b171dbc373c7b10dcd1e7e3dc879f0c011b863d986e09b1302ec0774d879b0e273c26f89f49b0f138427189c29b0b271427289ea9b0728544fe84e113e51c8e3d6872291230c3418888908f431eb43d086008daf1ec436b4d818c9216b4223844509ba0e443508d150a5135fe01b86e901dd1b4602486d10ee135f602484511af71b3c3d2875e9af319cc1934ca1807a092a37cc7a50df11df66508360824f192c270846509921df43c187330f9a0b7c2b386a0824b049c00b81249aef09546bac5bf048d35ce652862f0abe19da6b8c2df0e6a133a6b7c593062619f26b6c27304e20fba68ec6710b92347239ac7350e861dfa6b5c6710caa17043564d698cda0cec6994d678626322267cccf90d591db63d6876c9acb1d0c39a4d638e4a35863cd878c99ef19b419d8cf69abf093c1174d5d99861ed26adc66d065a33da6acc6730d1e182c1794cfb89f633ea698c3990a51344e6988d129aaf07241694d55810e0dec1fe4d538f8a1ce26a8c4530889353e2a285e29a9b1b440244d4b8a6a155a364c6c90e0535262cd85e29a8f1ddc34c4cf98c260bca3cac7950ae11f0e2dd86aa8f6f195c35546c18d821eda3bbc66b0f861f1c36486c10f6a1ddc67c855f0cf9342633583e70b2234226a2c1e30b0d350e33981e306861724359861305f5350669887bf0d8a344a69fc3eb1a7b02842234d3b8ce6078c1a185c905e6184c35947758f8a1dd2689c66b099613242b28d128d3f19a434f4d398b661a7a65cc673197134de2dd86b09a6b1edc3dc873a9a67193434e4d318cce1f0c3e386c90d821ed43bb84cb0992157c2f886769a5f03340804d2d8b32161a25ec3370bf512e625c80630979129e33983450d651286253861109411a6e2da86690c9a0cfc34d4d2b8b7a161a1f8c3f307e2008a694c6690cee349e6798d258cd219242d6869a8a5b13ec2964d238a06170c1d586590a8534861f58d0a9a3f1ad43564d1d86861ab23c9c1c10376147a3c8c6c90f2215c2387c571045a1e4c3dc870e9a3715c43da87c50f21329e280860b194e33240e0851e8d8b1b143be45ef89c60fa42d986690bde17c434c8cc1098d34663dc877687df0fbc1f680229a2f1a64660ccc10eed34563c587c89a2717dc34c4d118a0a141c0114d0f8c96139434c47598f361d62686c11d023e008a685c5a919b934263e386c10eee1f0c36487b50cee17c42634d078cd21a6a682c5010c72167c28f4bbf977e04d45b14d038142078c1a082469a0314042d18cdc99e733cc3e14cff8a5a109c3504cfd863e10d23c5c7ad0f1533ee1cc852c99f319ac26385f10cf533de13482da8d3319a434c4cf58eea33ce3e287b499e31e6c3894cef833617140cf4ced8082066c2e28cc88da31e643684ceb86d60eba150c0310376057c0c14297852e182c1504ce9808206f411c819a811700b4103808a99cf032c064862099cb09ac17941e58b7e024c045859b00ea07942c34489891212343104ce3805e04240334cd78a6a0f4c66b45378a0614dc2c34ce182be060266fc29b052e18f40e38556886b06f40dd8210876710d464e83b3076210b41b58416993b0f341e78416886b10d464e4cdd8ce6077c2c34cdb8b860fac2c3408f805a0834207808e99af010466b40df818e037a66cc0c70212037a66bc19f00420ec2249c4990926188266ac6a906960d3417785c50489334e02183d300cd3346339834a999f031c14680de999b332c04685a90421332e016808a8def1ecc37b4cc9837601040af819e998f08e4662c041037a06823a7c7b10e9d19fe36487b50cfd0c5e0ef821704220be403880b3011907de0b8831703ed1e16337859f0c721a3a3abc7570cfe1ed4364872b0f3a0b6c2b586008eaf156c2b0860105b61c1e3d087ad0e5d1b0e06280e483ef0dec319808709f2144c3c286c30e0e1d5c0fb856f07f9330e3e2872a99831b043e34cbf874a008a0fbc59503ed32f6135829e9977055c11d81548a3b140428e4cb985ea0bdc30585790d2932de37587a50db532d60b5824d03e532ce12681f48e8319a42d983e90d3217dc26346c78d8e1d02658c6690d3a1a7c2f785590cf132be3e3872d8f721cb20fbc08703ed32b613282da995719a43ba87770d921b043da87c70cee156434c45fb8cd21a743e386c10eee0f9c2ca8ca90bf6131a654c6690b6a074434d82cd8ae21f1c3dc879285970b3403082ca994f09c40cf4ca58cd6117c2634ca3849e16d419b83610d36328639c8c9f8f8a1f0a64ec3710769) (q (ReplayFast.packedGroup 6 0x38062e18e009c7b18f428e4e3b8ad2131a093c117024d03ee08180fa9c7305f428f4e37831e08b271ac6590a79358e6b182b09c6713ec32887a09c63151429e4e2f863218c433d4d2f8eca198a080c1011a5e033c17a4e2d80ca01842614e2b84d20b7238ec71d0c011eae2b985790f551ab6301860b0d5a15fc1794e298b92078c3d54e27849e0d82712ccf50995388e18a867c9c4309ac14d4e1f85ce049270ec17d1c37168c2914e198b6208ba70bc55f0ced385618e86949c270c040e982de9c231d943974e0f83be0bca706c26b0c41382e0f1834c9c13162c31686769c0f077c6724e0580e6332a701c45f0f6538061d584429bff19542e086aa9bf7164c1898678995732ac263855f0aca19dc67986988f6718bc3d98cab098e1f1c6fd4dfd993e131c6fdc5650d31197e2a284ab0cbd37e6679867882c7058c0bf4df78cf2357416e4d1f8c4e11942568d1e9beb07040cd4df382ce066a6f8cd19098d37be1be8ded8e6e01226f5c7c71a3236ca6f4c59f0c721a326f3c1e3049537962cf8dae9a3f0dec68f4de380ee028a6f0c6c10f51377e08684c09bbb04342614ddb8c4e151c3304dd98d9a1c040c84dd7890e1db43bc4dd583c60bca055c0770155038e67380e299f3163467c4d1f9a3e32926e9c17d053137463e38d191949373e67a86788f67346436087b28db31aec36c4dcd81e2372637386be9b5f18e428e4d9789a61a326c8c5910ced362667a867a9adf16446b78d8199ea19da6b9c5c70f6d35c624584c09adf1194699c3e7098d34c61f484c69a3f11cc3a6877899fb0f9c2654cf986f6143a66ac5c70d5502a605780a8999f0dac1d846b98d721afa666c4ad0cbd32961f38ca4995b19a46c04ca782923352651c66d1ae10c5e33983168f8b199c3ab47b9807a3722093c66d024d1ece3338d7283cb00b40f247b1805a33323d6c6691945193e3278d308f5719c467c43b380860eca3a0c4e30e811e963398d968f4704dc5a1479d8cda32b23cdc0371b111e663388d908473010411c47978cd236ba3cac6671add1e3e0208ca68f07169c67e47818ce2347a3b9c6691a651da60848cce85bf19b416f450f89f2143a294c4fb0a5105d6014817482e700a40b9437f80560dfa1bec02b06f90e06015838081e300dc07840ef806e03ba079c03701e503b601b80ec81bb009c06e4097806a025a04cc0350131026e01a809a832700e40c94195807206520c8c03903210e0e015838282ef00a40bb41978072065a1cec03b07390e7e01d839e873700ec1cd469d8cd21a72295c4fb0a550da63dc83688e0b1ee438247618f721da2369c7c50da51c7e3e2871e801b1e64006474b8f321d2a37fc7990dfd1b763cc86dc8ea71e643b047518f321d4a35ec7a50d791bf63d286fc8dd71e9437547438f4a1d4238ec7430e391c2e3a1870a8eb71e0c3ad46f58f061bd23b5c79b0f291d963d687aa8e371eb438d474d8f5a1daa39bc7370e991d8e39b87728eab1cdc3b147498e6e1d523a2c7810f1d1c5e3c087168e031e0438046fb8f021bea35dc7b30d751b563d9874888cf1ec423346b98f621ae2300c7a30c011b4e3ce86008ae31e5c2b844678eca119a1b4c74506d1012636a80488d9b1b4c02446cb8d9a012235fc6cb0091003635f800c8d7b1af400646bb8d7600326e5c37b0b1a18cc1fe8083042e05ac2894d398cd234e216dc66d05b50b8e33682e285bb19b416e42e18cda0b8233bc6670ced19f6333867c8d4319a435044cb8cd6132a267c66b099d131e33584c6899319ac26444cd8cd61332288c4f90a21144e27c851283ef16540fb4d958ce236526c9c5031b2536f62298dbc9b6f166c6db4d7783b635da69bc6711a6d1f0e33887c28f6f19c43db4ced837633b2677c04119dd022e059808a8f2714043c94ceb808633aa681c5cb1a0534be01f8d2e9a1f16cc6874ce58ce63392670c1bb19c133660178cd899af070466b40df805e037a047c0b5011d066e020819a833b01040ce419f8082067a0d1c04103450ec602183b0876b010c1da43af80860eba1d6c04307591abe33886ae8d5b19c435646b18ce21ac2355c6710d551ace33886b2834301040d041818062060217dc67305f51a463378690812300b4048408d805a02321bac50506e9039601780e481c300bc07040a7807a029a055c03d0155150e28185428d8700bc36140fd807e03f207fc03f01fd040601f8100815300f405440a3807a028a052c03d0149024e016809281c700bc07140fb807e03ea073c02f01cd147e280851e8a43140429045418a06150229fc5030a7d14f6281853c8a77140c29d417f806205fa0c1c031030506160188184871300cc1c4438780660e1a1c6c03307190e2e019838a871f00cc1c742f38ce60bca17ac67305e90bde33982f685f319cc17c45238a02148a34ac66f0d291a4e33786928d1f19bc347468d8cde1a326d2c59d1b4934a62c5862d1a511ae635c800c9b93028c03c807b80f6161a6e3c3b10a0a0dcc3104dc58c42035c0404cff8b0607a40f3862108d311a423580228103160c2c080811a211e3660a8c29054e2f4a393cc5f06be3112392c03d00820912389c58f02e207ca118c64d0b6a19a419b84fb031e368c39287270f361d0c389878d0f9e33fc1184dc3976604ac5f84dc196c204d45de4dbf825604d45a244498b7a) (ReplayFast.packedGroup 6 0x196c2f381cd07a60e9c2ab83a502d200cc30b82ca8bf311cc3b087a882d31a941a440338b7a114c2cd83eb0592110c223865b0bce0734029858700f2227402180330c1a128c0b081dd02d2182416585bd08a6166c1f582c90886111c32d85e7039a0f4c0298587074e155c1d2823f039e1514308834906561ad415c82d102120a7c17e85f9133a286c45e89710f2a35746d345f992e6189433d87bb0f6a1d9466186610bf2191c16d894492e7267c4b989e71ab6191c3148eac8e1b1d9433043a580860fac01982ed05960e9431e86a519fe371a1d3c5bd08a60fac16484470b36014c2c380790886196c2f383d3039a0e9c2a88ea30716105c3868e9e9d5b38443304eab8b6a23ba74fc23f1d3e0d22752c89b0626265274fc6b509a91ebe31386410cc21ebc3d38787193e143c74cc5591a0d3a5636987a69af7194c3e2c2690f891c16382836091d317e416d465b8b7a114c1f582c9088e110c029859b0bba072405780890cb6161c0ee8e9f19d21a9429e8ea48cb716f422983eb059235ec22342c988a616f42cd82c90bce0724354805307d60b4402d8e9f0cde1ada164c3eb0b36114c2de81cd059211141e9865b08a60fac2de82c9088a1aa41d3855111d13346084828b05a52686036809891d30fac2de859b00a61adc337858708a611141e981cd07161064039870d05a20d2402d81db03c91c3666e82d100b6332a164c1510d52014c2cd83eb0b7a23a2029c3eb08a616f428185010c36183c02981cd0aae0f4c222844302a23342029c60f0c2a140c283860708a6166c1f580330b7a179c4d082c9007a02bc11d8151013e052c221860d0e1a014a164c5bd08a6166c2f389a10a06072430783eb059211124d0c3eb13423a5474c4ea7878e2c4a74ac9a11d2a07241f584470d52141c2808e9d0d6e187430382cb06960b4418e8ea182120a7a74cc5010a0a10641e6838a9d2b183c30a850307d610f4057823b1d32028c667806f083126861f58445088608ec354834c8c23114c2cd83eb0b7a184422284430d5205444d0861b0c1e33442f3823b0699334635481cd113a129427949a188a60fac2de8611088a110c0a886a90b3623a666881510d52161c11f834c8e8b1bec366454f8d9a1d142a748db80c6019416848d39426151c504465b8cb6155a460c05d1d4d22a602d82d28e1b166c22985bd0d4a0b2c30b8ea50bcd185e6678043039a0f4c2ab863d0e191846021852507d6166c22985bd1d42179c2a281cd07a6155c280865b088e184433886b50d4a161c165863d0c2e333c386cdc7050a148a30bc89d00f208fc165863d039e0254021839107d600cc19584a30c1a187c38681e702c2077432182b905a2042414f82fd1182234c33086291152185c47448d38f5e1ea46b0872d0a5216c44698d5b11b5230632186250cc21ebc3d48d610d8214a42ac8678913b0414168470d80f208fc0e7867107d600cc19582b90c12187c2348cff03ba025438689a111820c1444e49a186260c044d0470d916a23dc30bc5b1049e08bc38683608c23114c2de859b1d42179c29283d3039a0e942ab460d88d2128a1d2c3eb0cb6111c280804300660b2c168863d00b604140848e95074a1834309861f0945183630b860d0c22161c03c823f0f720d240a281e71d53035c01146178946185c2c3823f19fe0d2274ac2cb0c7a333c1d884190a46006c0be8cca8cb714041f586a90d6e19bc31c858705963aa4667865b0a460a1474a4ea989d2124c176834a9d4307247508ea780b60b42750c5dd0a4a166c22985bd1d423a960e483eb0ce21aa435284470476022474c8ccf083207f4037858701460b261648e9b80c60b42667c3cd199d3a660e4804307d600cc1d283a100ce041425186090c3e186c74c8e9b1d470e2c20c4ea1839214941f5859b08a616f435b866f05960b4431d806302123a7c28385010c3a183c16480530696095418e8181053d3a7e2c382350692337412f417382ba05ca74ec20503013a6e2498587088e07f40444e998086140428f84930b0e18840b0844700f211a274bc6810c720e2c20b4e958cde010c6e38ccf0d02105a044c23b015e097a019c033005a1062029c1c900860fac1a4834d0ce6022416485871a160bb417282ef04be371c0298e408593141430d83b109d2111c0a584a281130724021805900be018c1e6825f0592106466e81df063609ac04482051a220a7c06382f89c170be470582f49d27164c33e4e9183be3a347374e8f8216039a746c60b05f13a2e679867c9d1309cc17c4e8799e619ea742c5c30b0d3a0e38d82808e0b1c1439d4e818576098c73fc0db050134761a181e31a3a184c17d4e7d8c4a19ea73dc26505fe0b72236c1e305f50dce1b9846c9cf30f9c1fe46f38eea1bca73bc6410d3939d608882f89ce70354236801b024538a61a18e289ce333fc1794e6f8b4e0c7c3474e6d8b2219f2735c5a70d1d39a602d80e09c9b09ac7264e678b8619641d5853a9ccb098c3d04e6388be19043d94e618b6a1a7a3d5c63b0d1d1ab635687ab0d1d397e32187a09cbb158433c4e5b83b6091a72cc63d0c41395e0ed85869cab117c2644e538b920d0c3594e5186f6144a727c17d053d39360be83169c970b043314e4985d21882723ccc1099539161f885869ba718f46e94e438cee33cc34e4e4199fe0be271fc6590c41))) (q (ReplayFast.packedGroup 6 0x80c0c5892b058628b409a8a5683171404281850703d6151c2a4854b1252209c41286cb04b6095416186f7033a23cc548817503162a7a2ecc5d917252ae655c8b9697171a1c59048138642081c1658812962b330c38c48138ea21a1c4094ab989ca0c842bd85810a02140c2d38ab90aae018c1ee83d905a62e6c34385e9040e106458a8b8b122d2c5658a8b0107f229025cdc6070d1a17744094ab995722e1e0e58b869733005c0464ab98d0e2ae23a5c74b0dd92e5e590868716592e56307861b0a06141425284a3085a0eba5c9cb170cba2b4a5c8cb2d163b2c7432e8adc97170b0c56e4b87839a204a5c0c2e10ade13325bdc5010a0e071c0c14b758a0214141c54b098ca20ccc395818f1b512ae612d81cd0ea129c620483d50711293e2328e3292c7249c15d89628a2b00bc28a4a4d8212039a41cc7c70e5a0b72415ca3b026a298240dc3310a412056548850d158d204e569835f1571176651d8135025a29842ec8a86901302d422c44b38c1e15ec2c0861b0a0600fc01e8043105612a42258819096620223f3c1c503051f0e34b8d871b091d4656e835f157d1b465848b19090629c2290c3351285146e12a85e48a2b031c0388d1089cb0c7c19082fd0c1e15ec49689930a2a139450987810a421ccc362851b10f6137427689fb13960fa4265452186561e7447b834710f5139626e85031416192419885ad09ca1a8228dc11713f5145618f8993064224b42818a0b0c1e0df424e8a131a4a13963e389fb0e5a045c73d44b389ca354a24ec6b50f850df61968968852b18e434a40f58c7a03d20b3c4e11315041e1e98814800700dc0018b7481ff1b4425840cf877a0d94238839f096601163a88770800b041c24881668007033c01d8b9501fe12445cb8521052a2dcc0018b9306d61fc431e85150a362e6a001c29516e600ec5ca80ff09222e5c23c80cf00722e0423880030fce127428482a116f609ec7618b8a800711c40028003008a09d431d80dd0dc61d2c1be83f709b62e6214ac52100762e5407f8491172e033c01c8b810d860a54148863d16f62e2c3f88b9310262e6c40ac1c11a95204e32e850d10711fc61b5838a8a4300ec5ca80ff09222e5c23c80cf00722e041d183d3079a33245cd8b9316f6143424e847116e61b0c31e8826893b001402284b107021d2c3b840ff80722e0401d8b9519ae2e6c24e8b970a42018c03283cd01fe2e4c0628b7308e2205432e82d11715148624e8b9700762e5401c8b8119ae2e6c29080ff020a2e2c32e88308a43033c00f80c516e6146c31e838b172611c440a88130cba14345c5828f16f5146e067803917023b0c5c5865d102a1fc4238827b17262dec28d838a893b00ec5ca810702cf0f4425f40cf80722e0401d8b95149e29340b3810709220f4407f801f019e14e41d843738a72067a0b3c039170200ec5ca8a4f149a059c24b85210a72033c1b98620892f125c24e862082cf00e45c0881b02ce2e1c44e8b8a970f0d7c1ab8b8719d22e4240dc1bd037e2e1c1af8b8a8a432e5c01c8b8100762e546678b931992335c5bd852117361434409881b095a20e2787c1bf033d3c360af817e9e1702cc6654b7d96fa08941138c1496fb2df410f8b83028e31025becc23028e2df2784c27103ce0bca6fac5431bea14ea783c523038e1472782c5a9042d176608580de816f02cc05b84188ba717642e985869a5f0cd43b982c11a5e1f223d9c45f09c61eca700c3eb08a63802781c14909e93c0617c814906993bfe2cc8efd863a1eaa77dcdf90d3117b60b88ee48bd717b42b985ea9957192c655464f89f6193a77cc5c709da129a77bc01d03353bd61d58659093d36b63258dac9de701c417b4cdb8a06336a287c3770a1d3bc66b287cf1a0d3bbe35a868e9ddb341c2b382da88df1c6c3b287a1050211bc3314dab858636aa16cc56b05b21e7a775c5510b72178a774c5bb0f6d3b9e32e84729dcb09fc131871c8f131e1c3bd475b87fa1d6c3c44ee387b20e3a770c2630da53b7e36287bf0cf93b7635a868c9db70b041968da71b1f363c1b04ed98d6a1e1276bc1d305b53b560af819a9da707341684ed184d632f414c810901c138e60be85a304211c3638687c88c1b0c2433e40f58b4638e2068c01d002e03d430640cf81a2033c3104ecf80de02b4665808d014a028c766c3eb0b963ac2765c47101760372764c5730afa1062763c415080e161a762c27103ce0be2761c105037e0b3a760c0250d7d123e298848f07613afe00e801902513af62ab85230b2e155a75dc63d0a453ae6238836506f91c5e366871704a5251e19b832f0666251a75bc0ed0016064275ac5c9068e1ac2759c5730afa106a758c5a91cad3abe08682d09d5b0efc3674ea38aee16141084e9f8b4e18ec34a440f8802103c2c34e85836200a401b8d4c81e302ec24180f0995f14641c54a1b81a6188228bc1c7003a339c14a85170305267e0dd819a897711e425d499d818e03824b9c071011925162a883ae917b14541c5442987720f0421440a580de02b4052465b8bea17f430bcd07195e0b6a308c073089f02d404643a78386060a1d2c3f11d090b260e2818084ff098c15d827e847f268405f86db0dd603ba0b4c3c7089d00ce2de845307d60b2422380330ce619c4029c34901420d2a019c5bd08a60fac16484470b36014c2c3823f0886) (q (ReplayFast.packedGroup 6 0x3d567998ba9051a0b2c13a837318723d2c5e981a5003e18f47a98eaf986e1b947574f33851a0b2c13781a5003a2ac455980cb05223ccc3108c151e8b14cc0cf46e58906011c76584710dca1d8c258428d834a007462181b318123d140c0859d06e630e41658275003a310c0d98c09034a06b460a819b19de0a345d48f4503023d5461e81db042a3d2c5e980b9003e2ac455981f90dd230fc3708ec71d960e3461b4eaf9d5e30f27a2cc4303663024165817d034a0b4462182cb036630241468ba900b614e436fc135169d14e600b8cca8a6314d40cf4373834a00745588ab31eaa30f47ab837317520b2c168827504de0a7c0318531188606b460a819f0a72188406a8f448a633d2c5e980b9003e32bc61b8ecb0dbe1b5c37380ef1e962f4c00f8ab1156611e42408f51075a3104298841f15ca18845c180d513422f9a1b9c1a5003a2ac4559810919ce0b3c799837318293d5e16586090c062ac455982850c7a30240d381b3182a041c6214f55834a3aba7a9c3d907153d461e983b09e9f10440464f4d821a12fe1ef84be9e9703147a4cba91e8f03347a2c12b17cd3d0e1fb83f9011a2d3a7a0c19f18293cfe2388387186d0dae1b583cd070d3cf632b84e71d713cee03780ad01193ce6052834117353cde2e386b09e6b0f6c2604f338356069c614828d18113cc603887b09e5f031c5984ead80763ab2796c011002a019a007c00f0026019a795cce701c10a1614782850c413ca602f84c29e4f10441c34def80760d946f74f25839a155a791c28b19b13c8603980750b0d10962128098995f0f646574f1f844e025a786c1bb1e193c6621180989e270d94293839c9bc705146f14f11815a332a75cc5c70d653a7e17f832f0f3936a631286789ae7139c729477d89ce35ca21fc64d066a0aec3be8d06886f0c8474f423d886e10fc2c34237846e08f42c34747876e017c3a38eb907ee02320fcc48301dd07c60f8856103f1366634386b69b0b006c0534b3182160382572c43d075901e603c8237014d2a2601583c31a9929d61ea8409070d280603680968f471e8c598812f166d0b1e1638139025e28924ccc7ef06ae2b82499c211042e02cc04647ef86b60d4c562427d80ee344213cc27915222b0c13e8a568e8b327c34e47299e262bfc1e08b1284ef1d146cc8a98831709f40b94177831636a40bb8f1c840b01bc05141778e5218742c1818b04ee0be428285010b4e181c34a817707163c7c6d48205053239ec79189331d1e2bac53f8a9315c62b94286865d1332045c500472984ee3c7c6d485a70c0e062c34a8583042a24cc163ca7f025a28ba13bc18b0b06169c13b82c7042e070c10a42c78b4e062c13b805d0c0e1a5478f857b12e6103416381c30bcd0b1e2c1825b042109de2d3860703161a3c2c1861d04ee004c00a8db902520bcc35a8149058d12ce070829a858f12cc41b42778a02169c303818b1b52160c30e850714ea09dc02d80b30fdd09de2d3818b1b5229d4303869502ee3c7c2c18a5300ce0b1c102861d0c0e0a6428a8277158609e4394427792e6103428a813704ee298c1e48a5c8e533c4457542c78b4e062c6d485050a02181c0bb838b1e3e160c529861d0a06141c10b818304ea0a6c063810302163444034807715120d6c5758ae315ca291c53483cb037200ac32e80350d7e353436b8729012e0b1c10d82a7033a2a82544cac3027228b2529c031005a085a0bbcf1f1b52169c303818b0d2a014402c805f00c601941db81771e411fbe10b8183133a0a6a0bbca7503d61fbc5758ac30372294c102807112e614545498d110822361413c80cd15c629a4286803702ed294e4ce8b928fdf29d409c813704ee0d6c51642778c3a140430381eb040a25cc28a829914a610446c28a6314ae296c0d882770a1a1fbc0bb4a758b06187428085070c0e085410885151e3124ce7918e7b0c3a14042828607027204bc5128a89040a362c14c8a7515023a3c13b850d150a19744994f23958604bc53e4f218c3a160c0c582f91b52169c303868f1e423c8c56186b504aa0d4c1a48ac49e4718742c1818b05f2169c303868f0d6a09541ab835b06922b82790c18b1b523c7278fcda90b4e181c0c5868f0bba3c7678e8ac306ba2aba78ec35b06be2ac21d3c5010a0e0e9a78dc10b09853c6614d818294b3040c06280e084f309e452c827714a509e613c827b152536a66d48f178a06140474dc1cd1d36155a761c40d011936a66d485a70c0e062c34786950af6187476185e703920814750c2cb1d420b423a2c1b3035a2a320bbc74502ed3c56015802915293c4e1e483c515ed3c462808503125a24a42a3892a9d87160c2f0840d016a08444b984e5051a39ee73d8137025e294273dca59025629fa719c109133936a62d3818b0b06085c272828d1725362e208838c9b0b009c0158a5a97272e4c517813514b12e4e09b8b929aa70a342724d4b821233a60e482d0948700e401a8a42973701bc0534b97886a067a5c9c13914412c7614f82ca95732ae455e81a915552ae60db81ad153927661ae8aea91e704ac54042d380c60194169482793b2045c4c2482581de362c2584813818e03923f3c2c1121517663438ad28a970f545ba45498a02140c0e6855700c60b4a0c5c3210596062a272c5010a0e1f9a0c5c4e51572204c19085030bb21a1c58e87511d1e) (ReplayFast.packedGroup 6 0x23c0638be7018a2f4c00f80c901960b3c0968b4f015a00dc35f80a518721b9c0778479002e2ac45598481188210f40468ccb187e0ed45cd841503b6101c2e28586814b023c0628bd30172031c5f386e701de03b436b874f06fe310c00f80c901960b3c0968b4f002a004400e81f90136121461e8c4102160e045c180ad00ce0f5c61b8365073a107c0528151186a0a9406e438180da3c621bfc01f011e032406582cf018a2f4c01b804701720e0435f86e706fe03bc61c847903f230f408584be8703007c0158029186e32bc604437f87a602e404780c717ce03145e9801f025a2d3c00a801d0dae1b9c07680ef08f214c41d6878d083e338c4d080ad17050b3e1db83c90776310c61c8ab115660f041e38c37187a22f42478620851f2684077841f08f20eb2047cf49011d03761688c28819f1d7c228409b8a4a149c7a0408f97a600dc04780cf187a2ea404d8c3909060372142cf4f187d03766218c3d0796005c09a828501ba2d3c61f83e100be3d3a04dcbd3002e026c02f83cf079a30ec61b8f43019e30f45d48471006e023c62183cb004e011c00e8d4d0d961b8c36a8ecb070609d4284850d0306302204dcbd3006e023c62180cf187a0f2c5d4809b08f203760138047003e04d45a78c3f01ba03fa04dcbd3013600dc0478c43019e30f41e58ba9004e011c6e4409b803e0ec41d6841f17a600dc0478c43019e30f41e58ba9004e011c05c801d01de03b42408c4115ca2e0c35f86d71342026c5f3821b033630541578c35194e3112067c08f18862ea401380470172007400f8ab11566033c61c83d1051a30ec1e48f47026a2f4c5a780370d7e1b5c37380ef01da11e41d6841f051e066c10d809b17060284767428f9bbe1e32146c017050a2ea2067c0171752033c61d8285826a2d3c61f8197816a3b0a067c0cf032e2f4c07c84b8832f00ec0478c43077e2ea401380470d7e1b9c75686db003a1e6c2428c4102562f9c0a38149170630d4211809b0436066c5be40cf9752007c0cb806300b6033c61b8135169e3c9c61f40cf9752009c01d808f18860efc02386cb0daa005c06741979752009c01d808f18860efc02386cb0daa005c7948f2d07ae30dc067c3651e860dfc01d8047011e310c1df8ba9004e1afc3a78017003a2ac455985090a1a30240c08135169e30fc76785191706108c6778f131829023e0478ba9032e033a10cc411187d065e01380470172005c00f812b026a2f9c5a78c3f019a2f4c01b819701ba30f47938c37043230ec1e08d4d0dda1b940774219816a103430887b081bb11c479f8411186d033e0478c091752005c0678f4717a604d45a78c3f043230f406e83c7078630ec61b8409089d037601b8027008e02e46a686e301ba09d413d82cb1851086601b8027008e02e400b801f1e4e30dc10c8c3907720a14046805b1a9a1bb4260847901dd0a161dc83f71bdd086605c84c3070204343748c290dc209ec06e420f841e15e410c40cf819e065e1ef8c3d07a630e41db80b9051a1b9c0fc40f187be130a047cba9011e033e7a38bd2811f2ea402380170022007c07480cf18720f4c28b8c3701e20f0c1e08c3d18760a14669810d07021bbc380808f170610c41d780a70a4a14d410d8c150f1a065a047c3c3187a004400f83c118760f4c1428cd307021bb436e848f002e00745588ab3026a2d3c047828f083e10ac21789a10b0e2f9c0ff80d501a605fc72c8180851f0f4c00e801f075e14bc4a28459030207fc2074285878230ec05a86de81e3033c61c83d3175200dc0138047003e03c4247839f00b61afc373828f002e0054008801d15622acc7a68469050a0b3a1cfc037004e011c0088cd31b920e06086828f817203a407780ed08f2335c3c640f18a2e30dc5d48c3d08e20a3c0788381185211c401b8027008e02e435f80491a9a1b9c3b186e31d9603b415e84b68703142401b8027008e012439b838307ee22a400b808d0dbd03c65d48517186e00dc013804701e10a3e28b8c37175200dc0138047003a060c078c275051e3b2a067cba9003e1d1c0678c3d01e200dc0138047003a0d94238839f1d9609d40c185091bda0e021cfc037008e0a3e6a686e2819f1d1c0678ba9006e009c023801d15622acc1ef8517186e0d9435f84bb0e9e060c137828f19be1494372839e89770d9401b80e9004e011c00e86bf0e9e1d2c25d819f196f0b443c644bb87be149425d839e8e9703a4086878d0aa2067a3a3c3b90a2e30da067cba9004e033c61e874709711d262068c3e8e8f00dc02380b908f23732372c47909710a3e13783df002e0054008801d1e9a0a3c2ab84691c7d145e00f8cae819f007400f80cf01e332bc61b40cf81e21ba437080cf1d96142413a8182851b00dc023801707b230dc7608747169d011e1468c290372310c0d88c09035630540d2801d15622acc0238f450a2d011e1468c29035630540d2801d008e067a162ccb701d9033e238836501e21d2c1c04047803e0a3461481b1181206e46218caf186e2ea40d58c151e962f4c29285351872011c61e86e509060b140674047803e0a3461481b1181206e46218caf186e06ac60a853518720d9429284b91e962f4c02380b908f20e7c3a486f101dd14660ff8ec701190dce28c8556851b3d2c5e981a5003e0dcc61c82cb04ea09bc1468f3317523d5414f8caf1d5d)))) (q (q (ReplayFast.packedGroup 6 0x2784339818903be0d9c4f1858b13ba14041b289c10ab218943208e8708410d9e0c481df0ce6157c2ac831f02ee0d944e089e1046a190468387c90f8e1f3c38d8d190d8e08bc118891e846b0cd44aa423183be162431582c306c20934108816b04fe2552117c31f03be09ac17c89d70222079627184ca8313229c2c989e303121ad44f089e50c820c440f288e50f5a0b044aa41e593ae229c18885bf0b26278c0c486b513ca2784320858f13ba14043378595135a15642c48561102220340c6898303c60d942c389c11ada138c21087c71a32079408882fb068221b20f2c55f0995063619881171de20b7a0c4c8a70b1e27742c989e30c7216544d6855f0ab216246f4878513ae12dc4ef823113ca0624229840913821474291854502d627842278983022e25546d387310e663584362864f0996274c26e8ee8831308c44f285bb0b12229c2ca89ad0b1e27742c989e30c7237a425b89df13ae1e1417e85010cde17a42f185450312100c2c3818d11ca07944c1831d123e2c244aa41e585fa158408b832f05be1cc46b0872b12a906362af856103c608d44aa8983054a34dc196811713a613742328ca28313229c2c789dd046227942dd85890bc615542f48595135a164c4f185010cde06244e083eb016e10640f2825e8313229c2ca89ad0b26278c2c789dd1bd218e44eb87850b1212dc4ef823113ca16ec2f1854513c2148c0b5844f1306045c32185e9049a0bf42af85590ac20624472832f05be1cc43998cf11ac21b141178529084e132a0c4c8a70b1e27742c989e30c7216242918595135a37a43c289d7096e277c11889e50b76178c2a289e102d6113c191817b1306045c32185e9049a0bf4280866f0abe1564408880d1016203c12c895503ca369c20c87310e660fbc3848d610d8a02e40f8852b0a5213340428189031a0d9c1ca86b8889f190c17e855d0ab60c7448f89550c562c2477288e508ca0d0c15289d2846316244538595135a163c4ee859313c618e46f484b713be275c3c282fd0a0219bc2ac844f13060c7448f848f1382192411888e50b7e078c2c383ff0bc615144f0862b05861c3421044b78aa23bac204851c8463093c2c989e30b1e27743c2831d123e08c44aa448f914e16544d6858f13ba164c4f1878505fa275c22789830a0219bc2ad85890b7a36dc22983eb06ca178c77581e30a8a15544ef88e504be0cdc0578cac889f157c2ac85610662045c16f87310e6633c436284cb09ba138c4e0886d1b7a36dc04a80a1049a08bc472443d885a19344aa443b84d22552210c4210d3110be66086a0885b15642b086168843138c4eb4415838605fa1f0cec505f2078c0cd43c38f3e1c8415842918212039c1488f2a873702d404942cf85fe0b3a1b9c3d906e5011623f839b008a12c21cdc47f08420e6a1ddc6590a810ee60bf8e3d030101ee05780a700f201ea1d6c1c10a66155a1cfc59d0bcd0e7605980dc870702d42068972870302c4053407d80fe01f42c3437f82be267a1b2c5bd07d6166c2c342cf84ca3a7c58a8280858b33840af8ed507de3ac2152c6571b290a563398e0c84df0c0476d426d84da09bc1f84237846e0a3e05787b8851b0f3c1d74249934202fc1624241849215fc12042858bea17cc2b8421990d213ac4e141f990c213b44bf41bb8b3e0a5206ec071199503564ee855113bd034e3128efa819716e429d40479a9a1dc425a4015870e0dac1b68442802300447a58bd280230054008806508f2018402384c11879029606a8a1a808f005423c801100ca007c2418481187231041d6843b076202945f380d3018e011c0df81c5039a14f43018b1c808f30a400a84811882120c61c801f0022019423c83ad085a30ec1e38047006e02945f380c71752009c6a686ed01d202e4076878d054a06ec0e08c3518120a5c621814904f6197442940a5802a120462084831872007c008806508f20eb42168c3b078e2b945c1841f006e03a402380b913421b6c37586cf01da00a460481c503761e32047c1ff0b0d005601b8047003e00545f380d501a6031c5d48027011e30ec167809b9a9a1bb43cd408f802a2f9c063828c802b02e407786ed006e004402e8047002e007c095812d17522d3c61f80c901960a140468c37081a00ac61d82cf1a99004604780c717ce026c61d8015187a004405a812d169d005606e80151706026c61d808f018a2f4c0638be7006e011c05c801f014a30e461f8a75186e00ac1e18a890d7e1bb436b828e814b023c0628bd3006e011c05c81f90dda2a240528c3681bb026c61d808f018a2f4c01b804701720f3c1ed83d5187230f461b81f915121bb200ac09b187600545a787491e75005604780c7025a2f9a008c0150022042c1ed8066814b026c61d801f14ea30fa04dc08f018e2f9c00b812d169e02940158c37013602b4142409b814a00041bf8c43003e023c06480cb059e031c5f3801d1706037461c838108461b6c3a1809b07390376052802b186e007c1e68387014a00ac61b808f018e2f9c0968219169d029600f808f0192032c16780c517a6031c5f38037008e02e400e86bf0dae1b9c07680ef08f2029461c80dd17062684500841f04360eb40cd8063196d037604780c517a600dc00f80c901960b3c02386bf014a30e40638be7025a2d3c00a8011015a037461e810b07a2019a06ec0b9008e) (q (ReplayFast.packedGroup 6 0x350c72981110c1e2b9223bc027005611da703c0db13312e664c482cb13322ec408880e701ca302402d8b9899cf339c07247078cda09a46d386530e0d37e608b82df865e075416f4df1811205526f7cda71c22015a6d5c2c31b55118618181d3194e0d6470942d9865a38aa006c3030c520b043238269065a0d8439e873b0e461d9439682b31566356c71581d703b2044c16c80ef08c200343764ded86060cbc0ea87349bbf2b442374bef81b62fba39ac1171ae61cd416f4ccd8c523332697c0871a5d376e68c872d1b9b13346e3c56f05bd2ace3148ab299ff18a467f4b8197021c626d5c2651cfd363e03881289ae7045c60a4b818eea330c5c04d63802e03826acc37701b211da666c645199934f605281289a6f1c240fa46f3982a1bcc09e4d2f987e2c745ad4bef98b229345db43078602363c18342e39c560b8c39784cd0ad21e824cccbef10262ec225fc2e3182908460ed8999121a12fc1084d01826211da67fc4fb0c8622a2676c5c10caa14f2675c1cf0ed50b8e33687790efe1e846b2856b05c511be314846e99c3117c1f484cc96fb15dc2c282168b4714042d1850916fa0e1a66fc3e91945335e0c3853c870f142407a83d9070d334e1f5841a996f18f47274caf8c8e3992656c6591b2530a627d8c28994f021c2ca81f4988b018402d825e987b0724460825e98732edc09a8b5a87eb072412f436d86da0fd261bc1df04d60c6c17c49778636381a49cc3e9099d214e4298939057625da429c2c110a5104e20284130b0d11b61a1846c9853063c1e145138c660dec2898c1588be2eaa604cbef025a2d525e9c27301ca0b2c5d74bab87ce13325cdcf2101192cd609b813916692e0e629835d18551c7e38f87a68f1324cc03882168a271e242894b7d86da161a58ec0b301252c56188830d11252c261a0874a95cb13341f1858695671914256866295132eac0958be894eb2fbc0958bb09313262449d82bb12f1286e02183a90045268605a80dc8da72b5456886d2933f03945d84999842a3cec120498985860b04487494588be1332486c2151e76396a45ec03f007a056a3c9c05b014d06763c9819c915319ac22f879e90a70b0c48647f18abe1332291c5231e0e05fa3dccd610a591ec612a8d028f57190432589d48f33166c2de83eb1b7a110c29283cd08311e362e58d3c8f07078c1a082fa8f030fac2cd8dbd0a4a106a3b4cdad08ca13846f887c6896701c4048412384d6048c0638cbd05920a6a091c26b1da2060403081c5096501fe03f81228ebf16742f4474f8e9e0cc4196895a8e9f262419a893e8e97078c67240fd818a03f23a4c64d193e330c68385671ab50a5e127812d03e908d632086250e761ce43608c9f1d3219e202bc647046901560188057005e015416882968e8f0f9c7128e088e87077c10846e18dc23b1239bc5990a56180c34740538cb2014a118c2ff02e20c1c58a82308e270c2c12781d10e251c3615d833318a51c0618281d51b6a35746ad46ef831e358c372c5470e551b8e18286790f6a330c198864d1ab6159c36e444b83b616742c340538692171402983ab1dea150c225846b03320fc2370c019003a048a039c09100e63bca36fc5a703be356236ecdf91a0d0c1e13283071dad1b5615e86470cc10636181818c874b140c1d246b98ce6390232dc6731ce10b3633482cc8c9f190469746118b4a3a5a2fac67319fd15b60218dc6887b193421e43958c7a0e5225bc5a1096d034e32080d282cf059c4c640d180aa034207dc0c501f50b662b682d88be7158c32d443b84d210ea0c5c1a70315162615c89988ae3190c6ed436989fa0da21b9c1c706e515760568f388a83195c6b94173834e05ca29ac31f1d2114ce0e18e9c8a63195c3cc4239837a08e2297c1df0f0514ae2dd87808a5300bc3b4452580de3c4203cc0af00f1000e01a8002879b0f343f84519815a2e6a28bc3d716e9142631e8e1c897f057c67644bb879a33aa247c03119c1113e2e580a1049510f619d8ef119ed10ee0e9833b05b50b3627d82cd1a49108609a8bae872b05f470e84111e090b8636284cc846b0b0433042318c5636aa117cd650f8219ea0c4c235130610ec0c4822f13ca08c411a8983072a247c13284210ac20b846b287c11c5e278a21dc11713ad108611789e50d6a08d44c18395123e09940c482310abe15844eb811705c21ccc36284cb099a13742328ee913a50e5611789e5031216241ca89e30d6a102619087aa872b08d44c18189045e279411889e10c4a19ec2b087b51986356c4aa4235831208bc4f282310b76077c11a89e30b1616444ee89ad1a0210241ca831b02fa38742028f04872b08d411789e50312278c118891f13c218c44eb855d0ab6202c40783948813162c4ee89d70aba156c405880f0c4618f44f0891f072b38bc3dd89550eca1c6c161864704c609fc3d086630cc206cc23283cb01fd08d60c481df045e27942c4831f0d6a35641a2886c84630c0c18a830d1306278c48f863b0d6a39ba117c1890abe156411882fd06060c54186898313c6247c33981df02ee08d44f086411a0e1f1c68c839506ca08bc4e0439584d6162440689ad062e16340be89dc846308c44c1843b066210f21b3c36b0a7508c60c485590b1220341b389ad0b2216344f189dd063e08d44f086411a0e1f243e7871b0d8e08c4726891e86cf) (ReplayFast.packedGroup 6 0x4542cd8629045e18ec347868d05fa0c8415284b708be300464a84ad1946322c467832f08be166c44b88cf022e38f40e9824f05be1c0c3b3873308e61b141bb8ce1099a253c2af8e6f1df5328e32284ad022a117c31483471a7e3ad46b584dd19460cb44a78967199b36cc1cc8dd69947322c44b894f022e074c66f4c9592ba322e08b82e298030a9425c82d510e604942568117180112de4f588af08ba258438384f909f627dc25b89f8854b16ec23c87b70a620a9427384dd10ea211419583e908be074c08b8ca28f8b15146c9479186ca13c2167c629124a036c477892505860b3a23bc675022a16ec31484d508ee1e443e28ae585961f9c63947c5897219d426a862904a2117c64c8761095a21cc18a83450cf61ac43da87751e811e4618a879088ef04542dd86291c9a11dc57247618cea18a44c584ad1c2e1d84189889a88ef18a4182867b0f6a1dd43dd876508be1f142cd8f4b1e7211dc6664ae5860a3ac43c8c5bb08f21edc29884dd09ce21d46c48db288ef114c6a74115822a1ad42dd887d045e26547a289f3095a12e41a284d513fa322c23b8c9512d6137c19989cd1a7e23e223bc4ad0c52137427689cd1b661de43b28e4b12d508be181862913fa117c08b82e312d504563148115045e0c5433d87bb0e361d943f38ab312463a044ae422f822a08bc35a85bb1e9e11dc7a283251dc911de3148851062a38bc3dd871b1d02216a08ac22f0d6a13542cd8629022a09446fc87bb0f6a1f043b287750d8e0c5423b8f3f04d60d144bb879115ca12b47258f3909da1e02572c95d115a3c44476479188be1e0c0f1811115ca137472a44778c5221cc2568e4b10b5094631489eb062a12b433d87bb0eca392c4b04115845e199c2cd85bb0c5211e47a7845f1bf21eec3da87c10e9a1c8c3b287750d8e11dc2a08f291e8a250c40188d90c8e0b04799833300ae392c18a8e7106c2226c2a284af08a6094407a897f1a9a263c1f485b719c21bb427c858b0f220454077821d05693ca611785bb1e9e1ad46fc87b50eea15043e086c70f761d9426a859b0ce218a4430884d062a216c1998f291cfe21142f0831b03be2b9c20782148a83195c76588610a82394c43484dd1b653d3e43a8f4513191e0622987809bf318a45ffc3150cf52fbe49282c317dd08be182862917fe08bc22f867b0f8a1ed46618df9119d08be314822e97ff1ad42dd8e4d17fe0c143148d3f1e9e117c33d87c50f6a1dd479c4f4f8c523ac64f5845d0eae25825ffc4b905aa135443a812510e6045c2568bfe9c9b0c1431486571e9e393427586b3065608bc33d8e3d0f6908be18288ef12c207541178d5a9c9b0c1472688751d6221327a7cecb1e913d362a885e69e9718a44f58f4712b93d26314887510b63d1e22f87c49e8b195c27584a69e872134713885a9c3b262c70e89109e8313744f582199b66086279fc6291e7e250a669c59b08a6334a79fce4b095a262a79cc95d1c82253a69fc5bb09da114c69f44e7843221a42738872843313b410c4f339bf61f04363831305821f1471388d89e530b04713884c9e4f18a472f85709e2737ec33b859111413c461608e269e0f253416088a111be3c161898e268bf318a42fc8e4a9df7114c1f584189de718a44d985910cee1eec3b287bd0eb21e1c32b82c100ae151407a89f706f615c44fc8e671cae27141b583e518fa372c18281df13193bc633b8e090b2226d270bc995128619ec6f08e4a8ec31d844b5830512851d863148e4b0f521d84360847306ee142470b83051d2a13e45034e17932a38244c74dab88be34643608c15099a385c4dd4b818606045c22f862904ca2e046d54ee58fce0b2c22f866b12223b941868ac09dd70c44186888e9db70d1c75cc4ed1d7134f618e8eda85c719b4323832d04d20b8a610c07d1a792f6e50d8df488eb3b1c10a42ad84d6117c33586290c8e392c3d48d190ec211d406c812b053e388426681c506fe0b442b4810d020a1e7c61082ad17b53b9e16089428e3b191c131871d1d0138fe31488971c7e223a772c6291222250c71fcee104c60c3438c8e3e88c3045c6b9877b0efe1c246b284609bab0d0c6ea4ee18c8e3b8274ac66d04d2191c74a8e4a9caf170429d4d7f8b4e05dc72b46bb8d7635fa765c6570b9213ac76544bf88be12fa76dc3430e953b5e458830b12511f9e16187e69dab15147334ecf8b923b2e1a386b29c97191c7254ddd85a63772761c2630da52e6606d8b989d830b2c62c4d378b2637ec12781d11a6e1ef272fccf906f63b9a65ac4fb1cbd147e65a851e9d630cbc71e4d5982fa3aec6ac8cb69ce31f0436387bb0eca0d8473886609d5f117c7288cf906f639e423981ed0cba0d823e2c305065a1f12713c3331c4d3ab61af8bec8247181c2808122892f010c234849701ad3a760e8824f194d3a6679080909a031ed43ba8c1508be1eec3a687bd0eb2340473c4e9786d61472748c08716b60b9c5b04e7f8582015c1b08e718a8a09342f34757860a199c19682690ca61d5a737c08303e9399617d82f704d60ca272dce0d185d39661a689769c9f078c1a082f69c9b1ed433d4e4189be36ca6aecd5d1bf51dae2db876a9c7f0aec73f4e3d99861dd422f81171b99389602080430a851bfe0c886ff0dd91f1632387c49c3b0b0c5594e118c8e098c2374e0d86ae3122572c5c90ce2))) (q (q (ReplayFast.packedGroup 6 0x238c64a84e31bd6341a091c0330c82059c16087ad03d611d42d2863b001a0c7434a811504d6015433986290dc2382c3e8884d02461d2c0f18a0d06ca0fbc2018f03159e031c63f864f08e22ee2154c5a50c760c7434a86410ce614bc45781df02ee0e541b289f7138a16cc68387c90f9e1d94363857106c20aa44fc452f8f5a23bc584887488eb059c1608033066a003408a86b709aa333463982c5191204dc0978bc71c66301a162c2e705160ab6603812b178d08d60ef836482cf00cc320800d04d6258422f885b02ce18ec18e8b09119e0cdc2da8d070f8e34641568897062208d2156c67303be05dc61b8365022233844a74235866e16d468387c71a321f2c38487ad049e074415c829902d607c40f9812d0fe1059e01989610c82003408a86b709aa25ac18a87b31c0632244a784dd06361e02019c11512da003411a831d055a22e4188816700650ab611a85a50c76003418e8695022a27fc4b682c1106a20dc339862903be05dc61b839506ca044450489cf19c21de43b28057156615c42a289f5141e16e432c8d0b1d8e029429e8b7d055714bc1624033822a08d4006831d0c7627fc4b682ab10fe00cc58489f5095a0ab2155c2350b4a18ec006831d0d2a04544ff896d058219cc0ef8177186e0e541b281111412273c67087790efe1d94363857106c2283c154c24d0b7211d2019c115046a16940068efd063a18ec4ff896d058209ac31488b910fe2c2447d824f03a2389c39f873d0e7633c43b28d191c9612ac01984dd0552273c6de8e01012a386450742a9906a20dc67085b7022208b435c818f0cb2283a019ce551b6604444e782f509d200cc62d4235822a27fc22f866b12da0b04323800d0c521adc50a84d517fe0c546398b230f761f0464487650f421b1c18d8ab3117227d471388fb046a0aa4155887f184e2f840df80f705a108d6666834110fd059e19583330e9623ea006ce410c5200344a182351316059c256864e846b00344c6845f1c82250c19a82350b4a19bc32086690c5215ac17e8311113605dc300869d0ece1f243e382610f42346471d460189ba138c4bf83eb0b7a114c7008ecd0c011d9e22f82c1066a1904314869d0f921f1c3a687651a32356402b8db3131e15144bf85711cce26422b5c00d131a390443082350b4a250c19a86410ad61374271897f07d616f42298e010f1a1806221899111b20e4469285ad031e34522b5c94305820cd432086290d3a1f243e387cf0eca346436380571b660d842a2897f049a049e2de84530bcd003672086410c52049c134800d19160cc44f5845d06060b8a006c47919160032231c45f05821904334862911520f0c3d481870f8a015a171c6690c01003613482c1066219043348629103e2084181800d0ad61d243d38e4b00ae12bc0db86bf0dce33fc39187a10566118c07741278662258422f8303022e049c6ed895d0f8e39dc69284dd09c6259c700894e846b045435b82e3128626543db831504690b8e08a86b709aa2c94593864106621d9c66683491d9a0b8c4b0896b0f66253a171c6410c52398c22f8e1d05c5398e134833113fa0c0c216c42d0dc508d61608335046a0d841268db69c8304544cb896d13fe322e181862908be322a70ec6291e8d1d163208e1d02ce1d143d34ccd8d6e333270bc0a11b791db60b3876c9bf316d46834dd78f8e341a469c8d3141d3626491846f131532562da8c94987b30f44304d6b911e231c77587ac8e270c2c3d6470591de24944fb88af05860c2c389824f0e09353e6608d309a2b3454296446f8662190433482c304ca0bfc2b5846f19ff1cbc67f46018ad618043d08d6519ff1f2477645f39a4a33fc3e3456b8ad617ca6a2c3110f592e065c08930999b13546464ca382b6055c03b80a6992b16cc4714c8f860a0bfc4974c47924a24c42718918912322441878313111d30f6198887e980316d419b83151d0e341a567c87f10ea138c4344a0d8b7e35123dbc98d132e1db4271897e8edb26344ca8e63132d112e2df844a8ecf0b54181832719110f5e1eb84c28ec331cc1af8c508d5f0c1418088b68ccb19c42e48d448aab26544c5845d0ec112de161848781b611de6398a4d178d11ce5e3813516dd0b8e4b5811706060b8a1d9c4eb0d5d0b3e4978caf12d508664288caf10b507e64888caf1285045608a85bb0c5207e415282cb0fce0b3c335845f076612e423b84731246262c4ae830d1d020d1438c86b10eea137410c447789721f9c165862910e6214442d84ad061a3a045668ee10e310ece2dd84790f6e14c426e84e710a2216c1868e810e321dd46d942cf8fce0b2c3148f4f124a258425c89eb061a3a0422e84ad0e322b345678ee0854b0a94167853109720b2c3f383b308e712b463743b39702248a167cb8110a10a9643a8925059e14c41618347097227ac1658961095a0cb463141f988ee04542cd85bb0c520a941d9863b1dfa1a3c4c6886112860c8422f85310c8e0b0444d84b9131612b423988d90666074412784b703f2137c2db8e410ef61de4678876d0eca08b42438665030e063c1c885450a7e26420fcc59b0b7625fc0fc84531b6e36f43cc85e30aaa022225bcc63187a311a239c5311316117c1a38d3f1d6a35ac4bf84dd199a26421d9c4d5132a21f47a28345097227cc3588d6b095a13b450683b3139a0e6464742a588ee) (ReplayFast.packedGroup 6 0x1edc3b685910cee1ef43c3811905fa148469389911cce15142a88cf9131d04661548c8880a70154320833108de014c152811905fa046c16b89248237046417e805500a60a9419886410642046c45782d788be045c39a8ddb0ace375a08dc33103a61cd417089608233015402982a505ae0f9c22f846f0662190431486910fda1fa448587e704d217cc25f892b0236046423a85631d2a118c25686591b1111d6134845f0662190433486291a0e1da43e487230f420acc27e84ff0d7511862a88e66871f138468f43678aa20d9c28e42e184d20cc4320862903a60c046f7843d05c615142d685b308ba27e44e28e6713d50b5e006846f01922492155c58d06f6166433785bf04aa35fc0ed83e31d4608540b580830eb63942152c46f0662190400689171366117c15283211142045c0e98e13031a1ccc2b282e0854b00342378917019318ec2cc85b680a7015419886410d2e003431484d10d6e3234152838f08be032417e82e304d225ac3fa87f70cf61ecc2c88e031a4e11d43dd894f09ba259c02987650cbe399a064c629001a190434b86b706622c8c3348c8901920c1416b8d070b6a0aac47c42d788be1f243e387a105ae36aa1c7c9fd0b221b8c4b042a5801a26ec4d98e1d129901560068055054a26f44ff8997071e2e04190846111710e3e4ff869117010b4e4de81bb18b22824169837b071e31f2348c599001a18ec2dbc4d30d290a9602a86b5054a00342dd85990b6e244416182cb09a616644be8de90aaa263c1bd8c68854b015435a82a48c9f12e43148cb50f4227bc2568acc854b00342cc82a50b6f18ec6cb456b92ca32bc49445559dc60e3c1ea85e2845f134c3484055801a18a402a82fd045e26f44ff8997142a19ec3da87751ae508be117832488eb003426884b91e9612b464c422f85fa003431485bb064e08bc4ca898d12fa19ec2c88d0106ee0dec284898e845f0034314822f1c9a19ec7a587b508ba1d5c3ba894d1ae625821cac37b1a01015600684d100aa265c35b8a15060a322202ac00d09a2015416587e718b20b966478911061e265202ac2a900a90aae12a835d18a10aa618a8303132903263578ea480ab00342688ae70ce2322402a80c905823164460811514b238cc14886a30cae1a942aa81571e9208ba08acbb7187204ac4b98bf2819325344b089431bda233a02ac00d09a216ec0648c7b00aa0034268811518b223040498359187e352c61c411585820d544a68d2f112d03261a3887d1e92218202ac1db0b3a0954486400d81920c340068925022a015406482a905560b9419a86410cde3bac0ef817706ca311c48c869d19821802172c30d12150aae064830d001a0324181891085530c3449840c980aa1694337800d0fce0b2c08a82a9055619a432080c9066a11d429e839515ba2b6c6338e1105ca1f243b98d070b56161c1f58acf068232521cac0c9001a0b2c3f3805505520aac320833508ea14f4131831f0cd204543438ddf0f921dcc6838d2509ba16cc3c089c51b0e272432c83948a7b0c7c4288d6b068214ba23ac2ab01920cd43208669055201542d2866f001a1f9c16581150c522b0c56084751c221f2468385b50b6614f422f871c8a7b23bc4e283eb141911d66298ac30cde249423a88c70b6a1eb4683888f0f8e077c68c83650c02246223acac303c60d041b28c4709ea316a064c2ab0c820aa402a800d0fce0b2c48587f50fee11d418f889701b61eb4467885b03c60d0429e8bb301ca204c06482fa8a7b078c2d2866f0d0e16fc5698bb10b0e204c6b682fa8a5f319c3438c6488eb003448587e70596036c5e98baf01ce0394409805b002e0be45f6812d03be332c5a942ab822a27fc22f866b022a25b4323800d1262098c02a87e7059618a41558e810e323b84369868715b50aae08a896d001a24c43f382cb0c522b0438e42a980aa00343f382cb0c52390432082a9066a0aac2378263131a1d142f989910cb20e5456d8462872b098c1c883350c8219a434384631bbe158c3e48d0687230cd4560846285572444492826908be0b8a154c00d121611bc4a14167862a0c34497412392160c3c4b54055801a0b2c3f381150d6e1354639403388f212b425c8c6e801b00cc320800d0ce604543148167066a0b0423a85a50c760c7402a869502460c44154856b0b6e0aac0ef817712ee30dc1ca83651e06193a155c641111216d468387cb0f921f1c6b087651a322acc30088ad114a0fac2de845309d2380422188b30722063c29642a982460c4423a85a50c76003418e869500aa059c1608033066a19043398629104622bc0ef8177186e0e541b289f7138a16cc68387c90eca015c55985710a8a27ac4fc85b90cb23b1c052853d0556085a091c4750b4a18ec006831d0d2a015408a8167058200cc19a86410ce618a415481230ad616dc29781df02ee25dc61b839506ca0524327c11d023e050464a8ed11a0e05e43e487c70eca34647258ab30c0212ac4e189c7094215c450d89c88a5f0cd43208629111216d468387c71a32180445285bd08a614ba300c4e31b6516de72c88448ad7169431d831d0d2a19cc58481e30b7e21146bf8255080e0852091c00d0066059c19a82c108ea0aa42d2831d0c8218a43d681231612100c229856b0b7a14ba2b5c7731a4a137427088f51c0223b2297c7c90f9e1d943638e7e8807)) (q (ReplayFast.packedGroup 6 0x1adc78987c10d8e2534783833506823232019c015001a015407a8033063a134c5cc8930806700cc07a89ff0cd6015417e8015001a18a426886b7142a2c8c6c887bd0f761ed43848775182a094449882c31c2225b2128c11105fa0c6c13588b91d3a23ec3c1887e81eb015400a800d01ea0c7435a84d315c903d602a82fd00660054006862909a203d412881df05961f9c5688ad504ce16ec22f826d182a329408884dd05220d14141867b10f90a4617d86130d650a0e3dd845f0c520d1410c426d8ef21b1416787bf1b21099e31489fd124a25846c88e110f75094602a8033065203d617e80150c520c6c07a8251112e22dc16085911b2234043dd87b506ee0dec3b287751162015c5598ca50c7a151445684dd0a3a195c4228573094d094600a82fd001a0c6c07a86290b2a09440888c151b561dec36287a90eb21efc789896b010e392c73c84710de5094600a82fd001a0c6c13584d10c5211b4117825106560ccc732884d0afe07a40438f45012212e447684ad16d1094631482fd002a0034135846d045e0b04268825104d611b418d800d11820a2c04983f504ce093c54442679b820d14426425185fa31941a2887d1b2234d47a1422f92d6233c0438d3681eb005416a862913fa22bc0438d3711de172407a41f98b720d9a0bdc2730c26077c3398255141a16fc10a83f106ce15743c7824480ab05ec0fc8055001a134c49882c3001a0c3416941f982f6015401980150c521ad43568e290f0a0cac16587e715b62b7c62f81f908be0f9c11781df0b4e14d40888c150ef61de43c387591b9615aa117c7e7059600342dd85990aaa31ac1bd8ed683f31f9c165800d0e0a27dc2d3837b0b761554635417b8d2201520bac6590d71048e27d85b1031e1c3a08ac5990d2901560198015001a18a4268805502ea04540bd82cb0fce2b4462c889106a2048c0ef8c2f0c8e0ccc12a811b1b2223e20bdc00d09a201544fe8925061e2fba0bac6b7142a24c41878c88822b003426880150c52045416587e718b22b44632889102460d140ef86470236364443e411b88be19ac3dd87b50f421dd41308e75182904564fe8925061e0b0c7604055801a1344019801500aa0cac4bb81150d6e28546b388b8822b0054135832b05ea0444672857f12ee1d2c0068629022a305436287bf1e2623e4199896a822b005416a89fd01eb3d3c1284055801a134401980150c52015407a86b7142a32242c883130cee22e43da8c370eea044460a40f580aa00cc08a80f5002a00341f386730c5216ec08c81df186e16742d18111182a1dec36287870eb21efc6e58ef1140d046618a88b6822b0c4407ac0150066003402a826b1baa03d4268867319122b9c63d8c590d4a2304148811481eb117c135862905720b044b588cf0b2219dc3de87bb0f6a1e1c384874d0eea397c60a8965022218f46e982f90532225c0e7816b0626093c0f94055802a09ac00684d1006618a44ff89fd1baa164447786770f761f043b286c712c20b0455989eb1e0a22bc2ce8ef280a716ec7a24033806600344de8053122e0b0c02a86b509a6121a02ac00d00a6245c16182fd1366117c31484d1137619ec3da894d0596191c7614053801a26cc00a82d50c520c6c18e88a1137637ec3dd87b50f821d943ba86c7129a3c1c1608ab30a8226c2019c00d137a0054019832b00a61ad43564053801a00cc029891705860152029c32b001a00543a588df06662532019c00d1366117c33589bd002a18a40298917058603d435a8e290f0a237c4da894d059613e432382631dc200cc1e186ef0f4e26c42dd8187136e015c32b8e3081eb245c02ac4d113760c3c7604053801a26f402986b50c7608ba029c01504d6375400686291376014c4508977068a2192029c1eb1bf61f043638f06802b01540298521002a014c4c6805501ea24443a281190ac616b41c7411992220b0c17e845f001a25f440187ff0c8218a468382e10f961f243e784e30f0e1d3438d87650d8e25fc330866306c2151425781b71cce1b344c886fb01b617cc79383230506099c0f5817481eb005408c8053131a117c006897d00aa18ec43080f50b5a16cc4c8897f0b32046a07ac00d12fa0c8444d8595010e18ec17e866f07ce200440286410c52341c3b482e10f961f243e387cf1316137427187870eb21c243a68d190d8e25fc1fe83fb1d3a30547578377089a2364088898f0f1a0284280859f07e609b42248ebb052605ec24b83f0802b014c02a852100a60a9444d8119001a25f44c680550c5200544888745058603d42da85ad0b6623644c8897f0556399c2a8898e81eb25f422f86410cd218a468382e10f92138c3b2897f0cc21514733899109f607e200ac5a70cde00344be86410c5218ec34780150b5616d446c81db0556168c4c7401592fa0f9c3348d0705c21f2c26e84e312fe16f4237898f070e142407a83850bb60052237c7590f0e13e42c68ceb1b950a9602980550a420a92170cd1719490a96029898d00aa190415289110e8a0b846838d250ac60e3e4c886591286098c23142e180a60a94488830b001a25f42ca8119131a18a43e587c90f9e1e1c3ac874d0d8e3abc4c782d789a606ea152c6910231046e4a182c10236263c1bd838f0f5e3b544c5411b8aa214747338377131612b42fc411980a600344be80550d2e18a426886b7132a) (ReplayFast.packedGroup 6 0x191c19d826905c633fc3b28723001a1fb43f483bb8582392c02b82b305620f2c0d6847d01fd030617e843b1aca1f3c6b482fd0c8e0cec13482e319fe1d94391800d0582392c02b82b3079611ec060882485030bf4323833b04d20b8c67f87650e461c6c00682bd0daa0a0433182b301760f2c1d2c47d10490e8e3b786e701dd0e4608b8baa871f0eac25443878b66138c350438584d20cec216437b83b609121b5c5b90a7d0d9e2a986590b720e8c29d4351839e093471c433d99e63822170c67305f218741b242db87ba202216bc67f05b508be2dc822e85a7170432a8cd68203050c08042cf84d60a7c0638ed0854b165c2a882a4859b3a0c3dd42c5831e1cbc39182b08557117c22e89ea854b3a5c29f40f181ee03c2117c597045d0a0e2da826d8f2e33046d6407d80fa04a2133c4530f31098619e85b503aa185a11fc07d024108be2a885e484330fa43b542118afe08520fcc26505c507de270887282f736046d9411b8c0e140424782988207095410840fd8b323b7207ac2c30c821c4a074c5bb0d6503260e8824f1c6d015664f8702806734d47824015820603f2006c00d0c520054019864100aa03d418f81df0b4e03a4088811b01920f9c60a877b0ef21b143c387590eca1f346e581f9066a0b0402b8d071a4a2acc2a285b502f6325447a8e6711d905ee006801500aa03d418f80e90066046c0648111182a1dec3ac85a703be0f9c3c38dcb03f20b0419a86c50f9a1de43a6845f0c5207dc0bd41f985ae25920bdc2cb0c8219a4683817b0ac60d0410c41f784d6356458488768193046c02a80f50b4e005418f80330c8219a4006862912c20cd416080c9124a07e447785b51a0e1f2c3e487230eca368c5598661030e063c4f5854513f20eec0fb836b1b5e27da0fcc96101920b2c1608033066a0054006817b068221d20bdc4d318c9046e074811101ea0154006894d0582134c21b82cb1c0e245a074c0f500aa005418f81df0b4e294c0bb80330c821a5c3348673001a18a461b8ec505f20bdc16587e70c160984309861f04e60cac117817b08be0f9c08d85f309ba1384271823f04ce16d468387cb0f9211bc3b28663095603a42dc81f91bea271c1d589ec81d31c8c4b3864f056603a425142678fc2100c1d288f4847f077c3398255141a16fc1a0872507e22b3a0bdc22f002a015407a831f03be0bdc19582f90c2630dc3f380331d8a19040068629124a25840bd88ef0b6a341c3e487230eca368c3308187031e15146c989f882f7208c305831f03be169c5298177055605ec4fb422f802a015407a831f03be0bdc19582f90c26098430580330b4e00344d9894d0be626dc23181f909f226d20fbcab313d611bc2b883e513f2399c4e240f580aa00cc3208669002a003407a845f01920b2c3f381f705fa134c5728ad10d0a08bc11f826d04ce0444703426d802a00cc320805501920b2c3f381f7047e00342698ad105fa03d422f86690c5238fc6a2871d119d099e569867303c62834133832b05f609cc06d899e84cf046c29784e3068221a41f98091181108fe48583350a7908be0068629122e1c744a641f781921f9c16580f508be00cc3348015001a18a411f81f7022230543bc822f023e0244269899916aa04ec62c422f8fce0b2c422885106162b0410c41f7847e032407a80330c820054762826d045e046c0fb84e109c6223c44b88ad114a098c2f988b3075619642e18df4845f0cd419b88ce83ef0054019864100aa032416587e701ea08fc1f3826d0b2a0a0c76286970236138427181f704c2184c2f9822f0e26311c491892b0b860eac6fa422f8fce0b2c46388cf04ce23d20fbc5950fce0b2c32082f9039e07dc3898ca90fd62b6c53d8681045d07de17c81cf118e1f7c18581f70d02317a141cad118b232e4185832b1952231a136c03301ea03243f382cb002a078c17c82f704c2184c19583410be6216c422885110f2099e1858390847f03243f382cb0066005400688a1122e253411f830b066a314c1a0886484a30cdc6fc423f8c82228448b88df05861c4a117c2f5065619042da8d070f921c8c3e58cf10b2a357c65482cd0bfa08bc160823f056508be3fb895d02ea259a0fbc2f5065622243f0859511da05d447a85ad0599046e6e8869c81eb01540198641002a003445780c9124a0b0c185871311de134c49288af136619cc760808701b607dc23b89f70d0a14042df82cb1d322d52064c055002a003418e80c880ab00cc34b8015001a134435b811b00aa0c6c572405582360ca402a80330d2e1adc00684d1045e03d445b422f802a046c13582fd00aa094401986970d6e003426886410c5216446c887b50eea3054088826d0f0608bc44b8889066a16d436e422f85fa1a5c35b8267045d09b642d8267866a0b0464682c518e5046e1288055001a134401986970d6e2c8c32080150c523224133889103be046c6c8892f05860b2c639426784a2015400684d100661a5c35b8b230c820054314826703be25dc61b811b065604446c88dab0f8e341c43e85b5161223e2133c00d09a200cc34b86b719120466188811884a3015400684d100661a5c35b801513fa0c5412884b712490946644831b115e03d60438b6f01262c7402e805b05a21d8202ac0330d2e1adc00684d1002a18a44dd886500aa0c54644831b096e245a02ac9bb0d2e))))) (q (q (q (ReplayFast.packedGroup 6 0x112429f860b0c0e18141f0878303c604446898365137d0f862b5893e846715ac0bd86410c7608cc34e833512b108ce224859b02f6190434b82b30c76182c30386050c061f243e387cf0e46346436385210a8a151c4f385b91b2612dc0c3824d037a25641198001066a0b042c3898705620d844ed83e30bfe0bf4267811107c114863e4876502f618ec31185208b2f1dd46fe4563998214ea224c4490ac618ec2b58958889305ec2b1853f0c820acc30585970892167c4a487471a12044412887831199167e224856312a511262cb817b0ac61904701894b02f6190470186230566162c2248e430f7a1ed41958759193e25dc34c85651aaa22522cbc2b302f615042c585630c82188c2cb8e031281150632083050a81165e32086970e9e390a2b1c17b0ac615ac0bd8641056618ec3118603066a0b0473b87c90f8e1c8c3b28d1900ae15c42a289e71b26061c15885ff135e34cc4ed456b801a05ea2b1c2b30c46162c3208555866a390a29fc17b001a14fa2a9c54700ad15066da87b5193e0cc434e453f8c7621c40bd86410566188c2c58e43066a2162253c6070c0a228c2a98886872b0cd43b940f189d203c21c3c3371cc1099e2b188f682f70acc2a0833d0a7e264c4fd8541094e0acc2c5863d0c46181c1c3817b0b7a15ac26e886f1c121ed43ba855510de099c1ca88668ad7129c4fd83870a8221bc701864d10b905ee2a082b30b16188c2b5886b02f621ba2b5c4e310d5158e34d8968870f25a44fd84a70c12193419a8773070e349426e84e11396282c07889f0894f129c50945558b3a30dc66e811107c625122a8c69f0d3a159c474453f8a82129c159858b0c46284c3718968894f27ec4f085510a7e15042dd82b30b16188c301899302f61374253887a8aa314fc2a082b30b16199c27c8623060a19e43de87b50aaa1dd4243855111ce2754765886e8aa3188c301855109ba23dc767887a8aab075410c453f90f6272c2aa85410566180c2b1853f11cd158e2a082b30c06272c70487b51d720cac2b183051c79158e30189cb1df2264a2aac9cb0c063b6c43d455383c60d922a8cdcf1b65150631d8a1086770cec4b4453f9df2255c380898486d313b466a42b38c7a0acc5024033806637ea159c00d0c7a2772078ce6706d203c4159453d8b36116229dc5b309c61a62217c4e1085e1e5a290c05712b1147e1e883b08a3b0f9c3b4451b858618ac33045118b321a32287c5e70bd6166435b4233837a0594119819a8a131bac37e8eb689ff01ac04b44fd840e0e72268c35918cd12fe0958bb2896f166c257c6b70bc912b62e88f20808b0ef402244ab8b361e0c30e8d6d08b1125e22985bd1a91123e5b68b1d189d121e23284df1a610e4e2c783eb08a6334c2de8393010632ca23bc151069511d6000846f801a2792117c597045e154428f445d860a1172233cd5d1b4d118e3128e4b0f52117639686c11cba356a08dc61d023511663398a0c889b0c4474e40d1809a03421ddc59707750ece32b83b2889318bc6c8443b8b363bea216c66f1afd10a635a873688130c7c36f42c584d20b146d8440387b611621fec6551cad0fee2df8c44875714946678efa871f114c221435182ca068a15bc08716c100060068000856719641c7400185660cec32380011a0e16ac6928d6904d20b044ef89d709c2274c23086590756399c4ee85430a8a189c0c380570e3e0ac2159c0010676191c68385b3138100063e3872d1b4e000419d80d5115d0306122834880031f1c39680c10676000431386290c560b04159835113b90ace06a891c8003003419d87c70e5a03543e4876500ae392c1e582690c8e0cec39182c105660ac40d682b70f8e1cb41818e2b05c602fc23e800086a30c0c1a840d5860603521a8c7cf0d8e1f1c396833b19ee0d441b041dd83ba066a1f2c59d0b7e146a1e1c5bd08890eee2dc8f4c8727179c20b85450a1d0e162de8e44856f00e401b82b686d313a477a42a58c561b52140c38709c6353a130c6270b1a14420ebc38709c6391a089c5a70811030606082fd0676191c134826119fe044c39188f905821d241588739030e0d8412682a5139a172c14088b703b6075c43e42a585fa0cec2d98d070f8e1cb4715811713f90a0606082d503d60c9a137c2c10565094e0ed85bf04aa090a0eccd650f9e1ccc362846509c21a840c9c565099d044e32386250709035608b8e2a81830354060862b05fa0cec134864719fe1c8c13081130b7a0764190888905821d2415982b10e72061c4228361014209340d4824504a6073c38a8cf7087a1bac37e8d650b5a22bc3e781931ad2002c27080ee83b316f43238269111e231c0ed825505820ac40c3885103af0284122411381aa0bf419d864702260c8445285b31a0e1f1c3968e2b022e22ba089c0d5018218ac2f882fd067609a43238cff0e460984337888f118e1fa448c87ed02ee076c225825505821d242df85b307c60ac439c843d1a0e061c1b081d903ae1f2c3e3824503521d7439680950e2e094c71584290e2a044c35e839306d1035617e833b04d2191c67f8723001a0304311862705820ac40c3826f049a074c21e85b30b5a16ac06a85990bce27744ef89c108a60a92060c2810181000625880ff0ede000423340c181820bf4323833b04d20b8c67f87650e4600341e183210fae1f541dd43c385fa) (q (ReplayFast.packedGroup 6 0x278431b8633125a2814181811719c239544e584cd0ade159413388b506423b62133c19314221ad42e384dd010a264c3588dff141621ec4b4834711ee093c07441e789f2162c68d8db4832721ec0f3808513260c1415b867b04ce1ed44f88cc303250ade31789e084cf119413341939d96064c47b4267810a264c0758d7b12d108b628185010aad079e042899303ce15842ac8a13060a10f44b441e7810a264c1848a13010a264c19d8a13010a264c0f385670b5a0b5c2d98a0b139625a4134864d19ee0b8c6b2862d0f821f3c5028cb108c227c427089fa83cf284c0f387b5193e112468341e7810a18344c941939b6225a20c3c73313f602144c98303022e0b644b4416d8d8a1f343bf8d6506621542075c08506fa264a074c3391b62063c6cf822c81b7071c0c0409584e2079c17d4085810a21ec04a834101d21e0c13582cb12d224b415d81e305ee036c2978328812b036c45a88f7049e03ac0b68095142616d44b48193063a061a115cf210115064e509864d0b6a036c45a80851422341c3e386c10f2902560b688f710f603a41a2819304d60c7417d8a110afe21ec7a289f101b622d42c9887b13f603ac12781d10f2a1ef43da87090eea329c0fa8487137204b44e580951df1064e49682cb12d221ec1a280db116a23dc1278085057630ac0c986551416331460e4193857614ac5088631006505b647b80eb01b622d4127887b01d202144b4816d068a0bd461a826b188a355c386892c82db25a407580db116a093c50985b502da061e21f892c82db03a413582f501e2284c2da887b12d2193407580db116a093c0e8808504ce1eb43e582b90e1233c414c8e21045a05ac15381f1025a29645e540eb81b60c4445a40e993f605b450984b702da284c04280e9142225a435a859908523bf449682cb057614ba074c16d1426044406d88b50cea061c4dc809501d213743ca87b50eea1324265846507d2139a04ac0db116a164c1888edf0cae27c423289690caa282c33a808501b622d424384c9099a272c26e856f10f603ac3ca88f71b7a1ef4127818f012a33c4115418787ee021406d88b50966135c15b416d82da137427184e110f6272c4f881870326134a091c1d1049e048a0c9c82f1066047408f8d110ce60fac2de836508a6079c65f8442830f05b427189cb09ba036c45a81930622061a0c9c0db0f01061e04280db116a26e42598e9082db02140b687c71a3204441d2416d8ee625a2080cc9f0eea119427081931b5902164b483351426144c47b887b13f6036c45a8085125a09ac69e846d022203ae5088ecb13e211943ca87b50eea121c5d589cb1a7e26e2042c96910f60cd4509851311ee021406d827505960ca407586b51d6903ae417883310f60cd4509851311ee021406d8275065203ac236811f023a344408882bb1d9627c432989fb08ca17240f1832b116a137427681471396091c12583e91e16061c267877b1ac2040404389b90b4a19941f78199141616bc67d41018d6a2d5a075c33514260cac309852a810b144c47b81e30656036c45a8833105e20c44168f0905e60bdc3a5827312d20b2c49682bb066a0c2c509887b0b9234ec765811f0202051c4f8802317ae091c5c4836301d63c2c20a8b531816021427f816d0db1144e199896883cb11942708caa82fb0fa40f240db82fa284418f80da863303944098e8882fb21ec4b489fb0a26284c326817d125a0c64318867b0f6a327c29d869b13961ec447b451382fa24b413183190c62199c1a289fb0cf61eec3da87750a263be44e5848713e213ac07445138cae19544f88a4f1415099e1a0826681b705f4496867313c2036c290860b0c26187467385128a4305f449689e101b6077c17c88130a2705f4496830d12d20b2c15d8bae894f0c6c61b826b196e38cc6e941d780e2008a0bec1d70b3a0c6c25389fb137230dc0ef878902fa2814088816b0b1a144c4f041d793f616ec50985b9141619242de89cb12ee0cac61b811107d2075a253c977094e284c25bc34510f5129e22484b7142205dc25344b792ee0cac25385030a02282c6948a04894f25dc61b89fb065604440ef867306ca342c4e583e303ad118e2da83370d4111263268968874b39544f042d78bfe17c42b3855905ad0086010806507150e3e1818315134900c60788031005e0a72159c111175503c62b580f082f70fac1c740f18892199c078817b056613e43118983060a36d43dd87b50e461d9466189550c8e09a4196846300ae09bc16c87a10a9a02fc1d2433d860a118a10cc5ff099d03c610c88e5089203c4159860b0c0e180c7298dd508da137417e81111b6a1ed43ba89d706861d1c265833d07c614f210cc44901e20acc30189d70b1613e470487bd0cce21b477c834512ee229c0e882191381112631d89e287c30f4c1d743938b0a105a078c17b01e211ba19ec4c9099611941f489ab1e7a269a078c56b01e108ce4c1800112a903c631d89e301e2382415940f18f761d940bd82330566188c30489d709c6138443689c113a603c44aa855313bd08ce0bd8233056619041c985b3067a1a621c9c17b04660acc2c586410c46155411982b31c1205ec32082330f6a327c34e832b0d3216d42b387bd0e121e1c2b58449056618ec311854107c2235c4708977094e166c18984d507250f86159817b046615043da87750ad6) (ReplayFast.packedGroup 6 0x876343806515a505c60988065043a05c411185d90ea1088e032852102ee01942308ad882e314040bb80650a0e061410e8a91006624c40b88ac502620afc11c834d049a088c1a0830713350d36032857b0aea17642f242398a02141c0bb818500ca15ec2c181e704720f8427340d78296035a11cc0650a41088e280888082e323f40b8888a843b0aec11141e78a06141c0e0c1c1033d04c6019806503ce2b0c57081310c0e05dc032861d1312087414c413180ca2b0c11c82bb00ca04c45618223858224ea098c61d0b060be456182230a06181c018829905361634664813084730d341c78a6900ca2b0c11185010a06141c1a58141029629fc78e84df00da08e455080970db61be421a8935127a24541d3862d1526119c0b944358c3a1404283860700620a6414d853308790e3e1a680651586160c30e85010aea140c2838607054e2a840cf8cc9038210d414c8a9315d6224c49a893d122a142c233434d80ca0aec5614223807e01042d541e783ce088c0bb8b1484470c54186893c83cf181c032861d0532140428381e7009e06040bb85b683cf1874019858303ce0be41118675071d088e30e85830066079c17c860700ca0a6418189a502ee087620a8f1c83cf0c5418180650c3a00c42c181e711ba0bcc2c6834c83cf019430e80310c0e0a6c0638d1100ee140c14c8cc90af6160c122824b082a05dc4d28341110904c607d85aa8067140c283821b034600cc1a48aa300ca12dc562403380ca160c30e85010a06079c10e82f905fa088c0c78a17006605dc1038c37143e24dc316858b04c60aec53e8a2d02620b32019c21d03ce18742c182f90852088c0c785030a02285c10d8065117e0afc49b831d006612de16085608067140c280818f142e287c3168033117d0afe15d81711521088e28185070436068c10e8065153e088c61b89888447079c30e8583043a0be421485030a0e086c0d18a8d0052019454f82bf05821404111883d142e22ec2d886511b1a1c443c5872b0a5a0efc2a742238a06141c0d18a770a0214140968aad155228a46c584b70bba2aaa10ec5030a0e086c0d18065043a2a7c55182e706b62a8210ec21b0a0616940c7883f0b1a220a0f3c21b00ca140c26285a5031e20fc0f3858d069a0e920f3c5030a02063c50b821b00ca160c30e82f905f60bf41a681e7155e29e415d893706360c7445f8a1f025a14ba0f3c61d0b060be417e82fb0a0614040c78a1700ca088c110821d049e22fc0bb8c37143e24dc33382bb14fa29140a88ad703ce280a262c5030a0e086c0d18a9d0a06141c10d81a300ca0d7c54f41e7898a079a2e0c515009603722d5ca69054e2a822b0ca1d12f2063c480406591b62dd4032453f8a7e0f2c1e48b0c8a7f3a9c58d44498a02141453843c5878a0f2c57c42d18a06141c78740658a7e112408682d100ca130a224c4490b5511c62c6878288933c5c0e48abd13b23c5c0df8aab03922af40e28a9915fe2c6c2bd85830a0617042cf8a6308e222ac2b081ed089223aa2e0cf17165a05dc35b45b7862a210a2d5cf170b561adc59645ab9e2e2cb430e85010a0e181c0bb818117163a822d2c7fd1082063c3f245a397162baa2cfc28b1499163e5968b010a1a2a6a2c6c11d023e34422b5c5830c3a3c041a4456582920be22b0c9e9031e256a2aecdb70ab9156e2c1861d0a0e14143f188d50fca0cb446e8d0d05f515560078cca8aa70f7c2a04551826a04b4528454d8af615d42f285e90ea20d8e0e683628a83072c11644618a02140c23088ba8a7f140428188d2882b140428384148a77163c48188ff12020c4c6d48de10ae114be3168d368a43177456e451387be08b227fc05f00ba08b2273caaf152207b451644df948a0d6c523440b953e149c564438988160e22260c3131a6d1246281850509220ec225bca8d0a1a2a92257c54508df15d42bd84ae88c3230c2a388be813f027c223445f96062bd41fc8a34889328fc1f0c52504890cee281850507c109ee30e8607053a14042818b2d15362b74532827b067510f60628080885314042838203082b070c0c043dd946604b4540427d819a09f21d2cac506be2ad21bec46f01090d8e1ee822c867724ec49a8547126d0ce61ed84c286130034042430198a20d6464640a783d2029c0a942cd859a19e2171c5bd008600f41f58d5085af013402884c0858b0fa43b442b78626164c19b8e8b1bf1099e01f8043095108be04680930b3a3c820ecc5a70d2903a62d880e883a7169c18f81df1d1a1a520c6c13516b1061e2328938810b02144fd40eb8ca20b12042c1d3010a264c08b80eb1426061c36289e108be13342b785650319074e07584491425064e19884e10c9611941818117099e07646e340eb8326284435a81931422074c45a817704ce19bc04289930cda044c496826501d615a41f383e91372272c76689e111ee117c74f872f0f4218fc1b4887a81d703ac4e5822f13e214c443d40eb810a264c0e988b503262844089892d04ca099c336877d13e21194075887b09da0da44b48dff1d6a18fc15d8a0b185223da117c1870d8a02144c9846509be045c26741d384ce064c50886b510f602144c9830103a6064c50882b709f213ec2ad8969140a282c6d386390d9208ba15bc19314221ad404289930a6227c44b484650e0d099e2f881931422061c36280851326))) (q (ReplayFast.packedGroup 6 0x2bea02cc0d9004e186c30e85070a0a0b44552803900b22adc0d4835915de01b410d8221149200f40408099005a02b4037802301ae028a04cc3dd0103016455b82d1154a009c01c81a915ee0d64577806d0442292410d81451bc602ac02f805b083e05a42618af880db020436786db0b0215d438b835d03d601b45808ae3146614945248a01150212cc17384170d0e0c9a036c5010a0e07ac0f682c91529016602c806b826a28ca02cc059149207241688aa50072020401385010a0e14cc0598a95034e01ac10384fd04be2a0410d806d0d9e1b6c04b406b8a0e14042998a9505a22a9403586f715c6062c0f58f0b00e204cc54040598132016409b8ae281330b4455280f3010216042ba8419013205dc26c8afa81332a540d380af0392097c044821b15de026415780bd14d503ce280850709ca14cc1448a3302762b8a040c3b701e501ae16886e9004e2a9401c808100d61b2c53585030a0a0edc079836315fe0efc57a83b108f21e6a05cc3b70c1e187430a85030c0e2be41de8b95017103ce280850301e5020604080bd156d020655281a9154a00e401385010a061b2c1db80811e4a2bfa079cf250e5102f60828ce880d706a40d68ab700d62bfa05dc4790a061414240848515f2147c57a409980722a5478a815d1bb102061db83c5077e124457a406b8bba2c0202cc06f0115002e5248083006a002c02c8081028205245358afd0176296c03586db0dfa02f408d8aa480d701ac2818505084a026457b841f084e0a3457a40bd804a1be405e8131158d02f6375860f0c3a1854281860703560a9c0ca86cf01e60edc23c8397017315b457a408181722a0405e80bf14b629ac017803f010104c67918ae30a52336454a827503de05ca08dc2d1087a2b1c07dc35f156d01662bd858300b20196125843d048d01665248aef00b201ac03286db0dfa002c281850703462a9407d8a6b017e02ec1578a8114b606440d581a7158e14a454a40fb94922bbc02c80b9010600fc07d8a81010202f40178a5a81f700fc577860f0af6050c359803101f60cd43ee40fb8b1a0cc404ec3351195016628185070436089c02c40658a06141c04b8f1f043601660d18aa480671fbc2c48ac2806300c401981e7087a11ba019c033065615ec2c1811b0262213c125814b01f60164032861d013a1f4c42a82fb057609f453382af153d052e2bd8583007a010412541318066016409880fb006201941968915134a0c3c15d8325158504c608d80330656156c07d80310b06187417983071b4a0ca208dc059066600ca07dc05900660ccc07d80330656156c42740fb80660cac2bd85830a0603ec664824304aa105207dc065006200cc195857b0b0603ec12a824303ce12bc10e40fb80ca1874303829d053200c4019832b0af6160c07d8041087a091c11d82fb064d03ee032861d0c0e0a7414c803100660cac2bd85830486092c01e827a813b0cb4431403180620164019809d05460d54556843d157d0276018806515b900c60bb805900660cac032861d0a02140c07d811b026200c418e89911336227c199886311ba052c0b88429013905c62c1850302e210f42ee844f15b2102c25d881482e315ec2c1834d048d052e07d8177023604c418e80590582268a098c177026201640198333044504c607d80650c3a04c40a58915060e2152098c50702ee14040c280fb0262160c30e803306560bec02c806502e20afc3ed88470fb216320b8c50110760c1c440413180b20194280899b057e227a08dc05900660cac03285830c3a140428382f31336227c19988dd0236061415f8914823715ec2c1861d0c0e046c14c8415048503ee019832d00b303ec4bd8033065615ec2c18171087a04c446a824b0ffa019412a8899082a0c4c1a7850112de019430e8607053201621a7c4150c3a181c230861d04f708ec3d2832681f705c403280fb0bba2b741ab803281f703ec019806515b20d3c2d18b2c81f7140c4ba850101f625ba0b8c50312ea14044b7803300ca05c407d821d95b20d5455e417180660cac2bd858303ce090c46a81318ff61ff4019832b0b0618744a382fb0b1a217a019c03312d903ee2a3897880b3366c4874033843a04c40b8803307c20e3a019c435071e10f409884290066019402c8add04f62ab4160802f054e03ec4804461853a0ca202cc435071e10f409884290066019430e86070a82016456e8aad058226241538901053a03ee539830701f510f62818507037a067a183c307008215ec2c1834119420c1a21ac1710d6d0f8612a8326871f05c403286b70ea10d3629284e6860f1874238414b80621fca04ec5830af61c9430d861d0a06141c2828cc905260914121834b013a052c0a28ea8859b15ec2ba85e4847700bc283850500ee031c011423985ce0c9210ec033043a05c411c82c1120108e6445850111fa140c29d42239116140447e80650a0e061415f88c8843b087401981711206140447e858b0c5a04c417e80650636232413182bb158a0b9c53e812b0599087601981711206140447e858b0c5a04c417e88dd04d237dc08b88f082e305c4160808482e304c40b8831d00ca15ec2808575158a08741118ad90bca178c214854b102a266c23a8a188447087418e81e7069201942bd85810b06088c52282450bbe150456583d3088a2b24211898108ea2742111c23b0ea1) (q (ReplayFast.packedGroup 6 0x21fa131c26312850f3627088ac87172494270892283ef07dc43a418d831a04dc1c543c596ba04d45dc41ef83de0efe28688b0877b361c1de400f801e3cb409443bd8f8627fa1dbc0db05310ec6186843e831b06345da43a387ce133a139c273023a0bd21c5c13916710dbe1ec836f071507760ed81dc812f0ef46e4403b874612d2004c2f91d8a18741398372800f06a428486db012e001c004803a872f122c27742dd8bfe0b720e6c11703990e3e33785b91a59073618282df1aca07343e085f10cf506f60e581bd1b250dd61f68374871b024404980171cd10c1e5b28b4b0a4e2db20a3c67d19ea121a090c0c7028e04820b9c173060d0e260b9858c870b05cc255437382e60e121aac17317b505d60b98174869f05cc35c434d82e6196a18bc17308d10c4e0b985f4861f05cc6e242ff82e60fc2169c17307dd0b460b98316804705cc011406782e6019a167c67302490b262da82b8857f05cc30c827304e2077c1c242bd89f218d4131879e8467003411942b98c9610ba137c64704dd075e07881d6852b03c414a429981e20a6214fc0f1053d0a6e078829a856303c416742af8c5632ba152c35f1c190a8e0788ed081ab0cb406a42058ae615dc22240b7892e36dc229859b07d616f4282850300163d441bb8445087602dc102829d84aa1492147c4971b6e072c229859b0b7a0fac669841701660ddc0058d2108b2097a146c4410872161a13ec0f1053909ee184886c8477002c51883f915e102a60548441051d08c608583d6844b02842e583411bcd02f608580bc84471d943918647057a0a94158854505a5087e1128221184908765c28b7f043e2e3a10dcbbb026a2d7a0fcc01b003e04a20f5c35f09a1075e18e8cbc839b1ccc6b286c50f8213342af867c834f119426640eb865a03aa074c1d501d1069609a8b56832b09346814191866208c20c5c33505820d820c0cb37025a2e7a0b9c309101905be17f81f88237010401e85850afa092a076c11d04e61e0a06bc0b1079e10c46c283ae819f009401a8d4c817b3a3c0788f2a817719bc3398324813f07f4702408b840e0ca2024c2f30251011e307861b094a0f3c5ca403b8dfe03b2005c00b0a2e002c28085051ea6011c01d809f008e01240d6808b01760b4401d40bb94aa04d451440498116011c01d8a6300921394144813715d5027e02485010a0e14cc1688ab88117011c01d8d5300930b4413b404780161404282811b0116002c224853f007602f401c82b9019e011c04f80bb00921d54096844901ae0424228817281af114452e40bb80720ae404f80490eaa02ea023c0470015033e045800b089214fc01d80bd00721404282802700921d5409a8d8b0177002c2248451146d027e0138029004a02ec510403985a200e2023c5010a0a362a01dc00b0116140428280cf013e00ec6c58a3e8077002c04580cf013e112429f85010a0a0e341e683f7082228d451c8a37145a00ec32e804714b228840138d7c808f28d401d8a390c1e186c2528a230906207402340cf8b0614042ba85030a0e069406781b7037206cc0d68aaf15222a7c0c08429172d033e0d285030a0e2b640d5819f1555027e005808b089214fc04f8b1b1626009400585010a0a0e341e683f7161600ec06b80ce813f002c0b78135025a295c53e80c7013d05be005813502de297c5ba8063133a04b4542417394ba2674541416f8cba021205ec0bd001505762ed8b248117002c2a5800b0a0214142ba808b0b02106c1c640bb944e354c516408b8016022c0ae80bb02de05c6543812b14c105be2bd857514c204dc57384fd0bcd022e0b7899d01160b2c045828b150e04bc573408b82e2057400580bb0af6187428085750a0e181c2f385330532022c00b809e82e3039c0b7c00b00c62dd20aec00b07b22e1c1164039807600e4553414b93be151c4ee413b801a247a099c0bf104904c61b9821282370fdc1c641058af615d42f340fb839a338a079c57b0aea178a070c5750af6178c2a085e881b3107c3e140d7877a1b3a05ec501079902ee280850507aa0e2205cc6d1017211fc2408a6c81732c142428a6e805b00fc066802c81571a1c26a40a38d0e135a04fcb7500c60382040c40d09b501660858f34801701640058b010d52183c29584d515f501b66b18cca80b32c0435b8afb02ee016452d806d146617040408a80813310341cd406d827201b2040c12f00db01b4571400b80162bea037c3db1e3501ae01e823a805f22b404389b0801700bc57c800b15fa016452d860f0c3614042838a5909aa29ac05c84a302ee00dc05d806f102e27b445687711a9a06940b78181152900be005805914b63cbc540812d09a61034519400b95fa016452d800b150200bc53580990de204b4097876314662b8c0408af9166213542cf801702ee1a1c7858750805f016452c8a5a80172bdc57e805914b600bc0638f2f15f201ac040876f0dae1b9c005803f04fa344452480690849002e02c8a5b018e183c30d8a6b094603bc40c8873005a08ec0058a32813302fc05d80ee81032bdc57e805914b60f1c03780bb00d60314535406f8962003425a406b95fa016452d802f0af61604281850508f202ec23f8a6b15ea00fc00a83b5013e344202cc059158e03ec03588f3026e13f4571402d8a0e141401681d680db1a1c580405991e6016409a8a330706) (ReplayFast.packedGroup 6 0x36f41d5817a8afb242c46380eb125515de6d8879d121515ce4e1850913d515c64ae84e112c115b616080ea846b190411a418d88d20d640c6440b8b7e14621e2c81b0a4d042e085840a85bf0b7c1e2456197f604b45b3455b977604ac5fa45518c9619244f7454f887e1a1c0c0454b884a04ac1ab453f9362113447644ad93d6192c25644418f8e1ddc36084408a77351c49244f9866220e434f44ad936622bc477846300aa1132224c64b1a8e04042ac87b51c4511066da89f6878b0b6446741399b761a1c09c83c482df05bc6444139827204dc59e4007971a316c5ee8c41000e308a0dac00b06ee06d2197c32f10960cb4424442f8aee15f42f343d787960f1c6494237888208da108c211073d0f3e2bc857f0bcd0d6e224835d085d0d5e1ab8be706b62f921abc35d1d590d4e1a98c7906ae315a1a9c35306b6318a183c9ed13ee0c1c4da43a3879e23ea185c9d313ca13844eb430788ca0e8a17fc51d137500064be89bd0002253211ac64513e902d605a839b1c0a103a0dfc137178905be09b8bc6804b0094183882882cb12b47854115837e0592004c0090c0e15d434a811502322b9a08ac0090c0e18742ba86950b062b9c15482f9046a0e240fb8b1e8013002408a816e8557119415589d28323192c326895c822b06440dd8599022a0df418487ab07ae188c33489d713a6247c4ee88a708ca0c2c27c85ed12a906460dd81d903a610dc0ef860b0222383c042837d06121eac19589d713a6247c4ee84650202138416187a70d3a15c43e389df1a3214fc1c7416f8322076421b862306fa0c243d589d71306274c48f8465066205ba0c8c1bb022a02141be80f1001a260c48f89dd0322229a12ec59101a500260048402846b13cc13884ee8013046429d823500120ef42778c9b09de0ef4339835d189a174412e822f02722daa004c53b03be08d4339852f001209c42794009801207dc14740098b3a19cc0ef80090f12047417f8179051e0c34110428f8d6e326a138c67303be167413880090292383a11ac53b046a1adc14742358ce613741de82350f010a3e14784ef1935151e61b814912ed14fe1f184ce8a770aa4201c6b7191102c60588402888b173c222452f8b3a34aa03ac52501220e6c03a844688eb263423a89608a532f2409a8b708a4f265c23a896c8a473cec03880cc8a43103c2f4450b8b42148a1c9c59b0b0a07a41c9841d08ae332a222c5d50b0d0a9615284451cb5096616082c31209095e2cd850a80cf095c12c80668a3f096c12e80668a2f0d141d940e9849e03a2286c15b05ce0552093c59b024d142e76485e88a1317bc33d87b50eea327c3a041a5834a2eca20dc57d0ae6135420d42bf810a00344d64249849204ac5e78bf116ee001c5f140bf817e03ba138c61d057d048608e827080ef01dc09040658af601921c7c503071d05ee2de817a82470ccc09143558cb20d52273c12d14750cbe199832f10ad139618e8124819b056c45e80cd0045137e042823306f912ae0a481eb83d612ac62540a58cde0c7c05244db8b0215ec22340a5814a04a226cc6731c91134603880dd063e04a2262c9bd136613844d844c3898613140978ba0898b04dc261cbb702562fca1f5cc0302562f12102c3eb040a105a25bc13516cd12be25789a0892f2dbc0968c0687c30f8424b8ba2896b04e409b8b3e896331cc1ab8c8c84e3047c1388022814b05dc052416582ca066a257c5a90402161a255c3571865125e09a8b4689230c34188888c87db0fb4393835b1865122e644812f180d1216602812d16d9089e1038b1c843f2f0c0958bfc843b087c10e822718911206732832688ff2eb40958bea88e3106426b446988d22ccc09c8ba888df31641af8c3e88d304d409b8b4e886310c45ad812d17e510c6097843088cf15d42c0841688c30b9c19340658b060192113c227182d113e32286470c86257a003c2a7000d11265a7835b169911161ac8c64887f36fc5d0812d167510d62a88a2102562892212c42506be0d745d7443182722d12217c35f16a5087e10f821c842f15d42c18216883f107c62e835d186108462b98210874f30e409c8137167508363388c2081c7042c071420385762542047c20d011d070e2178c6106a631520b1c3a70386080c0b18620885f0d5c1ad8c76841f002c1078a2b15622af40f78a8e884f1f9c042440b87a235c21edc3db08150e4e2bc83928847108c62a835d18590fc61f8835f06b22e0a212cba706b62ea2211c35b06be30ea20fc35f06b6310a205cc0d036631c21edc1b10372303a124c3db04910fc65e8835717a90fbe0e181c904f90fb6126835d0e4d0efe32c8cc883db07b41df41af835e03fa1c5c5070aea18741dc827c84430e2c49841b78d521ada0dac5750b0210620d6c1b5035a06dc0d48c1e835b06d460981ad186106d60d581b9036a30620c0c18102721e8a0c0cb430301001e110800687c304b40958b3e87bb27244bf88e301d6253a1edcb7308462f02124cbb316e62e8c5ce8249174907fe05a822e82ff195429541138d6a044a0b0c1ff02c205fa01dc0bf078e04cc006803a847b16042bd8444841307ec104823c81f7010c1e980fa87b310444b943d781e238520c9c16d03250f565de812b17ed0f361e688ae879f23b427088ee84cb054c0ab80a109dd098e132826284930a9c12441f783ee)))) (q (q (ReplayFast.packedGroup 6 0x1dd4011811705ba3732069c023022e0b7a02ac0090caa0aa40428625010e3ae476d832b00aa19ea043c085055201ce006802f831200ba02ac7bb0f6a330c02a80730b0a2442039c263044501564a18577119d00d60b38977023100be4e989d7028e2702011c8ef1b622582004c37d032600bc004831d16120214184830b13a6275c47285a30b6a1ce41368111186e229c4aa8311049e062a004c009005e06440c9826b0ce6008c02a8119006a05cc0f1853d0f060d941f1811100e6021c4f980f513f9021e2c98573089227142d980d3010901ce06c88ac806b00d4081807313fa23e423281d1049e09443e587c70e123464263855f03ea04b414140738b26388c2d187b480ab06444bb8547094e30dc1958111028a1a746de87c71a32015418a844080ab27cc4fe8187139900d645b88af111216d46a34023801200bc0c8819309ba0ef470b8dbd00e625dc0a28c36801300bc0c8819304d6002418e8b09004600d42568055115a26c425e88ec80ab12b42d184650e06015408882f905ea073c195869d0f8e346469988df11420c440af40558f2e09b436285670b6a1f3444488df0d3a0c441ac8ca6806b0f3426283a300aa1132011c31d010a1664584826b0ce605dc0ef8977094e30dc168832b0222047408f816b02f20dfc01a869d0f961f1c3c38d611a320c1c0438797104626cc477896100460984372854513f20dac1b8838e810f27ac67e89b0806b0ef41d183730b6a206415c88228013064c017819104d6135c004811902361e0c08884b3006a021c4f988ad13d635047494087868203642cf85670b66021c08084490e0626ec0ca89cc810f26cc043858d16c1036645b8449115d00d625c8193005e135c004826b0322046408d8783096604446c183bd01b20f342628d0301423a4c043824d0f7a1efc5b48b2f16de1c2437a80350bc217740f8813d096e123c01481b302d1046e03984ad0206168c17f87b50ab216d471188f8820727cc45682b711d901ce6c183cd056e0e8a004c977186e0c6c19583410222002440c882305921f82017c1930ce600bc039817303c60d0429e836507c6046c1de8385022203b407a830913a503d623284cf0d8a1f346878395129d03b618489d680e7064c039802f01da07940818221010a0c24112891f01ea2392112c8ad111e2224325830d066e09443e487cf0eca1b1c161851b06c215141268126844332541108229062208944914229992a0c3411288ed049e0ec44ae4225992a1da42d1826d0ade157c1f48703052e238a110c8ad058a2292081c92511de164445740ed8ce605dc18f81df010a0c241b2891f05960c2c27787e7061a316a017c0730b32064c3398103045205cc2df8e990b3208841a0817308b2046c07681e30ce609c41428923005e0c3413f84ef1a0608941b9824d033208d2142c59902e611641f1864b08ca1da42cb84c70ace16cc38186c50f9a0e5444b8311050a340c1268ca712990a1627789a9010e09fa138c59904420d040b98459023603b40f18673124a22bc4d9830d010e09fc2778d03044a0dcc126819904e109fe5b88b6b0d0e2d72110c34102e6116408d80ed03c619cc1de82211a0608941b9824d033209c4270823592ba08d44f7427192c227e411ac5ad076108a60f2822882bf16d419b869f0f961f1c3848d1902be1e5c23287691a66157c14b88a0845312b411488ad136223b429f81d10b2a0f9c2da83370e160a142fd42298c96119411487c71a3234cc48b88a111be1c4c15d894c84530e5412888ce83cb08841e685910745040e039859903260c7c0f28341020507960f2830d1246245c46389250b6a14720f2c19300e602140ef831f0fce0b2c0bb85990ce6079429783e307e624cc0b5837f046a316c60d828d04e22e2440c88230fc208a43b44235846a08841d1862b04a21f2438d827f0ae107961de84ef0fce316a0afc53f115901ce0c9815f065201cc0f2828182e603b41a0853d1e12046c16941e580e6057c0f2828f13e624bc47c864b05021c4a147c1e502ce3a4c3da87750b42168c49189eb11da18c4689812d098101ce0af819303ca0ca40b384d7051e0d040398b5b010e201c004428f82be07940b3828f13e6360c47c85b50b3d0a3e0b385a485030aec4b5415f851e16740c981df02ce19a4339815f070e27cc49788f91b0627f432584630b6a0cdc23287c70ed20a041f189cd0a5e14044b582bd140d057e2ce81df0ce605cc07683410b7e095422582530e4a0b4c0af82130d6e14821c3c5510a7627ac4768777070d14ee32585a30f6a19f471785590a7515461de82210746336c318855118010a3e0c98167051e16944f988f913fa192c2da82fe8b4b16942d487b4851f135c3d883bd09de0a3a2d4cc9f0eea16a42d189eb136223b423185f71a6516a611083a30c62064460045a59cda38bc48b45a38c96327c34c85b511de11942cb42838b461ed474988f9050627f22d1c64b193e040475586988b4313741de84d50f01079645b88af115a0794447459f8c961a6417f87c713fa1b04749405580aa09420cac195194d164607a808483cb18c40f2458d866a258217fc4e11a8e0bfa0c9c1930b170c244c1419386fa0c244e989d706160c0c0c940e991ca277c4aa80e9114d162647289ad089a229a2c2c577118d15fe47788ed11c6045c0c343ab8b36) (q (ReplayFast.packedGroup 6 0xbc4189409b86a2068c28384448043166c21783cf0bce069c108838f0b7e3c3468281a300420682024c59b081a0f3c2f385bf0b721adc20886871bca0a840b98f30800f001c02486c30a9e1352024c007000a046400486b70b3619bc340854f1d1e0394073801d00c23bdc2df85e7008e339c32c819e800f046435b8687004e103408c859b0bce1adc34385bf024e146400285b902a6068c7628348800b001c09c8141000a1b0c08c809b0d6d00162068007027204fc1e78071082205040a1800901f2046423c86b705961a1c0d6812900923c240668375000a070c04683528273001c36181190d6e1a1c0df40278d8606fa003c007004e04442cd85bf0bce0ffc206812702321adc33786870d0210b4140881302be2e4c610863f013a0b2c06a402782321adc2cd80070b7e179c2068026800f056c00381270272115c65183ff02321adc337868706920b2c1778f1d0889056e003840d027205240c64139800e1034089c1190d6e009e343854f149a044a003c009195a009c2cd85e7024e046400381a709761284747841b0d0e04e46ee846903060d7406a40078012009c1e78127023211e428c815b039a1a1c0dd82cb035a0754003818318ba06545eb41d5861a04ea0e6c1190d6d063626a881301371a1c0c64027839a0524004811908f21adc3438813059606b4013841f01360fc20e6c127023207340a98519039e01ce072807301cd073e2a786b6839b0f3c08c86b70d0e06ec0dfc2cb0a9506ee18c8348836719cc047c08f0e8506be12082530a49023e5bd808e834f166c2178418824304841a641938c061824251414787ae0f2464b411b8236051c4904103866a040c16188d0832319244b8409d810e262404e813c8307064c04340498c3e11ac02440ff97ee04b45b0408d810a0034405880f01fd005e07280e7003e007400b806300c2016c0468ccb037607640c1819083331a0c0528322832b009c04dc037084610941e4809a832704f42718988827b04f412c820283233a8c308418f82b6056407c8d8e804f009c212418b83f23afc1a480cc830f0f1c0d7417f92aa0cd44f2405586620152089c11306ad029e72780a705ed046635a84d50012014c165832502fe04642138c5882ff0c3404282c318b105f60df8c8682f3021400688e482e701740d0413b827602120b6c695074e182c024c071009105a62818c2081ff0f1c07f40d181ce039474780d082bf0c0c24841478582241a09ec2591235027e059809f1d8d048e20084ae82370aec161895682330c0c18a8912822b040435b8db6822704b41ad4103866e0cd4462410188a60b8c2de81df1a420e240da820705c103d620481490a6903b60a482a481d7093415240e997d204b45a840d9976204d45aa40d588422d4a069c813074d01d62de85251b7a01d2050c64d056d021e04389090582249a04ec56302f9021e161896281073c8c0f54073802e1e4a011c32d0045015619b809c80471894011403582da086427c402384d2008c19e402f8b8a06642a140238eae117423e872104dd0026004802f00460d142dd86b502fe1ac477f8409010a1374276800d00aa3474088895513ae0aac4ef891f0cd6132427d803480ab00344aa89d71382277c4728189114e19ac1f48122806b0abc3bc4023805e002435a8599004613b41b48dff1d6a0214301800d0d1e0bf44c180d30e5e1ccc362803500aa11944ae82c101d5015608b866d001a13342b4895505820abc2be811301d100d64fc89610ada23ba011c58b010a00344e98009005e021400680350d6a008c75a84dd13ae119408b84c90efe359406a89548047113c18180d300461ccc36280f5090e0b041ee40358d6a05fc6ff832b068e021426e800d0606034c39986c50afe07544eb82ab1382045c66f402f805e021400689e2805f00240178613006a0bf415483451c1e046201ac085001a274c0178009010a189401a807309da0d1479b867b0f821b1c3da87750f7a1c243dd80550b7603b4232808709f6020c6a180a11a0604442f081a707c6111a041c465010a003430786670b76020c15780d90756162206cc1df12ee348414882b3122d020e04286250b76233c06c889709821134041894d0876333c0bd40d98c1e077c690829105662532043c4ed068a183c2dd808711ea350c69f8111175626da043c08512ce0b041998e27116625dc69082cb09ae3192011c9f912c2271401188ef073216bc0c787b90e6100d604286250cf61ed4661803509720024042800d0c4a19ec3da8073130613b43ba8cc301a6028469f834709ae35dc1938c8718f6321423d832d12c20e444a64035931627ac06a895c805f00240438345006a00240438085001a3be401740878012015415480850c4a113c0438eb91db60cac0808e7d0f7a1eec3da8d610e461d9406c8ee71322250c46c8663031e16c415a84830a5901ce03980848203262c4f581cd11d903ae4c589ef01d623b202ac085001a278c0048085001a195402a83451df204044bb8119005d0406004865500aa3be4042800d02ce00ba07ac95d090e253a02ac0850c4a0aa433d8009010a1954154805500e63ae41958edb01e2189428185bb0ce21eec3da87c10eca1b1c06c898b1dce250c46c864506c2389c330824d113615142ce839f024e0ff46768c2108aa135c2158537022a08bc60440d99986) (ReplayFast.packedGroup 6 0x4740138f090b720d52024c1371765010626a82ac803f00dc002801f047207aa01dcf3b1b6e102c290401f806e0ca42ce8009064a0bf400285310076007c1f082ad010217a42de80071b85007e00280090d86055c28683410082125c0688e8f0cb2128406b801f09ad01062ae8f3a8077002417e800509d2001c5f8812d16ae31cc04084bf000a31b45f8800908f21b0c5ec8e8f007631ba01bc00507d9009625a821a803f007c010c5791b41007e2f5859d0262095a00ec47f0492087a002c2cb003e00840028085001a204c08d80d8800b008400e80050166007c4b9839d040e07f408c88130d6e19bc0bb8365024d008608c86b70d0e00940108813003d009600f80050bae174408c839d0d6e19bc0bb8048803f00940388025003a001408c801f0d860fac2618a75044e081c3c08182804b009408c81cf003a001408c8009003e00fc07b804102b200dc2928f3b0a3e0e840bd40418232001401285d70ba2010433980491b3239ea024c0b300b5010601280050bae174408c834904aa0c8c7858e7b0d6e19bc790401f9976055c00f8154804b001400e86c31976055c08c83490012055401e8e8f0d6e1a1c06686130149007e01b85251e7604041a4401d859600740208009003e009406c811109d200142ee8119009212341cb80cb004d012600e80410012007c01280d9074e050c08884e9000a046408780bb0bba174435b8683004e140c32c8367037a38940658e3500ce37cc24940419026007e012801d087e009400e801f001213a400281190d8610c40a986b700f202ec2eb85d10d06010419182fb0c261874673404184aa05dc03d40258596007400f800909d200142eb85dd0ba2046435b866f0d0e1a0401281111026010401385030cb238940658c2107520482012c1190d6e00742a786c30012046400286b70d0e007c2748153015e029c26f401d85960094002800909d200dc00f85d70bba04640e6804902220e7427e81fd1aee096c409816d003a066c6568027022501260e6866f004a001400484e9006e007c2eb85d102a61b0c2618171045500de14e8518804b00142e881190d6e19bc3438025013e05dc04d839d1cf5009633780b3163a05dc117401f859600142f08151003e053c0a4832b001213a426e85dd023211e40458c09086210fc05d81b70d06021c4c4813d07d201242b08d390f8e346469884cb08b6030c07786ed004a3a3c0a34025981200dc2188e85004a058c1ed8b49019e2de2012cc090cb2126466380251a9a06e4242408b81161a1c0db408b803e05240db866f0d02022c0c082c719cd022e00f8149000a0604309808b1c9e029617c81df188a039a045c11909bd007e00285d70bc2174400f808b017608ac113800b06ee119a045c01f0292001408c84c3036e026c12a81d30691007e002801f0d0e022a00fc005016605242eb85d1023206dc337801f1c9e15ac02dc09f1735007e33785d7069209540b2815f006229fc1198309104d005e0268316800b02f4052805b002e07342cc866f000a046400481450282007c341850d06460d240bb85bf06f6076c61083bf0425029600b800500e30b2c2138c0880b7035400b82cb000a03a4604808701d60b2c604800909d204f408c80b51311007e0698430802f073400281190012005c341801f00b6038c0728071064614941758d75010a0df41848641023623946a288a680e301c43378177014a0c7c10086591d7e07e46c7818f0a4603e40568365194616fc0d7840f0382143a072c0710cde05141738ebf064606640c581770cb216fc1bd819f038201741cf812312e5038e165842714e9016e00b81cd00b61b0c00f81cd000a04640aa852503a6137a00fc01f01ab052405ec0050271007e00f800909d213740028119017902d626e80b4817b0b2c53a8139027a262404380b5865634e43e38d190c02046a00fc017039a007c02dc0df018e016c268401f8012073400b80050232007c36184e90d0619bc0a985251e7614640bb8201041616fc0d78413081e02d200fc4e902a2007c04dc0e701ca016c29c401f8d861a0c2cc866f03a605dc100820b069216fc1bd844b1e42007c05e809b016b02d428740bd880a0db205ace1b01ce339c03183ac803f12340714017839a166400280090d2a180c00b80d10596035200bc005039a0b2c00484e9002e03b426140178b321a5430486070c0619bc36180e701ca02f400b806300c2007c25285cf0bb602d404d83af03ba32b209cc2cb0549049e165817d0306044e5d8813718b10356212813708dd033625181930c3e0d3a04dc5cf008e103c0ff408f8b9e02d2024cb41025a2f32020cb3501a9009e4c4809d0c8219340c84007810e262409e850910a5001626981191b320014003881300430b2c09d830902360c3406a4005823236642038007000a17342cd811900121adc3378681004203740d984de804310442cd805f00ba012c1168ec7004219640668c20800f044c0e68687004e073434381190136073434086870cde104420380050b9a166c08c8007001100860b08ebc800f001c0aa81570a4a023c1a4400789d214640a983490ad606cc76285871e42332c28582ed00be017402581750aad001608c8005000e012435b868700420ffc08c86b70d0e00242cd804101370a0426f40418b9e1a043378041013619641c78169019b))) (q (q (ReplayFast.packedGroup 6 0x79c014401780c6000c2a686b70d0e0c740bb80310af6160c00b801d0032011c01080298486009e02a8af2804318742818507033e068c664806104ca267413e401d8006018c2a686b7063a005c2bd85830a06141c0a88349048a067c71680470011005e1a58016803315ec2c18019048e006e02a83a48033002c1bb85810aea1494219841d0161005e61e83a4800f0d8c2f440038042000c3378d78800700840318003000e005c01e801900361a8c35486b501e20c9c240826b0625006e00c8021002e1494003800305fa018c26e86b70d0e0c74342854f0516302423b801d09d200ec2e880790b0e0f8c00d401d88ee13d429280268033000c055800300321aa401080170a4a001c031843f051600740a684ed0d6a120403c8066803b018c0018019000e008400b8525087e0a1c14586a9003a1a1429284f1004f10e411b803a803b1494193848108da15e4054803a803300242794017800e000c010806301e2006400e826b063a01f42448493036e1adc04a8e650d4607a418984d5002e0144027804b009a155421f401d8006008401783268037021423a85271dce0b0408b894f0b6600d200cc007000600840318019063a06dc35b86a309aa0a5418e8e650af209ac35b846d012a16ec078801b011e059474c85e707260dbc1dd819d043a05e200dc0f1087e0a2c00d8f2a8033002400c401b988a00ea00cc00300420c9c35a84f2800f000c03180f1000e0c74342802709bd001e00380030d6e13ac13d400780c6021c0048021064e018c00186b70d4639cc14a40038042018c03d827b00060544292808b0766125c03f84d5063a0202001c27b00c6000c0a7808b00fa0ecc26f400380c6000c18e807304f5000e13d808b09d611e4001800700f6008403180f1064e1354020826b006e0a2c1498c0717c231cc6088c99092602fc01481b1012e324200bc4a5002e3caa003c27b00ea01ec13d81530042018c04584e900b2001c1c68082800f0c7415683e10d160244113809307363a6400d801900be01744608cef0692001c00e405989ae0162045c00904f5020e269849680ff2fe40968b6280fb126c24a829480b30164156407b8042018c03d828b018e020c0a4807f063a022c345807d133a0fec0f5408b81e21442041c06309ca01fe26a802108c2018c03d828b096101ee031807b00fe020c2758125063a1352041c0630106021e18e80090249020e03d8021064e135c00482eb0f2101fe031807f063a137a040c3c5010901fe26a807b80e2008423984fd01ba23040f540718292387a033c1530a4a00ea01bc06301e208c401b8489021608142774059871a125a01bc48900b1008601b8063064200840db8067040e01c414582a480e3018c19080210d6e16ec2ce80f106361a8c1068067040e2a240db835907a9019e031832100421adc2dd859d01e20c6c351820d036e10fc149806704260954038807589d60022038c32f01fd019e031832100421adc07886a30b76167418d820d087e0a2c0db81fb007703ac0744021806e018c010820700760a2c3b0403b8042081c156803b02920c0201dc06300ce0ab2010c021006f018c19084d48043018c18d802108e6125c06386710b76167403e402180c60c8401084d5092d0086031832109aa018c01081fb04aa1674190831b05fa11cc7918037029212c201bc473018e1374167807f006e08fa010c03b00e2167403183210636125c1f082930426076c01081e109ae36dc1c0834914b2054a01dc07100c60c8401d849680e3018c19084d500c6019c0a4808308e5019e18d812480c7001413d4049948204b4545403b89ea36dc26b40378ba63acc042884d10ca21f443f85b504b900be35a84de804f1a8c353820c804b32741d7401f80c6155a002c2cb0009001e2e283ae800b00140128007003e00dc409807500cd00960028009004a0ecc003801f004e204c017839d03d5009e00f81570d86009a012c005001214c401b8813028a050400f800509be14340124037804e0014003809b006d00be29481830349009e00284271b85001e00381770b4e007c33780050012009c28b831f03be1a4c18c84d306ca009601283ed03060122013c009000a14c426f4025884e31d200fc01f001213a427580070cde001403980f500e201ec0888149023e204c024802508e62efc01d8989004e0ba43448337066a18fc32085030926040c26c87f9005e0c5a03dc005000e007c03980f5006e01c604d807080e7002427584de803f007c00281eb029200de2138036807702740d2403797e204b45ab401f800a12ac0028007003e03d404d847f06be370a00fc0050956001401b83230402001c0bb85a7001213a4275866f003e053c0f5401f8076054c1a485bf07ca148416d875e800f001c361801f000a01c6213804880cf109c0d2405b8aca0bca003c05b001200142988007003e012403383250652081c23985290306045426b40678012001423c80250166059c012816f1776156c5ef879b12e60f641c186ed07ee320464187530782114202dc0070012007c02d80bb064a0ca428682551d1e0344250860f041201ca02dc00502ce109c62f40498092370c0d284fd18bd001e26a8009000a14c4274806700b60bf40038c7280b70024002853109d2007c63980071122122c12a805a80cf0c94172840280b713a40888149023e) (ReplayFast.packedGroup 6 0x214006800313c6002c28089dd06f22c5c58380450c4e35bc4eb400f964a000e00a81770006006402580131996003a00ac003002a0066021803f0c1e186c13382d70172206200ac003002600cc0cb800f80060134025804f00a2160c30e8001001e0b1a001c01509aa05dc20a802500420064001860f0c3a009c14c80d10136002401d849d03ed009e00a8d4b0031009600a8019007a0084012808501562e42010c025002a000c307857b0b02186c2ee85df0a821aac1e9849f088600ba00ac4d500521a1c0bb8027013200540104029802a0b32013c0150209009600c80030c1e186c25c8f1b07a2296425440158032016c00c84d50aea181c030868f0bb61404001860f093a05dc28380db09fe002c015857b0b02186c042800d004a009c07d8039093e110c00483bd002a2aec5888b19152e02e40c340258a923c72010c0190052160c2ba82150a0200c200cc021172600b40128003004200dc3438018806f00dc307857b00aa118435986b7003100de00583770c1e15ec2c0861b0a06154c2ef8541036a0f4c042800d13be0afc24f844308be274c1cc89c0804b00b401285e1003100960bb8025004300b428085070a66008430e829f059609e409d4021805a02cc28085070a66000c307857b0c3a15d410380990a4a136c01085e30d0e1adc194832704fa394c1fa40218c1e186c2a9833b093e022a00fc00910d9000e024801f0002187403180210532000c20a40218092007c2f0805d1aa6012400080210082026401b404180ba354c00082170a2a0102019c0010042011c07981b70065011e02e8001003e18743038d53008d012602c8177003e105400080630c3a012414c405980c60174000801f0c3a1404283860700b20b1c29980470531017600f80010c3a14042838063172614cc14f405580160ddc2c1861d065212041f780550715008600f85dd0aea181c000868f09a9007e26a802d003e00840bb805d01323c742808d530061017600f8104804315ec2ba86870bc9007e01684d500ba15d4303868f0a06140402f8065004e008400f80de80bf00b426a805d00be0b1a032c1091da5017e2ba86070d1e05dc28085030136009c0848f2500be01b202dc3df1e35016628a8024805b1354030857502ee15ec28080590bce00b402d406189aa0176343854c805b18742808507005a061202dc099006101660bb8f1d0c3a140428380db053e152202ac1c90c1e186c30e86150c0e2274044830e805b00b414d40498c0e011e0e48ea080832bb40978a8a807b0724668403b95d2002c2808b29147a07bc54b4037801614045768b2d148207bc54d40218c3a01840104035835606a45574031841e0d740058501145e2a4c0f68aea805f0ef4595402d80160ddc2ba8507038a0ee2014cd531e39009e30e85010a0e05dc34383b68043071c14c80de801f003c02d8db8803705dc0494017810a00340a540078b323bba001c0f10bc239ac26a40018002000c30e8063000e10a452c83ef113a09f2003c021000605dc000857b0aea001c00d8687013217a2003c0030002018c01081770af6187428085750a0e005c34380070bca036c52c827c8043000c00084d5003b005c00dc02d14b205c200bca5910550006001860f00c603c400080170516006c0bb86b501fa14ac03884350132236c070401b80c6005c14580010006160c00d81c9003a0084012820709fa02cc193825f06861202010c003003a183c2f08d9500e210d41038098803b20ac27e81708037005c001857b0a0215d4281801b1d36179a00dc003002e001c0db80630516160c30e801b06360bec4d084d51055006e0018017000e018c14582890002160c2ba83270426006c20680a2803705c403a8124800f15ec2ba80070bc9005e00080030b06187403180170d6a06dc00e842904fa006c18d82fb00d60194622899c8037018c001861d003a10a413e8001002e1ad40db843d0bba178400583770b0215d4193820704aa1064051800b06ee09dc394802b0a06141400d8077018e290c35f86d7004213b427583b502522c1c5878a4b00d23c62010c32f15e5007600080170d6a135400b80010d6a06dc15240178002000c307857b0b02186c2ba8d95002e00842f180e10aa6072c1e984a5001200740bb8089078613c200ec0030af615d42f180e100be072c000801d004a081c27e83271a3a097a012c00b06ee16042ba84708043018c001861d002e10a413e85df00de2e44042401d964a000a00bc54d00050006001800b06ee16042ba8063002e000414580190d6e17843438417044e20aa00cca65025604d454584fd148100060018017085200c400583770af616042c1861d0aea018c13e843d00321adc2f0831d0d0e105c1138001003601ac0a4824b004d006e2738a8680030d2c0428c3d0476000200cc0630006005c214861d04fa183c2bd861b0aea00642f180e10aa60f4c252800909ee08f405b8f3b00d6012200cc003002e10f421485df00160ddc2808a7315ba2ab42c782a712c9005e001800b06ee15ec2c085010aea140c031854d0d6e05dc3438017051620ac00c850f082e3c9402f80928033183c2c0861b0aea140c282839b08a6009427784a5021a0ce200bc0630006153435b8687063a00c42bd8583002e143c00c81e7003a090c00d401d8af6160c0a880c0803300c42bd85830696)) (q (ReplayFast.packedGroup 4 0x2c0ba865902220ac4006837f08b6348c26783e91381002e001800111ca001c4c18955067e16d432686a10f96358467889df00161cac45384a7002d000e003898310da0024002800f13c609ac18e89d709c6270400188a709ba000447285b5049e0c4400982a305320ac40eb8273018a00440e48df080270004472824f03a225540c4816b06fe07cc691870313be367400540038ce6077c21b800309a5003e43680071306255432680050002239400788a7094e27743168c00801f000447280a112a9000600a8007130609ac00789e51baa00047298657003d003e0038983001e1a5c35b84d510da0d040bf8c8c801f001c4c1831d161209ea003c007060a02140c48da90f6a330c3dd87650e4618944aa826900460cf4196805704de0b641e58132800f278c009891f01e2003c4f280070d6a0004774801e801f003c0424015800a21b2009c86d04ea0012007c2d50465000e0018364801b000c14a400b86660322001c003001638b4289800d1641002e2818501002e002a006c5030a02005a005c00b00062c82005c00300160ddc006815d08cd003600685db001d003600182bf0a0614040058505162e2c3c1fc8a3b002600347a883d3020e11e42a08f25155200d4046401389fe006a006c003010a0034307861b0026274c00e84a48027) (ReplayFast.packedGroup 1 0xc240038983000227944368053001100064368005000e260c13580f1000621b400088e50b6a2044004800f13c6255418e864d067e1a844eb87c71a32))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25769 : (runProg 6 (evenMask 217) (s25769,get4 s25769 0) p25769).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h14 h16 h32 h46 h64 h78 h91 h96 h106 h109 h112 h120 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u15 := (R u32 (R u16 (R u14 Z761 14) 16) 32)
  have u12 := (R u32 (R u16 (R u14 Z770 14) 16) 32)
  have u8 := (R u32 (R u16 (R u14 Z772 14) 16) 32)
  have u48 := (R u32 (R u16 (R u14 Z774 14) 16) 32)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s25769 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4394 u48 48) u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1110,(R (R Z5825 u109 109) u124 124),Z1110,Z1110⟩,⟨Z1954,(R Z7391 u64 64),Z1954,Z1954⟩,(R u57 Z2929 57)⟩,⟨⟨Z225,(R Z5046 u15 15),Z225,Z225⟩,⟨Z1311,Z6262,Z1311,Z1311⟩,⟨Z2196,(R Z7747 u64 64),Z2196,Z2196⟩,Z3196⟩,⟨⟨(R Z545 u91 91),(R Z5311 u124 124),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u32 Z1502 32),(R Z6626 u64 64),(R u32 Z1502 32),(R u32 Z1502 32)⟩,(R u121 (R u117 Z2538 117) 121),Z3505⟩,⟨⟨Z913,Z5541,Z913,Z913⟩,⟨Z1736,(R Z6970 u64 64),Z1736,Z1736⟩,(R u117 Z2747 117),Z3756⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4623 u48 48) u109 109) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1135,Z5958,Z1135,Z1135⟩,⟨Z1982,Z7592,Z1982,Z1982⟩,(R u121 Z2945 121)⟩,⟨⟨Z327,(R (R Z5131 u48 48) u112 112),Z327,Z327⟩,⟨Z1340,Z6410,Z1340,Z1340⟩,Z2237,Z3237⟩,⟨⟨(R Z646 u78 78),(R (R Z5379 u106 106) u124 124),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1544,(R Z6694 u46 46),Z1544,Z1544⟩,Z2610,Z3574⟩,⟨⟨(R Z968 u91 91),(R Z5584 u124 124),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1796,(R Z7064 u46 46),Z1796,Z1796⟩,(R u117 Z2785 117),Z3837⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4708,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1176,(R Z6026 u64 64),Z1176,Z1176⟩,⟨Z2023,Z7649,Z2023,Z2023⟩,(R u57 Z3000 57)⟩,⟨⟨(R u1 Z402 1),(R Z5190 u124 124),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u32 Z1401 32),Z6493,(R u32 Z1401 32),(R u32 Z1401 32)⟩,(R (R Z2293 u112 112) u124 124),Z3331⟩,⟨⟨Z743,(R (R Z5423 u91 91) u109 109),Z743,Z743⟩,⟨Z1593,(R Z6760 u46 46),Z1593,Z1593⟩,Z2663,Z3619⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z5710 u48 48) u106 106) u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1831 4),(R Z7157 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2843 117),Z3879⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z4972 u15 15) u48 48) u112 112),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1235,(R Z6154 u46 46),Z1235,Z1235⟩,⟨(R u57 Z2091 57),Z7699,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R Z3074 u64 64)⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z5258 u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1472,Z6534,Z1472,Z1472⟩,Z2413,Z3413⟩,⟨⟨(R u65 Z843 65),(R (R (R (R Z5481 u48 48) u91 91) u109 109) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z6852 u46 46),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,(R u53 Z2725 53),Z3692⟩,⟨⟨(R u117 Z1059 117),(R (R (R (R Z5771 u48 48) u106 106) u112 112) u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1865,(R (R Z7289 u46 46) u64 64),Z1865,Z1865⟩,(R u120 Z2905 120),(R (R Z4228 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4528 u48 48) u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1117,(R (R Z5842 u48 48) u112 112),Z1117,Z1117⟩,⟨Z1961,Z7502,Z1961,Z1961⟩,(R u121 Z2933 121)⟩,⟨⟨Z264,(R (R Z5066 u48 48) u112 112),Z264,Z264⟩,⟨Z1325,Z6286,Z1325,Z1325⟩,⟨Z2216,(R (R Z7765 u46 46) u64 64),Z2216,Z2216⟩,Z3203⟩,⟨⟨(R u68 Z586 68),(R (R Z5319 u91 91) u109 109),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u14 Z1510 14),Z6642,(R u14 Z1510 14),(R u14 Z1510 14)⟩,Z2560,Z3531⟩,⟨⟨Z926,(R Z5550 u106 106),Z926,Z926⟩,⟨Z1761,Z6982,Z1761,Z1761⟩,Z2753,Z3782⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4653 u48 48) u112 112),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1148,Z5978,Z1148,Z1148⟩,⟨Z2000,Z7633,Z2000,Z2000⟩,(R u57 Z2949 57)⟩,⟨⟨Z332,(R Z5155 u106 106),Z332,Z332⟩,⟨Z1352,(R Z6434 u46 46),Z1352,Z1352⟩,Z2241,Z3247⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z5397 u48 48) u112 112),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R (R Z1552 u78 78) u96 96),Z6702,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,Z2634,Z3585⟩,⟨⟨(R u4 Z976 4),(R (R Z5656 u48 48) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1805,Z7108,Z1805,Z1805⟩,(R u117 Z2789 117),Z3859⟩⟩,⟨⟨⟨(R (R (R u4 Z158 4) u8 8) u12 12),(R (R Z4922 u15 15) u91 91),(R (R (R u4 Z158 4) u8 8) u12 12),(R (R (R u4 Z158 4) u8 8) u12 12)⟩,⟨Z1180,Z6070,Z1180,Z1180⟩,⟨Z2028,(R Z7656 u46 46),Z2028,Z2028⟩,(R u57 Z3010 57)⟩,⟨⟨(R u65 Z421 65),Z5207,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1441 u91 91) u96 96),Z6506,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,(R Z2318 u46 46),Z3341⟩,⟨⟨Z747,(R (R Z5444 u91 91) u106 106),Z747,Z747⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z6802 u46 46),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,Z2674,Z3633⟩,⟨⟨(R u68 Z1013 68),(R (R Z5733 u48 48) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1837 4),(R Z7171 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2847 117),Z3883⟩⟩,⟨⟨⟨Z175,(R (R (R Z5005 u15 15) u48 48) u112 112),Z175,Z175⟩,⟨(R u57 Z1248 57),Z6194,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2123 121),(R Z7708 u46 46),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z493,(R Z5275 u106 106),Z493,Z493⟩,⟨Z1479,Z6558,Z1479,Z1479⟩,Z2445,Z3424⟩,⟨⟨(R u65 Z854 65),(R (R (R (R Z5491 u48 48) u91 91) u112 112) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1680,(R Z6874 u46 46),Z1680,Z1680⟩,(R u53 Z2731 53),Z3708⟩,⟨⟨(R u117 Z1069 117),(R Z5782 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1885 53),(R Z7339 u46 46),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u120 Z2909 120),(R (R Z4285 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4564 u48 48) u106 106) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1124,(R (R (R Z5850 u48 48) u112 112) u124 124),Z1124,Z1124⟩,⟨Z1968,(R (R Z7563 u46 46) u64 64),Z1968,Z1968⟩,(R u121 Z2937 121)⟩,⟨⟨(R Z279 u78 78),Z5086,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1330,Z6358,Z1330,Z1330⟩,⟨Z2224,(R (R Z7829 u46 46) u64 64),Z2224,Z2224⟩,Z3207⟩,⟨⟨Z599,(R (R Z5333 u48 48) u112 112),Z599,Z599⟩,⟨(R u32 (R u14 Z1514 14) 32),Z6662,(R u32 (R u14 Z1514 14) 32),(R u32 (R u14 Z1514 14) 32)⟩,Z2582,Z3539⟩,⟨⟨Z938,(R (R Z5567 u48 48) u112 112),Z938,Z938⟩,⟨Z1765,(R Z7008 u64 64),Z1765,Z1765⟩,(R u53 Z2761 53),Z3801⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z4663 u48 48) u112 112) u124 124),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1154,Z5994,Z1154,Z1154⟩,⟨Z2010,Z7641,Z2010,Z2010⟩,(R u57 Z2953 57)⟩,⟨⟨(R u68 Z367 68),(R (R Z5172 u48 48) u112 112),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1363,Z6454,Z1363,Z1363⟩,(R (R Z2264 u12 12) u48 48),Z3261⟩,⟨⟨(R u14 Z657 14),(R (R Z5402 u48 48) u112 112),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u32 Z1557 32),Z6732,(R u32 Z1557 32),(R u32 Z1557 32)⟩,Z2647,Z3594⟩,⟨⟨(R u4 Z984 4),(R (R Z5673 u48 48) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1815,(R Z7124 u46 46),Z1815,Z1815⟩,(R u53 Z2819 53),Z3866⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z4945 u15 15) u48 48) u112 112),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u32 Z1187 32),Z6106,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R (R (R Z2056 u8 8) u48 48) u56 56),(R (R Z7684 u46 46) u64 64),(R (R (R Z2056 u8 8) u48 48) u56 56),(R (R (R Z2056 u8 8) u48 48) u56 56)⟩,(R u57 Z3014 57)⟩,⟨⟨(R u65 Z428 65),(R (R Z5219 u91 91) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z6517 u46 46),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,(R (R (R Z2395 u106 106) u109 109) u112 112),Z3355⟩,⟨⟨Z751,(R (R Z5461 u91 91) u124 124),Z751,Z751⟩,⟨(R u32 Z1608 32),(R Z6825 u46 46),(R u32 Z1608 32),(R u32 Z1608 32)⟩,(R u120 Z2693 120),Z3645⟩,⟨⟨(R u53 Z1027 53),(R Z5751 u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1853 68),Z7227,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u120 Z2894 120),(R (R (R Z4096 u15 15) u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5019 u15 15) u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1279 121),Z6222,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2151,(R Z7728 u46 46),Z2151,Z2151⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R Z517 u12 12),(R Z5291 u109 109),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1490,Z6578,Z1490,Z1490⟩,(R (R Z2449 u109 109) u112 112),Z3430⟩,⟨⟨Z882,(R (R Z5500 u91 91) u124 124),Z882,Z882⟩,⟨(R u65 Z1698 65),(R Z6882 u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u53 Z2736 53),Z3729⟩,⟨⟨Z1097,(R (R (R Z5799 u48 48) u112 112) u124 124),Z1097,Z1097⟩,⟨(R u117 Z1909 117),(R Z7352 u64 64),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z2917 57),(R Z4303 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4596 u48 48) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1128,(R Z5861 u124 124),Z1128,Z1128⟩,⟨Z1973,Z7576,Z1973,Z1973⟩,(R u121 Z2941 121)⟩,⟨⟨(R (R Z303 u8 8) u15 15),(R Z5101 u91 91),(R (R Z303 u8 8) u15 15),(R (R Z303 u8 8) u15 15)⟩,⟨Z1336,Z6394,Z1336,Z1336⟩,⟨Z2232,(R (R Z7845 u46 46) u64 64),Z2232,Z2232⟩,(R Z3232 u64 64)⟩,⟨⟨Z618,(R (R Z5366 u48 48) u112 112),Z618,Z618⟩,⟨(R u14 Z1519 14),Z6678,(R u14 Z1519 14),(R u14 Z1519 14)⟩,Z2602,Z3563⟩,⟨⟨Z956,(R Z5574 u124 124),Z956,Z956⟩,⟨Z1782,(R (R Z7033 u46 46) u64 64),Z1782,Z1782⟩,(R u120 (R u117 Z2781 117) 120),Z3823⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4683 u124 124),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1160,Z6010,Z1160,Z1160⟩,⟨Z2018,Z7645,Z2018,Z2018⟩,(R u121 Z2977 121)⟩,⟨⟨Z387,(R (R Z5177 u48 48) u112 112),Z387,Z387⟩,⟨Z1394,(R Z6478 u46 46),Z1394,Z1394⟩,(R (R (R Z2289 u106 106) u112 112) u124 124),Z3317⟩,⟨⟨(R u16 (R u14 Z666 14) 16),(R Z5415 u124 124),(R u16 (R u14 Z666 14) 16),(R u16 (R u14 Z666 14) 16)⟩,⟨Z1564,Z6739,Z1564,Z1564⟩,Z2659,Z3614⟩,⟨⟨(R u4 Z990 4),(R (R (R Z5690 u48 48) u112 112) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1822 4),Z7134,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u120 (R u117 Z2833 117) 120),Z3875⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z4956 u15 15) u91 91) u106 106),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u120 Z1218 120),Z6130,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R Z2078 u112 112),(R Z7693 u46 46),(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u121 Z3039 121)⟩,⟨⟨Z440,(R (R Z5228 u48 48) u112 112),Z440,Z440⟩,⟨Z1464,Z6526,Z1464,Z1464⟩,(R (R (R Z2399 u78 78) u106 106) u109 109),Z3384⟩,⟨⟨(R Z755 u80 80),(R (R Z5471 u91 91) u106 106),(R Z755 u80 80),(R Z755 u80 80)⟩,⟨(R u32 (R u16 Z1614 16) 32),Z6839,(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,(R u53 Z2721 53),Z3675⟩,⟨⟨(R u53 Z1043 53),(R (R (R Z5765 u106 106) u109 109) u124 124),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1860 68),(R Z7247 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u120 Z2901 120),Z4186⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R (R Z5037 u15 15) u48 48) u112 112),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1300,Z6246,Z1300,Z1300⟩,⟨Z2189,Z7736,Z2189,Z2189⟩,(R Z3180 u64 64)⟩,⟨⟨Z532,(R (R Z5296 u48 48) u112 112),Z532,Z532⟩,⟨Z1498,Z6610,Z1498,Z1498⟩,(R u57 (R u53 Z2512 53) 57),Z3491⟩,⟨⟨Z895,(R (R Z5507 u91 91) u124 124),Z895,Z895⟩,⟨Z1718,(R Z6955 u46 46),Z1718,Z1718⟩,(R u117 Z2741 117),Z3737⟩,⟨⟨Z1102,(R (R (R Z5818 u48 48) u109 109) u112 112),Z1102,Z1102⟩,⟨Z1937,(R Z7369 u64 64),Z1937,Z1937⟩,(R u57 Z2922 57),(R (R Z4360 u91 91) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4395 u48 48) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1113,(R Z5831 u109 109),Z1113,Z1113⟩,⟨Z1955,(R Z7392 u46 46),Z1955,Z1955⟩,(R u121 Z2930 121)⟩,⟨⟨Z228,(R Z5050 u15 15),Z228,Z228⟩,⟨Z1314,Z6270,Z1314,Z1314⟩,⟨Z2198,(R Z7758 u64 64),Z2198,Z2198⟩,Z3197⟩,⟨⟨(R u68 Z574 68),Z5312,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 (R u14 Z1503 14) 32),Z6630,(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩,(R u121 (R u117 Z2544 117) 121),Z3527⟩,⟨⟨Z914,(R (R (R Z5544 u48 48) u106 106) u112 112),Z914,Z914⟩,⟨Z1738,Z6972,Z1738,Z1738⟩,(R u117 Z2748 117),Z3763⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4624 u48 48) u109 109) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1136,Z5962,Z1136,Z1136⟩,⟨Z1984,Z7594,Z1984,Z1984⟩,Z2946⟩,⟨⟨Z328,(R Z5138 u106 106),Z328,Z328⟩,⟨Z1346,Z6414,Z1346,Z1346⟩,Z2238,Z3243⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z5383 u48 48) u112 112),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z6697 u46 46) u64 64),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,Z2611,Z3575⟩,⟨⟨(R Z969 u91 91),(R Z5585 u124 124),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1799,(R Z7067 u64 64),Z1799,Z1799⟩,(R u117 Z2786 117),Z3841⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4732,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1177,Z6050,Z1177,Z1177⟩,⟨Z2024,Z7650,Z2024,Z2024⟩,(R u57 Z3001 57)⟩,⟨⟨(R u1 Z405 1),(R Z5191 u124 124),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u32 Z1407 32),Z6494,(R u32 Z1407 32),(R u32 Z1407 32)⟩,(R (R (R Z2294 u106 106) u112 112) u124 124),Z3333⟩,⟨⟨Z744,(R (R (R Z5424 u48 48) u91 91) u112 112),Z744,Z744⟩,⟨Z1594,Z6769,Z1594,Z1594⟩,Z2665,Z3620⟩,⟨⟨(R u68 Z1008 68),(R (R Z5718 u48 48) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1833 4),(R Z7162 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2844 117),Z3880⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4978 u15 15),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u57 Z1239 57),Z6162,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2093 57),Z7700,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R Z3075 u64 64)⟩,⟨⟨(R Z490 u106 106),(R (R Z5261 u48 48) u112 112),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1473,Z6538,Z1473,Z1473⟩,Z2415,Z3417⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5485 u91 91) u109 109) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1659,(R Z6855 u64 64),Z1659,Z1659⟩,(R u53 Z2726 53),Z3696⟩,⟨⟨(R u117 Z1064 117),(R (R (R Z5772 u48 48) u106 106) u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1871,(R Z7331 u64 64),Z1871,Z1871⟩,(R u120 Z2906 120),Z4250⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4561 u48 48) u106 106) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1119,(R (R (R Z5844 u48 48) u112 112) u124 124),Z1119,Z1119⟩,⟨Z1963,Z7512,Z1963,Z1963⟩,(R u121 Z2934 121)⟩,⟨⟨(R Z275 u78 78),Z5072,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1326,(R Z6290 u64 64),Z1326,Z1326⟩,⟨Z2220,(R Z7787 u46 46),Z2220,Z2220⟩,Z3204⟩,⟨⟨(R u68 Z587 68),(R (R (R Z5320 u48 48) u91 91) u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1511 32),Z6646,(R u32 Z1511 32),(R u32 Z1511 32)⟩,Z2575,Z3534⟩,⟨⟨Z930,(R (R Z5552 u48 48) u112 112),Z930,Z930⟩,⟨(R Z1762 u106 106),(R Z6991 u64 64),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u53 Z2758 53),Z3787⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4656 u48 48) u112 112),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1150,Z5982,Z1150,Z1150⟩,⟨Z2004,Z7634,Z2004,Z2004⟩,(R u57 Z2950 57)⟩,⟨⟨Z333,(R Z5156 u106 106),Z333,Z333⟩,⟨Z1353,Z6442,Z1353,Z1353⟩,Z2242,Z3258⟩,⟨⟨(R u16 (R u14 Z653 14) 16),(R (R Z5398 u48 48) u112 112),(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨Z1553,(R Z6706 u64 64),Z1553,Z1553⟩,Z2635,Z3589⟩,⟨⟨(R u4 Z978 4),(R Z5663 u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1808,(R Z7114 u46 46),Z1808,Z1808⟩,Z2806,Z3860⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4923 u15 15),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1181,(R Z6086 u46 46),Z1181,Z1181⟩,⟨Z2029,(R Z7659 u64 64),Z2029,Z2029⟩,(R u57 Z3011 57)⟩,⟨⟨(R u65 Z422 65),(R Z5208 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),Z6510,(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,(R Z2319 u46 46),Z3351⟩,⟨⟨Z748,(R (R Z5446 u91 91) u109 109),Z748,Z748⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z6814 u46 46),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,Z2675,Z3637⟩,⟨⟨(R u68 Z1015 68),(R (R (R Z5735 u48 48) u112 112) u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1838 4),Z7178,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u117 Z2848 117),Z3884⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5009 u15 15) u124 124),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1268 121),Z6202,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2125 121),(R Z7711 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z509,(R Z5276 u106 106),Z509,Z509⟩,⟨Z1481,Z6562,Z1481,Z1481⟩,Z2446,Z3425⟩,⟨⟨Z864,(R (R (R Z5492 u48 48) u91 91) u112 112),Z864,Z864⟩,⟨(R u65 Z1689 65),(R Z6878 u46 46),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2732 53),Z3710⟩,⟨⟨Z1076,(R (R (R Z5789 u48 48) u109 109) u112 112),Z1076,Z1076⟩,⟨(R u117 Z1900 117),(R Z7342 u64 64),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u120 Z2910 120),(R (R Z4286 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4567 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1125,(R (R (R Z5851 u48 48) u112 112) u124 124),Z1125,Z1125⟩,⟨Z1969,Z7567,Z1969,Z1969⟩,(R u121 Z2938 121)⟩,⟨⟨(R Z280 u78 78),Z5087,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1331,Z6362,Z1331,Z1331⟩,⟨Z2226,(R Z7838 u46 46),Z2226,Z2226⟩,Z3208⟩,⟨⟨(R u14 Z605 14),Z5338,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R u32 Z1515 32),Z6666,(R u32 Z1515 32),(R u32 Z1515 32)⟩,Z2585,Z3540⟩,⟨⟨Z940,(R (R (R Z5569 u48 48) u112 112) u124 124),Z940,Z940⟩,⟨Z1766,(R Z7015 u64 64),Z1766,Z1766⟩,(R u53 Z2762 53),Z3803⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z4664 u48 48) u112 112) u124 124),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1156,Z5998,Z1156,Z1156⟩,⟨Z2012,(R Z7642 u64 64),Z2012,Z2012⟩,(R u57 Z2954 57)⟩,⟨⟨(R u68 Z372 68),(R (R Z5173 u48 48) u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1364,Z6456,Z1364,Z1364⟩,(R Z2266 u12 12),Z3263⟩,⟨⟨(R u14 Z658 14),(R Z5405 u124 124),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u32 Z1558 32),Z6736,(R u32 Z1558 32),(R u32 Z1558 32)⟩,Z2648,Z3595⟩,⟨⟨(R u4 Z986 4),(R (R (R Z5680 u48 48) u109 109) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1816,(R Z7127 u64 64),Z1816,Z1816⟩,(R u53 Z2820 53),Z3868⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4949 u15 15) u124 124),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R (R Z1205 u8 8) u56 56),Z6114,(R (R Z1205 u8 8) u56 56),(R (R Z1205 u8 8) u56 56)⟩,⟨(R u120 Z2059 120),Z7688,(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u57 Z3015 57)⟩,⟨⟨(R u65 Z430 65),(R Z5220 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z6518 u46 46),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,(R (R (R (R Z2396 u78 78) u106 106) u109 109) u112 112),Z3357⟩,⟨⟨(R Z752 u80 80),(R (R (R Z5465 u91 91) u106 106) u109 109),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R u32 (R u16 Z1609 16) 32),Z6829,(R u32 (R u16 Z1609 16) 32),(R u32 (R u16 Z1609 16) 32)⟩,(R u120 Z2698 120),Z3647⟩,⟨⟨(R u53 Z1032 53),(R (R (R Z5754 u48 48) u106 106) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1854 68),Z7228,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u120 Z2895 120),(R Z4118 u15 15)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R (R Z5022 u15 15) u48 48) u112 112),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1280 121),(R Z6230 u64 64),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2157 u46 46),(R (R Z7729 u46 46) u64 64),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R (R Z518 u12 12) u15 15),(R (R Z5292 u48 48) u112 112),(R (R Z518 u12 12) u15 15),(R (R Z518 u12 12) u15 15)⟩,⟨Z1495,(R Z6586 u46 46),Z1495,Z1495⟩,(R (R Z2450 u109 109) u112 112),Z3451⟩,⟨⟨Z885,(R Z5501 u91 91),Z885,Z885⟩,⟨(R u65 Z1700 65),(R Z6900 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 Z2737 117),Z3732⟩,⟨⟨Z1098,(R (R Z5800 u48 48) u112 112),Z1098,Z1098⟩,⟨(R u117 Z1913 117),(R Z7358 u46 46),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u57 Z2919 57),Z4310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4599,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1129,(R Z5866 u124 124),Z1129,Z1129⟩,⟨Z1974,Z7578,Z1974,Z1974⟩,(R u121 Z2942 121)⟩,⟨⟨(R (R Z306 u8 8) u15 15),(R (R Z5108 u48 48) u112 112),(R (R Z306 u8 8) u15 15),(R (R Z306 u8 8) u15 15)⟩,⟨Z1337,(R Z6398 u64 64),Z1337,Z1337⟩,⟨Z2234,(R (R Z7850 u46 46) u64 64),Z2234,Z2234⟩,(R Z3233 u64 64)⟩,⟨⟨Z619,(R Z5370 u124 124),Z619,Z619⟩,⟨Z1531,Z6682,Z1531,Z1531⟩,Z2606,Z3566⟩,⟨⟨(R Z964 u91 91),Z5576,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1787,(R Z7036 u64 64),Z1787,Z1787⟩,(R u120 (R u117 Z2782 117) 120),Z3830⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4690,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1163,(R Z6014 u46 46),Z1163,Z1163⟩,⟨Z2020,Z7646,Z2020,Z2020⟩,(R u121 Z2979 121)⟩,⟨⟨(R u1 Z389 1),Z5182,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1395 32),Z6482,(R u32 Z1395 32),(R u32 Z1395 32)⟩,(R (R Z2290 u106 106) u112 112),Z3319⟩,⟨⟨(R u14 Z669 14),(R Z5416 u124 124),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1566,(R Z6744 u46 46),Z1566,Z1566⟩,Z2660,Z3615⟩,⟨⟨(R u68 Z999 68),(R (R Z5691 u48 48) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1825 4),(R Z7136 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u120 (R u117 Z2834 117) 120),Z3876⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R (R Z4959 u15 15) u48 48) u91 91) u112 112),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u120 Z1221 120),Z6138,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2083,Z7694,Z2083,Z2083⟩,(R (R Z3050 u91 91) u124 124)⟩,⟨⟨(R u14 Z459 14),Z5233,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1469,(R Z6529 u64 64),Z1469,Z1469⟩,(R (R (R Z2400 u78 78) u106 106) u112 112),Z3385⟩,⟨⟨(R Z756 u80 80),(R (R Z5472 u91 91) u106 106),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨(R u32 (R u16 Z1618 16) 32),(R Z6844 u46 46),(R u32 (R u16 Z1618 16) 32),(R u32 (R u16 Z1618 16) 32)⟩,(R u53 Z2722 53),Z3677⟩,⟨⟨(R u117 Z1053 117),(R (R Z5766 u106 106) u109 109),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1862 68),Z7252,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u120 Z2902 120),Z4188⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R (R (R Z5039 u15 15) u48 48) u112 112) u124 124),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1302,Z6249,Z1302,Z1302⟩,⟨Z2190,(R Z7737 u46 46),Z2190,Z2190⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R Z540 u91 91),(R (R Z5297 u48 48) u112 112),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1499,(R Z6614 u46 46),Z1499,Z1499⟩,(R u57 (R u53 Z2518 53) 57),Z3495⟩,⟨⟨Z899,(R Z5508 u91 91),Z899,Z899⟩,⟨Z1729,(R Z6958 u64 64),Z1729,Z1729⟩,(R u117 Z2742 117),Z3738⟩,⟨⟨Z1104,(R (R (R (R Z5820 u48 48) u109 109) u112 112) u124 124),Z1104,Z1104⟩,⟨(R Z1948 u46 46),(R Z7384 u46 46),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u57 Z2926 57),(R Z4366 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4396 u48 48) u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1114,(R (R (R Z5840 u48 48) u112 112) u124 124),Z1114,Z1114⟩,⟨Z1957,(R Z7393 u46 46),Z1957,Z1957⟩,(R u121 Z2931 121)⟩,⟨⟨(R u14 Z236 14),(R Z5056 u15 15),(R u14 Z236 14),(R u14 Z236 14)⟩,⟨Z1316,Z6274,Z1316,Z1316⟩,⟨Z2207,(R Z7759 u46 46),Z2207,Z2207⟩,Z3199⟩,⟨⟨(R u68 Z580 68),(R Z5316 u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1504 32),Z6634,(R u32 Z1504 32),(R u32 Z1504 32)⟩,(R u121 (R u117 Z2550 117) 121),Z3528⟩,⟨⟨Z915,(R (R Z5548 u106 106) u124 124),Z915,Z915⟩,⟨Z1741,(R Z6978 u46 46),Z1741,Z1741⟩,(R u117 Z2751 117),Z3778⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4649 u48 48) u112 112),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1137,Z5966,Z1137,Z1137⟩,⟨Z1986,(R Z7601 u46 46),Z1986,Z1986⟩,(R u57 Z2947 57)⟩,⟨⟨Z329,(R (R Z5141 u48 48) u112 112),Z329,Z329⟩,⟨Z1347,Z6418,Z1347,Z1347⟩,Z2239,Z3244⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R (R Z5390 u48 48) u109 109) u112 112),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z6698 u46 46) u64 64),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,Z2613,Z3577⟩,⟨⟨Z970,Z5586,Z970,Z970⟩,⟨Z1802,(R Z7106 u64 64),Z1802,Z1802⟩,(R u117 Z2787 117),Z3854⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R (R Z4914 u15 15) u48 48) u112 112),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1178,Z6058,Z1178,Z1178⟩,⟨Z2026,(R Z7651 u64 64),Z2026,Z2026⟩,(R u57 Z3002 57)⟩,⟨⟨(R u65 Z415 65),(R Z5193 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1409,Z6498,Z1409,Z1409⟩,Z2310,Z3337⟩,⟨⟨Z745,(R Z5426 u91 91),Z745,Z745⟩,⟨Z1595,(R Z6775 u46 46),Z1595,Z1595⟩,Z2666,Z3623⟩,⟨⟨(R u68 Z1010 68),(R (R (R Z5725 u48 48) u109 109) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1834 4),(R Z7167 u46 46),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2845 117),Z3881⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z4995 u15 15) u48 48) u112 112),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u57 Z1242 57),(R Z6166 u64 64),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2095 57),(R Z7701 u46 46),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3076⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R (R Z5270 u48 48) u106 106) u112 112),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1475,Z6550,Z1475,Z1475⟩,Z2418,Z3420⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5488 u48 48) u91 91) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1663 1),(R Z6865 u46 46),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2728 53),Z3697⟩,⟨⟨(R u117 Z1065 117),(R (R (R Z5773 u48 48) u106 106) u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1874 53),Z7332,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u120 Z2907 120),Z4252⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4562 u48 48) u106 106) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1121,(R (R Z5845 u48 48) u112 112),Z1121,Z1121⟩,⟨Z1965,(R Z7518 u46 46),Z1965,Z1965⟩,(R u121 Z2935 121)⟩,⟨⟨(R Z276 u78 78),Z5074,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1328,Z6350,Z1328,Z1328⟩,⟨Z2221,(R (R Z7793 u46 46) u64 64),Z2221,Z2221⟩,Z3205⟩,⟨⟨(R u68 Z592 68),(R Z5325 u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 (R u14 Z1512 14) 32),Z6654,(R u32 (R u14 Z1512 14) 32),(R u32 (R u14 Z1512 14) 32)⟩,Z2576,Z3536⟩,⟨⟨Z932,(R (R (R Z5559 u48 48) u109 109) u112 112),Z932,Z932⟩,⟨(R Z1763 u106 106),Z6998,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u53 Z2759 53),Z3789⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z4661 u48 48) u112 112) u124 124),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1151,Z5986,Z1151,Z1151⟩,⟨Z2008,Z7637,Z2008,Z2008⟩,(R u57 Z2951 57)⟩,⟨⟨(R u68 Z361 68),(R (R Z5158 u48 48) u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1355,(R Z6446 u64 64),Z1355,Z1355⟩,Z2245,Z3259⟩,⟨⟨(R u16 (R u14 Z654 14) 16),(R (R (R Z5400 u48 48) u112 112) u124 124),(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨(R u32 Z1554 32),(R Z6710 u64 64),(R u32 Z1554 32),(R u32 Z1554 32)⟩,Z2639,Z3591⟩,⟨⟨(R u4 Z980 4),(R (R (R Z5665 u48 48) u106 106) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1813,(R Z7117 u64 64),Z1813,Z1813⟩,(R u53 Z2817 53),Z3861⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z4930 u15 15) u48 48) u112 112),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1182,(R Z6098 u64 64),Z1182,Z1182⟩,⟨Z2030,(R Z7682 u46 46),Z2030,Z2030⟩,(R u57 Z3012 57)⟩,⟨⟨(R u65 Z424 65),(R (R Z5212 u91 91) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z6513,(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,(R Z2320 u46 46),Z3352⟩,⟨⟨Z749,(R (R (R Z5447 u48 48) u91 91) u112 112),Z749,Z749⟩,⟨(R (R Z1604 u91 91) u96 96),Z6818,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,Z2680,Z3641⟩,⟨⟨(R u68 Z1016 68),(R (R Z5736 u48 48) u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1848 68),(R Z7184 u46 46),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u120 Z2890 120),Z3885⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R (R (R Z5014 u15 15) u48 48) u106 106) u112 112),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 Z1270 121),Z6206,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2131 u106 106) u109 109),(R Z7722 u64 64),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R (R Z514 u12 12) u15 15),(R (R Z5278 u48 48) u112 112),(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨Z1484,(R Z6566 u64 64),Z1484,Z1484⟩,Z2447,Z3427⟩,⟨⟨Z869,(R (R (R Z5493 u48 48) u91 91) u112 112),Z869,Z869⟩,⟨(R u65 Z1692 65),(R Z6879 u46 46),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u53 Z2734 53),Z3719⟩,⟨⟨Z1088,(R (R Z5796 u48 48) u112 112),Z1088,Z1088⟩,⟨(R u117 Z1903 117),Z7343,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u120 Z2911 120),(R (R Z4287 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4579 u106 106) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1126,(R (R Z5852 u48 48) u112 112),Z1126,Z1126⟩,⟨Z1970,Z7568,Z1970,Z1970⟩,(R u121 Z2939 121)⟩,⟨⟨Z281,(R (R Z5094 u91 91) u109 109),Z281,Z281⟩,⟨Z1334,Z6370,Z1334,Z1334⟩,⟨Z2228,(R Z7843 u46 46),Z2228,Z2228⟩,Z3209⟩,⟨⟨(R u14 Z606 14),Z5339,(R u14 Z606 14),(R u14 Z606 14)⟩,⟨(R u32 (R u14 Z1516 14) 32),(R Z6670 u64 64),(R u32 (R u14 Z1516 14) 32),(R u32 (R u14 Z1516 14) 32)⟩,Z2600,Z3547⟩,⟨⟨Z941,(R (R Z5570 u48 48) u112 112),Z941,Z941⟩,⟨Z1771,(R Z7021 u64 64),Z1771,Z1771⟩,(R u53 Z2763 53),Z3806⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4670 u48 48) u112 112),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1157,Z6002,Z1157,Z1157⟩,⟨Z2014,Z7643,Z2014,Z2014⟩,(R u57 Z2955 57)⟩,⟨⟨(R u68 Z373 68),(R (R (R Z5175 u48 48) u112 112) u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1366,Z6458,Z1366,Z1366⟩,(R (R Z2267 u12 12) u48 48),(R u120 Z3292 120)⟩,⟨⟨(R u16 (R u14 Z663 14) 16),Z5407,(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨(R u32 Z1560 32),Z6737,(R u32 Z1560 32),(R u32 Z1560 32)⟩,Z2649,Z3596⟩,⟨⟨(R u4 Z987 4),(R (R Z5687 u48 48) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1817,Z7128,Z1817,Z1817⟩,(R u53 Z2821 53),Z3873⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4951 u15 15),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u120 Z1212 120),Z6118,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u120 Z2066 120),Z7691,(R u120 Z2066 120),(R u120 Z2066 120)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u65 Z431 65),(R Z5221 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1447,(R Z6519 u46 46),Z1447,Z1447⟩,(R (R (R (R Z2397 u78 78) u106 106) u109 109) u112 112),Z3359⟩,⟨⟨(R Z753 u80 80),(R (R (R (R Z5466 u48 48) u91 91) u106 106) u112 112),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨(R u32 Z1611 32),(R Z6835 u46 46),(R u32 Z1611 32),(R u32 Z1611 32)⟩,(R u120 Z2705 120),Z3651⟩,⟨⟨(R u53 Z1038 53),(R (R Z5758 u106 106) u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1857 68),Z7229,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u120 Z2899 120),(R (R Z4161 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R (R (R Z5029 u15 15) u48 48) u109 109) u112 112),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1288,Z6238,Z1288,Z1288⟩,⟨(R Z2159 u46 46),(R Z7731 u64 64),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3158⟩,⟨⟨Z523,(R (R Z5293 u48 48) u112 112),Z523,Z523⟩,⟨Z1496,Z6602,Z1496,Z1496⟩,(R (R Z2451 u109 109) u112 112),Z3456⟩,⟨⟨Z887,(R Z5502 u91 91),Z887,Z887⟩,⟨Z1706,(R Z6916 u64 64),Z1706,Z1706⟩,(R u117 Z2738 117),Z3733⟩,⟨⟨Z1100,(R (R Z5801 u48 48) u112 112),Z1100,Z1100⟩,⟨(R Z1919 u109 109),(R Z7361 u64 64),(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u57 Z2920 57),(R (R (R Z4342 u48 48) u91 91) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4609 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1130,(R Z5867 u124 124),Z1130,Z1130⟩,⟨Z1975,Z7579,Z1975,Z1975⟩,(R u121 Z2943 121)⟩,⟨⟨Z321,(R Z5112 u124 124),Z321,Z321⟩,⟨Z1338,Z6402,Z1338,Z1338⟩,Z2235,(R Z3234 u64 64)⟩,⟨⟨Z637,(R (R Z5374 u106 106) u109 109),Z637,Z637⟩,⟨Z1533,(R Z6686 u64 64),Z1533,Z1533⟩,Z2607,Z3570⟩,⟨⟨Z966,(R Z5578 u124 124),Z966,Z966⟩,⟨Z1788,(R Z7052 u64 64),Z1788,Z1788⟩,(R u120 (R u117 Z2783 117) 120),Z3833⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4691,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1165,Z6018,Z1165,Z1165⟩,⟨Z2021,Z7647,Z2021,Z2021⟩,(R u121 Z2981 121)⟩,⟨⟨(R u1 Z392 1),(R Z5184 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1398,Z6486,Z1398,Z1398⟩,(R (R (R Z2291 u106 106) u112 112) u124 124),Z3321⟩,⟨⟨(R (R u14 Z677 14) u46 46),Z5417,(R (R u14 Z677 14) u46 46),(R (R u14 Z677 14) u46 46)⟩,⟨Z1568,Z6745,Z1568,Z1568⟩,Z2661,Z3616⟩,⟨⟨(R u68 Z1002 68),(R (R Z5692 u48 48) u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1827 4),(R Z7141 u46 46),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u120 (R u117 Z2835 117) 120),Z3877⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z4963 u15 15) u91 91) u124 124),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u120 Z1224 120),Z6146,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u57 Z2086 57),Z7695,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3072⟩,⟨⟨(R Z464 u12 12),Z5234,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1470,(R Z6530 u64 64),Z1470,Z1470⟩,Z2401,Z3386⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5474 u48 48) u91 91) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 (R u16 Z1620 16) 32),Z6845,(R u32 (R u16 Z1620 16) 32),(R u32 (R u16 Z1620 16) 32)⟩,(R u53 Z2723 53),Z3684⟩,⟨⟨(R u117 Z1056 117),(R (R (R Z5768 u48 48) u106 106) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1863 68),Z7254,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u120 Z2903 120),(R Z4194 u91 91)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R (R Z5040 u15 15) u48 48) u112 112),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1305,Z6250,Z1305,Z1305⟩,⟨Z2193,(R Z7744 u46 46),Z2193,Z2193⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨Z541,Z5302,Z541,Z541⟩,⟨Z1500,Z6618,Z1500,Z1500⟩,(R u57 (R u53 Z2524 53) 57),Z3501⟩,⟨⟨Z908,(R (R Z5525 u48 48) u112 112),Z908,Z908⟩,⟨Z1734,Z6961,Z1734,Z1734⟩,(R u117 Z2744 117),Z3739⟩,⟨⟨Z1105,(R (R (R Z5821 u48 48) u109 109) u112 112),Z1105,Z1105⟩,⟨(R Z1949 u46 46),(R Z7387 u64 64),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u57 Z2927 57),(R Z4368 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4488 u48 48) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1116,(R (R Z5841 u48 48) u112 112),Z1116,Z1116⟩,⟨Z1959,(R (R Z7394 u46 46) u64 64),Z1959,Z1959⟩,(R u121 Z2932 121)⟩,⟨⟨(R u14 Z248 14),(R Z5063 u106 106),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1320,(R Z6278 u46 46),Z1320,Z1320⟩,⟨Z2210,(R Z7763 u46 46),Z2210,Z2210⟩,Z3200⟩,⟨⟨(R u68 Z581 68),(R (R Z5317 u91 91) u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1505,(R Z6638 u46 46),Z1505,Z1505⟩,(R u121 (R u117 Z2551 117) 121),Z3530⟩,⟨⟨Z917,(R Z5549 u106 106),Z917,Z917⟩,⟨(R Z1760 u106 106),(R Z6981 u64 64),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u117 Z2752 117),Z3780⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4651 u48 48) u112 112),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1146,Z5974,Z1146,Z1146⟩,⟨Z1995,(R (R Z7629 u46 46) u64 64),Z1995,Z1995⟩,(R u57 Z2948 57)⟩,⟨⟨Z330,(R (R (R Z5150 u48 48) u106 106) u112 112),Z330,Z330⟩,⟨Z1349,Z6422,Z1349,Z1349⟩,Z2240,Z3245⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z5394 u109 109) u124 124),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z6700 u46 46) u64 64),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,Z2623,Z3579⟩,⟨⟨(R u4 Z973 4),(R Z5653 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1803,Z7107,Z1803,Z1803⟩,(R u117 Z2788 117),Z3858⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4920 u15 15),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1179,Z6062,Z1179,Z1179⟩,⟨Z2027,Z7655,Z2027,Z2027⟩,(R u57 Z3003 57)⟩,⟨⟨(R u65 Z418 65),(R (R Z5201 u48 48) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1418 u12 12),Z6502,(R Z1418 u12 12),(R Z1418 u12 12)⟩,(R Z2316 u46 46),Z3339⟩,⟨⟨Z746,(R Z5430 u91 91),Z746,Z746⟩,⟨Z1599,(R Z6778 u64 64),Z1599,Z1599⟩,Z2668,Z3632⟩,⟨⟨(R u68 Z1012 68),(R (R Z5732 u48 48) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1836 4),(R (R Z7169 u46 46) u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2846 117),Z3882⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4999 u15 15) u124 124),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u57 Z1244 57),Z6190,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2105,(R Z7704 u64 64),Z2105,Z2105⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z5274 u106 106) u124 124),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1476,(R Z6554 u46 46),Z1476,Z1476⟩,Z2444,Z3422⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5489 u48 48) u91 91) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1674 1),(R Z6870 u46 46),(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u53 Z2729 53),Z3707⟩,⟨⟨(R u117 Z1067 117),(R Z5781 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1879 53),Z7333,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u120 Z2908 120),(R Z4275 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4563 u48 48) u106 106) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1123,(R (R Z5846 u48 48) u112 112),Z1123,Z1123⟩,⟨Z1966,(R Z7562 u46 46),Z1966,Z1966⟩,(R u121 Z2936 121)⟩,⟨⟨Z277,(R (R Z5081 u48 48) u112 112),Z277,Z277⟩,⟨Z1329,Z6354,Z1329,Z1329⟩,⟨Z2223,(R Z7823 u46 46),Z2223,Z2223⟩,Z3206⟩,⟨⟨(R Z595 u80 80),(R Z5326 u91 91),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R u32 Z1513 32),(R Z6658 u46 46),(R u32 Z1513 32),(R u32 Z1513 32)⟩,Z2581,Z3538⟩,⟨⟨Z935,(R (R Z5566 u48 48) u112 112),Z935,Z935⟩,⟨(R Z1764 u106 106),(R Z7005 u46 46),(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u53 Z2760 53),Z3799⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z4662 u48 48) u112 112) u124 124),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1153,Z5990,Z1153,Z1153⟩,⟨Z2009,(R Z7639 u46 46),Z2009,Z2009⟩,(R u57 Z2952 57)⟩,⟨⟨(R u68 Z366 68),(R (R (R Z5165 u48 48) u109 109) u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1358,Z6450,Z1358,Z1358⟩,Z2256,Z3260⟩,⟨⟨(R u16 (R u14 Z655 14) 16),(R (R Z5401 u48 48) u112 112),(R u16 (R u14 Z655 14) 16),(R u16 (R u14 Z655 14) 16)⟩,⟨(R u32 Z1555 32),(R Z6727 u46 46),(R u32 Z1555 32),(R u32 Z1555 32)⟩,Z2645,Z3593⟩,⟨⟨(R u4 Z982 4),(R Z5670 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1814,Z7118,Z1814,Z1814⟩,(R u53 Z2818 53),Z3862⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4936 u15 15),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u32 Z1184 32),(R Z6100 u64 64),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R (R (R Z2055 u8 8) u48 48) u56 56),(R Z7683 u46 46),(R (R (R Z2055 u8 8) u48 48) u56 56),(R (R (R Z2055 u8 8) u48 48) u56 56)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5215 u48 48) u91 91) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1444 u91 91) u124 124),Z6515,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,Z2321,Z3353⟩,⟨⟨Z750,(R (R (R Z5457 u48 48) u91 91) u112 112),Z750,Z750⟩,⟨(R u32 Z1607 32),Z6819,(R u32 Z1607 32),(R u32 Z1607 32)⟩,(R Z2692 u56 56),Z3642⟩,⟨⟨Z1023,(R (R Z5737 u48 48) u112 112),Z1023,Z1023⟩,⟨(R u68 Z1851 68),(R Z7187 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u120 Z2893 120),Z3886⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R (R Z5018 u15 15) u106 106) u124 124),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1271 121),Z6214,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2140,(R Z7726 u64 64),Z2140,Z2140⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R (R Z515 u12 12) u15 15),(R (R (R Z5285 u48 48) u109 109) u112 112),(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨Z1487,Z6570,Z1487,Z1487⟩,(R (R Z2448 u109 109) u112 112),Z3428⟩,⟨⟨Z877,(R Z5498 u91 91),Z877,Z877⟩,⟨(R u65 Z1694 65),(R (R Z6880 u46 46) u64 64),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u53 Z2735 53),Z3725⟩,⟨⟨Z1093,(R (R Z5797 u48 48) u112 112),Z1093,Z1093⟩,⟨(R u117 Z1907 117),(R Z7349 u46 46),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u57 Z2914 57),Z4291⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4593 u48 48) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1127,Z5856,Z1127,Z1127⟩,⟨Z1971,(R Z7574 u46 46),Z1971,Z1971⟩,(R u121 Z2940 121)⟩,⟨⟨(R (R Z302 u8 8) u15 15),(R (R (R Z5095 u48 48) u91 91) u112 112),(R (R Z302 u8 8) u15 15),(R (R Z302 u8 8) u15 15)⟩,⟨Z1335,Z6390,Z1335,Z1335⟩,⟨Z2230,(R Z7844 u46 46),Z2230,Z2230⟩,Z3211⟩,⟨⟨(R u14 Z609 14),(R (R Z5356 u48 48) u112 112),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u14 Z1517 14),(R Z6674 u46 46),(R u14 Z1517 14),(R u14 Z1517 14)⟩,Z2601,Z3550⟩,⟨⟨Z942,(R (R Z5571 u48 48) u112 112),Z942,Z942⟩,⟨Z1773,(R Z7030 u64 64),Z1773,Z1773⟩,(R u120 (R u117 Z2780 117) 120),Z3809⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4672 u48 48) u112 112),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1158,Z6006,Z1158,Z1158⟩,⟨Z2016,Z7644,Z2016,Z2016⟩,(R u57 Z2956 57)⟩,⟨⟨(R u68 Z379 68),(R (R Z5176 u48 48) u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1367,Z6462,Z1367,Z1367⟩,(R (R Z2268 u12 12) u48 48),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩,⟨⟨(R u16 (R u14 Z664 14) 16),Z5411,(R u16 (R u14 Z664 14) 16),(R u16 (R u14 Z664 14) 16)⟩,⟨(R u32 Z1562 32),Z6738,(R u32 Z1562 32),(R u32 Z1562 32)⟩,Z2658,Z3613⟩,⟨⟨(R u4 Z989 4),(R (R Z5688 u48 48) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1818,(R Z7133 u46 46),Z1818,Z1818⟩,(R u53 Z2822 53),Z3874⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4952 u15 15) u91 91),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u120 Z1215 120),Z6126,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u120 Z2072 120),Z7692,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u121 Z3037 121)⟩,⟨⟨Z436,(R Z5225 u106 106),Z436,Z436⟩,⟨Z1453,Z6522,Z1453,Z1453⟩,(R (R (R Z2398 u78 78) u109 109) u112 112),Z3382⟩,⟨⟨(R Z754 u80 80),(R (R (R Z5470 u91 91) u106 106) u124 124),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u32 (R u16 Z1612 16) 32),(R Z6838 u64 64),(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,(R Z2716 u124 124),Z3674⟩,⟨⟨(R u53 Z1041 53),(R (R (R (R Z5761 u48 48) u106 106) u109 109) u112 112),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1859 68),Z7238,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u120 Z2900 120),(R (R Z4163 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R (R Z5036 u15 15) u48 48) u112 112),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1299,Z6242,Z1299,Z1299⟩,⟨(R Z2161 u46 46),Z7735,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨Z526,(R (R (R Z5295 u48 48) u112 112) u124 124),Z526,Z526⟩,⟨Z1497,Z6606,Z1497,Z1497⟩,(R Z2452 u112 112),Z3489⟩,⟨⟨Z890,(R (R Z5506 u91 91) u124 124),Z890,Z890⟩,⟨Z1712,(R Z6931 u64 64),Z1712,Z1712⟩,(R u117 Z2740 117),Z3735⟩,⟨⟨Z1101,(R (R (R Z5817 u48 48) u109 109) u112 112),Z1101,Z1101⟩,⟨Z1924,(R Z7366 u46 46),Z1924,Z1924⟩,(R u57 Z2921 57),(R (R (R Z4344 u48 48) u91 91) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z4621 u48 48) u109 109) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1134,Z5868,Z1134,Z1134⟩,⟨Z1977,Z7586,Z1977,Z1977⟩,(R u121 Z2944 121)⟩,⟨⟨Z322,Z5114,Z322,Z322⟩,⟨Z1339,Z6406,Z1339,Z1339⟩,Z2236,(R Z3235 u64 64)⟩,⟨⟨Z639,(R (R (R Z5375 u48 48) u106 106) u112 112),Z639,Z639⟩,⟨Z1535,(R Z6690 u46 46),Z1535,Z1535⟩,Z2608,Z3572⟩,⟨⟨(R Z967 u91 91),Z5579,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1789,Z7058,Z1789,Z1789⟩,(R u117 Z2784 117),Z3835⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4706,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1169,Z6022,Z1169,Z1169⟩,⟨Z2022,(R Z7648 u46 46),Z2022,Z2022⟩,Z2999⟩,⟨⟨(R u1 Z398 1),Z5186,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1399 32),(R Z6490 u64 64),(R u32 Z1399 32),(R u32 Z1399 32)⟩,(R (R Z2292 u106 106) u124 124),Z3323⟩,⟨⟨Z742,(R (R Z5421 u91 91) u106 106),Z742,Z742⟩,⟨Z1571,(R Z6747 u64 64),Z1571,Z1571⟩,Z2662,Z3617⟩,⟨⟨(R u68 Z1004 68),(R (R Z5709 u106 106) u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1828 4),(R Z7144 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u120 (R u117 Z2836 117) 120),Z3878⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4965 u15 15) u91 91),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1229 u96 96),Z6150,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u57 Z2089 57),(R Z7696 u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z3073 u64 64)⟩,⟨⟨(R Z487 u78 78),(R (R Z5251 u48 48) u112 112),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1471,(R Z6531 u64 64),Z1471,Z1471⟩,Z2412,Z3412⟩,⟨⟨(R u65 Z840 65),(R Z5476 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 (R u16 Z1623 16) 32),(R Z6847 u64 64),(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,(R u53 Z2724 53),Z3691⟩,⟨⟨(R u117 Z1058 117),(R (R (R Z5769 u48 48) u106 106) u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1864 68),(R Z7256 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u120 Z2904 120),(R (R Z4226 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R (R Z5041 u15 15) u48 48) u112 112),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1310,Z6254,Z1310,Z1310⟩,⟨Z2194,Z7745,Z2194,Z2194⟩,(R Z3183 u46 46)⟩,⟨⟨(R Z543 u91 91),Z5306,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u32 Z1501 32),Z6622,(R u32 Z1501 32),(R u32 Z1501 32)⟩,(R u57 (R u53 Z2525 53) 57),Z3503⟩,⟨⟨Z911,(R (R Z5535 u48 48) u112 112),Z911,Z911⟩,⟨Z1735,(R Z6967 u46 46),Z1735,Z1735⟩,(R u117 Z2745 117),Z3741⟩,⟨⟨Z1108,(R (R (R Z5822 u48 48) u109 109) u112 112),Z1108,Z1108⟩,⟨Z1952,(R Z7388 u46 46),Z1952,Z1952⟩,(R u57 Z2928 57),(R (R Z4393 u48 48) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25769 ok25769)
