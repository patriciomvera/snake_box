import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s25036 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 112159246352412) (lf 90117) (lf 90117)) (node (lf 15637881001) (lf 1080987063388209180) (lf 15637881001) (lf 15637881001)) (node (lf 121510062301325) (lf 1022435872199081998) (lf 121510062301325) (lf 121510062301325)) (node (lf 1974385) (lf 103364025614356) (lf 1974385) (lf 1974385))) (node (node (lf 1646737) (lf 12483338330) (lf 1646737) (lf 1646737)) (node (lf 1450153) (lf 1135006070466052148) (lf 1450153) (lf 1450153)) (node (lf 122609976631447) (lf 1022420480512458788) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905641107641) (lf 999903581216161818) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14161191059) (lf 131950321729620) (lf 14161191059) (lf 14161191059)) (node (lf 16711622837) (lf 1080989267377651812) (lf 16711622837) (lf 16711622837)) (node (lf 123709890896033) (lf 2056414) (lf 123709890896033) (lf 123709890896033)) (node (lf 3490077) (lf 990895284463042616) (lf 3490077) (lf 3490077))) (node (node (lf 10478020867438799962132) (lf 1144040757645852679) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 97926090784102505085681668) (lf 1135043453861691476) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 136904835899593) (lf 999887087736193038) (lf 136904835899593) (lf 136904835899593)) (lf 3440987))) (node (node (node (lf 1204359) (lf 139646903238684) (lf 1204359) (lf 1204359)) (node (lf 15906250917) (lf 963872586516316206) (lf 15906250917) (lf 15906250917)) (node (lf 53331750412365) (lf 1022431474555158548) (lf 53331750412365) (lf 53331750412365)) (node (lf 1085497268139327664) (lf 5903651740395191353366) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 13624270987) (lf 138550948438140) (lf 13624270987) (lf 13624270987)) (node (lf 1466531) (lf 963882482926272588) (lf 1466531) (lf 1466531)) (node (lf 103971162662587912732344344) (lf 15235072038) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1711436586065756220) (lf 96767761055776) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 98966248267908) (lf 1080981565829988357) (lf 98966248267908) (lf 98966248267908)) (node (lf 9224227823600260169882) (lf 1144026463994495052) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 107598678076773038304280644) (lf 81373255860236) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309875) (lf 127555966140476) (lf 3309875) (lf 3309875))) (node (node (lf 10625756950164750401552) (lf 102266258702364) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 963880284776317062) (lf 1144040757645852762) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1958125) (lf 7231979438893234110478) (lf 1958125) (lf 1958125)) (lf 3359079))) (node (node (node (lf 1351813) (lf 1135002772535476270) (lf 1351813) (lf 1351813)) (node (lf 34637904994319) (lf 1144009971320127534) (lf 34637904994319) (lf 34637904994319)) (node (lf 1008921229187940496) (lf 124809469149206) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2007157) (lf 103364159832086) (lf 2007157) (lf 2007157))) (node (node (lf 79174434898054) (lf 1117004866700378188) (lf 79174434898054) (lf 79174434898054)) (node (lf 101716973625493) (lf 136351925076046) (lf 101716973625493) (lf 101716973625493)) (node (lf 1117015867454455960) (lf 1044959920468590648) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 140204511707326) (lf 114359947362336) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 5973155865) (lf 138546787336197) (lf 5973155865) (lf 5973155865)) (node (lf 17114325179) (lf 1035945568885194830) (lf 17114325179) (lf 17114325179)) (node (lf 108203214782563847118798918) (lf 990895281510252556) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211591) (lf 14765572166) (lf 3211591) (lf 3211591))) (node (node (lf 15369412773) (lf 12482986012) (lf 15369412773) (lf 15369412773)) (node (lf 13490512069) (lf 9372063007504822370404) (lf 13490512069) (lf 13490512069)) (node (lf 7584194637) (lf 127552879132686) (lf 7584194637) (lf 7584194637)) (lf 3359091))) (node (node (node (lf 335889) (lf 1116991672560844852) (lf 335889) (lf 335889)) (node (lf 8781505959783715651750) (lf 9372080992216517935150) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12544182333624451366932) (lf 16845586458) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16443547829) (lf 990879889286758426) (lf 16443547829) (lf 16443547829))) (node (node (lf 11879456911) (lf 136347495546885) (lf 11879456911) (lf 11879456911)) (node (lf 12819259559) (lf 1135024766324801622) (lf 12819259559) (lf 12819259559)) (node (lf 17047478486) (lf 15235334214) (lf 17047478486) (lf 17047478486)) (node (lf 3195149) (lf 104464745218086) (lf 3195149) (lf 3195149))) (node (node (lf 102264984453258) (lf 1080989262411497479) (lf 102264984453258) (lf 102264984453258)) (node (lf 855787295642878112) (lf 1117010363385823316) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 66528037642341) (lf 5903633721598635327502) (lf 66528037642341) (lf 66528037642341)) (lf 3375445)) (node (node (lf 7046766631) (lf 6040436764) (lf 7046766631) (lf 7046766631)) (node (lf 13758980291) (lf 1022420478901846028) (lf 13758980291) (lf 13758980291)) (node (lf 8523751535) (lf 7969714097152671875092) (lf 8523751535) (lf 8523751535)) (lf 3506557)))) (node (node (node (node (lf 155655) (lf 117656804573212) (lf 155655) (lf 155655)) (node (lf 1433771) (lf 1117018059967332380) (lf 1433771) (lf 1433771)) (node (lf 8707854109071898132676) (lf 15234875406) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13577312605488510992464) (lf 990899680093700116) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7379454317793767374980) (lf 123157785346055) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 16174686353) (lf 9371954894725486215220) (lf 16174686353) (lf 16174686353)) (node (lf 999917878962176150) (lf 1022435873675477028) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 136905573990584) (lf 990906277566218266) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 12013756563) (lf 136347495596039) (lf 12013756563) (lf 12013756563)) (node (lf 16711622809) (lf 1080990366889279590) (lf 16711622809) (lf 16711622809)) (node (lf 1013431976714698912) (lf 7674485122781442850828) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3277089) (lf 122060556140600) (lf 3277089) (lf 3277089))) (node (node (lf 2214780943) (lf 1144046255673950320) (lf 2214780943) (lf 2214780943)) (node (lf 125907840344261) (lf 1080981565830021206) (lf 125907840344261) (lf 125907840344261)) (node (lf 9150666052579048063176) (lf 90169483231246) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3318163))) (node (node (node (lf 1335435) (lf 102266259431470) (lf 1335435) (lf 1335435)) (node (lf 15906349197) (lf 1035930180554375214) (lf 15906349197) (lf 15906349197)) (node (lf 62127843434513) (lf 9932922900) (lf 62127843434513) (lf 62127843434513)) (node (lf 111830139851395718072385586) (lf 999883789738131478) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1155085) (lf 112155421147141) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 1035940076964331596) (lf 1482805) (lf 1482805)) (node (lf 123709622509769) (lf 1022431476434206768) (lf 123709622509769) (lf 123709622509769)) (node (lf 1139548161054703836) (lf 990895282852429856) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14429659287) (lf 1117010364392734806) (lf 14429659287) (lf 14429659287)) (node (lf 12685107381) (lf 1035940071327088716) (lf 12685107381) (lf 12685107381)) (node (lf 107598678076771388835266596) (lf 7674539165976971395084) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227961) (lf 14899724350) (lf 3227961) (lf 3227961))) (node (node (lf 2617548835) (lf 1026916379263352860) (lf 2617548835) (lf 2617548835)) (node (lf 1035945575395639430) (lf 1144052852273938522) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1941675) (lf 8560145012202737745934) (lf 1941675) (lf 1941675)) (lf 3506535))) (node (node (node (lf 319495) (lf 918833288956182580) (lf 319495) (lf 319495)) (node (lf 91277957880799342247591950) (lf 1026916379263713326) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8855446076609772716176) (lf 1022405086678351898) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8121131061) (lf 8560145016600784257046) (lf 8121131061) (lf 8121131061))) (node (node (lf 1140973581) (lf 1144026464598868044) (lf 1140973581) (lf 1140973581)) (node (lf 134702322458773) (lf 12482986068) (lf 134702322458773) (lf 134702322458773)) (node (lf 12765696388194831515674) (lf 15235252284) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3293443) (lf 14899478560) (lf 3293443) (lf 3293443))) (node (node (lf 14563877015) (lf 139646903238746) (lf 14563877015) (lf 14563877015)) (node (lf 12819325103) (lf 131948912263246) (lf 12819325103) (lf 12819325103)) (node (lf 128108608413863) (lf 104463000387596) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342663) (lf 14899871824) (lf 3342663) (lf 3342663))) (node (node (lf 10846892702916925472774) (lf 131953878499356) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14027399365) (lf 9298276032309361573990) (lf 14027399365) (lf 14027399365)) (node (lf 16175177957) (lf 990874391325884436) (lf 16175177957) (lf 16175177957)) (lf 3252619))) (node (node (node (lf 79791760605869320014184452) (lf 1144013269854748677) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1450033) (lf 1008908583192756276) (lf 1450033) (lf 1450033)) (node (lf 12544308436063486509076) (lf 1022418281220735008) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8523800679) (lf 999895884634652698) (lf 8523800679) (lf 8523800679))) (node (node (lf 14026940557) (lf 139646903238734) (lf 14026940557) (lf 14026940557)) (node (lf 104465954128038) (lf 126456320278618) (lf 104465954128038) (lf 104465954128038)) (node (lf 193520556769312) (lf 1044959922079203408) (lf 193520556769312) (lf 193520556769312)) (node (lf 3162383) (lf 101166881374256) (lf 3162383) (lf 3162383))) (node (node (lf 102264984453258) (lf 1117018059967332359) (lf 102264984453258) (lf 102264984453258)) (node (lf 104465954111648) (lf 139646433181780) (lf 104465954111648) (lf 104465954111648)) (node (lf 66528037642313) (lf 82472901722126) (lf 66528037642313) (lf 66528037642313)) (lf 3359063)) (node (node (lf 3825606697) (lf 138546787237916) (lf 3825606697) (lf 3825606697)) (node (lf 44535388921869) (lf 1022435872064864268) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449927759) (lf 7010501419716539875348) (lf 7449927759) (lf 7449927759)) (lf 3441023)))) (node (node (node (node (lf 286739) (lf 126452763508764) (lf 286739) (lf 286739)) (node (lf 12550791339) (lf 1117024657037197340) (lf 12550791339) (lf 12550791339)) (node (lf 8707854107422429315212) (lf 1022405086275698708) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057856721) (lf 114359142055956) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 2885787659) (lf 125356808921188) (lf 2885787659) (lf 2885787659)) (node (lf 3557187619) (lf 9371972909123995729972) (lf 3557187619) (lf 3557187619)) (node (lf 1777753) (lf 1022418281623388198) (lf 1777753) (lf 1777753)) (node (lf 1040507) (lf 118757591285786) (lf 1040507) (lf 1040507))) (node (node (lf 46732801187861) (lf 139646903238740) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622825) (lf 1117024661466447984) (lf 16711622825) (lf 16711622825)) (node (lf 843875) (lf 5682263784414951669772) (lf 843875) (lf 843875)) (node (lf 3162407) (lf 104466221613116) (lf 3162407) (lf 3162407))) (node (node (lf 4228079639) (lf 1135043454465704056) (lf 4228079639) (lf 4228079639)) (node (lf 1026932878448541828) (lf 9298239994716249522262) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9150666052579047833768) (lf 91268994875406) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3490145))) (node (node (node (lf 1597603) (lf 95666437832750) (lf 1597603) (lf 1597603)) (node (lf 1062952877965000844) (lf 1144016571611463726) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 101553901350691461298454544) (lf 1022405086409916438) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2007219) (lf 7010483406417541988374) (lf 2007219) (lf 2007219))) (node (node (lf 9887797112474236461060) (lf 963882479369502796) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 31339638464533) (lf 1144026468021420108) (lf 31339638464533) (lf 31339638464533)) (node (lf 136903762043033) (lf 15235153968) (lf 136903762043033) (lf 136903762043033)) (node (lf 2089087) (lf 990896382364074016) (lf 2089087) (lf 2089087))) (node (node (lf 2214797335) (lf 125351037190149) (lf 2214797335) (lf 2214797335)) (node (lf 16980091067) (lf 9298194953222417596492) (lf 16980091067) (lf 16980091067)) (node (lf 134705543946405) (lf 84671790792716) (lf 134705543946405) (lf 134705543946405)) (node (lf 3350935) (lf 999913479639531588) (lf 3350935) (lf 3350935))) (node (node (lf 11476967587) (lf 98961684070428) (lf 11476967587) (lf 11476967587)) (node (lf 5973286983) (lf 8855473106447699329120) (lf 5973286983) (lf 5973286983)) (node (lf 1859787) (lf 107761669537806) (lf 1859787) (lf 1859787)) (lf 3457387))) (node (node (node (lf 1368199) (lf 963869282075574277) (lf 1368199) (lf 1368199)) (node (lf 97318524477583) (lf 8855446057362144362542) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107619411) (lf 1022418280818081818) (lf 6107619411) (lf 6107619411)) (node (lf 7852564565) (lf 114359276273686) (lf 7852564565) (lf 7852564565))) (node (node (lf 2214731789) (lf 117653516173317) (lf 2214731789) (lf 2214731789)) (node (lf 9002839869819446395028) (lf 131953878499412) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 138553499295948) (lf 16845881406) (lf 138553499295948) (lf 138553499295948)) (node (lf 3178761) (lf 7010591500505180471332) (lf 3178761) (lf 3178761))) (node (node (lf 12416458905) (lf 1035951068658057312) (lf 12416458905) (lf 12416458905)) (node (lf 12819341473) (lf 1080990361923141710) (lf 12819341473) (lf 12819341473)) (node (lf 1071983720075411622) (lf 14899314700) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3359055) (lf 14899937368) (lf 3359055) (lf 3359055))) (node (node (lf 11745419427) (lf 112155421147164) (lf 11745419427) (lf 11745419427)) (node (lf 15638077641) (lf 1022395190134030348) (lf 15638077641) (lf 15638077641)) (node (lf 16980484325) (lf 7674539170375017906196) (lf 16980484325) (lf 16980484325)) (lf 3449251))) (node (node (node (lf 1384583) (lf 12482887685) (lf 1384583) (lf 1384583)) (node (lf 1369155862660448272) (lf 1135009372759359540) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 12618104419557713788950) (lf 1022435873407041568) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 66528440295513) (lf 7231970438291049119770) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1204243) (lf 6040485893) (lf 1204243) (lf 1204243)) (node (lf 104465551376534) (lf 139650460008538) (lf 104465551376534) (lf 104465551376534)) (node (lf 123710025212121) (lf 1044959922616074328) (lf 123710025212121) (lf 123710025212121)) (node (lf 3277077) (lf 108863462883376) (lf 3277077) (lf 3277077))) (node (node (lf 33537319477275) (lf 1144039658604183652) (lf 33537319477275) (lf 33537319477275)) (node (lf 13356277955) (lf 1117018059967332436) (lf 13356277955) (lf 13356277955)) (node (lf 136904835916005) (lf 7969687072256372719630) (lf 136904835916005) (lf 136904835916005)) (lf 3490135)) (node (node (lf 11879653543) (lf 131948912214044) (lf 11879653543) (lf 11879653543)) (node (lf 12248998395249496195084) (lf 1022399588314824718) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7449731119) (lf 7010591491709087449108) (lf 7449731119) (lf 7449731119)) (lf 9060335621)))) (node (node (node (node (lf 1204357) (lf 136347495137287) (lf 1204357) (lf 1204357)) (node (lf 11879669901) (lf 8264952088618760306734) (lf 11879669901) (lf 11879669901)) (node (lf 100949364581849158054887438) (lf 1022418280415428628) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1085498367919587504) (lf 1044956069761974292) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 11476770955) (lf 131953878687856) (lf 11476770955) (lf 11476770955)) (node (lf 12550840499) (lf 9372026952319524274228) (lf 12550840499) (lf 12550840499)) (node (lf 66526963769431) (lf 936839988602601510) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056379) (lf 127553684439066) (lf 2056379) (lf 2056379))) (node (node (lf 83418980840616371656237060) (lf 1026938369496236037) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 105015911276699) (lf 1144050657277231224) (lf 105015911276699) (lf 105015911276699)) (node (lf 1859747) (lf 7674512144379207122956) (lf 1859747) (lf 1859747)) (node (lf 3178801) (lf 114361826410556) (lf 3178801) (lf 3178801))) (node (node (lf 1318945) (lf 1144052852273938437) (lf 1318945) (lf 1318945)) (node (lf 98530627489893313900199942) (lf 1117018059967332442) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 892971) (lf 101164599672846) (lf 892971) (lf 892971)) (lf 3424613))) (node (node (node (lf 303109) (lf 1080959577006932014) (lf 303109) (lf 303109)) (node (lf 26941189349415) (lf 1080959575597367342) (lf 26941189349415) (lf 26941189349415)) (node (lf 132505178579089) (lf 1022425977131155478) (lf 132505178579089) (lf 132505178579089)) (node (lf 1859795) (lf 999887088273063958) (lf 1859795) (lf 1859795))) (node (node (lf 1171471) (lf 1035940073407561804) (lf 1171471) (lf 1171471)) (node (lf 101716973740181) (lf 123157785346126) (lf 101716973740181) (lf 101716973740181)) (node (lf 1008925627905540248) (lf 936849884207251512) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1720444884832075838) (lf 107762877497376) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 3825410069) (lf 126452897726554) (lf 3825410069) (lf 3825410069)) (node (lf 1564735) (lf 117653516222542) (lf 1564735) (lf 1564735)) (node (lf 9003056068993060733092) (lf 990879888347234316) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3227973) (lf 14899773508) (lf 3227973) (lf 3227973))) (node (node (lf 10773132748219717271556) (lf 112162668904476) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 7047028805) (lf 9371981942711529554020) (lf 7047028805) (lf 7047028805)) (node (lf 9224444023323630321834) (lf 990910674807488526) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3441009))) (node (node (node (lf 204805) (lf 1026919680013271092) (lf 204805) (lf 204805)) (node (lf 105015105904783) (lf 9298194936729743179822) (lf 105015105904783) (lf 105015105904783)) (node (lf 48933972369477) (lf 1022435873004388378) (lf 48933972369477) (lf 48933972369477)) (node (lf 16712114405) (lf 6936696432321592819738) (lf 16712114405) (lf 16712114405))) (node (node (lf 5436088337) (lf 125353251864654) (lf 5436088337) (lf 5436088337)) (node (lf 12416606359) (lf 117660227158102) (lf 12416606359) (lf 12416606359)) (node (lf 15034212566) (lf 1022435875957178438) (lf 15034212566) (lf 15034212566)) (node (lf 3293449) (lf 8560172045895129923620) (lf 3293449) (lf 3293449))) (node (node (lf 1269787) (lf 1035953267547095140) (lf 1269787) (lf 1269787)) (node (lf 12685090993) (lf 1135043453861691470) (lf 12685090993) (lf 12685090993)) (node (lf 57731273498665) (lf 990873291411587086) (lf 57731273498665) (lf 57731273498665)) (lf 3211601)) (node (node (lf 1384489) (lf 1035940071326973980) (lf 1384489) (lf 1384489)) (node (lf 5302231115) (lf 1022405085738827788) (lf 5302231115) (lf 5302231115)) (node (lf 2072813) (lf 84672327663636) (lf 2072813) (lf 2072813)) (lf 3391869))) (node (node (node (lf 1384581) (lf 12483338324) (lf 1384581) (lf 1384581)) (node (lf 132503030849705) (lf 1144013269854961716) (lf 132503030849705) (lf 132503030849705)) (node (lf 119311441748119) (lf 15235022880) (lf 119311441748119) (lf 119311441748119)) (node (lf 13872496543863466033208) (lf 999902481704517658) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 3422773267) (lf 125353251864660) (lf 3422773267) (lf 3422773267)) (node (lf 11511308765289616048152) (lf 1117015865373425760) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 123710025179297) (lf 1859804) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211543) (lf 14765391920) (lf 3211543) (lf 3211543))) (node (node (lf 18143888187405) (lf 1117019160351539302) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613893) (lf 1135033558256894036) (lf 1613893) (lf 1613893)) (node (lf 136904835915977) (lf 7010483402019495477262) (lf 136904835915977) (lf 136904835915977)) (lf 3277145)) (node (node (lf 12416524453) (lf 117653784674332) (lf 12416524453) (lf 12416524453)) (node (lf 121509793849485) (lf 1022413881966198798) (lf 121509793849485) (lf 121509793849485)) (node (lf 17114718439) (lf 7969840197942238478356) (lf 17114718439) (lf 17114718439)) (lf 95666571690012))))) (node (node (node (node (node (lf 286725) (lf 9060335644) (lf 286725) (lf 286725)) (node (lf 1400875) (lf 1135030259721961500) (lf 1400875) (lf 1400875)) (node (lf 130306960629957) (lf 124809334865934) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856913489) (lf 990896381558767636) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1384601) (lf 12483354714) (lf 1384601) (lf 1384601)) (node (lf 16174686377) (lf 1144013269855010868) (lf 16174686377) (lf 16174686377)) (node (lf 118211661586583) (lf 1022421580024102948) (lf 118211661586583) (lf 118211661586583)) (node (lf 136904835801273) (lf 8560145018799807512602) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10403111059) (lf 131950455947348) (lf 10403111059) (lf 10403111059)) (node (lf 1515689) (lf 1117018064396681316) (lf 1515689) (lf 1515689)) (node (lf 123709622460577) (lf 15571116136) (lf 123709622460577) (lf 123709622460577)) (node (lf 3359007) (lf 103366441533496) (lf 3359007) (lf 3359007))) (node (node (lf 2214813719) (lf 1135039055815114757) (lf 2214813719) (lf 2214813719)) (node (lf 97926681079912863791333380) (lf 1144050653250650196) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136904835899561) (lf 87970459942926) (lf 136904835899561) (lf 136904835899561)) (lf 3473755))) (node (node (node (lf 1335431) (lf 139647037456412) (lf 1335431) (lf 1335431)) (node (lf 12685025421) (lf 102266259062830) (lf 12685025421) (lf 12685025421)) (node (lf 62127843434573) (lf 1022435872601735188) (lf 62127843434573) (lf 62127843434573)) (node (lf 974965) (lf 7010456384819777716246) (lf 974965) (lf 974965))) (node (node (lf 11476885643) (lf 138550948454524) (lf 11476885643) (lf 11476885643)) (node (lf 1466515) (lf 112162669019212) (lf 1466515) (lf 1466515)) (node (lf 103972048106303450790821912) (lf 1022418282294476848) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1711436586065690684) (lf 990893083829141536) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1237015) (lf 1080981567239487574) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 1080976068271833164) (lf 1548349) (lf 1548349)) (node (lf 107598678076773038304280612) (lf 990874390789013516) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522869) (lf 990906279982137406) (lf 3522869) (lf 3522869))) (node (node (lf 15100813465) (lf 918829986595848220) (lf 15100813465) (lf 15100813465)) (node (lf 1035937878814244998) (lf 1135039055815114842) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941731) (lf 7969849201842958352398) (lf 1941731) (lf 1941731)) (lf 3408231))) (node (node (node (lf 1613957) (lf 1144009971790233646) (lf 1613957) (lf 1613957)) (node (lf 25841409253391) (lf 963865983809404974) (lf 25841409253391) (lf 25841409253391)) (node (lf 1080978823225868432) (lf 1044959918186889238) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8389599349) (lf 7969849206241004863510) (lf 8389599349) (lf 8389599349))) (node (node (lf 95667176464518) (lf 1135019264605519877) (lf 95667176464518) (lf 95667176464518)) (node (lf 134702591025317) (lf 138550948364366) (lf 134702591025317) (lf 134702591025317)) (node (lf 1558312547387064394) (lf 15235219512) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 140204511576254) (lf 118757993938976) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 10268893333) (lf 138547391594586) (lf 10268893333) (lf 10268893333)) (node (lf 1564847) (lf 1080981565829988430) (lf 1564847) (lf 1564847)) (node (lf 108203214782563847118798886) (lf 999902480764993548) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227975) (lf 14899789894) (lf 3227975) (lf 3227975))) (node (node (lf 8412526037914533249156) (lf 123157785346076) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14027399367) (lf 9150666050922397696102) (lf 14027399367) (lf 14027399367)) (node (lf 8389501029) (lf 5903633724897170210836) (lf 8389501029) (lf 8389501029)) (lf 3424627))) (node (node (node (lf 598033) (lf 1116991671687872519) (lf 598033) (lf 598033)) (node (lf 8781442908838841073806) (lf 102266661617716) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12544308436063486623764) (lf 1022407286104293408) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8523817079) (lf 999887088541499418) (lf 8523817079) (lf 8523817079))) (node (node (lf 14026940559) (lf 138546787237893) (lf 14026940559) (lf 14026940559)) (node (lf 12819259543) (lf 1144031965579558998) (lf 12819259543) (lf 12819259543)) (node (lf 1843297) (lf 1022435876628267088) (lf 1843297) (lf 1843297)) (node (lf 3244301) (lf 8560172046994641551398) (lf 3244301) (lf 3244301))) (node (node (lf 10403070090) (lf 1080989263955099748) (lf 10403070090) (lf 10403070090)) (node (lf 104466222612656) (lf 1135024762163740756) (lf 104466222612656) (lf 104466222612656)) (node (lf 62129454227529) (lf 7010438366023221690382) (lf 62129454227529) (lf 62129454227529)) (lf 3391829)) (node (node (lf 3288670245) (lf 123151745400860) (lf 3288670245) (lf 3288670245)) (node (lf 13758980235) (lf 1022421578413490188) (lf 13758980235) (lf 13758980235)) (node (lf 7584211023) (lf 990879888884105236) (lf 7584211023) (lf 7584211023)) (lf 3359103)))) (node (node (node (node (lf 548871) (lf 8926216220) (lf 548871) (lf 548871)) (node (lf 1400995) (lf 1080990361923141660) (lf 1400995) (lf 1400995)) (node (lf 8117504253868195217548) (lf 16845488142) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13577312605488510992432) (lf 999906879348441108) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1138699) (lf 123157785665632) (lf 1138699) (lf 1138699)) (node (lf 16174686377) (lf 8486529193584326639668) (lf 16174686377) (lf 16174686377)) (node (lf 972895731106496662) (lf 1044959919126413348) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1121530463204868280) (lf 999913476820959258) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 14161240211) (lf 138546787287045) (lf 14161240211) (lf 14161240211)) (node (lf 12416622761) (lf 1117019163908309094) (lf 12416622761) (lf 12416622761)) (node (lf 1013431976446263456) (lf 990869992742436876) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3178789) (lf 14765457464) (lf 3178789) (lf 3178789))) (node (node (lf 4228128791) (lf 1144046255204073479) (lf 4228128791) (lf 4228128791)) (node (lf 918844288368394372) (lf 8486529212276024311894) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9150666052579048063144) (lf 7305658328797149446158) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3375457))) (node (node (node (lf 1597579) (lf 918829990421299246) (lf 1597579) (lf 1597579)) (node (lf 846773498378748044) (lf 1080966176828162094) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 62128917192781) (lf 15234924564) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056437) (lf 8559982887014198624278) (lf 2056437) (lf 2056437))) (node (node (lf 9887580933094851559428) (lf 112159112151116) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 31339638579221) (lf 1080976073238118476) (lf 31339638579221) (lf 31339638579221)) (node (lf 136904298930391) (lf 1022435874480783408) (lf 136904298930391) (lf 136904298930391)) (node (lf 1139548161054703804) (lf 999902482107170848) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 14429642899) (lf 1135024762163740677) (lf 14429642899) (lf 14429642899)) (node (lf 1548475) (lf 1080976068271882316) (lf 1548475) (lf 1548475)) (node (lf 134705812644037) (lf 7969687071156861091852) (lf 134705812644037) (lf 134705812644037)) (node (lf 3277113) (lf 127556100358206) (lf 3277113) (lf 3277113))) (node (node (lf 2885984291) (lf 1135002771930857500) (lf 2885984291) (lf 2885984291)) (node (lf 1646665) (lf 8486529217773582450784) (lf 1646665) (lf 1646665)) (node (lf 1958115) (lf 104463134605326) (lf 1958115) (lf 1958115)) (lf 3309929))) (node (node (node (lf 581639) (lf 98964972617780) (lf 581639) (lf 581639)) (node (lf 91277957943849737030778894) (lf 1080959575597465646) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1728595) (lf 1022407285701640218) (lf 1728595) (lf 1728595)) (node (lf 8389566565) (lf 104463671476246) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214731791) (lf 5637783557) (lf 2214731791) (lf 2214731791)) (node (lf 6936804533563976614036) (lf 123157785346132) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 139103322218701) (lf 16845865020) (lf 139103322218701) (lf 139103322218701)) (node (lf 3416479) (lf 127554087092256) (lf 3416479) (lf 3416479))) (node (node (lf 10805780629) (lf 139646433181703) (lf 10805780629) (lf 10805780629)) (node (lf 17114325179) (lf 138546787336270) (lf 17114325179) (lf 17114325179)) (node (lf 131407143297191) (lf 8560172032700990390284) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375437) (lf 127557308317776) (lf 3375437) (lf 3375437))) (node (node (lf 10847144904496058220550) (lf 136351925075996) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14564270277) (lf 9372063008604333998182) (lf 14564270277) (lf 14564270277)) (node (lf 16980517101) (lf 82473304375316) (lf 16980517101) (lf 16980517101)) (lf 3375481))) (node (node (node (lf 1106053) (lf 1144013270325116980) (lf 1106053) (lf 1106053)) (node (lf 62125695688745) (lf 1035930180957028404) (lf 62125695688745) (lf 62125695688745)) (node (lf 1761367) (lf 1022420480244023328) (lf 1761367) (lf 1761367)) (node (lf 8523800663) (lf 96767358402586) (lf 8523800663) (lf 8523800663))) (node (node (lf 11879587985) (lf 139646433083399) (lf 11879587985) (lf 11879587985)) (node (lf 104465954128022) (lf 131953878499418) (lf 104465954128022) (lf 104465954128022)) (node (lf 193520556703776) (lf 15235416144) (lf 193520556703776) (lf 193520556703776)) (node (lf 3178773) (lf 103365904662576) (lf 3178773) (lf 3178773))) (node (node (lf 102264984453258) (lf 1135032458745249797) (lf 102264984453258) (lf 102264984453258)) (node (lf 103366442483872) (lf 1144037459110920276) (lf 103366442483872) (lf 103366442483872)) (node (lf 66528037642281) (lf 5903651735997144842254) (lf 66528037642281) (lf 66528037642281)) (lf 3408215)) (node (node (lf 7046832169) (lf 139646433083420) (lf 7046832169) (lf 7046832169)) (node (lf 42336231399437) (lf 1044959917515800588) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449927727) (lf 8560027921910960783380) (lf 7449927727) (lf 7449927727)) (lf 3473791)))) (node (node (node (node (lf 548883) (lf 126452897726492) (lf 548883) (lf 548883)) (node (lf 12550758563) (lf 1135043453861691420) (lf 12550758563) (lf 12550758563)) (node (lf 8707854109071898083468) (lf 1022407285298987028) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057660081) (lf 8560262109091584475156) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 80396297311661228071944203) (lf 126456320532582) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 3557187603) (lf 8855473082258443518004) (lf 3557187603) (lf 3557187603)) (node (lf 53332287348821) (lf 1022421580158320678) (lf 53332287348821) (lf 53332287348821)) (node (lf 1007707) (lf 122060555894810) (lf 1007707) (lf 1007707))) (node (node (lf 83417800140907063963435012) (lf 139647037456468) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16711622809) (lf 1135039059975962736) (lf 16711622809) (lf 16711622809)) (node (lf 1876195) (lf 5903624713299868942348) (lf 1876195) (lf 1876195)) (node (lf 3309863) (lf 8560172059089269456956) (lf 3309863) (lf 3309863))) (node (node (lf 4228079631) (lf 1144050653250650117) (lf 4228079631) (lf 4228079631)) (node (lf 1026932878649892996) (lf 9372026971011221946454) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9150666052578913616040) (lf 8560081961807954444302) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3514795))) (node (node (node (lf 7158066364012550996100) (lf 1008901982968873006) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062952877562298508) (lf 963865983540903982) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 101553901350691461164236816) (lf 1022407285433204758) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2056419) (lf 7674566193072293806102) (lf 2056419) (lf 2056419))) (node (node (lf 13758472331) (lf 112159112249420) (lf 13758472331) (lf 13758472331)) (node (lf 33538661720085) (lf 12482936910) (lf 33538661720085) (lf 33538661720085)) (node (lf 136904298930377) (lf 16845766704) (lf 136904298930377) (lf 136904298930377)) (node (lf 1720444884832141422) (lf 999903581618815008) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 3825410071) (lf 125353251864666) (lf 3825410071) (lf 3825410071)) (node (lf 1548469) (lf 9371981929517390020684) (lf 1548469) (lf 1548469)) (node (lf 9003074085041039229124) (lf 6936696424625011425292) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3547567) (lf 8560226106682844512324) (lf 3547567) (lf 3547567))) (node (node (lf 12013838499) (lf 98962086723612) (lf 12013838499) (lf 12013838499)) (node (lf 7047028807) (lf 9298240000213807661152) (lf 7047028807) (lf 7047028807)) (node (lf 1859755) (lf 108861181181966) (lf 1859755) (lf 1859755)) (lf 3506539))) (node (node (node (lf 1630343) (lf 963869285229969460) (lf 1630343) (lf 1630343)) (node (lf 131403519221927) (lf 9298167915131978907694) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430134467) (lf 1022420479841370138) (lf 14430134467) (lf 14430134467)) (node (lf 7852564533) (lf 14765178902) (lf 7852564533) (lf 7852564533))) (node (node (lf 3288473613) (lf 6040436741) (lf 3288473613) (lf 3288473613)) (node (lf 9002857884217955877012) (lf 136351925076052) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16913244364) (lf 1044942873944719428) (lf 16913244364) (lf 16913244364)) (node (lf 3211529) (lf 7010609514903689986084) (lf 3211529) (lf 3211529))) (node (node (lf 14563942553) (lf 1080987064797626464) (lf 14563942553) (lf 14563942553)) (node (lf 12819308721) (lf 1135033558256894030) (lf 12819308721) (lf 12819308721)) (node (lf 1908841) (lf 127552744914956) (lf 1908841) (lf 1908841)) (node (lf 3440975) (lf 1818844) (lf 3440975) (lf 3440975))) (node (node (lf 15503515811) (lf 112155823800348) (lf 15503515811) (lf 15503515811)) (node (lf 15638143177) (lf 1022398488668962828) (lf 15638143177) (lf 15638143177)) (node (lf 15906676941) (lf 7969687075554907602964) (lf 15906676941) (lf 15906676941)) (lf 3187075))) (node (node (node (lf 1646727) (lf 12483338318) (lf 1646727) (lf 1646727)) (node (lf 1450159) (lf 1144016572014116916) (lf 1450159) (lf 1450159)) (node (lf 103367511405016791359471638) (lf 124809335013408) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 66527500640313) (lf 7674692296060883664922) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1543675923) (lf 8926216276) (lf 1543675923) (lf 1543675923)) (node (lf 1515577) (lf 1026943872825852000) (lf 1515577) (lf 1515577)) (node (lf 123710025212113) (lf 15235481688) (lf 123710025212113) (lf 123710025212113)) (node (lf 3293461) (lf 114361021104176) (lf 3293461) (lf 3293461))) (node (node (lf 15944730714125) (lf 1144039658738401380) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624713411) (lf 1144039658134208596) (lf 13624713411) (lf 13624713411)) (node (lf 128108608659657) (lf 990876589946519566) (lf 128108608659657) (lf 128108608659657)) (lf 3178841)) (node (node (lf 12416524455) (lf 136347495596060) (lf 12416524455) (lf 12416524455)) (node (lf 12249124496039062568972) (lf 1022401787338113038) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16175194343) (lf 990893083023835156) (lf 16175194343) (lf 16175194343)) (lf 117656804573189)))) (node (node (node (node (lf 1335429) (lf 136348502523932) (lf 1335429) (lf 1335429)) (node (lf 12684976269) (lf 918836590242529326) (lf 12684976269) (lf 12684976269)) (node (lf 12322920481182758551566) (lf 1022420479438716948) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8892402629997261095088) (lf 14765162516) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 13624254603) (lf 136351925075973) (lf 13624254603) (lf 13624254603)) (node (lf 12148170915) (lf 9372080995515052818484) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769429) (lf 1022431475763118118) (lf 66526963769429) (lf 66526963769429)) (node (lf 2072701) (lf 90170691190816) (lf 2072701) (lf 2072701))) (node (node (lf 83572884127876) (lf 1026938371710943318) (lf 83572884127876) (lf 83572884127876)) (node (lf 9224227824150620029098) (lf 1144052856300486780) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876069) (lf 7969660049559096819724) (lf 1876069) (lf 1876069)) (node (lf 3211569) (lf 118759872987196) (lf 3211569) (lf 3211569))) (node (node (lf 6509830173) (lf 1144052852743716988) (lf 6509830173) (lf 6509830173)) (node (lf 98531217785703672605851654) (lf 1080990361923141722) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909387) (lf 990895281644470286) (lf 909387) (lf 909387)) (lf 3457381))) (node (node (node (lf 565253) (lf 1116988374025961518) (lf 565253) (lf 565253)) (node (lf 26941189349391) (lf 1135002771931119662) (lf 26941189349391) (lf 26941189349391)) (node (lf 132506252353737) (lf 1022431474689376278) (lf 132506252353737) (lf 132506252353737)) (node (lf 1859763) (lf 87970996813846) (lf 1859763) (lf 1859763))) (node (node (lf 5301985295) (lf 1035940073541779532) (lf 5301985295) (lf 5301985295)) (node (lf 103916265447589) (lf 125356808634446) (lf 103916265447589) (lf 103916265447589)) (node (lf 1117015867454570648) (lf 1022431476971077688) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 14093884496544902529086) (lf 990900780410650656) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 5972893717) (lf 131948912263173) (lf 5972893717) (lf 5972893717)) (node (lf 8523341871) (lf 138546787287118) (lf 8523341871) (lf 8523341871)) (node (lf 9003074083391570215076) (lf 999887087601975308) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260741) (lf 127556503011396) (lf 3260741) (lf 3260741))) (node (node (lf 10773348927599102173188) (lf 12482887708) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 5973352521) (lf 9298240002412830916708) (lf 5973352521) (lf 5973352521)) (node (lf 1941613) (lf 118756785979406) (lf 1941613) (lf 1941613)) (lf 3457393))) (node (node (node (lf 335877) (lf 1026919677798285319) (lf 335877) (lf 335877)) (node (lf 105015105872015) (lf 9298239972726016966702) (lf 105015105872015) (lf 105015105872015)) (node (lf 46734814781461) (lf 124809334964250) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712114357) (lf 7010483408616565243930) (lf 16712114357) (lf 16712114357))) (node (node (lf 5436219409) (lf 126452763508814) (lf 5436219409) (lf 5436219409)) (node (lf 12819308711) (lf 1026938375267713110) (lf 12819308711) (lf 12819308711)) (node (lf 139653010940118) (lf 124809335324742) (lf 139653010940118) (lf 139653010940118)) (node (lf 3326217) (lf 96768163708966) (lf 3326217) (lf 3326217))) (node (node (lf 6107144219) (lf 1035953267681312868) (lf 6107144219) (lf 6107144219)) (node (lf 12685090977) (lf 1144052852273938510) (lf 12685090977) (lf 12685090977)) (node (lf 66528037642343) (lf 8559955861018387841038) (lf 66528037642343) (lf 66528037642343)) (lf 3244369)) (node (node (lf 2751782949) (lf 1080976068271767580) (lf 2751782949) (lf 2751782949)) (node (lf 6107537483) (lf 1022407284762116108) (lf 6107537483) (lf 6107537483)) (node (lf 1941709) (lf 6789122476433113088020) (lf 1941709) (lf 1941709)) (lf 3416479))) (node (node (node (lf 1646725) (lf 12483354708) (lf 1646725) (lf 1646725)) (node (lf 11879702673) (lf 963869282075836468) (lf 11879702673) (lf 11879702673)) (node (lf 122610110881991) (lf 1022408385884373028) (lf 122610110881991) (lf 122610110881991)) (node (lf 13872496542763149099064) (lf 103364428267546) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10134659219) (lf 125353386082388) (lf 10134659219) (lf 10134659219)) (node (lf 1405189058262794264) (lf 1135030263882940512) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 123710025113761) (lf 2056412) (lf 123710025113761) (lf 123710025113761)) (node (lf 3277079) (lf 14899609648) (lf 3277079) (lf 3277079))) (node (node (lf 33537319477269) (lf 1135033558861054054) (lf 33537319477269) (lf 33537319477269)) (node (lf 55531042021443) (lf 1144040757645852756) (lf 55531042021443) (lf 55531042021443)) (node (lf 136904835915945) (lf 7674566188674247294990) (lf 136904835915945) (lf 136904835915945)) (lf 3342681)) (node (node (lf 15637749925) (lf 1080981565829988380) (lf 15637749925) (lf 15637749925)) (node (lf 121510062301381) (lf 1022425976594284558) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040911023) (lf 990895282047123476) (lf 16040911023) (lf 16040911023)) (lf 98965106622492))))) (node (node (node (node (node (lf 548869) (lf 9060384796) (lf 548869) (lf 548869)) (node (lf 3154468875) (lf 1035953265466703900) (lf 3154468875) (lf 3154468875)) (node (lf 121509793800333) (lf 124809469083662) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129722695761) (lf 104463537258516) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1646745) (lf 123157785346053) (lf 1646745) (lf 1646745)) (node (lf 1450129) (lf 1144013269855060020) (lf 1450129) (lf 1450129)) (node (lf 122609976533143) (lf 936838889090973732) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905574121688) (lf 104463939911706) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 12013723795) (lf 136347495596037) (lf 12013723795) (lf 12013723795)) (node (lf 1515673) (lf 1135032462906196068) (lf 1515673) (lf 1515673)) (node (lf 8302034753247350751392) (lf 5903597691702104670220) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3211553) (lf 104465953177656) (lf 3211553) (lf 3211553))) (node (node (lf 2214813711) (lf 1135039056419192944) (lf 2214813711) (lf 2214813711)) (node (lf 97926681115941660810297348) (lf 1144052852273938516) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136905372803273) (lf 7674584203072756809742) (lf 136905372803273) (lf 136905372803273)) (lf 3490139))) (node (node (node (lf 1597575) (lf 810743599364210734) (lf 1597575) (lf 1597575)) (node (lf 15906250893) (lf 1008908582790103086) (lf 15906250893) (lf 15906250893)) (node (lf 62127843434569) (lf 124809469132820) (lf 62127843434569) (lf 62127843434569)) (node (lf 958547) (lf 7969687076654419230742) (lf 958547) (lf 958547))) (node (node (lf 13624369291) (lf 139650460065918) (lf 13624369291) (lf 13624369291)) (node (lf 12550824099) (lf 1008918479200059468) (lf 12550824099) (lf 12550824099)) (node (lf 103972048137830297584074776) (lf 1022424879364341808) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 139104664527069) (lf 8560118000500578123808) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10256777027746147745798) (lf 1080981567373705302) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 68723570810909) (lf 8486466156383682871372) (lf 68723570810909) (lf 68723570810909)) (node (lf 107598382910851810972958756) (lf 5903651734897633214476) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3178809) (lf 122060556189758) (lf 3178809) (lf 3178809))) (node (node (lf 15100813457) (lf 95663149137948) (lf 15100813457) (lf 15100813457)) (node (lf 8486466154191170060422) (lf 1144046255204073562) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056429) (lf 990896381156114446) (lf 2056429) (lf 2056429)) (lf 3424615))) (node (node (node (lf 122887) (lf 102266662068276) (lf 122887) (lf 122887)) (node (lf 34637770711055) (lf 9298122879135705120814) (lf 34637770711055) (lf 34637770711055)) (node (lf 1080987069898653840) (lf 15234940950) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 8121131109) (lf 990896381692985366) (lf 8121131109) (lf 8121131109))) (node (node (lf 95667109314694) (lf 1135019265209892940) (lf 95667109314694) (lf 95667109314694)) (node (lf 134702591025301) (lf 139650460008526) (lf 134702591025301) (lf 134702591025301)) (node (lf 1558312547387064346) (lf 124809335242812) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 1148555359906676926) (lf 122060555943968) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10805780631) (lf 138546787336199) (lf 10805780631) (lf 10805780631)) (node (lf 2089151) (lf 1135024762163740750) (lf 2089151) (lf 2089151)) (node (lf 108203214782563297027211302) (lf 103363488743436) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3260743) (lf 127556637229126) (lf 3260743) (lf 3260743))) (node (node (lf 1368103) (lf 125356808634396) (lf 1368103) (lf 1368103)) (node (lf 14564270279) (lf 9298240003512342544486) (lf 14564270279) (lf 14564270279)) (node (lf 7315693645) (lf 6789077440436839301140) (lf 7315693645) (lf 7315693645)) (lf 3473779))) (node (node (node (lf 335897) (lf 1135006070465789957) (lf 335897) (lf 335897)) (node (lf 8781505959783715651726) (lf 102266661666868) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 102762974708232082422267924) (lf 1022408385615937568) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8121147495) (lf 87971265249306) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805715085) (lf 138547391594574) (lf 10805715085) (lf 10805715085)) (node (lf 12013854871) (lf 123157785346138) (lf 12013854871) (lf 12013854871)) (node (lf 53332287299617) (lf 124809335406672) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260685) (lf 14765309990) (lf 3260685) (lf 3260685))) (node (node (lf 12483518610) (lf 1117018059967332357) (lf 12483518610) (lf 12483518610)) (node (lf 104466222612640) (lf 136347495645268) (lf 104466222612640) (lf 104466222612640)) (node (lf 66527500738633) (lf 990874390923231246) (lf 66527500738633) (lf 66527500738633)) (lf 3424597)) (node (node (lf 3825541157) (lf 131948912164892) (lf 3825541157) (lf 3825541157)) (node (lf 112163810721930) (lf 1022425976460066828) (lf 112163810721930) (lf 112163810721930)) (node (lf 7584210991) (lf 999887088138846228) (lf 7584210991) (lf 7584210991)) (lf 3383707)))) (node (node (node (node (lf 155659) (lf 9060433948) (lf 155659) (lf 155659)) (node (lf 1532075) (lf 1117019159478976540) (lf 1532075) (lf 1532075)) (node (lf 8707800064226900869260) (lf 1022399588717477908) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13577312605488510795824) (lf 8560172037099036901396) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1006739467) (lf 125356808634373) (lf 1006739467) (lf 1006739467)) (node (lf 16174686353) (lf 8855464075059188760628) (lf 16174686353) (lf 16174686353)) (node (lf 999917878962077846) (lf 15235055652) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 136904768684216) (lf 114359544709146) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 7748434236364146507923) (lf 138547391594580) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416622745) (lf 1135033562417823846) (lf 12416622745) (lf 12416622745)) (node (lf 1013430876934635680) (lf 999877191997177868) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3195173) (lf 14899675192) (lf 3195173) (lf 3195173))) (node (node (lf 4228128783) (lf 1144046255808168048) (lf 4228128783) (lf 4228128783)) (node (lf 8412634141899923931268) (lf 9150611998930776129622) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8855486620552901755048) (lf 7674593210272011567118) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3408225))) (node (node (node (lf 1335443) (lf 95666437734446) (lf 1335443) (lf 1335443)) (node (lf 1062952877965000868) (lf 1116994973847191598) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 101553310987325458780586000) (lf 16845537300) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007267) (lf 84672461881366) (lf 2007267) (lf 2007267))) (node (node (lf 81000833945388945089052676) (lf 112159246368844) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 33538930286629) (lf 1117004870257147980) (lf 33538930286629) (lf 33538930286629)) (node (lf 123709622509721) (lf 124809335144496) (lf 123709622509721) (lf 123709622509721)) (node (lf 1139548161054572732) (lf 103364830920736) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 963853893275631750) (lf 1135024762163740679) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16980091067) (lf 1144026463994593356) (lf 16980091067) (lf 16980091067)) (node (lf 134705812644005) (lf 990876589812301836) (lf 134705812644005) (lf 134705812644005)) (node (lf 3309881) (lf 999907982081310788) (lf 3309881) (lf 3309881))) (node (node (lf 3422855203) (lf 102266661404700) (lf 3422855203) (lf 3422855203)) (node (lf 4899528773) (lf 8855464099248444571744) (lf 4899528773) (lf 4899528773)) (node (lf 1958091) (lf 999906878945787918) (lf 1958091) (lf 1958091)) (lf 3342697))) (node (node (node (lf 1171591) (lf 98964972666932) (lf 1171591) (lf 1171591)) (node (lf 97318524510351) (lf 1116988373153300526) (lf 97318524510351) (lf 97318524510351)) (node (lf 5839167571) (lf 1022408385213284378) (lf 5839167571) (lf 5839167571)) (node (lf 8389566549) (lf 990900779739562006) (lf 8389566549) (lf 8389566549))) (node (node (lf 3288473615) (lf 8926167118) (lf 3288473615) (lf 3288473615)) (node (lf 9002857885867424759972) (lf 125356808634452) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15034196172) (lf 936853182742134846) (lf 15034196172) (lf 15034196172)) (node (lf 3514795) (lf 7674593222366639472676) (lf 3514795) (lf 3514795))) (node (node (lf 12416393365) (lf 139647037456474) (lf 12416393365) (lf 12416393365)) (node (lf 12819341497) (lf 139646433181774) (lf 12819341497) (lf 12819341497)) (node (lf 1071984270166999238) (lf 114358605185036) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3457357) (lf 1044956074325377112) (lf 3457357) (lf 3457357))) (node (node (lf 11745435815) (lf 138550948364316) (lf 11745435815) (lf 11745435815)) (node (lf 15638012101) (lf 9372081023002843512934) (lf 15638012101) (lf 15638012101)) (node (lf 16175177933) (lf 5903651739295679725588) (lf 16175177933) (lf 16175177933)) (lf 3408249))) (node (node (node (lf 1187975) (lf 1144013269854748679) (lf 1187975) (lf 1187975)) (node (lf 1369121227842846736) (lf 1080966177230815284) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 48934106488855) (lf 1022425977802244128) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798679) (lf 990893083426488346) (lf 7986798679) (lf 7986798679))) (node (node (lf 14027071633) (lf 117653516222469) (lf 14027071633) (lf 14027071633)) (node (lf 101167016493206) (lf 136351925076058) (lf 101167016493206) (lf 101167016493206)) (node (lf 1585320401054597152) (lf 124809335472216) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3195157) (lf 104465416306736) (lf 3195157) (lf 3195157))) (node (node (lf 18143888236565) (lf 1135032459349426276) (lf 18143888236565) (lf 18143888236565)) (node (lf 1597507) (lf 1035953265466703956) (lf 1597507) (lf 1597507)) (node (lf 108807751456828358694338600) (lf 6936669404126758780942) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3424599)) (node (node (lf 7046897705) (lf 117653516222492) (lf 7046897705) (lf 7046897705)) (node (lf 44535388872717) (lf 15234859020) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735119) (lf 90169885884436) (lf 8523735119) (lf 8523735119)) (lf 3506559)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131950321729564) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550758539) (lf 1144052852273938460) (lf 12550758539) (lf 12550758539)) (node (lf 44535523106831) (lf 1022408384810631188) (lf 44535523106831) (lf 44535523106831)) (node (lf 132506789224625) (lf 118757188632596) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 9597722763) (lf 126456320548966) (lf 9597722763) (lf 9597722763)) (node (lf 1378130076700524562) (lf 9150620987438333214772) (lf 1378130076700524562) (lf 1378130076700524562)) (node (lf 66526426882133) (lf 1022424878693253158) (lf 66526426882133) (lf 66526426882133)) (node (lf 2072827) (lf 14765211674) (lf 2072827) (lf 2072827))) (node (node (lf 83418980732527781374738436) (lf 117656670388310) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105016045559963) (lf 1144046259230720112) (lf 105016045559963) (lf 105016045559963)) (node (lf 1892579) (lf 6936642381429482881036) (lf 1892579) (lf 1892579)) (node (lf 3162411) (lf 107764756545596) (lf 3162411) (lf 3162411))) (node (node (lf 4228046863) (lf 1144050653720461432) (lf 4228046863) (lf 4228046863)) (node (lf 1630279) (lf 1135030259721961562) (lf 1630279) (lf 1630279)) (node (lf 909421) (lf 96766553096206) (lf 909421) (lf 909421)) (lf 3375461))) (node (node (node (lf 106501) (lf 1026916381478387758) (lf 106501) (lf 106501)) (node (lf 1062952877964951692) (lf 95663552053294) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 132506252353741) (lf 1022408384944848918) (lf 132506252353741) (lf 132506252353741)) (node (lf 2056403) (lf 7969714098252183502870) (lf 2056403) (lf 2056403))) (node (node (lf 13758505101) (lf 112159246467148) (lf 13758505101) (lf 13758505101)) (node (lf 93091568007182266614972436) (lf 117660227125326) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 136904298930329) (lf 1022420481854636088) (lf 136904298930329) (lf 136904298930329)) (node (lf 14093884496544902529086) (lf 104464342564896) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 5972893719) (lf 125353386082394) (lf 5972893719) (lf 5972893719)) (node (lf 16980091061) (lf 9372026965513663807564) (lf 16980091061) (lf 16980091061)) (node (lf 9003074085041039229092) (lf 7674566187574735667212) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3178821) (lf 114362363281476) (lf 3178821) (lf 3178821))) (node (node (lf 11476983971) (lf 1135006070465789980) (lf 11476983971) (lf 11476983971)) (node (lf 5436416069) (lf 8855473108646722584676) (lf 5436416069) (lf 5436416069)) (node (lf 2056395) (lf 990906276760911886) (lf 2056395) (lf 2056395)) (lf 3285391))) (node (node (node (lf 335879) (lf 98964972716084) (lf 335879) (lf 335879)) (node (lf 105015240155279) (lf 9371972905825460846638) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430134419) (lf 1022425977399590938) (lf 14430134419) (lf 14430134419)) (node (lf 7852433461) (lf 14899396630) (lf 7852433461) (lf 7852433461))) (node (node (lf 5435957261) (lf 8926216270) (lf 5435957261) (lf 5435957261)) (node (lf 9002857885867424645268) (lf 138550948364372) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 138553499295948) (lf 15235317828) (lf 138553499295948) (lf 138553499295948)) (node (lf 3227913) (lf 103365099356196) (lf 3227913) (lf 3227913))) (node (node (lf 14564139161) (lf 1080987064931844192) (lf 14564139161) (lf 14564139161)) (node (lf 12819308705) (lf 1144040757645852750) (lf 12819308705) (lf 12819308705)) (node (lf 62129454243941) (lf 5903624714399380570126) (lf 62129454243941) (lf 62129454243941)) (node (lf 3457359) (lf 15571058792) (lf 3457359) (lf 3457359))) (node (node (lf 15503581351) (lf 963882476215304220) (lf 15503581351) (lf 15503581351)) (node (lf 8560262142083443769540) (lf 1022399588180606988) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1941733) (lf 990876590349172756) (lf 1941733) (lf 1941733)) (lf 3219847))) (node (node (node (lf 1187973) (lf 12483354702) (lf 1187973) (lf 1187973)) (node (lf 16174686383) (lf 9371864822732938641460) (lf 16174686383) (lf 16174686383)) (node (lf 12618104419007622332438) (lf 124809469231136) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 13872496543863466164312) (lf 7969840201240773361690) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1812111379) (lf 9060434004) (lf 1812111379) (lf 1812111379)) (node (lf 66524279119913) (lf 1035951072080609376) (lf 66524279119913) (lf 66524279119913)) (node (lf 123710025212065) (lf 15235530972) (lf 123710025212065) (lf 123710025212065)) (node (lf 3326229) (lf 118759067680816) (lf 3326229) (lf 3326229))) (node (node (lf 33537051025429) (lf 1080990363332509798) (lf 33537051025429) (lf 33537051025429)) (node (lf 13624729795) (lf 1080990361923141716) (lf 13624729795) (lf 13624729795)) (node (lf 136905372803303) (lf 999883789201260558) (lf 136905372803303) (lf 136905372803303)) (lf 3211609)) (node (node (lf 15637749927) (lf 138546787287068) (lf 15637749927) (lf 15637749927)) (node (lf 12249124497688531337228) (lf 1022405085873045518) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 17114734831) (lf 101165002326036) (lf 17114734831) (lf 17114734831)) (lf 139647037456389)))) (node (node (node (node (lf 1597573) (lf 138547391594524) (lf 1597573) (lf 1597573)) (node (lf 12685025445) (lf 102266258964526) (lf 12685025445) (lf 12685025445)) (node (lf 12322920480632667160590) (lf 1022425976996937748) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1085498367919390896) (lf 14899380244) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10403045515) (lf 136351925182584) (lf 10403045515) (lf 10403045515)) (node (lf 12148170899) (lf 112162668920908) (lf 12148170899) (lf 12148170899)) (node (lf 66526426865737) (lf 1022435873809694758) (lf 66526426865737) (lf 66526426865737)) (node (lf 1711436586065756268) (lf 6789149504627947126816) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 810731505810817156) (lf 1026938371845161046) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9224227824150619963546) (lf 112155823816780) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 59930430971973) (lf 990873291277369356) (lf 59930430971973) (lf 59930430971973)) (node (lf 3260721) (lf 14765490236) (lf 3260721) (lf 3260721))) (node (node (lf 6509830169) (lf 1144052852273938439) (lf 6509830169) (lf 6509830169)) (node (lf 98531217821732469624815622) (lf 1117019159478976602) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 614443) (lf 8560136005003482988558) (lf 614443) (lf 614443)) (lf 3506533))) (node (node (node (lf 1155205) (lf 1116988373152940039) (lf 1155205) (lf 1155205)) (node (lf 34637904994343) (lf 1144009971320078382) (lf 34637904994343) (lf 34637904994343)) (node (lf 132506252353681) (lf 1022435872735952918) (lf 132506252353681) (lf 132506252353681)) (node (lf 1728691) (lf 7305658333195195957270) (lf 1728691) (lf 1728691))) (node (node (lf 81605370723237347941498886) (lf 1080976069681348684) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 103916265447573) (lf 126456320278606) (lf 103916265447573) (lf 103916265447573)) (node (lf 1117012018962432152) (lf 1022435875017654328) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 140203773386943) (lf 108862389141536) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 3825475609) (lf 131950321729626) (lf 3825475609) (lf 3825475609)) (node (lf 1564859) (lf 139646433132622) (lf 1564859) (lf 1564859)) (node (lf 1892455) (lf 87970325725196) (lf 1892455) (lf 1892455)) (node (lf 3342661) (lf 8560226107782356140102) (lf 3342661) (lf 3342661))) (node (node (lf 12148088997) (lf 12482936860) (lf 12148088997) (lf 12148088997)) (node (lf 7047094345) (lf 9372026978707803340900) (lf 7047094345) (lf 7047094345)) (node (lf 7584194661) (lf 14765113358) (lf 7584194661) (lf 7584194661)) (lf 3482023))) (node (node (node (lf 598021) (lf 1035926879268028468) (lf 598021) (lf 598021)) (node (lf 131404458745999) (lf 9372026949020989390894) (lf 131404458745999) (lf 131404458745999)) (node (lf 48933972254741) (lf 1044959918455324698) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980549861) (lf 7674566195271317061658) (lf 16980549861) (lf 16980549861))) (node (node (lf 9731956877) (lf 131948912164869) (lf 9731956877) (lf 9731956877)) (node (lf 12819308695) (lf 1035945574522470486) (lf 12819308695) (lf 12819308695)) (node (lf 17047486687) (lf 124809469542470) (lf 17047486687) (lf 17047486687)) (node (lf 3522827) (lf 101166210285606) (lf 3522827) (lf 3522827))) (node (node (lf 6107127827) (lf 1080989262411497477) (lf 6107127827) (lf 6107127827)) (node (lf 12685025441) (lf 1026938369496236116) (lf 12685025441) (lf 12685025441)) (node (lf 62129454243913) (lf 81373390077966) (lf 62129454243913) (lf 62129454243913)) (lf 3260753)) (node (node (lf 3288670247) (lf 5637783580) (lf 3288670247) (lf 3288670247)) (node (lf 6107553867) (lf 1022408384273760268) (lf 6107553867) (lf 6107553867)) (node (lf 1957999) (lf 6936696429023057936404) (lf 1957999) (lf 1957999)) (lf 3441021))) (node (node (node (lf 1253521) (lf 117660227125253) (lf 1253521) (lf 1253521)) (node (lf 16174686383) (lf 98962086985780) (lf 16174686383) (lf 16174686383)) (node (lf 122610110881943) (lf 1022413883442593828) (lf 122610110881943) (lf 122610110881943)) (node (lf 136905641238745) (lf 7969849208440028119066) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10403094675) (lf 126452763508820) (lf 10403094675) (lf 10403094675)) (node (lf 11511308765289616048152) (lf 1144037463137697888) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 123709890961617) (lf 127558584352872) (lf 123709890961617) (lf 123709890961617)) (node (lf 3293463) (lf 127555160834096) (lf 3293463) (lf 3293463))) (node (node (lf 33537319477261) (lf 1135033558256893959) (lf 33537319477261) (lf 33537319477261)) (node (lf 55531042054213) (lf 1117024657037197396) (lf 55531042054213) (lf 55531042054213)) (node (lf 136905372803301) (lf 7969714093854136991758) (lf 136905372803301) (lf 136905372803301)) (lf 3359067)) (node (node (lf 12416589993) (lf 1135024762163740700) (lf 12416589993) (lf 12416589993)) (node (lf 114912724033677) (lf 936826794463068174) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718383) (lf 999902481301864468) (lf 17114718383) (lf 17114718383)) (lf 12483354652))))) (node (node (node (node (node (lf 90119) (lf 117656670355484) (lf 90119) (lf 90119)) (node (lf 1342097980609806346) (lf 1080989262411497500) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 130306960629901) (lf 1044959917650018318) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129454063665) (lf 7969876226739257507860) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1646761) (lf 123157785649248) (lf 1646761) (lf 1646761)) (node (lf 1974449) (lf 9298167918430513791028) (lf 1974449) (lf 1974449)) (node (lf 999917878962176198) (lf 1022431475628900388) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 136905574121656) (lf 107762474844186) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 14161207443) (lf 136348368306260) (lf 14161207443) (lf 14161207443)) (node (lf 2039993) (lf 1144039662160953444) (lf 2039993) (lf 2039993)) (node (lf 1013431976714764448) (lf 7010402336126691033100) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3244321) (lf 114361557975096) (lf 3244321) (lf 3244321))) (node (node (lf 4228128795) (lf 1144046255204073477) (lf 4228128795) (lf 4228128795)) (node (lf 97926681115943860034904068) (lf 1035945568885227606) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 136905372803241) (lf 8560027918612425900046) (lf 136905372803241) (lf 136905372803241)) (lf 3539291))) (node (node (node (lf 1204363) (lf 102266259415086) (lf 1204363) (lf 1204363)) (node (lf 12684927117) (lf 1026922981299617838) (lf 12684927117) (lf 12684927117)) (node (lf 62128917192783) (lf 1044959918052671508) (lf 62128917192783) (lf 62128917192783)) (node (lf 974931) (lf 990876590483390486) (lf 974931) (lf 974931))) (node (node (lf 7453250302387237781643) (lf 139650460082302) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550824083) (lf 1026932877709574220) (lf 12550824083) (lf 12550824083)) (node (lf 103972048137830297449857048) (lf 1022425978875985968) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 139104664395965) (lf 101165807632416) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 118207768879251) (lf 1117010363385823237) (lf 118207768879251) (lf 118207768879251)) (node (lf 173726931255324) (lf 1026932871938129996) (lf 173726931255324) (lf 173726931255324)) (node (lf 107598678058756990325784612) (lf 6936669403027247153164) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3211577) (lf 14765506622) (lf 3211577) (lf 3211577))) (node (node (lf 123156108083344) (lf 95663551791132) (lf 123156108083344) (lf 123156108083344)) (node (lf 1035945575462789254) (lf 1144050653250650202) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1941707) (lf 999903580410855438) (lf 1941707) (lf 1941707)) (lf 3457383))) (node (node (node (lf 188423) (lf 102266662084660) (lf 188423) (lf 188423)) (node (lf 91277957943850287122169894) (lf 1008901980485795886) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1080987069898621072) (lf 16845553686) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 8121131093) (lf 999903580947726358) (lf 8121131093) (lf 8121131093))) (node (node (lf 1187857) (lf 1144026464464650316) (lf 1187857) (lf 1187857)) (node (lf 103915996881045) (lf 117660227125332) (lf 103915996881045) (lf 103915996881045)) (node (lf 1558312547386998810) (lf 1044959920737026108) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3162371) (lf 14765260832) (lf 3162371) (lf 3162371))) (node (node (lf 12416393367) (lf 139646433181701) (lf 12416393367) (lf 12416393367)) (node (lf 17114325167) (lf 126450683035726) (lf 17114325167) (lf 17114325167)) (node (lf 131407277777063) (lf 990896381021896716) (lf 131407277777063) (lf 131407277777063)) (node (lf 3293511) (lf 14765654096) (lf 3293511) (lf 3293511))) (node (node (lf 56628003282983) (lf 126456320278556) (lf 56628003282983) (lf 56628003282983)) (node (lf 15638012103) (lf 9372026979807314968678) (lf 15638012103) (lf 15638012103)) (node (lf 8389501005) (lf 7969669061156398088212) (lf 8389501005) (lf 8389501005)) (lf 3506547))) (node (node (node (lf 598057) (lf 1135006071070359604) (lf 598057) (lf 598057)) (node (lf 8781505959783715618958) (lf 102266661716020) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12544308434414017740820) (lf 1022413883174158368) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8121147479) (lf 6936714446720102334490) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879456909) (lf 139646433083397) (lf 11879456909) (lf 11879456909)) (node (lf 12819161239) (lf 125356808634458) (lf 12819161239) (lf 12819161239)) (node (lf 193520556769360) (lf 124809469624400) (lf 193520556769360) (lf 193520556769360)) (node (lf 3326221) (lf 127554489745446) (lf 3326221) (lf 3326221))) (node (node (lf 12483518602) (lf 1117018060839911524) (lf 12483518602) (lf 12483518602)) (node (lf 104466222547104) (lf 138546787336276) (lf 104466222547104) (lf 104466222547104)) (node (lf 66527500738601) (lf 999881590177972238) (lf 66527500738601) (lf 66527500738601)) (lf 3490133)) (node (node (lf 7046766629) (lf 136347495546908) (lf 7046766629) (lf 7046766629)) (node (lf 1679437) (lf 1022431474018287628) (lf 1679437) (lf 1679437)) (node (lf 8523735143) (lf 87970862596116) (lf 8523735143) (lf 8523735143)) (lf 3408255)))) (node (node (node (node (lf 548875) (lf 125353386082332) (lf 548875) (lf 548875)) (node (lf 1400971) (lf 1135033558256893980) (lf 1400971) (lf 1400971)) (node (lf 8707854109071898132620) (lf 1022401787740766228) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507191877809) (lf 107762072190996) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1812045835) (lf 125356808904804) (lf 1812045835) (lf 1812045835)) (node (lf 1466419) (lf 9150611980239078457396) (lf 1466419) (lf 1466419)) (node (lf 999917328870719638) (lf 1022413883576811558) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1024123) (lf 999917874867535898) (lf 1024123) (lf 1024123))) (node (node (lf 1220629) (lf 139646433132549) (lf 1220629) (lf 1220629)) (node (lf 16711622837) (lf 1144040761672581222) (lf 16711622837) (lf 16711622837)) (node (lf 827491) (lf 78074720927756) (lf 827491) (lf 827491)) (node (lf 3309861) (lf 990896384243122236) (lf 3309861) (lf 3309861))) (node (node (lf 1812127759) (lf 1135043453861691397) (lf 1812127759) (lf 1812127759)) (node (lf 1026930679425286276) (lf 9150621006130030886998) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9150634525732254580904) (lf 8560036925811680657422) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3440993))) (node (node (node (lf 1597587) (lf 95666437783598) (lf 1597587) (lf 1597587)) (node (lf 1062946280492531852) (lf 1135009372356706350) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 101553901283135817486237712) (lf 1022401787874983958) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007251) (lf 6789122477532624715798) (lf 2007251) (lf 2007251))) (node (node (lf 9887797105876965343236) (lf 112159112200268) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 33538930286613) (lf 1135019268766662732) (lf 33538930286613) (lf 33538930286613)) (node (lf 136903762043081) (lf 1044959919931719728) (lf 136903762043081) (lf 136903762043081)) (node (lf 1139548160517701820) (lf 7969849211738563002400) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1677910037) (lf 1144031961552699397) (lf 1677910037) (lf 1677910037)) (node (lf 12685107381) (lf 9298167931624653324364) (lf 12685107381) (lf 12685107381)) (node (lf 128108474179749) (lf 999883789067042828) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244349) (lf 108864805060676) (lf 3244349) (lf 3244349))) (node (node (lf 11208532131) (lf 918833285130780700) (lf 11208532131) (lf 11208532131)) (node (lf 5436416071) (lf 9298185957018279116896) (lf 5436416071) (lf 5436416071)) (node (lf 1958059) (lf 8560172033800502018062) (lf 1958059) (lf 1958059)) (lf 3359083))) (node (node (node (lf 1237127) (lf 98961684070407) (lf 1237127) (lf 1237127)) (node (lf 105015240155303) (lf 1144009971320176686) (lf 105015240155303) (lf 105015240155303)) (node (lf 6107603027) (lf 1022413882771505178) (lf 6107603027) (lf 6107603027)) (node (lf 8389566517) (lf 990906277297782806) (lf 8389566517) (lf 8389566517))) (node (node (lf 5435957263) (lf 9060384846) (lf 5435957263) (lf 5435957263)) (node (lf 9002857885867424759956) (lf 126456320278612) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16913268957) (lf 1044959920871243838) (lf 16913268957) (lf 16913268957)) (node (lf 3383707) (lf 96768029491236) (lf 3383707) (lf 3383707))) (node (node (lf 14563877013) (lf 1026943869403299936) (lf 14563877013) (lf 14563877013)) (node (lf 12819341489) (lf 1135030259721961550) (lf 12819341489) (lf 12819341489)) (node (lf 1071984270166999206) (lf 14765096972) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3490125) (lf 14765719640) (lf 3490125) (lf 3490125))) (node (node (lf 15503532199) (lf 139650460008476) (lf 15503532199) (lf 15503532199)) (node (lf 14564335817) (lf 9372081028500401651824) (lf 14564335817) (lf 14564335817)) (node (lf 1974509) (lf 6936669407425293664276) (lf 1974509) (lf 1974509)) (lf 3424633))) (node (node (node (lf 1253511) (lf 112162669371468) (lf 1253511) (lf 1253511)) (node (lf 11216124826914795094032) (lf 1116994974249844788) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12618104419557713788998) (lf 1022431475360464928) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2039929) (lf 999900282681229338) (lf 2039929) (lf 2039929))) (node (node (lf 14027202705) (lf 117656670355540) (lf 14027202705) (lf 14027202705)) (node (lf 104465954029718) (lf 138550948364378) (lf 104465954029718) (lf 104465954029718)) (node (lf 1585320401054597152) (lf 124809469689944) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3227925) (lf 107763951239216) (lf 3227925) (lf 3227925))) (node (node (lf 18143888236557) (lf 1144039658134208517) (lf 18143888236557) (lf 18143888236557)) (node (lf 4765294659) (lf 1080989262411497556) (lf 4765294659) (lf 4765294659)) (node (lf 108807751488355205353373736) (lf 7010456380421731205134) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3473751)) (node (node (lf 11342766245) (lf 123151745450012) (lf 11342766245) (lf 11342766245)) (node (lf 12249124497688531386436) (lf 1022398488803180558) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8523735087) (lf 96766955749396) (lf 8523735087) (lf 8523735087)) (lf 98965106622469)))) (node (node (node (node (lf 1138821) (lf 136348368306204) (lf 1138821) (lf 1138821)) (node (lf 11879669925) (lf 837768498414780462) (lf 11879669925) (lf 11879669925)) (node (lf 12322920481182758551622) (lf 1022413882368851988) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1085498367919587536) (lf 122060555845652) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10403029131) (lf 131953878671472) (lf 10403029131) (lf 10403029131)) (node (lf 1482931) (lf 9150666023434607001652) (lf 1482931) (lf 1482931)) (node (lf 53332287348809) (lf 1022425978204897318) (lf 53332287348809) (lf 53332287348809)) (node (lf 2089211) (lf 14899429402) (lf 2089211) (lf 2089211))) (node (node (lf 83418980840614172431630340) (lf 1008923973335646294) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103916399648923) (lf 1135043458022473848) (lf 103916399648923) (lf 103916399648923)) (node (lf 1859779) (lf 7231790286609372577804) (lf 1859779) (lf 1859779)) (node (lf 3457327) (lf 108864268189756) (lf 3457327) (lf 3457327))) (node (node (lf 1288063580436086798) (lf 1144050653250650119) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 56630687948871) (lf 1080989262411497562) (lf 56630687948871) (lf 56630687948871)) (node (lf 893003) (lf 8560117990604973473806) (lf 893003) (lf 893003)) (lf 3391845))) (node (node (node (lf 172037) (lf 1035923580733145134) (lf 172037) (lf 172037)) (node (lf 1433647) (lf 1008901980485697582) (lf 1433647) (lf 1433647)) (node (lf 123709085556881) (lf 1022413882503069718) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056371) (lf 990879889018322966) (lf 2056371) (lf 2056371))) (node (node (lf 918813498284261508) (lf 1026932874152804428) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 101716973740197) (lf 12482986062) (lf 101716973740197) (lf 101716973740197)) (node (lf 1117015867454570696) (lf 1022425979412856888) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1720444884832141374) (lf 990899680899006496) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 2214797333) (lf 126452763508826) (lf 2214797333) (lf 2214797333)) (node (lf 2072765) (lf 9372081008709192351820) (lf 2072765) (lf 2072765)) (node (lf 8707908163813707907236) (lf 7969714092754625363980) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3195205) (lf 14765555780) (lf 3195205) (lf 3195205))) (node (node (lf 1351717) (lf 1144013269854748700) (lf 1351717) (lf 1351717)) (node (lf 5973286981) (lf 9150621013826612281444) (lf 5973286981) (lf 5973286981)) (node (lf 1663147) (lf 114358739402766) (lf 1663147) (lf 1663147)) (lf 3408241))) (node (node (node (lf 139269) (lf 1008905281503756340) (lf 139269) (lf 139269)) (node (lf 131403519221903) (lf 8855473078959908634670) (lf 131403519221903) (lf 131403519221903)) (node (lf 117661905731730) (lf 1022431474957811738) (lf 117661905731730) (lf 117661905731730)) (node (lf 16980582645) (lf 127553416003606) (lf 16980582645) (lf 16980582645))) (node (node (lf 3288604689) (lf 125351037091845) (lf 3288604689) (lf 3288604689)) (node (lf 12819308723) (lf 139650460008532) (lf 12819308723) (lf 12819308723)) (node (lf 140202833862871) (lf 1022431477910601798) (lf 140202833862871) (lf 140202833862871)) (node (lf 3260681) (lf 104464611000356) (lf 3260681) (lf 3260681))) (node (node (lf 7969822190145161576596) (lf 1144037459580928096) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12819243169) (lf 1144046255204073550) (lf 12819243169) (lf 12819243169)) (node (lf 66527500755045) (lf 6936642382528994508814) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490127) (lf 15571075176) (lf 3490127) (lf 3490127))) (node (node (lf 8486285992611741450374) (lf 1008918473160097820) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663051) (lf 1022401787203895308) (lf 1663051) (lf 1663051)) (node (lf 16980484301) (lf 999883789603913748) (lf 16980484301) (lf 16980484301)) (lf 3375485))) (node (node (node (lf 1253509) (lf 12482936837) (lf 1253509) (lf 1253509)) (node (lf 11879702697) (lf 98961684283444) (lf 11879702697) (lf 11879702697)) (node (lf 122610110882003) (lf 1044959918857977888) (lf 122610110882003) (lf 122610110882003)) (node (lf 13872496543863466164280) (lf 990895282449776666) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3422724115) (lf 125351037140997) (lf 3422724115) (lf 3422724115)) (node (lf 1405154423310975000) (lf 1080987068354396256) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 123710025179345) (lf 127558584336488) (lf 123710025179345) (lf 123710025179345)) (node (lf 3162391) (lf 122060556075056) (lf 3162391) (lf 3162391))) (node (node (lf 33537051025421) (lf 1080990363466727526) (lf 33537051025421) (lf 33537051025421)) (node (lf 14161600707) (lf 1117019159478976596) (lf 14161600707) (lf 14161600707)) (node (lf 132506789404841) (lf 84671925010446) (lf 132506789404841) (lf 132506789404841)) (lf 3227993)) (node (node (lf 11879653541) (lf 139646433132572) (lf 11879653541) (lf 11879653541)) (node (lf 121509793849541) (lf 1022408384407977998) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175194287) (lf 7010609506107596963860) (lf 16175194287) (lf 16175194287)) (lf 95666437472284)))) (node (node (node (node (lf 1138823) (lf 138547525812252) (lf 1138823) (lf 1138823)) (node (lf 11879620749) (lf 102266259013678) (lf 11879620749) (lf 11879620749)) (node (lf 1712209) (lf 936830092997951508) (lf 1712209) (lf 1712209)) (node (lf 1085498367650955440) (lf 127553281785876) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 11476787339) (lf 138550948364293) (lf 11476787339) (lf 11476787339)) (node (lf 1532083) (lf 112162668970060) (lf 1532083) (lf 1532083)) (node (lf 66526426865689) (lf 1044959919260631078) (lf 66526426865689) (lf 66526426865689)) (node (lf 14020088513050675347516) (lf 8560036935707285307424) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 98966046916740) (lf 1035945571099918422) (lf 98966046916740) (lf 98966046916740)) (node (lf 9224218816401005428890) (lf 963882476215320652) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 57731139018789) (lf 999880490532110348) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309873) (lf 14899707964) (lf 3309873) (lf 3309873))) (node (node (lf 6509830161) (lf 810743593928343580) (lf 6509830161) (lf 6509830161)) (node (lf 127008023060679) (lf 1135033558256894042) (lf 127008023060679) (lf 127008023060679)) (node (lf 109412288176133264657432618) (lf 103363622961166) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3539301))) (node (node (node (lf 1220741) (lf 1135002771930857477) (lf 1220741) (lf 1220741)) (node (lf 26941189316623) (lf 1080959575597416494) (lf 26941189316623) (lf 26941189316623)) (node (lf 1080987069898653896) (lf 124809334931478) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1126034062429536434) (lf 96767089967126) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 783705509597364358) (lf 1117004865827602437) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 134702859493557) (lf 131953878499406) (lf 134702859493557) (lf 134702859493557)) (node (lf 9150593986187843141784) (lf 124809469427768) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 140204511707358) (lf 990906277968871456) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 5972959257) (lf 136347495645189) (lf 5972959257) (lf 5972959257)) (node (lf 12819325103) (lf 117653784674382) (lf 12819325103) (lf 12819325103)) (node (lf 57731273252903) (lf 96766418878476) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162439) (lf 114362497499206) (lf 3162439) (lf 3162439))) (node (node (lf 15369314469) (lf 117660227125276) (lf 15369314469) (lf 15369314469)) (node (lf 7047159881) (lf 9298276031209849946212) (lf 7047159881) (lf 7047159881)) (node (lf 8389533805) (lf 14899331086) (lf 8389533805) (lf 8389533805)) (lf 3506545))) (node (node (node (lf 204817) (lf 1080962875541815348) (lf 204817) (lf 204817)) (node (lf 7010555477762724118670) (lf 9298276001523035996206) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12544308436063486623812) (lf 15234973722) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16980549813) (lf 7969714100451206758426) (lf 16980549813) (lf 16980549813))) (node (node (lf 10805715087) (lf 131950321729614) (lf 10805715087) (lf 10805715087)) (node (lf 12416508055) (lf 1080981570796257366) (lf 12416508055) (lf 12416508055)) (node (lf 139653010940118) (lf 1044959921408114758) (lf 139653010940118) (lf 139653010940118)) (node (lf 3178765) (lf 103365233573926) (lf 3178765) (lf 3178765))) (node (node (lf 6107127819) (lf 1080989263820882020) (lf 6107127819) (lf 6107127819)) (node (lf 12416589985) (lf 1035945568885194836) (lf 12416589985) (lf 12416589985)) (node (lf 66527500754985) (lf 5682272792713718054926) (lf 66527500754985) (lf 66527500754985)) (lf 3342673)) (node (node (lf 3825541159) (lf 117653516173340) (lf 3825541159) (lf 3825541159)) (node (lf 6107521091) (lf 1022418279878557708) (lf 6107521091) (lf 6107521091)) (node (lf 7584211047) (lf 7674566191972782178324) (lf 7584211047) (lf 7584211047)) (lf 3473789))) (node (node (node (lf 1384593) (lf 117660227510358) (lf 1384593) (lf 1384593)) (node (lf 132503030849681) (lf 1116991671688134708) (lf 132503030849681) (lf 132503030849681)) (node (lf 119311441649815) (lf 1022418281489170468) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905641238713) (lf 990896381961420826) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12013707411) (lf 126452897726548) (lf 12013707411) (lf 12013707411)) (node (lf 1515701) (lf 1035953271103864932) (lf 1515701) (lf 1515701)) (node (lf 123709890961569) (lf 1859806) (lf 123709890961569) (lf 123709890961569)) (node (lf 3326231) (lf 7010609525898806263864) (lf 3326231) (lf 3326231))) (node (node (lf 33537050976269) (lf 1144040757645852677) (lf 33537050976269) (lf 33537050976269)) (node (lf 55531042086981) (lf 1144046255204073556) (lf 55531042086981) (lf 55531042086981)) (node (lf 132506789388489) (lf 990879888481452046) (lf 132506789388489) (lf 132506789388489)) (lf 3391835)) (node (node (lf 15637815465) (lf 136347495645212) (lf 15637815465) (lf 15637815465)) (node (lf 130306960662733) (lf 1022431474152505358) (lf 130306960662733) (lf 130306960662733)) (node (lf 1144046262788341934) (lf 8560136008302017871892) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 112159112134684))))))
set_option maxRecDepth 524288 in
private def p25036 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x76c64f5035a06a01a282fc069206a02c282ec0431e75416e183833d05d141662fa86c0a0af00f402086190b5e08ba82ac5f30a9d1df63be87e50f16139a829c4ab0d0941462fb827d0c31413e1838686a093144c82447a5807a0104117820d11411d4e3d287d10ea541361438618a0970a7c17450498cb215f4299479b8f7a1e6a823c30705a141162f385408dab1f2436a8068a027404c034501980d240640dc504385aa0bb2820c64b0b86143c16882cf036e0c8c291869f207f1e643e887dca07b051c044503b849e075a812d027204a1a2237bc7d30ded40e625a8088a04b054481250378eea1bb63ea86eca06b1b8436947778eee1f24819c707034140c625a902f887a0222816c04f00a20bc23e1c7d10f8618a2815c7c90eed1ba63e986e8a0530c1c3444faf8cda11bc7d785408eb31d64370c7d50dc1409e0a9902581d60222811c33905d14086027805105d9407e0768088a03b0ce41b4501b8c560c1c34385850d12407480f84ab2035407e25c8cfb09e2340280ec62b060e1a2425a901b899e33ea80cc70d0da5405e25386d780d21b5c3bc5013a0261b5280ac4330eee404e3e4875aa0230a24044500f92e225cc044416782aa02220b2c167004e0592806c28d05160222805c2750bee099234ecf5b0c9a165c34e500985e20ba408181470259401e0cd84eaa00b1a5c2fc86c09edf3dbc3be476d8fa21db23abc7930ead400e0aa81fd200303bc04447a78f7a1e9a7ffc78d09d13ff6305826904c13fee3ed878c8ea31f943a84fb18a223ec27fcc6690bce1aca7fbc0e101813fd61088fc69fe70e5c2a04f9989763e627f8c3cd01113fbe34c820d053e0c7a7f6c6d700d11ca638387c90e511cb63c4872c9fd711442384fe98a92163a7f3c35905d13f962f086ce9fc7178435947b18bee18722cfc7b10b3d3e962fa86be8d471a3c35146cb8d961f62367c69309763e643be86b30d9e188c7d24fcb8fca1df27ccc693098e13142cd8fca8d731a4435c4791810202140d3477f8bda1ae225dc68f0fc61f9c36786cb0fae1dfc25d46cd8d9a1e427b3c6991ecd0bf60348f9905f912ee26384c50b2e189434e44b7896e021425d4fe18d221a747efcfa10d6b1a4433485e70d69151628885449fbb145428c81d68f5f1b3c3d7859e9fb7173c7c4822d04ea075a3c2c6cd0f093f662e38fd78d223f5c34e87d70d9e1df43f18f609faf0f742f686910c461894359844509853f563ed877e86331a6414f83189fa70f8c1f080329fa31acc222c4450efd3f3e01781629f9b15542a14fcb8c4e1aca7e4c5170a3200ca7e3c33d1ed71a647b54fc58cd61aca7e1c7df0e9b1ef43a64fc18996175c3574a57867a08341958a569f7f182c7dec7d90fb61eda7ddc5e11f731a4435a4fb78fae1b3c3f186b29f433e843f14fb58fa21e927d9c3371ee93ec61cb85449f5f1e9c3de876e9f5b0a1c1164fab889a11ba7d4c5bf1f4f1a3c34e46b38d221aca7d2c7d70d393e8e3be8fa18fca1f5a38bc7bd0e2d3e7e06280c3004e01f40964f9d860e1a2a7cdc2fb00d23e6639586d78f6a1b5a7cbc2a30c7e041c175454786e20e8a129c0510a8e094c0eb42d5808207bc0d781c285970b2c31882d49f2b040407f863e9f270a6418d4f91852e0baa7c7c03f0cb604827c6c63d090d152e28a854b0b713e2e02882090416075a7c4c1f103de08b21bac37507413e1e0f482f69f0b0f0c2234f8380a60f1c0444ecb9d96181c7604f8186a63a827bfc5150d2e18fa7bec0b70bb608b27bdc31502c11c363ea870c8003003c003800100d20e64368873f8fa61cfa7bcc6970bfa0d1c3604f77841a08cc116831f012e039c05b4f758d2a174432e86aa86230c4418980889ee70f440444f7181f6047a3d9c74f0b3e1b343d94f6f8fca1e2a222c6cb0fcd10fe21f808108893db634c820d1ed70cac18e4f698222118a7b2c5d709993d8e28985329ec31a442f683dd0d66189c2614f5d87961a125e1c29f0c7d2ed62c5878a86330cf418d41819eba2f0c5e3818106322f1432b87018d2a1c02356c6950d591c062ec86aa86332c24348870116a20c643eb86cf0fc61ae42f78f6286331a447b083190d4219345ba43199ed23d943258bb50baa0c627b4c699041a0c7a7b2c6910d3a16ec2e1831917693d8614c8a930c9e1a841928a0a96a3083452bc699053e0c6a380c6991ed106065e3869106462d4419c833b14ae2c2414f8211065a0ca434c8321178a282c549815903363d843f086cd0e0206025a8cbc70d222c245a886cf0fae0cb45e28f6186461a84327832f15252d463f18bc70d221ae42f68b509ebb3d845e28695178e2c247b28f5d1ed30ce419d8a571ecf0a7c108831a9ebb2f1c33186911eb93d967b0832d17893d8e1a48a569ebb1adc3f186cf0f163d727b0cbc70cc61a447b087d70fc21b3c36687e30e021acc35b85ef0672295c5848211053e1a6418d832106460ca40ac8a931416066c0c0c18102222dd27b0c643178e1a4434e86a10b76170c5da8b0906461a6410683191ec20c7a18cc20d1ec60c8c18c8a0b064a2a4c33081c1045a0d4c1664f638d320c8c18d8f618532282c1928a929ebf1a443be877f0d9e1b2c3eb87e70d3a16543594f5d96ea282c24d819b09d13d6e349844f09853d661b883c10cb20e3a2c5c7e50fc516262c480870b15) (q (ReplayFast.packedGroup 6 0x1b2c34e50d98cb60b3a86bc1250dee1b2286ac5d70d51434e04e8ff6a1a3027406047c18cda1fac3e087e8a19f09ec13b80888f831e9c3b687c108de154c248868ca19b0d1c2fe86c4a1971314864cf6f09d1431e290845f0ece1e72862c5c71f4d430e2e390af21833e8c7d350bf81c6030a83dc3dd20f63d6a85ec7550f0542ee2eb86aaa173126c27350b781da069a85ac18509d542ce23d84bea1631b3427350af88a242761ed84c2a0f71e0c83cc7550835417e6c1818b1ad1416e0ff858ca08b0f742615041850a0a04044503b88be1d943c050318c8e126c33a50098da61c541384ff383fe3f6e32c858c9f5f0dfc2904f9f893219d27c0c1891d913df607080c29ef7125433a4f7787b63d6a72cc03520bd349e347904090671a647bb40a1809a02823f2c2a310651f6e2888fae8fab10ec81847d3a05a402234ec68f0d391f460288fda8f9f00f47be45338a2614ca3e4c66d1fe51aee34886ba8f8f144484e47c582f6349a3e0c51120891ef62e790788f77173c83d47b580a240ea3d6c29f20b51eae3488e588f43013c7cf479986aa3e023cbc0971ef514862878520822700dc08945418a2215020dcc03903710e0e01d8382870300ec1c0438580760e12057c035015d02ae01a80aa815b00d405640b1806a02c2092c0470249045e01b8116817b011405e41cb8092072a0e4c0490391046601b8118870f00ec1c341bb807206ea08ac03702290e6e025839a873b012c1ce439980960e6235bc6910d6d150e28885428ec71f6c3b147938fb61e5a36cc7e50db11da63f287a08ebb1f943b447038fca1c0a39dc7b50e751b963da86e48e3b1ed438e47458f6a1d723a1c7b50e891ce63e487388ddf1f2437747338f921d0a049c73301251c8e39987228ee31e4c3b847678f261d9a3a7c7930e9d167e3de859e8f131ef43dd477b8fa21f3a3b2c7d10ec91cf63e887988e631cc439e475f8e621eb23a4c7310ef51cde398875e8e431cc43a442958f120a5238fc7890f551c563c4871e8e271e24389470f8f121c3a388c7d50e6d081e3e982068d8f1f4c36346dd8fa61c42314c7c70c511b6e3e286288db31f0431442958e420a52103c715040d024e36e809280d31b6c03446d38db201a2368c6d300d11b263688068802b1b2400a50ad86fe171432883f3015208cc0db85289f9b177c2888fcc8eff1a443bf44c78d26131a261c6930985131634984c489931a4c26445238a1e148a293c50f0a4d149628785248a53143c2945099809a426282cc69720b13fde0268ff6a0ab145482a50758b9a41d280dc6952035402e104900a9f4b1a5c7d2425383e2094a2a3c0530a8d3f0634a8fc0a15717b47e24f938d323e4a1bac05306e9075e02881d6874b014c1d243a980a60ea21d1c05307450e8602983a0874f014c1d346c38d2e1b0a360c6970d811afe34b86be8d8b1a5c36243218d320c8205bc03d016d047e01f811e823700fc08d40c5809a03122a8c5150aa13dc601f8f70825b013c09640c3809a030a05fc04d017d030602680c0823b00fc08e4121807e048229ac5130a6914e628985388a9f14542a7454d8a2a15320e1c04103850e36021838c8717010c1c5439180860e421c7c043071d0e4e021839286371a6418d431d8d320c7218fc699063d14de28985368a77144c29d46af8d2a1aba355c6950d551aa634a86a8a137013484d50978d1e425a849c68f212541262e49048a0cb173c8324fdd80a23f727acc0431eb142a61a08164a14f0c8c1b546bb86761aea852c0bb072e36ca363c6c70029028605f809f014216e2851c06902261bb436950a1874a145c1bb863e814f18fc08680a688ab16cc10a82130c7e114e22984550065427e7568f1909ca3c6a053c5b30b62029c7e4509d8bce150a84dc0e3213302840604263809a0144131506f8a2a075483750978d262bba84ac6590afa1a12849c6930d222ea2848c05309191aee2f586690d75423e1ec842108353d766d5823f1dc10c26184812905d914ce32c8f5d0a654236244908b8c5e1a22844d0390a19421e6a38e0302f23ac281cc4b3207142160b681791a5941a60a481470d113fee258848a906740b4016810303ae0bc23d2ce611c6e063c6bf469f803e00840b1406ba0ca411c035884520361e94841906900d6010c824888f0b86193c347803d008201e48428287045e0c1c83585af1f160da430e82e90332107c31886890922140c419869f09de1f667fd87d8a10b01ac842905906762292842c5c320b201ac452828720d6193c0359084a0d31e948419068a10b3f844495083807a01041919079850e08d2834c06b20f2211419c806b050e41ac0219049111e41a444950818c5e11e434450698b86193c83447e38fca1f8c35a5079868a2292035c06b00f2006c03d801d20f141fe32585c320fb1a3c34f507b850e08341175079860e0a7c19e905b05d63f740eb85750be61a342a6847f074141de76a8e0105623c0a83ac03d008610d4209507387ba3d6a838c17318911a8634786a0a0df15d482a4247838a09a4123506d9bce34f40b98e64a0d715d42f986189cb3114426247558f7a1d52699cd271a6605cc72c4d2782da05e469350698d1e3f7c34f506784fa0d0c1838368a0cb00f40208275041208ba823c65b208d1e9614387a4a0c716bc30e5047807e010414b9046a0c3) (ReplayFast.packedGroup 6 0x1dc624d8770a487114491c5241a4821a3425984b50c43403430fc6210b42187a920c43d09ee10ec188868ca47f173421a86168f9314443e4523d828a04b291dc5bf24733e9c7d190449edf3dbc85c52379f4e42d63d486748837109c1ee85e30b7e3e9c3ef87d70fc21d547e586cd083642d4263517b8ed21f5a7dbcfb720f940ce36a9032a237158433a50f58b7e446a874cf3921ea3d424d4c3452009269e2ba904e934b0ccc16649a383ae0ba238dc0d304da02ac370871a8f271e4c33a499f8cea43a42a04833866e26848bd89a122fa19744d489a5066e3f044d1837f0b8a18c44cf86a5134e20cc913852890671fdc0db8832a2f745ec3575235866e176435752338cee48c63bd87b8a45f0fbc20f8616a45b17cc30b522b89ae4432913c3db089e489a914c79b0f05489e3ca8fcb098548961af8688a4470fcc36cc74f0f390aae15586d8a4430f341c9521f9f46131290ec3450d8126ae1cb87da933f267c4d486511349267e4d5921d133d26ae90f89ab0ba2487c8b289aaa43f19344d2521d8caa269290dc5d722c948661168233050a02da908d2110fd5485e0e085d5045948562b085230f2619da909c5610a411e4e3c987cca4231e24305520f976a1aca8a5c5d52295115634c8454a41719347d34453a4160524096847905c6114a906c58700d60222905c105020e114e33e863e824f00b4013812708a5482608381050c7d481e2fd8260a40b1174901c0f3022d104e2d085ad0819102e20985a70815101e20383f90b71004e0098382a4030a94109831ea3ff044c17b872d0de547f61d6836f022a479c1c051fb8296046a8fcc6dd039208dc05f51f78b5216dc20751f5805a00a40b051f382f204523bbc06700ca01843bb84a0a3e317242c751ef89fa187237fc7210dfd47b622e836f07011b162fc86c48dcf0e0439886e6a3d7100422451e98b4216b420751e78e621bd28f2c6071ead478e2aa8382a36316fc8d851e187661b528efc29705d147762fd81d50a9d476e2d385b7045947660f28039008e04cc7f646db8f4e1b6a8ebc1090c7d47560798114a3a70a5c31f41b38366070a8e8c4fd0971473e29681c2a39b14bc2c951cb8226003405551c981fa046a8e3c2d90c7d4716172863ea38714bc1c751c181ea05cc08a51bf890a0e828dec097016d46ee0518162a373025406e80c0a36f18ec17651b5813203a405b51b383ee070a8d8cfbf1f4d3fc60218ff0a35f16547dc51ad877633a28d5ccd9193a14fc67851a98e1e1b4a229c453091144063279100a34f06a40dc51a58d722ed42754bc38d322f0a8d1c14f024146860a984b90102069a153c2a7063d467e06f80c2a33b025c0b1519b813a058a6bcc18f1af146661968feea2ff0a7c1a5917f23010c7618e91978b5e1b028cac5c51f25464e1ed83f2a3230444233518d9fda46328c7c6630d6d46363bc84a2a317195c34251898bb20cc43555187820604b23f2c7e503ae00a40b151858c4e166c26150d9860243628c1c7ed0fc21ae435b85950c463e9a8c0c34b0d8145fe2d78320a2fb17648b1517b8b520c628bcc66322ef0cec35b5175867645c28b9c5c31f4d45c62f786b8a1b30a5c86c516f8efe2afa891c32b224545b632686a0a2d7154c291513586820cb489a91370d5545a618386570d11459e07581a6a2cb197c19a86aaa2c70cdc35542a18542075a8b0c2090461457e10485b8a2bb056c8adc44f09893e4e1bf852888ab0a6422a8f92a2b30f742f8841c862f0c5c31f51578c9e43128aacfa71f421ada8a9c44f22151dae255914c8ec71d8c3b55151812a00ca8a3c33f228d453e19f827306cd43c632790f088e31254238514d8cb60c3c344514b838214d28a4c4030b71451e108910ea28b0c9432786a09c87060c0c38e42a2871bbc08951418db21f5a89fc5b7046144f61ee80bb0be2106a89dcb13064a29b289cc07f0106069a89bc5a10d8144d631886c10b5e0c6a899c07d0891448614c82ce862b0c540b2508f8bda1dfc2109121211d44c60e0912f8baa14ea896c341222544ae2e9838ea25319348628fa31eed449e2cb8fa6a24b113422f5123841a0c6a890c18d09d5447e3ec84e8a23b1d943bd87c308c60aac33c510b8cc6190c885511b8fce44663658fa6a22f170c3258fa6a22b027c0625113841a443a883c44f220d4446326866b0926442688484e8a21f0ca47c9510d8bf21afa871c33f21c5442e7af84c30b2e166c7db8fa6a20f193486d8f5f09861f9c88351098f1a1e2c365858b1f4e165435951078b361aca882c553072a1532881c78509894406088832508ce41f487fc7670fc1439e1b883a0a16342c43f045818c86199c87384951eb60e543c085810a9943f63228451092a40ea86ac4cb21a943ee2fc83c507a6153287cc1831c9543de3888382a1eb117470e50f39faa130a878c32520f943be32690c4a1db0e043988068a1d7174432e86a8a1d31da43e545818ef6154c33a45338b0214ca1c4c5d307123d8a81dc37f20753ffe04e80be8f531b2c3e647a38c8a155c33b4771a1b63ffa3abc3dd08a21e8c3d48fd50eae1dc4264841d031e11d2873c451092a3d6c237876d0f0143960a6811ca1c7084418d50e1813a0312137c6d30e2a09ba7d7c5c51f5d40ee81d8f76a1bf1f9c7ea8f76a1bb3e8c83e50cb8336056c86550db9faa))) (q (q (ReplayFast.packedGroup 6 0xbfc7c85321884e4c7298fc63105d54c7605d8db6a6370c1c17553198c863eda98bc3970aaa1f6a8eac12f23a94c56956863ea627121409653119fda1de425251d78216475a987c08d019202b2986c03b076a3fb2985c04b206540de08a903709454c261fe80b6a52303a49485307878a054c23d84f909714c1637180ad07ce0e2a81ac173011e035481a92e6a5570ac4955530389fe4c060a984c0846b0f4c97d422b845616a411a46ff824a1bfc1ce52ff805e470a97ec2a9022d4bee0a992c085470a8c31f52f98a5e163a4cbc99703414bde1e183a0a5eb05cc97252f3879a0e3a172c2e503854bc620280b6a5df055434192ed87a612f241ec0e5016d1d0641e8740a5d70dc41e0838aa5d30f2c25c52e781aa0fb405652e5811e02b2971c3af07314b861008088a5bf0fb48fe52dd8afa172430c52dba41204b2171c2e30c7d4b6638281a0a5af025406e80b6a5ab03ec09642d785ae18fa969c1fb1f051d0e07e8742a3c3012c8f052d18032008404452cf802e007c0444f8f9f1e046a161cf9502350ade16182b70c7d472e37091caa59b01f404084c0871b0f3c076844086e70dcc1c652cb823a3e3e7c78f94858b08042c742b9823a0ae4162863e81370af487240998132026c2dc52c988fa4b0a963c3cf029211f425c52c58a5e0e328e1c3cd238549e601b9278a58705248c352c1807a0394044424d849a095c2dc52bf81ea0ac408952bd83be0bda8e6c3cd23994aee27a81a6a57314b416a52b7829211f409652b580924ace36987138e5a0bda0e5c71303954ac6040807f071e00c40e152af822a40dc25052ad8902041c09652ab83ca0bda3a1c14f023500163a18fed000a0e62873c3c121cd3dce0778f72a5530944688c1d7005202fa3e2c7c51a2205c468a52a78cbe19740e14be197c205f40b88bd6a54b11b46214f899f121ed417552a3813a3f22950cc5909ca315a94ec5b3253932d62728cbc9837306c63f8cb50566306294fc0cb17fd458e2ec862d22c54a7611991b304614a3e1808bb096db304409d8c70951f156c5b640b187da03540584a8d855e04e40894a8b8a2614545458a8f0ab62a32830d28f20c2322a94dc13f026e308a93ccfed0de20452629c0dd24f12f86629816f17c14a66020803d046502ae04780aaa367144c28c91b2a52f053c260529581b603345ff529387960e3a640c2cf05d62a5e0a180fb02352a5654b8a949837320460d82ad1825320615782b119014a4620080b6a51f079c0f08c7aa51b06a480c528ba51605ec0b88c0ea517306c0b68c52a50f4a1c368528981a203645f351cb8dda472a943c6ed02312d86202839096bb2d745b05285a4ee2f840bc8c1aa4ef05ec93b5283803e01b405b5281845a49fe1608bb0a4fb33a42728cf0a4f708b417f8bb0a4f3025405f527782fa2f4a647cc8f195e077464f4c8f83d607846475263878a498a677cce709ca33ba93acc2309ca3082606cc1d08da3032939cd03140b144c28a8a04a4db14043544b77829604825b8cb710aaa2dda508c0fd023d2816508926d0ab615845024a978aaa2a5a5d8c5130a323d625d6cbad175615845d84bad8aae156c5d64c398096011c61c4b5f816e009c08e4b5d8a2614545af855716b949c631c85150a2e0e8c245526f9a0633cc3398cc2a4db144c28a8a0b0aae281a935c5130a3207ec0e150c78b8a0dfc863526999aa1174679526788a21312932c5130a2e0e3a931c5150a2e11ec1d25261847e09ba92fc7f70ff2022292eccf319d6139463c525b87f60f241c651eb8506080430c50218c764082605c03f181528462898515141228442aa8a0ca297053409050a181d247aa7f4c2d504c13d8e07484409eb307e40e14c6998d2318c1588c1098833374677846d1881302e07e80971f9125a604280830b1924261ee84c690c703bc223485b8bc2198c7dc484f8cc2452a164c047059235a236bc6d7094114ae1588377823a3572172c5d51ec50b260248d91009636cc17282df1b320ddc32d8661090636ec29583c7078237041648db08a57198432d80491b22012c6d9873b1b62218c6e082c98ce6216c4848d8908ba0b246ae4483829211fc1e284bc86ef01246c882df1b320b940258db31ee235742418dbb029211fc1e284bd1eb2196433e8db105aa0ddc6e044839ee235740248d9105be3664172804b1b6614ac22e8db10782120a295c0491b22213c1588d8905aa14b432c8dc10ce62422241cf711aba0b940258db31eb20dc439d852b09063702431c1f51fd1216e339851f12d11cee1b8838e8a631cec3bc448385ca01246c882df1b3219cc484886308ba0ac46d88d890a620e3a1bbcd890562147c42d42e5809236440258db318160ddc0a4847f078a12f402782e505be1a1c2a490a086ef01246c8804b1b66302c6048377090647124cbc705107b1bb408943779b7601246c8804b1b660ddc2a4925b1b820b9c16f81d51b5640146cc8673107a0cec4cb4377809236440258db3181630241bb82e705be3e5c0964377810a0e941bb91c4a4b715243425259853e0baa92bc5db0465484e3229212a4ab03b40778366a41f126c331920f09d1494e06f8ffea4a3184c30785b8a49f1144264524d867a0da2925c61f06be1a32924c3110112161c34651898cae4622923c5f30aea185a922d0b1241545ae30f81b722d5) (ReplayFast.packedGroup 6 0x4ec49f68a8902222b9422786930c8e22144448afd26523de480286c115ee289455c8af50b4216b42ee83dd208a02ec0ad85110cca1e0c3c087870f0a18a43aa87a70eca0a44149913d083a4e542318467083e10a4211842506de071c24f8379154a1b2420686c7015208140494a8994d244d454453ed852e197c17f8335190113162f7815b0cc613147dc53eb94ae270a9f4c14b034d4f9e19d89a0a7cb14542c48d02a7c711f417553e1867a444a9efc3351ee92b9652b8ae48f6309f43d853dd94ae2bda262c44509894f6e2f78fd0a0f31e0c2119078a7b30a5c17f82e8a7af17c41ec87aea73f0f749cf53d589b21b0a9e9c5af046146be8d78fa6a7a3176c9e7c273045d4f362f686b2a797155c3e353b98b9e08c29d8ca5727624ee2893cfd50d96449c87953b194ae0d149d84bab8ac22eaa9d8cafb20b2191c9e587d71f964ec29e5cfa70b7e2bda882c667092a11343b6877b08de44147bd5207841209cc90353c99f46456a954c1f125514f1e06f80c097672cbc5a784231765488e78d8f210ce63c0a8edc5cb0d51457e020803f05a5437e86f86b69fa33f447bb4f938b8a0dfc2e586950bee09d48af820907ae476c11881b70152488c7c9522f8b8a0dfc1ed85f50b963ddc3c1879b0e9a48bc7d74393a4420e4c1e48616a45f154c917537d86fe4df29e2ce9502da386a9e1c1111aab02ec6aa53c1888a41129dfc15b277b11148ad53bb9e363c5422e8e00a7732b9457d915315f94ede04680c9015d4d3e2fb934ea76b0f2c26053b39d8e386c0bc8d4ea183430483953b195ca41cc55c4eb19b4a39140c48eb0a3af0f241c950c9a19241ca051c0a323ad34960bf8d249edf109c7b79072a6ff4be41e9937ea75f17e42a6515f8bb2458c8af53ad87960e4a3d9c7b326651df6210877d1eed4eae02180410a7540ee227903aa6f311349bc4471889a11c29d4c1af045d19c63b2864d0d1e143c7d7837f0f8619c422f537d8fae3f2c9b4844f0fba1d943ef874d26fa464a9d3c37f26654e96088886aa7470edc98853a18272118a9cfc5f10b3d4e760b68462a73701440298550a7334e4441a47598eb210b29cbc1af03ad4e562ef855b0cca150a9c9c79b27094e462ea8536a71f2bfc4278a6aa71b00dc01d84669f2b3e5408f538b88464cca301c37f0ca2143c1ed85c10f361d342cf8faf0c060fba9c4c6d923254e1e7e593689ef7191c7bd535786724d5a9afc64726bd4e161bf9212a707025c0b45381871e102a0eac1d505d13dee3338f7aa6ff020c2c9537d82e6119a9bdc1c505e60ba29bcc49508c54dde1e5838a8eaf0e5c3ab87c8a6eb169c2db8232a6e7010401e822aa6e300ac9b844718cce11c29b8c02f02d5475e8eb816aa6df0f641f9536d829a4722197c20d05320cbc18f536b889e0f742644bbb9776155c5e25369889e4da2856c79b0e9a42b290ac5bd24294da61ed84c8a6cf026405b5219a432025c11953658b4216b420453638ca216f42b0844f06fe0f6c290922909913d9e1a48f669f9f00ac7e75361805e047a9afc667092a19e20f9c1f303ad3d3624a8f4ca69b0524096520783aa481a5dcc55b177143ce22784c886430a949a683208a8b17a41cb87570a893f167e2845121e61f9a9aec65f22f94d6e14393598b9e1872123c5f30c36091c82a535783aa4774174855305e619da9aad0e1018a027c18f53538b86192c2914f9982b63e629a8c5cf041a08b2900d34d24012e06322864b170148462f085bd10b615849084ffd8bf647740ea85531ff94d3e10485cf0b714d36014802d02c54d0689b86aea46748cc305420b8052082c90c502f887640ba547c561151d48362c2920ca06f04ec81b42b9829a0ae2002c04b000947fe09c91fe8a630ec429851258c9a4492151cfdd05454c663319318824f01dc093503b8ca240ea80fc04f203d4cc617f9330a57f04e495f52a981c24aa28f5c5cf23d547ce09b91f2a3db0ec48f65205826a48128a7c32b229d1e8e33287a28dbf07ec36f52d583f64d028e7c1fb239d4b1e0a192d4a58b13dc96351cd83f64732957c3cd25890e36281838ca34f076c8d352138b7a484a94ec5a32539477e18091de8f9317a43e451bf878646fa3e3c6690f8d1ed60f887b49343295c4d0473b82964722164c04505910f061e0873aa2630f2c93245478cc244c214ec3c10a8d0a6e14e829aa2c304ec957457f84ea45821c4c57f07114d2e2228fb8a693295c56553478afa4d1632c904e8b3b100430e424b817617c419d8fb90fd61c5c3aa824b0b3a107297cc3d30981059e0fe81668a6304d41b7846d070a14c425147338776036c36446e987860e9a36fc3cd25f114d602381350da90e6632c8534817b105406786e30dbe1ccc3748399001e02f29a1c0e321a14d0629781c2a67f050436a400b80761ce436a800b07014cf60708ffea67700a4129809881d303a420091bca67316842d7822c8e131c743844f7383fe3dca051c0a5014616e2984c0e926110a6e14d8032a66f17342dc53358b8e0f6c1f7501f828a407a050c24d01c20282999c3d907dd3ef67de860ca6630a5c4d250818cae4352246c48d2102121a133c3c30745097e13385af04bd4cbe28885df0f5d4cb62ba868ca6570d143615329868a4162895d12b081d4c9e3ef879b0a514c9614f833d26354c8e06f90d09f23)) (q (ReplayFast.packedGroup 6 0x1d94231817b026e004a1c1c44f21b61a748ad8f7709861e343ee83df09ce1d9422f8463076a03d409b93ef07052ba689684248e6717cc14393aa8bd74da47d190ee83ab18c40ea44258cc2295c58343058f061d548ac41c78bd61994288844f0d1e16fc2ad8ae915ea3e9c8d883050092071c24f87df0fba08e43d38789273e167c3b2877b0a8218241ef938d084a1cca449c037007611a2397ca570e5e2b3c3308b0722a62b9a397d21d0b5e4cac35e910f0bea2b3c330864127b207145808ae911250c9e27484e7027a03649594013a252113c8b6869d064e1e0439787650dde1ce4231845f02260ed40094aff88fa12da57ac6650b7e156c91b4ae98b7e4e548bd8fa695bb42f489e47aba6961eaa567c65f0cc24f845824a3d8bc6179451e4abd96de2df42ab8b74951f2a3c5b84aa98ab615545df4a29860e0d1434484f10d8514ce32c8532938f15f430f45338bea14ca3becacf03a22c344498b0f0efa2bd456e85cb1452197487590d51552271c57481651eee056c74b878509e61fb48ba8f6894530744586877d15ea2b3c57f8a29161642045548ae92076124455e4a2991262c3c3318acf15fe19440e88b0d15ba1df457a8893161e2c242658aa915d24f6c51483371f252c260e88b0d15ba172c19b86ae95bb271c4498b0f161217843be8af503a22c345678e9115522ba41ed8fd11f8a198c56e8b0b095645a2748c893161e17843be8af503a22c3456790811616198c4448ae8957b0744a0748958cae45f2449cae9112a2b745678abd15ea124c22688929d0f3ddc9149194957b07445868ae9112a2b7456789c702ca056c74b8e9509e613c42658e8d157a3a44554849508462c2c58485cb0bea506c84a83931d0d225644a84d7281529ae0b29408912b2bd43becae9157a07445868acf0efa124424d916916151df656790730f021d9422781d1161a1df45358aa89127432c4e341d18d9e2bd49ea940706720744a128b0e83a3501c19c9405159e1b3c57a94231552193444988952222442419d8add161628a4183938f0fbe1f843cd86cd09d212448a686890d1a18ac31686310cb2154c17482eb15fe07440fa812b1ee2170c2908fd306f24d3c76187910b19501ea0293d50d9e2bd45679407284a2c3c8848b0b271e1f5c2c5877f1579509682c8abd084e2c22a03d3d50d9e2bd4a038b0f157a109c58485f527aa107c9ad5407a80a2b3c3678af522122c2c9c787d70b1645d41a18a28a7ab1b3c57a93d5159e1b3c57a864d09d61e343658fa7271e16542df8b0b1612483c9948b0ea213193424d86632211501636793d515e91b3ea0286cf161d50165748acf280a2b7422694231552193486d87cd157a48e42dd85bf0b862c2457f84350bea185c2a9857d1ef62c2aa02d42315522b3c3268ae9089e1b3c58793ed157a2c24a0392388d9f508c5548ae9159e436c3f3917514524b8c58485bf0bc250143675423959e43bc3eb8fcb1eee2ba2a10c3c507494f560cd89c6a7730a1c9dc5003868a4f52299c5c90afa4b7484a85330c2e400c343541f82b650760b28e94a5c30f44970541b86f20dfc8248afea2cb19ac7f14f698f6228a2535c5d722ca29ac4e386551ed1506621385bf09ce1f647d354178cb240a2a0ac6cb222d504e33186b2a8230dfc707540fa2d22c329c7d20b222e16fc57f8b090afa4e3c8a289c6a81b1ae486d87e6a8172ba40b289c72813056c74b54078b7a16fc57f8b0d0cba4352a02c15b138d0c1632385bf060a3dea946c1db25191aa632b86a8a8073bd46f7845d1ddd3b0e75c8ec308ba379aa00cfaf06fe4e229ffc02700fa0472822c45120894ff69a993fba07e445a9fcc5cd27554f961ed859e898b0a0c26243218a264f92109c213064102f61d780bc824f01bc09353798cd64de2903c343240d465632891949f5f19447d74b818ca22e0288ec5cb22c91926324911ca56b00e495a53f78aa6155c2a68bcc948b173430c4a3b948a29641cb8a3aa7eb0f3c22051e9886a103c20591e907c24bcc91f53ab886a1872984c55327e1485e2fa923e8f53197c86a44738096011c23945d18f52445a2a3c5d12755083e14383330a8e070490b93390f7a083c984935aa6670dfc99953f380fa11023d4c5570f511ece1ec87b2a667108499952318b7a158488d923127e3178c21386088f531ea481853ef8e621bd408953ed89ae3e929e0c5cf20a146be3e687cb0d96162c8d7511b8c8a446a9ded3c126f146d62e7828704564ce411691b526b54b8e21a92e2a763109c27353798bda3ee28f5c5ef23d54b8e2e687b08443085c11085b8a42705dc69e51eb8bda28ea131c20926e6173c2fb87b120a208b413191ea8e67182c30487330ce947ae0fd902ea28310d430f5119817645627b2c3350cbe45947b286ac8597043c1654ab99f42445a3c3c0210f0d2a262e786188523191c1bf82909113056c9de86b2910b191c9bc47938b4247a420883c9088d1e1e037811c8d8f143c8a091168c5305440d344c583f24ce48f544258e7e4b8a182d1190f990a4e1e88440852315843c9921281272b9422793eb01260ce41a1833d068a28942628afc8127295c04942058ab61502049d3eb2762024c3318ae522ba1e143f680a915ee0cdc2e586af099a45dc512827d0bee0d8c1b3861d060a10e40d340a98cc63f8a049ca5727d6) (ReplayFast.packedGroup 6 0x18722cec37d06f22ea4154832320fe1f7c3ee87e10f361dec366859d01260a5433d86df1296251c193459d8b6e173421a84090b3a1032185c30b089e197c165824b0e5e004c320831f12fe16bc21a935a863f170c860430b8496004c32f8b5b222e1f5c7e5915d13d50b2e12580130c620ccc18582cb169a445c3eb8fcb22b6056418f8ac48597004c185824b066618c4165831f222e1f5c7e5907315e11d4652b816486171d44165c65f04961904009872f01f20ccc165830b02c91d4632f824b066618c418f8b1a8597024c14a81b71752113c3a841b7852a024c2e1920b0fbe1f743cd87650ef64d4c818867b036e189c17982cb08c526069fd852092ff024c14a8751a19628523a5d07317511c4e5aa9073174116762d785cd04461672338c44f218d17ae3898fae81f31cbc0098561049603e43a58751166a2dfc8948ba481f3092c32080130e5e1d2c5b5875101f23da489483db222e1f5c7e589f681f3159c2ab856505522ccc4c0897f16f60dfc22785c321de17ac3ef87dd26fa1e6c3a687650ce24cd48c98b6f08be03e406a813b21452dae009872f0aae092c5d085f30aa6173c82649f7898e056c4fb475180261d2c397856104961d445bf8ba5177e1f5c7e58db88ea3004c3a585c30e5e155c125875117422dec90587d71f962daa6dcd07316ad2f36316862b0b7208642064b6ba0e62d52530cd7f09f236e23ecca5716291d462a985cd245a1d2c1258013083e10d43a88b6b13ee1f6480347518026170c3978093052a49123a5c72f0496197c5c2874b052a024c0098561179e155c5e685f30aa62ea45ad907320763f2c7b4878b0b9a185c20f90b88e97197c39780130ac2092c5e78557179a1d2c2f9935a8e97092c32f872f002615845e78435166e2d6c5c285c5083e154c9e093a70cbe092c53085f107b21cbc0098f93072a1d2c3a880bb08313e4e2ab8561179e2f342f993f69ed3092c4d493e11561002624d8bbf0fba1d9444987e10d9a1dec3ef879b0b8640c429093530cf6189c1be81e508c60c9c00491fe8fb31f6488b4f5ba3ba1df25cbc33b145d2c361bf90ef21fe44924cfc557133d2ae636f82f68e2740fc87746df8ace07949a946cf8aca19cc27384e901b210ba359c7130df91096839844527990a5624d809284c71e6c7d74015852a0052125ca570d66092c131865f084a1f9c7ea915b02b62732359c24b0d3b197c197ca5715dd0c2e19486610cb60cbc10685cf06160a1c0d2873b26a208c40de8097016e10d49fc861f0b5a17cc2c786df07a643a427a8408884b092c32f872f0cc63fe48bb8f691619092e397824b04c6024c212869d14ae1b3a34ec72f0026170c33186410d3a0ce48aa469d9ff21a743f44425884a295c39780130cc6445c3eb858b0d661ca62f685ef14391a763bd8fb50e5e004c31893cb26f61e8a2a7c13d03421ca417b42638e5e153400993e10a9e098c568454f957202a2131d3e10a9a092c565854f06461cbc00985c30cc61904143830b034a068c5598263279a287c06187eb01761e6c6df84fb172d153e39780130b86198c320863120fe3edc3ee87d70bce17bc3bd858b0d9e1a7450f454d8cbe4f8456a424ba7c2004c7ad87e70d96445c125865f15a9092e32f872f1eb61fa400987e70d962efc331877b0936446c81885530aae198c3be8b130be6153c2a691dd038a0e54517824b15853d6e39786631ff21acc8ba93cd0b2a1df43978f691eb6109450f4f5b9eb61f749054f698cbe10945174f5b8efa1dec818855323ba2872761c567064d3a467d086b8977f170c90546d98db24cca186c165237a0834118430b8cc2196c317862d0c56173c143937306d60adc185830d164e4ce4817843b0c324e6c2c74b97850e45ac5934b7d9eb61e148c14b75a1ba41ca5b8c75522792dbe227837f08cd2c9e2e793390c392c5e1bf938923292c0e2c48f568e5f196c32f8b030026445c39787d70b16295c7fc865b0efa45d42128a2c959f16f41bf8acf21dd2c3e1e08f3a961319ac88347338bc21ae2397cb090e5e196c399911315812c260098b090cb619049f08ad30b8643045764b0b8aaa1f22584c65b0cbe2c0e52b8b1695d319b43ab4add8aaa3cca56dcadd1eed2b3e7e1938a9493445c009473386822b02397c65b14ae2c622ddd3c9241516067d7903f20f9004e32d80130cc2295c58140138026198452b8acc848f1f743bd87df0f4e199432086310a864dec33b4013848e004c3318acf220e19842c08a48848f004c3318acf0e66024c24d872f0cc219042f78adb235e3ee481887eb0fce1fb42a987170d961b3490585990b7616fc88484e70336107c1238a0695b70cec00947338b02198439993e1144d1cce39987d70b1645e400947338026198c567872f0cc22b6c399910715cd1cce56786610c82444c197833902b2176c7d385950b7e3ee43f391270e662e5a56dd0ef220e2c9a15fc3491ece0afc0ea469da6ae1ada2c0c72f084b0bfc1a181d480271094397910d084a1984009912d15cd004e0098093084a135c39785f9159e19842c0912d15b516063208581220a165c261c7dd1f4d0f7e2df920a80271984574801315cd0e0e20684d48027113c24d8acf055219043b880130fba1f5c3b28fcb08c60e0c0b6915a80272b3c24d90db0f1a139c3b8844f055219048b6869d0f02)))) (q (q (ReplayFast.packedGroup 6 0x6dc3978247001212543338641002a19d43e5875d038e3faa00ac0130e5e155c2a981b7048e0024235801521fa0c1412585f5247e136435f424b8e5e004c2b080150cc2197c4d48bba836f06dc3978247001200542fc824b220a1f72125ca490d39071e0918015068a3e420dbc1b70cbe2d1c5a5872f0012199c3208247092a004c2ab86750f9a1b2c8b941b78e5e091c0048495089a199c00a80130c820aa4185824b012606dc58683270eda1dec237867522360e542a993af038e485c5cd432780260c2c32085c309850c2e32080130e5e091c0048495036e005432f89a9173d0c1632f8f691661092e2268667092a170c5df87df0fba1f843cd87650eda1dec36681d5112611cc7bd8ec326bd071e00a89a9165105760cd89e0822701249464009802a0d1400a872f048e002404990590026198432d8f790d86401426b858902262cfc5218b870176155c6e090e122fe2b62089c0130226005439782470012024c36184d7200a3de482c8641063e28cc5a181c71681044e00a872f048e002404986c309ae197c52b8ae080130054994811304960c1439782470936004c154864102ba2efc3f086cd09d2066c52b80090ac22b7a0aec2470e5e004c32f82a90c8224b44958b9102ba2d12182c305002a1cbc12380130cbe0aa4320894512822d2c0ae932917450c1600a872f048e126c00982a90c822efc3f086cd060a1b14274819b0012154c9d784851f210c16009872f048e2efc3f086cd0616005424d84e7168e109c9948b9a8493199491841d586fa1594290415d893615840ae4113802a0d14123872f0936044c86490731f961e2c85c80d9084e1e0c38b844f0c8210a43b28463026e004c18f845f06f60df41828665271a1dec39e82a903aa17c40cb80bb00960e743a3873f0e5a1b242b3867b03ca3e1c95e85230b3209220eac0150cbe4ca417f8bc503aa296a089c429048e1cbc00982a90c820c9c24d844f0eca117c1be84632076445c3b890db0fae04dc3c68fcb2172456c06c939d01ea044c3788745085e158400443278e5e091c24d844f0cbe0c9a214c247089e1cbc24d80130cbe1e043ee9073177e0c9e86589e8860b091c227872f09360054009865f0552190431887650ef6117c9c690310cf20df42a985570ace0bcc1758327063e41cc7e5878b09c60c149d786c5090a1362193c6310e5e1904123849b0ef619e417982eb002640c42ab85530d26143c22787c30eca118c07b911b002a197c1548429168a0c9c5a944298936113c231813908be147481d920b0ee2436c3eb878d1f961b3c8ad875b273a450a193d3af090a1b12182c97d064d091e12393e1002a4ca4568424b868a0052123c54d0e5e004c2b082470b864f84565824b27e22aca125d4150f6d091e00a932927c22acc9f08ac90a9a1cbc9f08ad10026158400a85c30cc2196c320824709ae490c5634247a21a2c0a0dbc667072e17a44cf4015802a092c0d6ca5715ad06763338f9e832f02ec182907282bf171436c8fae81f3173c2bf401581f2092c39780130a1e197c1548641036e00545e7899d133216f48498ba902be127424f819d0bc60f743a587830f361e242cf85230c16182422c81e3032d067632f801504962d6a0afc24b002a197c0db8bcf01f21cbc009864116b62ea422790930b7a26644ce850f0552178c1ee907302be1e0c3c0867b0f361e242cf87650a42148c305860908b2091c1be81e5032f10a48d4415f8f9a3f543a5415d8b7a4fc421387b90f7e1cf43bd86cd0a42148c33d84ed06fa07940ce819f256500560099117036e1f5c7e5815d002a065c2f1824b147a057c5aa41978e5e1f7c3c480f90026170c0d6860b0c12036c3cd935303c6065c31386410a420df401c87dd0ef61f5c7e587650d1e092c28782a9048e1674369870f08b21ebc1ee824b057d11660f181b9835606e215fd3e115e106b639781970c4e03e43ee877b0eca1f7c3c4879b0496004c1548641048e23ac2e1860b0c12036c9a981e30a420df401c85eb0daa1d6c216849b035a19ea123c49f274219ea0d6c5c30c16182406d935303c6174429041978026170c07c86410fbe1e6c290837d26a600e439787dd0ef61e243eb85eb0d1e092c15486750cee40c424f84590dbe1b1c0d68247032e46c430480db09920afa2e8d30d0e562ae2264c675093e3f2c264859da0e6252a264c60901b600e480c42bf885a23ac80942478fae3f2c0db815c832f06dc00a87d71f9605742f1824b147a1c4c0afc2bf158905761258246802b004c2e180f90c821f7c3cd852106f64d4c01c872f0fba1dec3eb8fcb0d1e06dc12582a90cca19d422c86c7035a065c2cd85df13162e94264815f02ba00520cbc64100261cbc3ee877b01f21f7c3cd85c30cca148433a849f06fa3dec3eb8fcb0f1206dc12581970c12091e6dc8ba4832f1cbc33280f90fbe1e9c2a083950a861f743bd86410cea1244009879b0f461b7c9a987d70e06092c154862f256a033c06d80d923622e4c245824702460ce40cb430b8cca17420dbc30b036e03e41258013222e1f7c3eb879b1f963ebc596907316410c2e0db80f90496004c32f8b371f5e1e547e58ba926d2056c50a42cba44e3eba0dbc0f90496004c32f864106162ea42e189810496197c1858ba9059616dc2d785cd01f21cbc009864106f216740db8435179a) (q (ReplayFast.packedGroup 6 0x145c5b04b4b8b561b025a3d26f07ea1b1e68186c719d52d1628983c0840316ac28985a30a2a1624100861c966b2cd467f4b4399ce105466e4b41828a461a00ac04f0206005259fc0ed166f054c0d34b3599aa31e49328081010a4aec67c4b3381ca069a598c0fd24ca021408d4b2d8c722ca6027805309152c8602691509623077c17c4b0d88021352581c3cf252d2be6289851517592bd607d92b6958f009c8fd4a33809a28ca1bdc5150a2e0dea55cc0df034d005628c8517007a0052530c1f104a23f7252ec13925552926199926a8e2f09547ff42838c7618b410e82cf236509962d585a30506099438b861884cb09942d190510f621efe0fa865a84cb09f42d585b30c76168c31683070f620d0c175826506d241a407187bf24da069a36cc62d0db21a1a521c5570aaa0fd251eca3d030606145f8469d8a261454316869d0d0d28f6618818f17e928ce01f85190a2e027407e803293ef05e45ed499f94e626764e78325163525fe4bf8cd692fb25f4636498b93160efc1de8ce2931746b467849818a26145c92d497f99d214fc64d497d98ca14fc63b4945928a340a4a5c5c30c964c9c88b4947991211746094945994214fc670492d857a452a475cd0319aa147c64648838ca2220a3a0c7411955226609f90328257458c09547c38f861d2e0bc816f181d08060ff830a82571d2c44c820102560c1c17f865b1762228c2d585a306b2187244cc74b025622642d585a306b2186244cc74b025622645d888a38b66168c7d6489985fe1d2a448c3392059222e2d585a30c39220e2e1858090f749a46154875857608c2423cc2f17e6062462447cd83ea075a3e1d07118211efe81087cc8e974084095863b0e96211c3df83510f851efe095874b0f7e211e31d828306ae0ba23e6c63b0f870bac17481450b56144c2d185150c3a18641e880ed03ea48342c747a383ca07a463e474b8f461d2c31693310eb7295c539474b94ae2c6c09585ab26b616cc2d187a302560a1c11787c30c9e0c8c3ad8513160e170c3a584010f991d2e2898b070b86273c32782a9025633dc3a58f7118d2066c57e84350f9b2ac42c08ad68f8704ac14387bf8b661e8c2d1822c8f4704ac2d585a30f4646cc93586188f4704ac143812b0b56168c3d186188f6f07a406b82708f6b01040fb90108f5f31ec28f8c948ebb0b54174475b8eb6154c2d1812b0b5618623adc28702551c0e31d85150a320bac3da91b6850709d41418fdc825718b4095875b0aa6413c381475b9a061d6c28985150b121d743d6916316351d763ae86d88f4718ec3a5862d06662a5c167475b8f5e1d743d1874b0aa61d6c28985150c5a1a2436c83d30f5a16340fd863b0c5a330c6468a971a4e30ac1588a728f5f144c3d1875b0eba1b643d68b068f471d6c3b8c62d209d1d6e3ad812a8ebb04ac183875b8e060c822a7c0d70a9d1d2e31d82eb236e0d0c38b4741982e1174652472f991a330c1588c2a8e2f07d47ee47138a261454040807f0b191c0e28a87030ac215545e547038a2614545dc8bc08d8f181c658400d801a47ca095c5b302561b1a34ec68907a6416a095c515178e18ec289862d0e06162418387130686297436c868905da0f4c2c6807f01861c5c0958b930d3a2d5a38bd2b716ae02ec60247138a2a144c3818589060e18ec36c82e88e0718ec381834d22462c52387c10325451c0e2898bbd0a2a2f1c316868707ea155c68146df83e20da236cc5130a2a18b42c481f50d121b3e1e9858c8d8f0c6458a469d8a2a145c05d839707522fea33dc34306d119e69668677879e111a330c34b0749197e9d288208cb70f4418545d18956462a2ceca9b142a04445c245998b5216bc30c44558012457c22a459781260c122bfcec71e9e13947a3456588a2442a2a6c5850b0e0222290cdbd1ca6062476344638c862bd20b5c46302d60134029887509db3d247a184151b7d118e0b58463111613f47a9446389c601bc03984b9110612440b5849f0896118a273cff90ef905ae0b5887488c7432c3fe416b88c6228c0b5864d10f5118e7d9846282d7139c231816b111612443fe9419113241241bc887b09da1d843c587d708d213a40bd86a089db3f2c839888289cf05ac273446389da228c0b58891092221ec328846289db13b4448451d8bda504a276c64b11060c7c43d44e780de01cc2604463910641cc22787810eca118c3fe81111eca211a264c5f92735130e0378073097905ae43a84f709e2130c27c80530042007c0268491099229840c1816b1ae513260c48ebb082a3afa261c053009a013c7268e4f082a3592253c04125a5127e0278053091d11ce7ed868c87e30dfc1f8446f842a3daa22fcf0f1a8e05fc70144598206466a217c147230d10a681584a6883b0cdc7e043f594ae2c421f8c1111c110e9626b86c287370f7482290bd08390df60c28da686f70f0c1d241d383a61542193c3f50b2e0fc2185c5150a26163a182ca5715f10a9e2df907c84971714325907c848f39040c48d9e83ab17a47d841c78cd23eda0dbc1f505dd03de08f8a11054d025e2e390f0802b025c01940138012010401f82d080130aa432080130e5e00241238667089a12540db8693002a170c88b86c70fbe1f743eb879b0eca1db43bd8fcb03aa117c23186790cea0dec07b81390aae41cc226846f22b60e6c0ad8740802b) (ReplayFast.packedGroup 6 0xd7c381442d81a2032c40c928917a210b45ea934303062f5a216c0d1103210b4944856d17d6032c5e88a6117ba099c5f2853f1302013438788749303000428985150082256428f8bda90eb034440c842d01962f449448bd7030e2f8c12a90be8e1747e438548198196302404a8ff70859099e28a851704cd1d2612a80be8adb0f445ad442d81ae32c2006c6e10dda0034056414d81ae068208cc3af1fd903e61d98fec80cb046437692d8800333548988cd50a26145c9798b350a2a14642b6800103b205340328cf1085a07ac0f381e11956327410f887501f2075a032ccd519f2144c28b8b6100c91816647821f20c10196000860503c205342b68cd519f2260459a8749193613940324749966a0534000860503ce15b40ec81eb103221d416f874890eb4a1410e89f7182520662d985a318fa21d45d847498a2a14640eb82db166a03e4641818b186503e610e928f01f22812032c065191e30d40c18c4d0312062c5fb875f19250196032806105be30545ee906117620aa40bc88188c0b0534000806500c215b466a8cf913022cd493e8c270e922ec415482bb198e05ec3028beb1033472c96c475f81c21c5a3a4cb3520c20b6c16f8ccf0316310a0a6c0010ada2cd493f814d20c2472416f8ba124fe418416f81e71866060c625442d99e2079c64440018ada2cd4000842d029a472462c8183152e30f2216c001178a33643a48b3519aa33e44c08ce301b233c428985172536308c01b91e10e0e0e44202842d17d11d2666a8cf913022cd40cc925c8003335467c8981166a1d7c59a80010ada335467c898113162f1440c8749027e144c28b8a33006e1b44370839119aa33e44c08bc5166a139467784e3027e010c31c83e7080a2f9c0bc8bc1261e2ffc026870f09161362519cb35000213942b68cd519f226044c58bc5103204fc17985130a2e49d45b0814d07222e3c5198be707ce1b443708aa88003335428985171726335467c8981166a1d7c67c8cd51302262c2b68749178a000440c8b35027e0bcc5988b4514662fb436880690dc21cdc5548b53183a4db462a4b5393022d4c0a691c918bd2d4e6108c0f086610543038bef21a6305a5a2cb5319a92cc667c8cd51302262c2b68bc510322cd409f85130a2e00dc36a8707085a2d845f6442d966a05e40d0400190322cd409f82f319aa260402185130a2e49941c88073010a10149448a330da201a43708737085a335c5f38aa9171e315c0bc80ad261e00045ff846d0e1e30ea554c16f25c928ce01b8039006a2ef45e9481997520b7c61c467382da19ca3afc0c717464a2404a92f08e93335428983c1166a335467c898119d2036409f898b0a26145c66f804b0c0a2fac01a875f0da21b84932839101020f9c056930f01160304603460599aa2d4c67c456d99aa33e428985170e9218142b68b6117d519ce07a92788adb335467c87490c0a18b43458b35174a26044c585130a2e0e441e083e7080a2f945f48be717be012c33984e501b20c142658a33152e2f4c01b881924ee15b2519cbe500962fa431c848b17aa11b449393108e9316cc31d85a30a2a14643a481eb03da079c0f08ca318fe324410e8283152e3e223a4ccc103d207946578c8b05062a5c38146058e922cd45d28cd519f226044c586050ebe2cd4068803519aa144c1e0930b19bd1d7e59a8cd502f205bc6138b3118b9181659a8cd50c0a1d7c0bc816f18322cc4628475f99aa33e44c086050e922cd40688035174a262c5a2930b196d18163a48b3501a200d4316868b174a335467c89811316144c28b8b7b0c0a308c9328391078202141f38cd92392478462c86e302de28ca302cb3501a200d466a85130ce620640b7817d07820c144c085130a2e49941c8808507ce132c5c7856d009630e454b8c1c8adb144c28a8069202e1cdc3af8433085a1814554856d173a2f245c090c095532aa42aa864d16ea2e625c7cc212392315a40cc67310322cd25bdc749166a034401a862d0d162e9466a8cf91302262c0bc8b4516f619cc40cc81920652dee5bd8cd88e932cd45d28cd519f226044c5851324fa2eec93a8749197a2dec1e08cd896f707b459a817901a2335402585130a2e0e444bfc3e71cb11d2659a8cd519f2260493e8bbb24ea05e467784e301a200d4316868b174a262c02186390a2a139465d867303da2f045e28cd70096478403486e30e922f2c2498b7b24ca2ffc03980870e1e2e7c245897f171d2f2e2518bc788d613625e2cb4519a92f0659a817919aa33e44c080d125422f045a28cd69783023c01a85130a2e47843718b9301592eee59a80d1006a2e9466a8cf91302144c28b926507220f0404283e723924a84047816f015a1b8c5dd91e119b2139466b4bbb977607b465a4a33815a4c3c0478c01146631625decbdb24fe2f7a5ddc1ed03ce32ec93f8c869773316c0b88cc4975b04fc0988c3c9753012c0248c96974b04fc09e8cbc9747036494f4ba198ba060c6214b9f8c76145428c81d704b60baa54accf1254a337a549c5130a3244e40e14a8b8a2a2a2c54a8a430ac22a4a5c9c3e707212e46530863b05e10b1e163926a952b145454a8a8a95f32be41824b878c2e49ca5c2c945123d2dee2898517072233941f38405261e2f9a5adc5130a2a2d6a5b5c3b1267d2d6e30a905a96af33b42368c3e96ab11342334b538a26))) (q (q (ReplayFast.packedGroup 6 0x1f843aa86cd0122423c4164565865608aa035c06b14ae21e22a4c20d253101ae34d85490aca173c03545818c9a2dd22b2c5810aca198c52b889c8b031f9c36590ef0b02295c43745818fce1b2c2e6908322d915968bb809110761474416454994ae225a1f5c3070d19081e408811110b902462a487470c9a1bfc0488fa90fae162c2b2832b240e139a0d5c7ff02222122048c1ab01221d1c83288148357411c2c04091928600f4020820920ca159419593cf112e176c43786ff0a9217843a3864d0d2208dc01f803d0086171c7d487df0f1234847078c2907d60fb42cf860d012206ac10381e301a61c6413647cb8cb214ea2a4c7470b0200fc01e8041008601e403d8549208e219c40e8111041241943859207279e26144b6858d0bb61f2c462837f1c192136004830f0d0d14ee02080430ba614ea40ac85f02222052385c04100861c2a3e5c5530aaa1f2a3a3c549121a1d1c2c09047109a193c37f820920ca24042f085bf20fa3edc3ef87d70cd21e242c588fd12fa1ae23a3c3231ece21e233ac64b218916062c088e50dfe19d4832856512020c8c2f085bf263119d63a3867511ca1604321803d008208248328273112e08bc15385db0baa1f7c4379393111d1606472803d0082241c326820920ca159413983f5064608bc2df85db0baa23044b385810aaa481c4bc497d86723ff2472c54911ca00f402088c504124f424a1c03f008237b2472c5490dfe2644331890d11ca250c2f68fd090b321642b0885e92f7011c86b4947807a010c6a98f3b07da3d2a43acbb50a391f2e8ee897a8eb3378469b81731cbd1d1e19585648d4716fc3514741831e38e238bc4f10d7d1c3e72d8d791c611c2e32c912e8dff295c7bc88a48d4b34546ee816f1b9d19d619185648b7716fc2dd4671911e151c45045398aa614e447c464988462b722b2c27326e5151e32e854680270a5c17f80128a930cdc2a4454f80120a5c8af45498412176494c448780a2013c31e82f0882b4c3c20a8758878f07d41e385490b1909be30383bd04dd10968d1800905850e4e0f8835705dd0dee0f4854e83530ac46ff406380c606a44e789bb1ef2268405d85f10c8226f44e0844f20f6107c1bd923b13910dee2fa935a863f4ca44e441a98c8206a44e586570cb227344de89c513760c7c4e041a9835226f2124c663220e27020d4c6631382441c031c063139902561a283a480c748d40318657139619744e289c1137a0a542878009135a02540d489ce845b41cc4dd41a9889e1a4c4dd90730f02192433289a90ef9025633184251375018e32b89cb137a19744e284cb138226e403190fd1eee26fc3c284d70fda26ec28e89ce80c726f432e89c5099626e41bf86a50cae272c317809500c606a41168b0f090d06a64de89c513720dfc2ab85610efa27242f983931e71018e04a86a50cae272c4de865d138a190424881a909fa018c2ab85610efa48b44e441a98922195c4e589bd0cba27144e181a9139e198c4dd8425138106a68868fa50efa272412489ba812b195c4e5865d0c82154c04a89cf0cc606a424886750f96162c9e689ba835319742a9822d137a0024317848709120f040d4422d8cae272c4de865d138a19044df844d092a431c4dc84cb096e3d420d4cf7121d102568868fa50b11018e26589c10ce226e2030cf31082a3cb2008c06100c627dc0308011018e2cda008c1a9012a018c03080110c7618b443a837b0aca33b466d8b57045a087c2b682cd0d1633dc5bb894716b908b60308565012a031c2d185b3045a18ec31693e9059e2a4a2b2c1a90022088c65680cd2372300a0d4d16300222c34031409580c2018c4fb80c70c51018e030801100c602540d486390b6618ec02f810d06aa0d6c0e5c31b02c906f660d887b14fa29ec53f856515010256381801123720252031c0610c7618b40318b77134a0044030806316ee18ec10f81bd012a2e7c176406380c20044031805f03530d7c04ad29517f2033c6544063a4fe018400880c70b66009c1ad835f0f9d018621680c700c2018c63780cf01b62fd463387171721018e0088061085a03a46394061802210b4030805f147a3122030c061085a0044013929118e5018621680110c7218ec63780cf01b62fd4633809500be087c0868063085a318c5308c650352018406382a90e16469a031d14b0e05017e01e85190a2e2c82008cbed01a626044c5870f10ea0dec0088ca7186e034c655846d085a319c06393e901a603245fc80c700020de460b874113da05cc8688c4e80231c0c5f680c9085a0044530835f17e90046381870f0ada262c43a837b085a017c0318061000228cc1af8c7118ca25f4636836f08da0e7437f87470022072a519c703085a0d7c61848758c7221d424549478002144c4a3845d052a309c606851f17191c3e5f680d301aa10b4637870f1951262e4c080c7166e10b463c498197da10b44c0898b0a0613f4639498b81aa33aa4c0cbed01aa18e44c0848b04ce33aa4c0cbed085a26044c58aa9164a28cc6188501187d2c96638850119d92aa600083790b62168c208850118f128ce27180d3019210b402f80630002144c28a89f717ea319c636856d14c20dbc236897d073a2c945c5873f06fe1dcc25049f78a0233e24c5cbed01aa10b46378ce509ea339a4c0c5150a2e0ea243ac3c324e120660a592ba8e1f) (ReplayFast.packedGroup 6 0xd6c40e8d4d02f23b0211cc5c1040e1a3c3278fa7084617042f883d900ea01ec0d583e7088601ac00b8091017e081c00d80790fbe1f5c3aa87890c1a18242a9823b08322ff41ca93d7275e08e40eb8d8c8477108c2e0803f0082090411d823f27ae32646668c1f190a0b6c1588cb880ef16dc206406b80d6081c0d5898911d2244400c899b0b7e01dc03a803f008201e403d824304c6265415588c70f96403c4a488210cbe113c880851f1bd90aae00c806b13362b3c385897084c701ac02080430aa615849c8897084870064035899b0c9e024442185e523622294134803d00821592103c207002e024403a80bf10ae06ac42f882500f6111c990884a840f01ac435809510a60244412806b10d601d400b801d00f602fc42589a90742429442e42038696412a0d5c1ab06564ca403588a4835700f402087bc80330cdc00c83450d8216842d7929883530a7c1784019835201ac44a89950032255c03b803f00f62444260849b0cbe38520d4c06b112a265400c854712e201d403c807b223a486c2c984491312231c2b0894680331a540358091002e00740d48657210206ac28782070b961aa400c82430256210c46382ab1292171434982e111d20f942f88263083e1ecc101925120ad098e923826285c306ac0d4908100d6090c4638949003219442a98faf0f3a1d9c9ae865f16dd098e035809100ea005c00e804300f602fc47483a304c601860308dac84c713c47bb86850f06154c13142438352081c2e586a90cae41647d285f509e613c430e83530d1100660d482070b961aa432b806b012220bc48888f31f4a17d49f6801909e6185c47788cd11fa154c33685f10ead081e0d581a92102195c2a3806b00ea007403c807b040e244445789010032233422188fd0746163421185550ba23cf41cb88ee840f01ac10381a923122292103c1ab0352420432b8547012201e403d80190b1a1a142488243040e20ac81d8830848722ac81d88d4840f01e42a3807b0352195c00c858d00ea420422181ab008617c410388b3127a24dc1bf86488033006400e807b0bf2443480284d708ae0e847bf82e10aa1081e22781a90356420432b854700f201ec2c686850ba2124481d88bd11624c5c45c41ab835242042a38091106a23e445b893311b206ac4af81d188462b6a0d5c54700d601e403b807500f6403c0d488d911f224cc04888350cae3e942e593ed23b613cc48d9247032e0e5c4ac41a9835201ac03c807700ea01ec2a3900f0bb20cdc94c8345232d06a62a3809100ee01d403c807b035220ec92f81ab0b26074420e882a83a302440d58839106220bc2b085bd007e010c9b1940106fe05cc70641ab812201ac42188310c8a0744415922f105d06a60d48817007e010c483935d10c2044420e9411118106a603581a9122206a489a8878835306a40d5806b1042151c01f803d008601e403d85931312158410382ab1c1a352c32f817f066a3c4a103c06b007e486c265865f1c3106a69ae86450a8e06a41bf8207245e148c405420786fe17141f3809100ea00fc01e80170036010c03c807b0b26116c26b80bf088644340eb85491f5e38346698d4b1b5e3ccc7718795102a081c1f48243265d15262b0855712e9116e03c807b0b260dfc03b803f008612f42a48561102a116c491454986fe41720d4c54700ee01e403d85490b2606a425e859f10b2212442984cb1e9906a603c807b0a8e164c0488075007e005c26b80bf0d7e175c45e81a91156158405d8d5a8baf16b42d0803d0086132c208459f80f201ec2a385490b2600fc2cf8923100e22c42b08111099638622cfc07b00ee12f403c85470a92164c24a859f0bae010c01e84cb082216b490e459f807e22f40d485611c2515260e8913510dd148e4798077007e010c03d93ed10aa12f448a811108b7125470342ab80d6231c1bf891083a3132c83a41ab850e0aaa0d4c1ab115d01ae2cf889500d60cdc2ec9299041a2272035c59f00d60cb42ec854880d7167c0d4806b04d20aaa0d4c45b112d01ae2cf801300d60cdc338807908b601ec2cf85470cde164c33181d10bde00fc32285bd0ac2182c91987b9108a1cf40d485228bd705cc735459f80d6295c450445b807a010422d87bc8a9f172c29dc6570d55116e19b806b007a01043dd88a083a30744048806b10820cd42a781d180d6024442081d11072172c22d8091104a00fc2cf882f0a7638022cfc09100d60cdc42041d181220744417445b81220c8c94c820d104d0aae19b937283a30244412809100d621042a388350b7a17843008653007e00f4020807900f60cdc1158269112a20ec2c981d10cc6158491981a9855a06a20e8c09100d621042a388350b7a1804329850f0d2200fc020804300f201ec41d85930cc6158490a85231bd63b643ca845b055501ae0e8853900d514ee08887f680d7074429d806b0b7e178443c859f064622042c088728b3f176c2df803d0082010c115937504d2103420f8fbd1f5114ee320864d0c9614ec47c4539807a0104106832b24ad074652b8091104e21bc29c8887067607422b8c11111090746035887921de1f5c2c5864d0b7e3f8442d8fbb03a22274335887f09560c1c34685530ae217ac447453980d617842cf85bf0082010c3f587e70f121b2c1ef88af0856431433a86090c8214e22cfc09122ea20ac41790ef0fbe)) (q (ReplayFast.packedGroup 6 0x3eac3b18464801f19442f38669000a1964007839721561fac3d380570a81003e0078039268e248201cc00f0cd200e4476864d0fe619642f38307209e154c2c185d7034a4f342df87eb0fce1e24365860b054e09a48534039a29a003c9a380391241015e2a9904e8073003c428864f21ea3fe2007c4ab282d00163288005124e02544c989050cd2197c4c79107127d001632f898f120a238400287611f9641cc49f40058c9a00e2001c6510cbe000c2e2800f131e192c294879d0ece001401c8904800b171432f898f0a521e743b3874f0f2a1da432584e3006a00ec48283f3064e06fc2cd8004801f000c0078650800b015c02c805d00b600ec01b889308ce129431387790e8a001421885550a8100e601d803716a9003e2e280390a521e743a787950ed23f2c0e49329001e42bc4698b0b1275072601c864b0b8a14a43ce874f0ece07243ca8769007600dc15a8b55078207140ea88ca87831eb443b42b583920c1c27182b5121e23b42f384ab0d1a154c2a18877038a1eb215ac05700b2017402d803500760fcc0df88930b361244252868d0ef2154c00285408393189c334866d001e4e34487400f80764ca404a88d1001e248201cc65f006a00e448584751281000e328865f0cd619c446183c1046e3de49718999130619a42de85250f2a1e7c3b487231f9a0d0c0e2800300b2016c01c8037060e477c0e482e910ca1b7414786530e4a0bec15a43c192820f0434789990cd2149c4c185bd0a4a1e543b48fcd038a1eb444f4527886a20fc4a083c10d1e266433491770fd61e6c01c803b09c21dac43282870ca6187c2a985268d1f135c471892b0a3e1554994898287830f044cc86c30682227a1e0c51b0d1e24ac255876b007600dc183908d091a3dc41e08e0a8d1f20fc4a084510d760c1c3e0839711c519d6341836a8ce300e401d894a8cd7295c44d465f912a197c20e88be8cbf225449f8fb312ca00d401c84751209149601c803b0aaa1492328ca570ef906fe01a803b26dd010614380410afa06fc30f85c90c921536189868c8a5300e401d864b0a51004e009854c8a67004c299462180261882324c013205d1916009901e8537004c14d462580263dca306c0132491182600992408c07004c86740a78026029a2fcc0132081178e00990888baf004c81c45d1802640922e4c0130fa9171e009900c8b83004c7e945b780263f222cfc0131f0500ce00980328113004c044431180260c422a3c5ef0a8d164e74882a68acb4a9c355455180260f3c8004549a0be06540c68e3a815f023406486e3015d106600484188233012c08c400d81a2003222ac04b16d50a6614c8454822700e408945478cd61eaa29cc64d218114de0a281a68a5b051495d45238ca22dba28fc5e915d111d62e28b16855703d4155446981c60302230c0e10e91116e0049120859b002416642d380120b4a167c009059d110e00491ce857318ac316862f05711096143832b26a1106614b8c80882f17348f444118b5a1e4a00bc6930c05003e2e0938a8017004c1e981ff204d001e1f6800b0dc602b4003800f002d0fa695691c487cb002495c411981b204621cccec91e5206346df439588a211d48ac87550edd0e16729818f1b790cd60c28d6485c3060c72942d1831a065471942b79b7e3e0472a42ab82ea2a32150c00905a1098e0a392ad238d090e84d80c30182111c220809f0bee4cda11dc01325c108e61b783ad0709074e0fc863f056e473c2968593058a17cc0e942078cce178c1cb855b0a821d4c20b41b185de0a8417541ab8c8619345b24167806e00d46894091829e109203dce0102f2351203cc13b01b213940bd899680eb11a4312846080d71764115823100c306c40e14043802602240b381ff0d0d01062e4857d073100fe009804f207900f60b992be803b193486e90f2803744f485e936a802f00ec1f683b521d9004e0098016803316842d78232802f006403580910472007400d803f002e00f4415401b8082010c89b8536802f007400d8079012201ac11c900503ae018400b401d80d608e480281ab00f201ec00e858c80c33cac1228ee6807f01ac11c900500c2006401f803d847201ac0d5803c807f22e42aa88b6802f08e400b8075012202fc6d4801b00f202440358239200a075c00b8075017e081c01f80411b1e361c6ad823d05660ac46c98d9d06b2365a11cc34500d500f603a803d008601ec36186c10b4216b4209841109e6111a030c019035622f429c8896803301ac4d48019035601ac4d4801d8082010c03c807b0e1617542c885368033006446d81ab11be01d403d83e7088601e42c688d90aaa251a00cc0910356007441c84230bc6006442085c707b201d403d83e7088601ac103801b008201e411c91570fbe1d543c484170c120e542a98061275e075c41b853f1d9908e60218f3480c3024402080430aa6147c9cc401d80d6081c0d5801904722614327823b0842254c12183390176007426b8923218624f200ec07500f606ac1f3844300d6005c04880bf007a007402186c5074601841f68d0c848708e40d5823b112e02ec035801700ea024405f8341007a010c6d083ed1a0d08ee0d5807500f60f9c2218017012202fc98e423980ea01ec0d583e70886005c04880bf0082108c11c823b0176361211dc03f1c22081c1588f07040e0acc78c8019007a) (ReplayFast.packedGroup 6 0x1d5e84387ff10591b7635686dd0ead1ffe843818b0ffd20b671b81951afd20ae74481831c9d1fd63fa8e830306392203bc5a900ed209e8989148881344c420443e3881600ac1f1912a9017202c6a0816f1ced202e0b8880a904b0594352482182da05e469444098b4616c4204481d852e0b3a2dbc63b0c7216da40bc1751cc10a6e14d82ce9023021c4084815810201f425e459187a61644408c08309791f0e3288e268eaf378c69c8ea31d7e398475b8ebb0272012c39146b7a10a37540b78d1c8d6305243ab46a58d6e1a943588d251b991d2e3e18bd90e962f4c0b68bd6901705f469648079a7205dc73047ff9a4605e46e447f797c231ca3fac187031638aa17ec13d05f91fce01481c28fe343640d990428fc707dc0d9875c8fb7168c2d982308eaf1a5c96d45a78b4e44fa2bbc5a127a515a63ab8568884318042bb8421084e27421d3c3c5074d1f2e0b98d348f8b176c2074673826e19ca373c04b009201146c546ad806e00ec01a8d1685cb0b940d987ca8ad31b9c6e181331bb5158e1e290b28abb158c2b4855d176d1aa635686a88b6f04342db43bd81b20ef481947bb807603643e2470f808e1eea354c70f0d5235ac0ca8e208fab060c0c58e808eaf04dc3ab47cb8a3218fa3e2c3b520651eee02580491c791ee602881f101111ece6ca8e6b031e38fa3d5cea11b2a062471f479f9d42060c71f45498a9236ac75a81891c951e7606a80c91b6d1e5601b92868f2738940c58e7c8ab7156c182477f9ef23df2373c139026e04bc71746dd8dce1b723bcc6f10dca4bd2327c04d0c9d1ab635486ad031a062c6af476f8d82136a3b4c7691e960ecc79f4769877a0ebc7a247678ece1da406a80cf1a091da669a80c91af51d9e06880d9019634223b1ce651b06063c71d4757827a04c46e240dd809a0374044455b8ab62eaa032c13700c91d4e7468ec1030639423a4c1370e9113262c884c901110ff61fe92ae8e9f03cc0924749827604bc71a4747826204fc6e340f9809603e23a2c149097d1d0601d90ec8e7b11b448f473382a64ba2392c35f043e0b32391c3b5206909be1da836f04dd1c662d185b108191c2e07d91fa8dff3b740ee8ee88dcf07840f68e9c8dbb3a7c0ef8ea48d8b0abc1598ed08d77479c11c46b78d4a05f43e246b182ea05dc68946a59a661a92356ce231cb606246b746a98d52064c0c381911ac11aa638781850306358a171c47905c51a4e0b7816d1a41197e349865f0306359a12cc25922291a4e731865f1b011a467a38d4f07da3cda32ac1e503d23b3a003c3b5000d17ae2f58d3e88930f242244431886210ec21e85c906220a2c1b445d58caa464211dc15101da08ea2e0c2090a2617542dc452f81fa46721b9c1af04a601441e6852f044217041b9468fa41248f2338c153097119ae43a93b08cbf06143a0465182461e940c181891ae5193e07080888c4f013c02882ee8c4738740b68ec88bd33c548eb8f188b37195c3568595a17613322c1c17f02fa3792210c42b084227922bbca0113ae108c4f145559a8637f40bc8eaa8a9f39ac74686071d310e6e1cb839a82d34b3c96881688a9b059474b45439cc638a40c48d748a83021c04184b88a533ebc3f187948a4f0cec50b45259da63bfc1588df688eb066c9074465834a068c23280130966140c3104465834a068c30680130876492a218c43d08760c44346861506d110960f4903285430a5c18082a087e7113c14a90ca878302148994389a0922c1a1a4c1fd03f208aa19fc0f315190c9e01a80d31fd90ad606a92f4854f162c05442078846081a14cc5a70b5a0fe404c883c84df4b9c1f686e68423144c32c863e837f440c0df41ef86520a620eac1bf0d6e1ae43c29184839f0a5c16641c983d609ba0dfc7ed0d72073c2f687ed0e66460c0e484e30d6206fc26e8f2506922afa0e7c7ed0e66460c0e485ed0bde28e20e4c1ef039e07543f681c883df07bc0e781d50fda1ad452c877d042217dc19f827d228e098496e82d5084907260e486b883df1fb48b841cf83aa1fb48c781ce83ab06fc91a41cf8fc21dfc35b86b90c4616547d38b58837f138c0df84ce839341bc8f541bf8fda1dfc0e48733231e295c0df41c98fda1ccc0e781c922dd073e3f6918f0d6a1dfc35c81c90efa2b0483787288393138c19884ce837f2afc2a78ac080bb172c30b405b83de4e5a02bc1cf0aee4152020c3d10891003e34993e4800b12ac84a40038ca2197c0018005001e25ac32c88e3205217a424884ab121624ac226839700ae1f6a01cc5e71355003e0028003001e010401c934512dd00e63289345012a235c47b89190c9a19b41cb803907d5010602086510aa6016c4b780951232017446b405b8aa619442ef865900b6239c48783070d121244255892f072e11343ed405b8ca2177c04a932b00b6295c438405b8cb240a42a984910d0613e402d834106560d9202dc87d072e147c3ed844d11e10106328804100b6154c0df857d012a237432889210a3e24ea0dfc8d712ba4fb448c805d8a3e24c202dd34526522572020c96f0fea01044c340598a5e3a6a007c6510006001400788d70cd21fc402c88a900b623747f187e70d960f7c465405b8cb215f48a083890b8e12d42a6405980b24d1c46e40599fc61f9c36590ef1195003e001800f14ae223201cc03b006e12442558919089a))))) (q (q (q (ReplayFast.packedGroup 6 0xa946f7415982b2150a05ec235112a133a02cc47d017900f62b481671d823a846f38ea71a7a399471d82b503d2011c37187230dde3ae401e8058862f31840c18c46817b197c36140af817a1804057867884d705cc2a740bd90ca08d423b80af259a2cdc1e084cf0d4e0c5a057c4b108fe42dc11a883110ea11fc05788470fe902be23f8763091e08d433b80af0dee1eca057c82108fe1d8c2478769107213243a9812f008e19dc1f3803708d61c843038f4b1e8a02bc36a826b017a4eda303c821046a20e4264812f006e181c0f58f3f23c21b8c97a86f70a9d123e247862f06b61a1a3b1c47b10c91c864258db68cef12c455c447f8cee11f423f8ec88d03012c36880690e221c843e1447f8c021d8c21f8601095e08d43b190a10cee11fc23e883908d60f9c1fd8f430d023d5c77d87cb03d6035c02586ad0d921b4439f87111e721f0e1b791e307391a0623c81370f8630b434091c68ec721d433bc763046a18043ff86f70cee0ada3ffc763046a1bdc43247638c0221fc3ff86770ec521fe30083c110fe060c0c486771aed21fe3008e2d030a19dc6b448399072468a37bc477099e195c18b423599f208d2170c47b19c108d611a86f705c20f4c980487da5f2055418a836890f30cac0b242e19ea61bdc11a92f902aa0da418a847d05c1211e0728b368f8b2a5c9d9456b8ad63caa37bc837046a1bae30086788a43040c8ce44218dd60b8e37b874e846b0b8c43c8479009e211c34183690cfa148489c8a97046a1f1418b842090f30b8c423868306d212c40d380df10ef3c9c72981951b790f061e0887588fa2192423c521106d0b8e1a888950a42211c33e8cfb05c60c54170465f8d2e0b8a2cbc59713dd001e06a80068b2717842c94415875e10520acc1590cbd00360bc800c87270c0c1c945458cda1512439c12f24051d3e097874e90df052c5994747826e1d1a14cc5b5053121ae0a78f8e882b035420a41c981b60722290c60110d619dc438852110de1b0a290c47d0a4121be1a0886e90e313747a94317862e0592437c16510dd10867a387bb084121be74a8ec7030a36f2435c3cf088f03b4223467781c619da18bc699062d219e7298f2703223a523bcc0d50ef121967a491e51df509862d085a904c1205e43288171bc605c46ea481790ca05ec40b48659bf63aa40b68e7690c33a4c70b816d1d89217e09b8df290bb356468581731ae51f3e01481b50f9d21667648e970306395242bcec71a9e05bc74a4855861e0daa417c82f1d41214631882ec907b033c06d8d94863b0c74995482181a60354779407b80f63ab2349d06d0d2620f46ec481182fa05ec69047cb87720ecc79747c3826e04f46fa47bb9d2a386c0b98d4e877b0ef46e888211cb90ef61de882102de34621dec7cb1bbd091e1238eac863b0ef40b2831c85a3108416844b79c7e062c77643bd86960ef418e84f9259215247bc90e085a33c8c1688db4877b12dc18e92c9077a13e43dd85fd21c21af42a447bb863a42a4360425b84b64382358c00120661eec1d68cd6836f40140db86dc854b05e469f4033854a00ca1dec54113520c7496483bc863b1f0c18e84d909f213dc27886b1102a20448dc83450d524adc0a492d107962142429d1b90f491ac618e84d909ee13c420583cb0d620f8c40a80c1097a052426c84f90f491ac618e84d909ee13c4205837900020f2c42992b70d6200bc32c838e90a7136418e84f709e2102c1e584f907c63de406287a490a34d94360484b8c0e3702424c16d02f639ea2edc5db043616e2423c4cf106d1f1620591f70bb61f1411783e1238620da053c62d0c7618e40534845947a211a421c17302ea3512420d0050db920f60bc8d308ea7395c71f86071ca10ef618383450db90c7641e8841077a0d1418e83650e1e018c3a9483da00613c442083bd100e4b5c41e8815016e009c9a68334907b0ef4420900309e2201c27b84b3096a20f41b592ef106d210627c91a0907f0d141b3483da50617e21c2c3851d29202e7638f1d02e23a52403c80b100e3aa23a9c6b105ba2d2a021c0e700850f063ff854f03061d4c32886071cad0ef63e183bd029e0f0425b84f9258e046c0138ff7107d1c3e2c88e651c76064475a43c1877a053c30087c307821c3c27892ed106d20ae01380c08feb34fc6a986071a991c3e3e184b68dbb3de40d845918b223a140c58e2c8b23061c87c44bf80e601bc25f43bd877a1f0c27884b6899320f46f743bd8f8612dc27c84e3099218041e082230d6e21047fb8f7d04aa09440158027200a4ddca10934d0b221ab438783590ad21b743fa882b077a07847724841896e13e44088335256e05240168105097a3de487d81d7069e3f9a41fc34f0d51132630087c3078212dc27c88151022180441b83d30992052417043c1879e13dc1e084be907b387c3038e10907706146d5483980120af434348379e8e3be43038f548f87136425a84b309e213e441b87c3066a013c2fc47c38c9e09dc7be47a58ec61e943e1483789b213c427c883705c23de43d0483789b213dc27c83450d820da42d592ef0d021ffc2a786b10f4920d69e28ec69063225426a47c39aee062471647a5830a060c6b442e185c23b1a3cfd005036119463cf8e6a85c30b8474a43358f86194419a87a48d6f1adc763457b8af60222417cdef02da39aa3ffcecb1d41) (q (ReplayFast.packedGroup 6 0xc945334597912a165a222c4450d6919e61bc85d485e307cc1784677889a1b6a311d28b18d509d62fb827526b116667008ead02da39ea2c1c6231d2d15562c1855487170e2c78e45838b0634ec0bd8d1e8773133c40b426b899209ac3fa423f87721664759408d811a08fc309465f8e8e1d246f0464f83be07a476d461b80020de438c41c7838e3694722818f1cfd071e0e38d73032235922b4c5691cbe3abc0c88e3488b7116c9b8829a8b8317041048fe88c2707a438d455d8aba184c757448f891e3b22309c55d1cbe064c6be40a1a136184c30780a0877316641dc46078aee4d6a2f6c8510d1111a6234802b25ed0df62f6818706f917b6740818d1ae916662cc87d51c5101060778615008117ae33f863e8ba739946c181931d6916660c381831c8d1606928843e8ad3390c3c9455d8aba39f40c28da28abb061c0c68d7089df3ca40c58e5482bf057c4168eb088732bec4e1832514d110ae1a1836687e31a34344865924410f8e041918687c33d3c729846d1e810ee673181911c710d268dd831880c30a1c2e787bd04620d24030438d9d8e05f46a7438b9d8e05ec70d4389a276272217dc3cb16290b8600491d284ff26744db427b810a4fca12cce1d1aa205e476440a384b2104c05142799d2e35440b98e1c80eb02d421c807484ef0d1480286dd0dbe0bba138c2711bca34ec0b98e6284e309c46eb816f1a3d09c60bc816d1a5d08062d585a30402185a121c0e3048507562fa9358838f064c0ca8e2683130f4c1e7861a82bf057c0c581891b49057e722818d1ac901d62e6815e80b3225402c84cf19f1016625784b100ea071c02c4169809e013434f86a880b300f402c895500ea12c425785f880b3295c02c816900ea12c425781c786b20d3c31385c6836f09e413f808882d3225403a84b1095e00f40db8323007a12bc258807506ba0d3c0e3827b04ee180c0b4864f009e1aa20e3cb13038e45b43eb858b05c1071e4c685f8836f240c2fc416b8b8616020afc4130c39025e2c58f6080eb01d402cc059060e0d1482786c30c624f8a02cc67d0d0601641a281b680eb075403a84b107120e2c03ac33300ea075480d809102be0f849a3889509aa05ac04b89bc82d7225426a85530d06386c7858a65159a0ac49fe415f80ea12bc0ea9347275a22542e7906b09aa406c048803d02be187c2cc93f51ec60e3403f80c701c608bc16a81c30d5a00c41d186e702d5025e25884af012d05ae77c8f371c363d546de8ec71dca07ac1dc813724c1057e0ea889500ea135480d8091007a0c8c2a9857d02be05ac552888315e505ae341866f064612448b68ef91c363c2c3f0813903d21b3417d872b0e3a09c43db80db09dd057e2be93ad112a135480d809102be280c5978a8707e22eba0afc8950afa154c5578b0502be2b0a03ac1d500ea05ac19984b1064612441f081c70c3e107c565904f0c8242c435041c78b9a41ac2be855d119e23ec47f85ed0b86192c0e343e1912a2b520b5c33307c2075403a832302d6187c52284390bba0c1c59b836906723a448b6416b83aa12c40b5855c87c3075480d8091096212bc199816b0aba187c9e0843906221a1c031889506662cdc85f8a2f15f62b0c538819b278501d61958074871719f41f143898c3e42dc1f04075866610ac0ea89cf0ad22b5c2488074812f173c30f8599216e4fd47b1807f0d6e08bc9b8838b209247d40e14075956229cc04b81110fba1d9403a837906fe0e222b4cad7095e12c40ea901b0122273c2e7901b114e2bf45398ac50aba04440cd861f20a210e485b82431aaa28c22aec5cf0afa004c21c80b526b6104c2d7855ba56208ba215c89516350f8e99284791785075619581d487c30c1c92641d587c200f4191849108560f8c2ad830f06d20ce45688af722da1f5c2c581d515d510ae01e832309220f8c215855b95a2066457b911f22d910ae8d1803d15a22bdc53689c90222066c6f343e3807a225458943e1865600f458a43cb867628aa170caeb14560cec0ea423d928a256a01ec03d047a087428985150c020d641ae869d064215741e580010076144c28a860108d632346618c79064233ac0f3813d085a156c215868105c233fa1e5c6010d3a0f3c26081490e0508f619b823c873b426412642d185a2103a12bc2571ef90b461f09380847b00f41ce823d0efe1354438423d807a0e74111834f06ba08f41cc847d09ba135434b80910eae0b421cec23d073a0f8c1e591b9099e102a1f1c03d047a0e747fb91b9099e0f8a2a1ca971069123e0c38f2888ff133c41a439d873a11f401e834f06ba152223bc5bf1f7e1a8a1e0c5bf1fc90e7601e834f06ba0e6211ec601007a0f3c43142358c620ba201ec03d22c608d205ec05f108902be7ae823d0482364201ec0af007a054c05e92f8862f38146a481731d090ad62f58dee846b133c11a425d84ba0ad40c881931ad10ad66bb81951c5909766d58e4b031e3a1212cc5a50b6a103201ec03d015e02f443e403d815e00f405e92f90292214a01ec0af017a0f4c97c8149259a0e7401e838b005603043d2403d815e0f4c11a80bd252e18041ce937f056a4be40aa836902924b341f3803d0f4a0fdc18b825901860974413439d856a02bc05e92f90c0205249bf92cd046a0e7419b84d4873b174c20690990f490ad605e86ea854b0dbc1d6839c82cf) (ReplayFast.packedGroup 6 0x19d442941e383c633e2172c0010a2627c4503837f13b5078e42980590c5a078c0a7892d10020b9202cc4ab00b10b9625c83d30d0d078e316830703c615b431683070d0e292442981e3112a13f42d985a3161a08ba0f1c3070c5a1a1c429830707a6078c00083790b62168c111840d05ca225400083790b62168c111838285cb1a7442980430002144c25a87a30b8d078e42985ab0a26168c28a861d0d9e078c02c854083c7214c18385ab0b46187436c87f7105a078c172482d8b56144c2d18515050607ec30e86ce9003214c358c4f119fd0b9602185150a2e138c25584f128422ea4000803b18ea32fc61281390d610aee2d985a3045d07e600083790c7218cc289862d03f20aec172442d885a319c0698bd88fef10b463780db18cd1e8e407880506fe20021a3c3470001044e64681131941078e43a87a303c631fa3b7cbad10c51d2e00083b5076e338a29dd29b16d910265b38b3b16f2147c5b1404390a2214c0218153216e214c021815310a2459c2d585a30c3a010c42988510a26145431691390d9e413a021c85308121d2c29d874b0812010c429885110fa1d0c43f474b90a610240a78043079e214402c84b88adb15b4343453b8e861da2021c409008621343a5440999fe214c42885a31102016429d84cf0715010e67f840910a61a0c428800106f216c42d18043081a1dbc416805909aa20fc3fb476f90a610240a783d310a212e2021c853029e0f4c34188510b5618ec28985a30a2a18b43a5811b0972010c02c861d059a07ec367474ba346214a204c85310a216ac20486df0e96016418a876e8813214c931868310a218e42d1888108fa20b47fd8845099e1022422c85307a616ac2d1862d25064b5c021861d0e2646f405b8027256e2112440c85109b121fe5dc8c7290fb458c58648758f46328a432cb43180921464288cfe90c731c409a8c3090a718b481446238c464a2c6248175182121463168cf909e240a23b4cbe10ed22f640bb8c48907f18b43a1936d0d1120e60819382904f4ca426e411b804201bc08d41cf85fe073a405c305129e155c4a841898b56168c0c447ff80e601c418547dd98f230ac0bc822317d91f5663c832103362be23cfd20523ce47b23c9ce851d6a05bc6a4418988fa06223a2c333007d1bfe2d588a3050e49ac544464f8c9e1bfa2e9c5d3031a061c6bb418983121d1236fd28517b231ac0bf8c1085e30bc417540a5814a058a01fca57007d1abe0768f848b3316643ff87dd1bcd1aa69ad861f0be60b12352c27b133d163e0a288488a4f100421f447f818a4ffc06143b98c3e47c430e4347875a0edc66c427b972e0c94293422984f642da10dc61d0c3e17cc2c740ff80fe020c5af403f82ca086c114835f06b20d340b2821b04520d641af835303fa137407f8817200a039c1398225050e314c1dc8f75068e1624202840109b21aa401f8aff08fd0ee60b283b888ff12141ea40ff9ee203fa114c21b045211fc89c80eb0a6e210426e403d807a0c7223fc47f02ca1a4c11483650446086a23fc21b04523dc413982810f3e1372114c21b069e0d5c0b282290699101e2ec83468453086c1a7835709ba1af411482250f261aba114c165099e202a10dc165043608a42038839080e086c0b286a5227220c43ea4407a29608a21a6c8270dbd0d1e26686ae8453086c1148337106244e41b542298452086c0b284cf0f7508a6114807d024108a610d8229066e4fa40b284cf10ad08a65bb836a8437137410d8337246a133405a82290c5220fa114c4dd04360cdc1a6421b90a2086c1ad834702ca11fa10dc85109ba086c89c80e506a214dc420421b90a20d1c26e869702ca0da435e821b09a220d210dc21b0452089c0b288350802101c30e872e90a3214c428885f81ca18a2429c4dd069b0d141b143479ee213744298347069a03fe8729005005a03fc7bc82f0868f13744378369068e314c0b2886f10ab3dc43d2485390de214641f84dc8fab05943ea484b804e047a424c12d005a04144d14847a59a2cda04cd1630bb24ce404c44a587764054252483986b61a4a418cf7500d51d5e3ab81d6836f17dc0db91ee905b195c29d80590d11209e41392131cc9209e0b8817d1a61204607487f48e5f0c843978a8a8fff21240ba8e648feb01ec4088d3d02fe379a3eec1711bb11f5626787ca8f9f109c2ff47cb9c363a540ba8f1c8eb304cc4bd457b8af61d623e1c0af1dda3b6c1228d948f7b422c24545a98b52418a3c9c69522c61c76073871d26cd06d60da93a88e8f1d1c09e885e8e8f3a8c09c8de28d47050409c8df88cbf1d1c32f45ff8d462b0a1cfc39f0bfd1c6e6a0871b1ced1d267808df302ea39b232fc7490cbe04d46e1457b8af6346c0b78dd28af705e40b68d2a8af315e42bd476997c231aa3b1c6c51bd20ab46f84757835e1f3a3a9c3bb0dad049e090811f2346049a252c3bb09491c8673c8dfd02e6350a38ec219080d1c6e0b98dfa89d7052c9654097884e13ac3c6878b1faa025a38cc081016d1bde24d844f22b64e7490746ef945e0c9450b46eb8b8e0d8a25ec4bd0a151b9e83987850fda1472148c49505211b7e7568d4502de39ea36eca970d251b6e6a78f1d02fe386a36ac3330bf22152356c64d0c862b4a1b0c2ff06c2073c40e81f7152e4e5c17746a7892a118a0e0c1c115cd1a8e1928a628d03))) (q (q (ReplayFast.packedGroup 6 0x43c2141c201047a0fd213ec6430c9a2e0a133c4e10a1509962df8451047a267c0ad921f20f908f60ad83c0845f056c577420594ae272a100c6630c863d7c7cc41f9888a24220f1c269203905c633281708397056c9338909098e0f6c58f41b5952e06d20deca9708fe1e920dac5490e1e062607e919a81c30004070839c823f2a5c090811f142201f401380c102b105c62ef8204829f1ab47d4412b836a075a089c59904461a4a086cac108462ab207fcac508462ac205ec0bd06fa398c0c98d80817b0df475940b385fe2072053c6310d1101d619c85d280bf11942184043851201d200ac1331621004601b8722800333e4000806f002201b402184ff034d00468b18001002a004402f404380022cb402187ff00a60144027851519e631144a2873d19c1017e02187ff00a6013c31c85130a2a127c25f8c411252247448f855719f9004602f8001003e004494880a680bf000402185130a2a207c40d880f1026017c32191170cca155c24890b4814f005400080430e8a1a7c3b4405f965a010c3ff8053009e144c28a88091036203c40985571529004600a804300021ffc03983830e8a017c94b8011029d017e02187ff00a6013c2898515165a497448b880b1529005602180010ffe014c028804f0c72145400a849f00be13f46208b8480bf000400a8639093e01bc03980430979005602180010ffe014c028807309e213cc100805f0d8e029c11e8d031992087c00a8a04814f13cc02180010ffe13c4039820100be1b1c0298051043a08f202fcb2d00861ffc029804f0a261454492896312ee290c54a400199fe00042d1862d0d56044a008c0430c7600fc36f821f05a50006059835d01660044021874501fe017c1ac810d16060874021800106f2144c93788eb1411017e089805f01fe043413380b30446004402187450c6602f41ac828b04fa09940958551029242fc053412b8086000428a926f141a27cc615845d2355044e00884ce821b0044021874506a603fe28a85130166010c1438588816702cc07f814b002242dc08680b301fe004402181130f224a5a089c5a30b56186402186c707ea49bc93f886f0575043605980ff0022010c28a85130b12052c2d585a3216e187207fc0ff016616cc2d1928106d503fe00880b3021a010c3a285ab0b46044c30e82c70cb616cc2d18333045e100407f410d80861d140b840b3825602cc08681530fb6039495d41718a2614542c48112821b0434008814f808616ac2d186190faa044a095c10d0022010c3a28113808616ac2d1861924e5043602180b307a60c2c0fa80110a2a144c2c48189058a46da059c5a30b5602cc00885a3008616ac28985150b12187432d826710fa44e408640b38c3202ca086c42d0086145428985890a7616ac2d1861d0cb607643df8601000200ec1a38ba9201232c2008c01109e633fa05ec0430fba49ca008c6b1002102ce021800106f221ec19080430a26145454782e48023458c008405f865a0592008c011152e02ca008c01100be02cc31d810d059902ce02f8011017a02ca086c35706be0baa059c63b0fb64a741af82ce80bf004431d810d00be044c7b887250165044e08680110b56010c31d811326b61c941af821f0e5d044e2d985a324f6053a02fc10d002216ac27a86bf025618e42d9863b0912017c60581cb008600041bc863b06aa0b3c0a782830379017e00884f50c721224086805f0296010c00083790b56144c28a851726b6162405985f907520f52086c011017b0d6c1ae814e80bf18e4244863b0a2a145c086805f07523104432800106f221ec59c4011802207e200acc7902fa2fb2008c015152e005405e80b30e0602f400a8c0b008616ac2d180110c2e49cc63c8cc902e2317a008c0bd002a02cc8a582a90a26146410f876f002216cc3a580430a2a16243e88112816716cc2d19281029d005605e80b30c76005431181e3043e0b4c18c838380860d4e2d585a3170d0c6628980430a2a1bfc2c441e3808600042d585130b46145430e8589140a1b1c6788c2708ba27c2059c0bd03c602ca172c0430a26145455e41e38b660c640b240b3817a188c2db80430b56168c0598703170e010c28a85130b1218ec2d1851906a61ec417840b38166078a05ec0bd03f10b362d985a3029e49fc11741f98c36134a0f1c0430b56144c2d185150c3a162417240bd817a24b454b8703029f010c2d585130b46145430e8589168d02f6269875104460f9c29d874b09c6010c00083790b56144c2d185150c3a162436383f524de07e405e82df0c0a053c02489610f5e327a0a7c0430a2a144c2d585a30c3a162436387f7000200ec0348737086633aa05ec6390c76043405e404383c640840f1806f0042053c021835b061e2ec43fd811d0ce9078e0f1814f059a140c59f42cd83c6053c316868504761a220f1c853029e18b4166869d10a616c40f182cd0706053a2d8c853029e18b416685b10d3b002c34345b190a6053c27f82cd0707054c2d585a30c5a1a1c30e8713034d0b360a7835f0b61078e0a784f919e9053e1839021070618b4183868710a60f4c34e81e30d9e18ec16782cd029e1ed2367c383060e1a740f191b3114508f600083790a261454475823c8ceb332461582b3191916c6021868311161b1c947800106f2144c4758a068adb2c244f842e58d8e0b921c1c77103c6) (ReplayFast.packedGroup 6 0xc2c8c3812d0f7219647e3802f01ce4a4c03b84d2829f05bc03084ab09e205940a78d010122160c4de414f8c9a3ea43eb858b22ca065c0a789f8832f19347d487d70b16459411e8ad882df004c03084b3096a0c1c0b784f1265612ac27e869b032e134c0e58699067a4c943d683690616461c09687b90cb23f1c01780e7252601da0e5c2fb15be15b40ad85471455065e52b801315d505be301867a8027018425a80130aea05bc259862082df13f421e843b02dd00e622680388027018427e84b3096a171c310868306d2406c1639067041e004c14b82a10087016c1764013896a004c27e89c70b52173c0cb80b50ab6010a0cbc69b09a5043613a82bf2136402a07fd35d14dd01860568061068e4ca407f84cb154603fc575889515da26a404a8ab70efa2b641ec820681ff132c07f810d13a63de44d4809513a220cc4ec819713a9043607f89bd13923de44dd81d1106503fe07f889502ca132c7bc8345012a078c54f8aad092a2a8207fcf7909960d1404a86c10b4216bc0e5878301fe056c44a83db22fa0cdc856865d021a2c0207fc15b01fd0436086936315760744513410d9582043456d8a2c81ff0f6c5688a1f1566179405d90791211018605680ff09964d742e5889522fa0a1c19b865d06d646d403084c50aca00a494887190d510d1e05684cb061b0cc490085d9041a466490c856500fe07dc18640ff81fe02b2197c8110b3103fe26580ff14ae273c4dc89c11392178419786631fa226f2197c895139503fe2658a5701fe09cc19b842a81ff0d2c07f8663065e286c2f7834707962c8c59593bf1f710d1e2f7866301521f9c7ea834715450cbe33183530bde0cbc1e58fb90fce3f545758f7715a10cbe05487e71faa0cbc05487eb0f362b249c28fb315cd0d4e3318353079628fc86f8a4a86a702a43f38fd5065e288a07fcab106962c541a98af115ae03fc56d8ac486a7293c520815b26c63ecc52a434b912a0fd45568895145a22545768ad3021a2b6c5604347911205c458e432f87b6056c263416f86221a32006c00d0ee902b60b780f709e6138c26983e7086e10047648f511aa204fc06881a10e0a1b84056930f011603046df432d93ba2c244ef400180021c72194c00109d50c860008580863300042f540a180020282051c00101450b8600082e08617000496d42e580024d9a16bc0010d1d0b4e00083728533000414c42cd80020fa2131c00104c50b1e000886a8443000411042438002090a0e9c00103a50b1600093148123000404842c380023e5215fc001269d0aee000933a849b000412642a780024b2a141c001058509f600082d684cf0004904425980024712107c00108a507e60008f96838300042dc41bd800218fa0b7c0f709a61004279816f02ca1a4c0d5ca9710b105be200816e82e3056c484416f9d9209646a8816f02fa3a5c78f8329142103de07b817114ae27020b8c0f7038206f44fa850b09ae27a44fe90730f021db40b881650356284c24a847102460d142b441bd838203dc28584d702e205940de820f03f241cc29c87850b7e1f848b683231ef24ca44d4834506c20e22107c9dd13da27cc2288643247216fc99489f083f3277c10789e6837b06f40e0c0f714ae273452b80f7038226f422789cf2216272a0e0ca5701ee134c4de844f139e07042e692e3248e4f9c4dd93bd0cd21df20e0c9c90b7e3f5c4dd414f961226fa07bc1c1029e07e407b420f892a3de41a281e283f3142c0b284d7159206f47bc834515da078c24a8ad883c715743d08568838303dc0b8c34b04260a7c1a586611ef245fc80287d305e20f8c0eb414f82b603dc28584d7029e07043c187550f4e06f452b8f79265226a4561817122322b841cb877c82e3297c52d8a59147605c20dec50b09ae06ae7bc93290379053e07b850b0356295c99484d702b63de44d481e312121e0c3aa814f0efa28ac56f83972231053e0ad814e83c72afc560877d15661a9c55a414f92121e143f0814e835703dc269815b0a1645347bc8a5702ca06aa0deca2913520d1418386590d1a09dc1b48969050221220d5c0010d2e06f4349859907f2314c2ed80750d7a3a120cbc397032d03de0d5832f035603dc0ad81c10f0a1fb47fc917514ae1df49038a2e838324248ad8b3a8357078c07b84d303f206ac10792e314ae07043eb858b22ea293428e8a348383445c35083230d0207040e7420f94ae2bac0a787d7054e2bb20fcc15b0506080425d92e322ea295c51641e381ee099c269876b14ae0c1c34680a70d12154c320865903c61734971924703f21a045738a230efa41fc19d8fde83f3056c3be81f922b61e0c3c287a70fda1f1c35a81c5204507e650f877d15660cec0fc41e384fa1a04575859303c6083a13ec15b07820e2455f8ad102d62c02107c5e108ed03de07b8a57163506d62e6924681ef03dc5b482bf150a0444578833d036a379c7028187031606346ec8dcb08b2357207bc0f704fa056c0d6915b0f0a1f847d49117228a1f643ad93e1041e2c1a07bc0f704cd0296052919d081903de3b580f702b60aec00282c522b61e143f09117228a2a4215dc15b057619348ad87850fc23ea48a28a9885772dfc2df82ba81ef1dac5b48a8502220c9418380a715e22d348a7832b041a293c07b93550176355a162c2bb0b862dca15dc15b167a2a0c144c9091f46)) (q (ReplayFast.packedGroup 6 0x12471f81990ca21eac77d81891bde03cc25b83151dd602c49a18ef3021e04a477a940300f20aa41598ecf238600c496a412982aa13c434192f8821f02c40cc80490f56194471f8efb26863bcc04e80c7026203cc8ea86ed0e0a068427184e51dea05543418563276a3bc496f8eee818b078416d8eda816301240cc87ab020e03147748199009219443d581071c7e3bec9a18ef301720274063804d008e12dc09884e523723bd469f8743062a37bc22d8eeb067e1bc437291d91fda3b3c32781ed035e3bf496a80b11ddd041e01a80e3a37234fa062c0491c7e3bec0cc87ab0ca20274063813126863bcc05c8047096e40cc12d864e81730eec1d783b51dea3bc4777808188f6439a024cefb033203140248a97105e46740b34049820e04dc77a8049090a3bc41d8804b026202e47358a971bde02042728ef3268636540c68eed05ba0c547748eeb055e030401b879509360bf2040c1371dea012423584851de22a5c6f78037020e0ec402581310332020436b931101c60a52083c0d1019604a469f40818092120405c8e6b19660204774864f03da195477e83e504b1038e0308ef881030124240848519660b7416f82d91dda3b6c0c681db03c236547678efd0632074c04090d0817304dc02484851de212042358cb3030e3bb416e80c1017237bc06cc2e11ee102e60c28d951dea0ec40258cb3021e3be405c819f09ca036433940b99dea0ec477c80f5021e04c4659916101720366a0180851de50306173864e8173036401b83b12615021627983c9048501260628cb3025a02140248ef30172090c2798ef8817304dc77a80491de602e496380c5025a051c7748def006e04c41648d95019606140c68e6b1dda0b9c32792b3055e0c5477540b9876e0ec47778ef106e246fa03ec07d01810126062812d00fa01247768187031a39ac8688d94809304dc77a83bb09ca03140968147258e04c41738edb0c9e012405c80d91bde00dc0b39032818b040c73581851b2a066407d882f1bde041c08280f1004e00bc09b8ef519660304062808101c63bcc27283bb02ae11ac8b08ef9280601841c782110125055e7bc82bf09bd04de77d92c9256e11f47358027030a36540628f7909be13c477c40c7818e0302098ccb3027e04f409881371dea3ba471f8def01f64b1c16c82b908f206f205cc0b9025346e46ca40b9833202e40c287ab0a4239aa05acefb09ea3be2052c1a503460222002c4ab000a414c3178b290d1a029405a84ab000a1a340fe90530c5e2ca418980610c920d8205ac4ab000a1a341af84ab000a1a3430f843b087a13ec1968310814b187c21d843d0621028e18881290f79001644a84ab000a16142c3857508ca1dac07b843d0c920c4409487bd02ae4d841d14005802600142a984ab27da02940278053091618f42258575014622b445d88b50cd222449de40a38956004c9f680050aa6029402780530916112c2ba80a3067202d484e87830f0a1e6c3f686b511fe3ebc4ad40b5926a24e429488f4814705a4255832d009e014c3de84f5014502964648913129a0b2c4b940a3809a013c1aa869f038d00e602787a48027029405180b506e616142c3857d0aa610d40da85cd2102406c1c183a901ee01f424884ab0cfa1a0c04884170616004c27881b7081206c410a8a1513fa27a401c8a0e842b09c418a8554814b02d41b985850afa10d42e690811f4a029407b84f505a102962fa80b506e615f438b841681470c1c05180b506e615f41be84ff082d028e0378051004a013c05a83730afa10d42e69081014a0df4176841725e612ac33e829f052e048427880a3212e09c410a40a5809a02d421a876700a60084012804f06e615f42e6908107ce406c30084e30cde1a0c33f83010a160b0c97980a50cbe103413e83d708d6135c245848706720a3c2bd84a507790a3e40f880d100a2df4411421580a2013c1b9857d0aa610d40da908105da0a3c10a40b5816a0f041ce427d8cfe0084012845704fa416427043c1816a01440108025009a013c1c183730afa154c21a81b52102406c25592ef01224a4c176828f053e425c9c18215078213c40ac43c1886a4d9440b822327f1085640f88091026203c40288030c96085205ac373086a0e0c2c380b5075103de07b850c875342042f185d701ed0e0e232838327f20dcc2be8435004a0e7427f92f326c90e76183837c87070dcc2c28587070617441ce84ab25de0d5c313439da44a0e0e1b9867d0cfe11941bec04f00a217b21b9c28722810d86346835f0a190d4e2fe86c0853b17ec14e434b80c2141a049c0930609000611280008127024c9a44347a0d20c2a186c3311f820c32056c4f509e202b2196c04f21210b1e02c914c821b0d0c08642bf80c2143215bc0610a0909d652b8aa084cb22549ae803f265508f619d89ce842b144433686770f91083e89a806322f9081e19b840683c712bc02c84b10dd507466a481771d09072e0578eec832f059474b816f939e056c578407780ee4cac0a7c4f100c1039e2478e9680ef004c030881509e201dc07392c321a20ada073c33d1f8e3fd405e8215017d01de40a84fd09e2059442c814909064b1c096882b0b0613b44f5832d13c1004e0098061096612d4278932b095613f434d8077029e2c544e78ad70c9a1a6c5718af10daa099203bc3070d320cf499287ad06d2) (ReplayFast.packedGroup 6 0x28740108a230dce287a02bc02100ae28ac50f805f144a126c32194191439017e50f805f0042198c8838a2280bf025451840579446008402b8a2527da28c4331805e80af015c9948a3080bf441c50f40578042198c02b87e90fce1dec3658a1f00421a6c5df903122da289c2a9884f028d015e010851d143900865168021143e055c51580051442113408e8a31112a28bc0968077143a0c1c02b877d072e1f049bc833900be03741b44157912a28bc50f85bf143a14e4511405f800a04b402f81568043008450f41478dde2682010ca2d112a28bc0108a2b0b7e289490587e10d9a28742139007134100865168895145e04745188a2500424d1c51385c3143e482c3eb858b0e521ae2010c895145e0ce41839347144e170c50f802103362682010c895145e04745189111241628843eb80210b164cb4273411d943a288c50f90730f0a1f849948a2b07be22545174021828e016425784b10d06008492a811c812f107404b40a982ca218204bc1692436295c04b8597112a26f405489ff13c20a5433540a9912a272c7b789ba812f295c44a809301520574037819b012e2aca0aec165012600fc0ae816d95da0444227815b037e375c19c8a9716ee08fa054c09301ae02a43f38fd502ba01bc0b88a7682bb02a43f38fd50fd21d942f082950c8e483c33586f702b905a644a8a57083a2bf458c8ac515ae3dbc578416794ae2ac20b0cf8b00b608ca0abc0770a19046652b8a9e81bb0a34145804e80af04b42ba8057060e0fac071804d809a1422037ca57159100ee52b84ad095200ec8be806f26ba0cdc91a865d09fe13c41b3836b06060b740b2806b01ba056201dc9cd0956272c0ab8249007648ac4e7403b895a12a425581610076059c2fb816902320ee20b4c3430bee0734181826106d2140c30e416782ce05849f68157138226844e7866322ee1f9c7ea822c82cf12ac4e541618956272c4e4816102c7018c8be89cc82c31244231877c82af295c4de4091828a14dc027868d02661f92019c0912299005600a80328147005405140a5802a02920aac01503dd051e00a81e280ef005403b4137802a08ea099c0150af104c600a829a80bf005402f412d802a1192094c01525f5002e00a800a823b0054310411b802a14ca08cc0150c91043e00a92c0821300543124107802a1832071c0150c11022600a8ff080df00542fc406d802a178a027c0150bad013600a85c8807700542e34039802a0222010c0150621007e197838a802b1a7c037806d002a069c01c401581c60054010801f09ea046c0b1803b009a013c12e83510f95005600f802102c6005207cc4f909fe3d4a048c091059d038e34f8038802b013402780151caa063c74b4039809a00e2019c1090066058206bca5714dd031e01f8e96818b13d40a740b9827a035c21240af9d020d44731409b83d207b430540739d6a20ec74240719cc639e40bd817d1bae34bc54b91b902b1014e150914d20360242028c895012500962a984910d15008e35d8114802b00ec0118d9f002a360c0bd811b1ab9005600a8d9900a20d7c1aa803104be02bc52b8828804700ec00a8d9906b6360c01180151b32013c6b48021013635740c5816d1b561e5c6bb40238046360c687806f0042009408e8d5d02f200ee52b87fc804b005417f8d988047343c00a8d990042008c6ae90e505820af41af822a804700546cc805106b60d7c1aa8d9f0062097c0bf80af0ff100560288d91009e35a409981df002a008c08d8d5d0d661d3a011c06f00420aa401d8d890046089c6cf82af06ed008e15480230076362400a8051009e36440ef8d690266014c6d982c91a1e00d40128d5d0e9e0abc37d8d9f043a00c4069832701f20eb46e092d51b6100ee15480b8804b0aa43c34015809e35a40298db308da36ec23584c300e60054154804f05e60144012866f05da1e1c3188d5d0d0e0ac401d8d89238636c200ac073009e35a40298db308da36ec2358db70986014c6d983af009e014417982ef1ad236440ef8133059219bc00a82ed0e560a5c3f780c51fd900ee6db804f00a20bcc1778d6900a636cc6c881df02660b2401d8071002a1cac98680c5823220f41ab8d8280e300ec0298db31b6e0ebc0278d6905e6014417682971b22077c09982c900e20ab46c48f9b0f3a20f410f8d0e80e3014c6d9836f00760ebc0288d9103be013c6b4813300e20b246cf80b91b1206cc10e82270a3620f468786d107da43da05cc06f004214aa039c0531b66013c6b4846d1b7601cc037846b1b7e13dc25c4079877605043694031818a00c475080b91c7e01e43a887b31cd6064477683551dd2037c659879106a24fa48dc82431dd637bc69f8821067e1bc437280aa818b00c475080b90ea21ecc06f807927d246e415a40c180b2130205cc14500f2069c05c83511dda1d4473580df0326365205cc7511cd61c2c6f781991dd603043cc8ee905561bcc39680b881831d447358eeb06c61c2c6f781751fde0b640a28cb300c60b1477d40b982720c8c17982af06c6030417b40b5845615dc2d385c081631c1c17a842880f302d40188ea08093021c0ec83a106da1d02018c199009219443d58031237206240b340319df2066402487ab01c6012471f81990ca21eac77d84b70162041c9a18ef3017202740638047026200c477e80c52066138c4bf84cc8063)))) (q (q (q (ReplayFast.packedGroup 6 0x17c7758f21001a042478c405d82060d240b240279996098c31882dd004e0154081816523760c6a02ac007152e380473d87cb10860106072852c804f009c6cf800705ba3c4416f8edf048a26841af825e804f001c06f852d1e39003678a93bb04dd001e00384e3001a1362003cead001a01940138f17001a3ab406580fb1e0604f402e8f1b01ee0214873846923724b1c78a93bb1e3235140208055000d02160138f1700ba3c6c07b8ead001a032c07d82c9258e010202ec0271e2e0f14006805d256d009e07d8ead1996012c0428149259239ec0468e01006e02447818185030e4adc9568d9f1e2200b40138105037a118401880b906f60ecc83b84431e41024604292c90201023600692c6810b00349638f1b07623ab4025800d019603ec0208065885e39ec0c381348083380478d80412776019402fcf0303ca017a032cf1b1c0200dc44c8eac80833ab401b813f20663c0c756813f034202c4032400d9d5a032c07d846b08fa121478d8f17027e012c1d880d91c0200dc0988f030266351402080b91dd63c7400680d102764eea02fc0c11da900367008f1b0762332c1f3800d27760fec20183f71e3210546cf824d1ef9003609f800d0941010678d83b100963ab409f8ccb09c6427c78e808500be01046cf83e707f64c3c78a93bb0dc61ce404840859d5a3c6c78e909f1e06380409f8ccb006202340f48327010a4d0c37893bb238239ea020cf031c0200dc78d804101de3c8491181ed0da6463438f93bb23ae112428d86010add04ce09880d908fa121478b8ead01f604cc84f91b91e3a367c07481851cf504ce7008f1b076211ac78e81332776101409dc3f100c2024a099d16101e203d48ce8e7a826311f4098909f02660406080813585ba3c42099cead05ba4d0c788818d1b3d04c607d847d02173c7403093ea82033ab40c38e7a81a31ddc36b40cb81a2032c6a291b91b3d03662408ccb01b103f60a18ccb03be07b40f28edf1e423b541f282cc81f72a5c2cc85210fe903de1dd80a1237e3c62046cd9f1e0600c412380f7011a3b7a07bcead031a0b9c78840e19eea1352034c13508da3c5479083b3006a011c0708eeb01f608e429887350e621cfc152853d0a7e157c76f80f700d103ee0238f211e2a11b409a80e11dd612441d9803501f61cfc3b984a32446159c36480d106be3ab207dc0e11dd60ecc01a82a50a7a14fc2ab85591dbe463407bd2a90192367a070c3b3006a034c0f586d10d924634388873f0472155c15240c19e06332c0ef81e903da3b7c7758f2125fe0b4a051c04b21ce3c5a050c3b1076e3c5c1b88f1480170284005835f1e0502861f281f7199603ec07e810105460944127825c8017002c78d814105e60edc013802f035e094c1bc81f7199604c49dd81c3043e088428d8d4501423c6405183e70082140478e40a3870e1ce437193b72136367a050cd451c020f9466583ed012e39ec08581651ece0a8a04bc779238102461b783ad07010226044850302a60302044c3cf0a0619c2036c3cf23a1017e050843f217e0ffc070405d805e0e82010c45f10ba1c6c0c98d2d02fe375200dc093265222549f5801b02b62b9200dc02127d601745ca9349099e113c5a7890900361e0420f8bb30eca50748969181150e19e49b2405da7ba4d242dd8ae480433de4010932914a1008601093eb00ba09945298afb219a451c01f40218b7e4fac7bc8a470042056c1a08155146e0a2450c405d912a3de4529404f8f6e1c240a6401d818a4caa001c287060e0a14140804f0d1219641f58003003a04244b489a9014e0184283805d0612138202ec307050a0a0402783eb050e000c00e810900c2141c344865912d226a41e883c701461382001c2850502013c1f58553060e1a2432c80a7229a09cc52b84e3112a19bc0d18b7706ba0d5c09980890b3e042498f87e305d2000c2c781c51a2202442358095091a0314031874900ba017c3be86690f8e3ed43f4917680bb05bc4cf8e751cce35b47388e730d46079402280cf27450076027806100d9005e2808060801f003c00b8a57012e056c07b801d007e153200ec00f083a003c00b8435003a025c52b899f02b6059402e8dd5018a375a07bc1650026225426784dd1d25025e52b89ce80bb06b4088859d02d629e200ed1a316ee03da00bca57162a003c04b875b035a295c58a8b1b0b7a05bc4ce801d07ba2b12007c1ad02ce0dfc227800f002e273c2ea816f270e1d8200bc16706fe0f6c227800f0ca6083409d87830f021e143cd87650fc2465400b84670566092c02e8a1482773ddc0b3405d866217648564017889e1752007ca750b8a2a0c1bf83db10d221b42878f77059640ec74387830f021e142a981e7077e1d343b287e107de464c291841f01aa04ec368870d0372003c00b85dd1532017488b8a9a828f468c5bb8060823b099410740579342008603b802126ba28ba010c11d01ba289401080571442126427480dd0336289208ec0dd144a0084321807700ae28843c7878d0ef61b2c0ce91170aa6213c51340dd93420374511816502b6507c0568e9681bb01dc004802100ae2884333911d27be43545158a1f144e0a4450d4077942e28745118057144200841ee89a102b6493c3c08765143e15c44d0405780be28c402b8a251446135c53589a080af2684271805f1462015c1328a2e80bf) (ReplayFast.packedGroup 6 0xd5c134828700163c147028ed7139609fc1c486c514ba079490880110e4d006613981a306be0d5c34b83a5007207c41c9823505ad0006143835706be0d740d18273005e00d4006801905020294000803901d6089410c81210016011c315931f10721f2c020850109fe0a643528f751f8202dc105802b0576075c1c8854b07a9011e380899f04f6334402081f92705010674281751c09000601c812105de20e43e580c5046a0bbc174863705ae12a4000839f1f1900d61ae835716a10066006802f04e60d741ab8019246a00bc0d18121018a059413c40218d8603149a040198346048401a8019243900360d1802f024209cc1ae835f06ae07dc05283ab050e087c0018a57008200e4006933d004200d600386a51a9205fc7024021934208f40058f051a9238146d582c913960e2413f8035055e04e4064885b0bca26d495987eb0b7e1e2404d400d86ae0d7c0d1827303ee00bc090803906ba010452b8003043e0a1c05280211342003411e800b1e0a3a14702805b05aa272c1c482af01ea15cc2b591fe80430d5c1af81a304e600bc090835d0082295c10f919f004100e61d2900510922102010c021018a4cac01c4041a2fa3dd4318875c801b268411e800b1e0a3b847428d491c0a077c157800c807300e44d0823d1e5100e618b86a50e4100be1ae835f06ae1062013c15b15d9008e00f8e770326366a00fd1b910ae007c3dd80df06862b1c05f401f8f762a5c433401580b21a22008c70d0375003607a817323fd001e003800b01963ab2005c0071996002c6cf80cf0192033478c8d451dd63c7c27d8f1d0002183c293400ba372001c6a280d51e32332c78f84fb0f22090a003c02f0016004484f80071e0600340208d9e800f009c0058015277600bc78d849300223c641dd80071c823804079803705e6017c3ac4015805e138c78f8bc7000e39040138e010842001c72080271c0204bc079800b1e3600bc27180111e320eec78f8115022e0aa401f866f00ce128a008cf1f001a001c123802f09c601940088f170786002c78d80071c82009c70080f3025e011c66580ed0d5e11042e683e7002a11ac24b90e707421ba41ba8f1506da17cc02487410702070401c873102a21bd4781811703d241dc10b8eea802b004478b83c3005e138c076844107ce01940068d9f000e39040138e0101e604bc00a8115031e1bc473d86e5261e015200ac02f09c6004478b86af01da01940058f1b000e39040138e0101e604bc023801f002a18a478181e903da3bac30a8f208023003401784e300163c6c0038e41004e3804079812f008e0ec42368f1f00ca005402e80ed00223c54011822907ce47b43cf871105521dd401f866f0945008e0058f1b000e390423683b1004e3804079812f206e47f401183e70ace0a4c7904065883e002c78d80271c024eec22e8f1d07f603842f44015806e4634337806480230f24042400d805e138c0058f1b199600341d583bb04863c62006c02f0016004478b80691e32427c006809d24a605947e7801521c5003673d80df00163c6c0038e4108da009c70093c7233e46e4015808b1a8a210c006807b010202160ec805f02a200e2040c0370a6a4c1203dc237000e39040138e0101e604bc01b8047079a3c840e48eeb06be017c4bd406980163c6c0038e4109c6009c66591b9048635141e483d1277601a2008c02f0016001c720807b1d5a427c9a1801080f700bc2718ccb01be46e499193c7213235148cf8e7b013e01ec1e1824280f7332c78c8f1d00f60a740e0840325d501ee00580071c82009c700812f1e2a4eec1f6809680bb001c1234041800e39040ca805c805f00bc003804100f6091a020cf1d1e3e13d4020406785c61dca00fc00b1e36001c72080271c0203cc097806707760edc1df80a11e323c54790801f026e3c0c09286fd0df21cb4376808120ee21cc24e82f881034abc1fe83fb0db501761aa8f10805f3c7401793eb09ea3c7a017c10b001701740058ead0196138c0038e41004e38040978037008e091c0c1818b00f639ec788875f00620214819800b1d5a001c72081831cf600bc78c8f1f075e0ed478b80811e29002e005805c810b07740f48edf05b63c0a03dc027237201ea032c03724f23fb401f86f125f901760038e4100ba3ab40c18e7b048e3c74267859b259a434202ec847112a133c78e40418082133c0048657007d01566a280e91e3900be0038054804f009c0038e41005e39ec02e80df031e367a02ecf1d004e206478f404b8a0242da017c73b004f009c78f8007005e012c0a7850d00ab4d0c123404b805e28440048f1d00831654267402f9cf63ab400381831c81009e75680071c821d0c008c1831cf5001e0038f1e801713fc78e4007800e009c781805d1cf600bc27c847d15ea4adc7008139260e3c5c02592c51e32002c0088d4501ca14da005cf0303be07a40f681e500be3b7c7758f211daa002c78a401180221ccc78a402f800e00bc0208d45019203540698d9f1e323bac12b84fb06ae1b0426e402f805e3514020c00700823c72017c0271e063c6c0a0805d00aa39ec003814500ca3c5c24280f726264b1c01780f11c0246fc78c8085012e0fb478a80a300be49e2042d0e72775019602e8e7b006a009c7818f1b00aa019422a86e30155019602e8e7b011e01540138f03000e05140f481ed01fa)) (q (ReplayFast.packedGroup 6 0xd44e5806500c619344de406582c616fc2e189c902362712031c025139e0c7c4dd80351396018c0b189bd07be50643ef84910f124c247ce40359376058c32189c1083627240129329139d009601a89bd02c6018c33189cb00ca27242df83df0fbe1f843c486cd060e26ec9d8802527e10196334877d0cc6272c03189a68027004c4e58663006b00d40b1405f804e4faa01ac9c1220e26f2013c34500473de482c8023004e40141d280351712292c5cd83970176019402f8aea80cb019c1d3806480cf36cc75e87a121c2164201ac023004e2d22011c027200a0e9401a86c3018a019c040802313c9020605d80810106282a033c9a10047056c03388771d2a2d040114081817602044fd808380ce36f2040c0bb0cda0e5c2a28395038a048c0d44035804e2afc06e83a5200a009c2f880570efa00d455f839b15bd016e1b480438d1a1a241e88ff2805b0c1c1f59029014e0bac11a81f50b1d009e1d2831d004e00b401c854902ca0e94217900500b6080a016c3a5063a020402f86c309f6009c802869702ca000412e8a9705ae48f4318802d00860d6c17487cd106d010e3e5800b03e6010a02fd005074a084c14f805f22fd020606286c2804f009c8cf80608047008c01c40419546020455680831562010410089b8810302040028aaa81074ca4555808180822a8c2df81190a722a7203fd1b90db901ee74b8e55031e36fa03bc08f0c25003e007822e80eb003c3774073801e17fa037c00f133d01b6007843880d7003c5774069801e2c4a020c00f155d00ae00784d08053003c3e78388804f42fc8cf850c803f003c056801f004621e401385210e761b6a013c0232646059419e88768047008c0038315004e1f149d981890a91009e8dc85210a91008e191838d0a5e0e2a00fc00f004602b400f83848047003c056854309f60004018847d090211ac27180271ee2005c7a380db1e9e3c2c00f8e1b03d2050416480370045009e67d82e0803b099c9a6400f801e009c52b801d02ca056c0158e96804f225420e80691f6648d4036935d028e03141868165066e00740138825000201ac11581fb04d62baa013c01d02ca009c0008112804f46e400e833722fa009c0b285d926ba1a5403780b705ca00a499c84430aca3d64043836b2606488c0208aea80df03941b5836705ba0562036c5d900d23ecc8be935b066e0a1c8da85770c3e110c0fd80290e32086a034c00d2469019e870801e80cb1ba415f404d85fe013202fcb4105e101762778ec880b7461c04187e480ab4b1c059405388f20b82028c4cf001f295c007801d1eca22540b28052801f01bc7b28027001e014400e82950cc6066c23a84e90bce1e3c3c5877b0b1640c48c785531eb6000a026c3430015008601d8506803b45f452b8062801f00840078a57032d003e00788950056024a007c00f09c60072024cb77023d00761f38206801f295c007804d00920072029c15b018d00761078aa721d60074132404d801e295c5838ab10cba43549ef8a57139e05940b78027112a2bf401f819b1cc6211c56b82951d1d003e52b804d15622bc402987a9001d014e52b8af1139e009c57e83f315ad01360248027023a2a8c99489a9012a2aac54e877d04ea158428f4049841e1074132403581762afa010c11d066e0d140104027912a013490d8a57066e3f041828049007e009c0b28053006a09945d3403581ae00d402a8e79002e0abc7374055806a2ddc6eb405382ca035c0b68ad2809f007c7b88b770669013644a820514ae081c44a804d055203fa026c89515a648d40138165018a035c0a381111bad012644a8204808f0c1c005404384be1f0c4d0403980ea01ca01ac15b00e1008e1dd875302224aca00bc751002e46e41aa802305be0972011c03906b60d547b680010046001c12f86a503961bba011c00106aa097c01c8f6d006a0d5400b885f00720d6c99580ad00463c3a01cc30306b63dd401c4041899205d42a74039802e217c072835b1f8200e43f980b680730d6c0008695002e3f0404c80b6806b1f0c377401786b6001c1aa835b1fde00d418180010aee005c90e86a503a100d600082090462169405a4033952e1e92017c0c5104d00ae06292348033075427040058032001452b80568033406c086400580560c1c00c8287046e173c835802f000a04b41a881b1028a21240d3801501ca04ac11a4005803200ac0179329112a00cc002801309a6138402685068067133c438402f94ae0c1c80d82870c02021c03f80830b0e041c153861f00b2022425c806d09c6038c0548ec50e8e3c240278ef6805700ac00c8237060e1a34996828706d604b489c8791005e184407686450bda1d5c0b0402f860e0a1c1b5812d20360ca489c93470b5200bc0a287f1164d00be89c8791021e4ee2015c307050e0dac09691390f22054c09490b70c0d006680d830f0032002482782c7046e15d4187800920360a5c02983470085006614b8032802f4d7441840118c5e0a0a006c4fd002d002e1b18365000303ac1af835700020bbc005825d04a2030a005c35f00020d5c92c816480030514000916680070cec03b40018032000c01a802f04e6068c1ae835f06ae04840068001134208f40058fc1002226c406b89b7135e198c9ed89b280231d8c292400b800200d413989a1003208f400681a3005e0484001835d06be) (ReplayFast.packedGroup 5 0x9b47b881450e2a375c025803700f23a2a011c005000e003c001835100373ca40c98dbe801f46e4001801316ee09e2005cf530007004c001800b06a2008c02440038016004c01f835100060122005c007000b004c005800f0086001401984fb003e0062002c005007d003e01780130646002c00d802c8017004c191800b001e011c0398071009200f4036802912123de43c18b7100e9012626e801f09c100f6009800b001e0c8c03880c5005b201c01a88168017004c01e806d0f2200b403785e1002e0664191800b067200a48d2402d9ef201cc016919f264201d2023ca67064a01aa01ec03d0087004c74b800f82b61a04007403d80260c8c062804f0f9500d68dc8854805f004c024858280531804014401b805e006a002c0050035006600c801a80670a1c00d402d8c02111a013c6012399004631a80108037295c5688a57005a006c58a802705f6015c2f7940d15d5009e58a80270036481c0c08669220e2baa016c033005a0fd2019ca57004e138c14a8aeb089e432c4e44027806a009c00d87d9161200cc52b8ade804f009c9ee40338066295c4e44033806a4f7400f815b00660aa408881270ea2375a019c01b006a00cc227910b07ea4f7452b876b14d900ce01987d8806b295c5754015802a0daa019c09527b900b61a280028037295c034401580160cf4009834f0002006c2cc834d002a00ca00dc33d02c9005612a8c528007006c00a8023006a0c1c005800306d1006e00d801506a64014016401b8046000c023401580364c6c02383070c62005200dc6c30046014423e80470046006c82c9005007a15fc183805a807b01641ad8791227211cc00a403981be11bc05f4003865600041a78003007a273c0b2870f00fe00e2001c34f00020cac009804304e6088c00181650f25010e031803d00860172031c32b00ba1d140094043858e136a01ed32900863df490e800100ba00f43378745069e019403393ea80870d3c1a9403d869e0d4c994834f0086018c1fa803d0d82019e34b80010b5e16b411180510afe03bc208832080c70d3c802835900021b04031805904ee40140a48541109101962a492c90071010e1a7835900020c14360877f008600f49ee4043a00a1a24021868d0cb207fc2c68969079a088c00d8413109200ac0af40638d12010c346857f0cb207fc2c683cd0446104c015405d80020d3c073834f0002017422c839880bb0d3c000805c80bf00d407c8059108d01060c88e54806b03e48d0402d868a0c1c0168368804b01447a9401382c6004c4e489bb0b7e270429c89bc8027058c01293eb137600d44e789c11fb2004c020403580be009601289cf02c6))) (q (q (ReplayFast.packedGroup 3 0x5dc03b8237233d00868dc8d50803b3fd401c400d86a202ca004cd01004a0d2c00680bd02b2002419e8002801305240048053061500360d591b9004a008c00686b7003a00940068020804700748dc8025056e1a4c01d401d801e00748dc86b727c2004a00ec859004a0184004801c802f00ac67d400f94ae000a005ca57229a000a002c3330656000e0b28003005e00148dc80130016031400188551069002e0028003006a004c00180511069001600980030d263dc400187a50006004c349884b00fa0482001c00f0016000c0098017033200140118e6f1cf235d4022800100be02bc7348e8f032a09040f480cd1c52) (ReplayFast.packedGroup 2 0x22006c00505fe0052004c00701f20694062801f106e129c013840b0d220f8413a400794ae004a001c16500360cf400d8007152e002400680028037001c54b801d003646e413c401b80363a5a00ec0091d2e004c00e801a800f3a5c0208f2900120d44003807b00120d547868009000200c40048e970042)) (q (ReplayFast.packedGroup 1 0x103a000c00f27c2000c002804d003e015406281650002314c1c24001801e4f8400680f90006002c002801f00aa13ec00080b30296073c00c84fb0002) (ReplayFast.packedGroup 0 0x3800f001a0014059814b000221bc85b801105c216942da801700a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25036 : (runProg 6 (evenMask 217) (s25036,get4 s25036 0) p25036).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z199 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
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
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h29 h46 h47 h64 h78 h79 h86 h91 h96 h103 h106 h109 h123 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s25036 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4004 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1016 68),(R Z4885 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1965,Z6082,Z1965,Z1965⟩,⟨Z2859,(R (R Z7136 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z170 68),(R (R Z4390 u29 29) u109 109),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u96 (R u86 Z1219 86) 96),(R Z5380 u106 106),(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨Z2228,Z6362,Z2228,Z2228⟩,⟨Z3094,(R Z7367 u47 47),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z422 65),(R Z4574 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1424 91),(R Z5573 u29 29),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2495,(R (R (R Z6708 u47 47) u64 64) u128 128),Z2495,Z2495⟩,⟨Z3456,(R Z7693 u46 46),Z3456,Z3456⟩⟩,⟨⟨(R Z675 u46 46),Z4707,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1734,(R Z5786 u106 106),Z1734,Z1734⟩,⟨Z2706,(R Z6943 u47 47),Z2706,Z2706⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4046 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z1115 86),(R Z5226 u29 29),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z2032,Z6146,Z2032,Z2032⟩,⟨(R Z2911 u128 128),Z7173,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4414 u29 29),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5523 u29 29),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2264,(R (R Z6446 u64 64) u128 128),Z2264,Z2264⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z7433 u64 64) u128 128),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4605,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1499,(R Z5662 u103 103),Z1499,Z1499⟩,⟨Z2581,(R (R Z6747 u64 64) u128 128),Z2581,Z2581⟩,⟨Z3560,(R (R Z7768 u64 64) u128 128),Z3560,Z3560⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4770 u29 29) u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z1813 u103 103),(R Z5831 u109 109),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2737 117),Z7001,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4246,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1137,(R Z5276 u106 106),Z1137,Z1137⟩,⟨(R Z2078 u103 103),(R Z6222 u47 47),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2946,(R (R Z7256 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4502,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1328,(R (R Z5539 u29 29) u103 103),Z1328,Z1328⟩,⟨(R Z2294 u106 106),Z6526,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R (R Z3259 u123 123) u128 128),(R (R Z7478 u64 64) u128 128),(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4641 u109 109),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1583 96),(R Z5720 u103 103),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2634,(R Z6844 u46 46),Z2634,Z2634⟩,⟨Z3644,(R (R (R Z7829 u46 46) u64 64) u128 128),Z3644,Z3644⟩⟩,⟨⟨(R u86 Z908 86),(R (R (R Z4818 u29 29) u78 78) u109 109),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u68 Z1848 68),Z5861,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2756 53),(R (R Z7036 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3833⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4302,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1177,Z5312,Z1177,Z1177⟩,⟨(R Z2158 u46 46),(R (R Z6292 u64 64) u128 128),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z2981 121),(R Z7303 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4541 u103 103),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u91 Z1378 91),(R Z5557 u29 29),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R (R Z2453 u79 79) u103 103) u109 109),(R (R Z6650 u64 64) u128 128),(R (R (R Z2453 u79 79) u103 103) u109 109),(R (R (R Z2453 u79 79) u103 103) u109 109)⟩,⟨Z3373,(R (R Z7604 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4679,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 Z1653 96),(R Z5758 u106 106),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2677,Z6902,Z2677,Z2677⟩,Z3707⟩,⟨⟨(R u4 Z980 4),(R (R (R Z4851 u78 78) u103 103) u109 109),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1903 117),Z5990,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2808 53),Z7077,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4016 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z4891 u78 78),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1971,(R (R Z6098 u64 64) u128 128),Z1971,Z1971⟩,⟨(R Z2880 u64 64),(R Z7148 u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4395 u29 29),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u86 Z1224 86),Z5402,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R Z2238 u123 123),Z6382,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R (R Z3101 u123 123) u128 128),(R Z7384 u46 46),(R (R Z3101 u123 123) u128 128),(R (R Z3101 u123 123) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4579 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1430 91),(R Z5577 u29 29),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2504 u128 128),Z6725,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3472,(R (R Z7727 u46 46) u47 47),Z3472,Z3472⟩⟩,⟨⟨(R u15 Z710 15),Z4718,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1750,(R Z5792 u109 109),Z1750,Z1750⟩,⟨Z2713,(R (R Z6958 u64 64) u128 128),Z2713,Z2713⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4200 u29 29),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u86 Z1122 86),(R Z5230 u29 29),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2040,(R (R Z6165 u64 64) u128 128),Z2040,Z2040⟩,⟨(R u57 Z2929 57),(R Z7185 u47 47),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z228,(R Z4469 u103 103),Z228,Z228⟩,⟨Z1288,(R Z5527 u29 29),Z1288,Z1288⟩,⟨Z2273,Z6470,Z2273,Z2273⟩,⟨(R Z3205 u128 128),(R Z7449 u46 46),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u91 Z529 91),Z4612,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u96 Z1527 96),(R Z5682 u109 109),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2585,Z6773,Z2585,Z2585⟩,⟨Z3583,(R (R (R Z7795 u47 47) u64 64) u128 128),Z3583,Z3583⟩⟩,⟨⟨(R u1 Z814 1),(R Z4778 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1817 u103 103),(R Z5837 u109 109),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2741 117),Z7007,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3791⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4266,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1152,(R Z5286 u109 109),Z1152,Z1152⟩,⟨Z2082,Z6234,Z2082,Z2082⟩,⟨(R u57 Z2950 57),Z7263,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4512,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1334,(R (R (R Z5543 u29 29) u106 106) u109 109),Z1334,Z1334⟩,⟨(R Z2320 u46 46),(R (R Z6566 u64 64) u128 128),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3325,(R (R (R Z7487 u47 47) u64 64) u128 128),Z3325,Z3325⟩⟩,⟨⟨(R u68 Z581 68),(R Z4646 u109 109),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1590 91),(R (R Z5728 u103 103) u109 109),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2649,(R (R Z6855 u64 64) u128 128),Z2649,Z2649⟩,⟨Z3651,(R (R (R Z7841 u47 47) u64 64) u128 128),Z3651,Z3651⟩⟩,⟨⟨(R Z938 u27 27),(R (R Z4822 u29 29) u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u68 Z1857 68),Z5866,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2780 117),(R Z7049 u46 46),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4309,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1182,(R Z5333 u29 29),Z1182,Z1182⟩,⟨(R Z2162 u46 46),Z6306,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z3010 57),(R Z7340 u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4550 u103 103),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R u91 Z1389 91) u123 123),(R (R Z5561 u29 29) u109 109),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6666,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3382,(R (R Z7642 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4683,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z5767 u106 106) u109 109),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2683,(R (R Z6916 u64 64) u128 128),Z2683,Z2683⟩,Z3716⟩,⟨⟨(R u4 Z987 4),(R (R Z4857 u78 78) u103 103),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1928,Z6010,Z1928,Z1928⟩,⟨(R u53 Z2818 53),Z7086,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4030 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1064 117),(R Z4898 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1975,Z6110,Z1975,Z1975⟩,⟨Z2897,(R (R Z7162 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R u1 Z181 1),(R Z4400 u29 29),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u57 Z1244 57),Z5407,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2242,Z6406,Z2242,Z2242⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7391 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z459,(R Z4586 u106 106),Z459,Z459⟩,⟨(R u96 Z1438 96),(R Z5581 u29 29),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6732,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3498,(R (R Z7740 u64 64) u128 128),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z717 15),Z4722,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R Z1763 u106 106),Z5812,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2717,(R (R Z6970 u64 64) u128 128),Z2717,Z2717⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4222 u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u86 Z1126 86),(R Z5234 u29 29),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2055,Z6174,Z2055,Z2055⟩,⟨(R u121 Z2934 121),Z7193,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z254 u22 22),Z4478,(R Z254 u22 22),(R Z254 u22 22)⟩,⟨Z1302,(R Z5531 u29 29),Z1302,Z1302⟩,⟨Z2278,(R (R Z6490 u64 64) u128 128),Z2278,Z2278⟩,⟨Z3211,(R Z7457 u46 46),Z3211,Z3211⟩⟩,⟨⟨(R u4 Z551 4),(R Z4625 u109 109),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u86 Z1535 86),Z5700,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2606,(R (R Z6778 u64 64) u128 128),Z2606,Z2606⟩,⟨Z3613,(R Z7805 u47 47),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4789 u78 78) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1827 4),Z5843,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2747 117),(R (R Z7015 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4277,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1161,Z5294,Z1161,Z1161⟩,⟨(R u57 Z2095 57),Z6250,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2954 57),(R (R Z7282 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4517 u103 103),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1338,(R (R Z5547 u29 29) u106 106),Z1338,Z1338⟩,⟨(R (R Z2398 u78 78) u109 109),(R (R Z6600 u64 64) u128 128),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3351,Z7513,Z3351,Z3351⟩⟩,⟨⟨(R u68 Z589 68),Z4656,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1635 96),(R Z5743 u103 103),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R Z2665 u123 123),(R (R (R Z6882 u47 47) u64 64) u128 128),(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3680,(R (R (R Z7847 u47 47) u64 64) u128 128),Z3680,Z3680⟩⟩,⟨⟨(R u91 Z954 91),(R (R Z4838 u78 78) u103 103),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1863 68),Z5954,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2784 117),Z7062,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4377 u29 29) u103 103),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z5338 u29 29),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R Z2212 u47 47),Z6330,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3060,Z7354,Z3060,Z3060⟩⟩,⟨⟨Z387,(R (R Z4557 u106 106) u109 109),Z387,Z387⟩,⟨(R (R u91 Z1393 91) u123 123),(R (R Z5565 u29 29) u109 109),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2481,Z6682,Z2481,Z2481⟩,⟨Z3417,(R (R Z7672 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨Z655,Z4690,Z655,Z655⟩,⟨(R u65 Z1689 65),(R Z5776 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2694,Z6927,Z2694,Z2694⟩,Z3722⟩,⟨⟨(R u68 Z1002 68),(R (R Z4864 u78 78) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1946 u46 46),Z6034,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2822 53),Z7119,(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R Z3930 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4039 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z1105 86),Z5201,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2000,Z6126,Z2000,Z2000⟩,⟨(R Z2907 u128 128),(R Z7168 u46 46),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4408 u29 29),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1268 121),Z5414,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2248,Z6425,Z2248,Z2248⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7397 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z466,Z4597,Z466,Z466⟩,⟨Z1485,(R Z5585 u29 29),Z1485,Z1485⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6742,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3545,(R (R Z7758 u64 64) u128 128),Z3545,Z3545⟩⟩,⟨⟨Z758,Z4729,Z758,Z758⟩,⟨Z1787,(R Z5825 u109 109),Z1787,Z1787⟩,⟨(R u53 Z2725 53),(R (R Z6991 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4238,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1130,(R Z5264 u103 103),Z1130,Z1130⟩,⟨Z2072,Z6206,Z2072,Z2072⟩,⟨(R u121 Z2942 121),(R Z7199 u47 47),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z281,Z4494,Z281,Z281⟩,⟨Z1317,(R (R Z5535 u29 29) u103 103),Z1317,Z1317⟩,⟨(R Z2290 u106 106),Z6509,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z7467 u64 64) u128 128),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4632 u109 109),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1553,(R (R Z5708 u103 103) u106 106),Z1553,Z1553⟩,⟨Z2610,(R Z6789 u46 46),Z2610,Z2610⟩,⟨Z3635,(R (R (R Z7816 u47 47) u64 64) u128 128),Z3635,Z3635⟩⟩,⟨⟨(R Z885 u22 22),(R (R Z4814 u29 29) u78 78),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u4 Z1834 4),Z5856,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2752 117),(R Z7027 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3828⟩⟩,⟨⟨⟨(R u4 Z149 4),Z4290,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1169,Z5305,Z1169,Z1169⟩,⟨Z2138,Z6274,Z2138,Z2138⟩,⟨(R u121 Z2974 121),Z7297,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4530 u103 103),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u91 Z1370 91),(R (R Z5551 u29 29) u109 109),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u109 109),Z6634,(R (R (R Z2449 u79 79) u103 103) u109 109),(R (R (R Z2449 u79 79) u103 103) u109 109)⟩,⟨Z3357,Z7544,Z3357,Z3357⟩⟩,⟨⟨Z599,Z4674,Z599,Z599⟩,⟨(R u96 Z1643 96),(R Z5750 u103 103),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2670,(R Z6897 u46 46),Z2670,Z2670⟩,Z3690⟩,⟨⟨Z970,(R Z4844 u78 78),Z970,Z970⟩,⟨(R u53 Z1874 53),Z5970,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 (R u86 Z2788 86) 117),(R (R Z7067 u64 64) u128 128),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩,Z3874⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4382 u29 29) u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1215,(R Z5372 u103 103),Z1215,Z1215⟩,⟨Z2219,(R (R Z6346 u64 64) u128 128),Z2219,Z2219⟩,⟨(R Z3075 u64 64),(R Z7359 u47 47),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4566 u106 106),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1418 u27 27),(R Z5569 u29 29),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2487,(R (R (R Z6698 u46 46) u64 64) u128 128),Z2487,Z2487⟩,⟨Z3424,(R (R (R Z7684 u46 46) u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨Z663,Z4698,Z663,Z663⟩,⟨Z1712,(R Z5781 u106 106),Z1712,Z1712⟩,⟨Z2700,Z6937,Z2700,Z2700⟩,Z3729⟩,⟨⟨(R u68 Z1010 68),(R (R Z4868 u78 78) u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1959,Z6054,Z1959,Z1959⟩,⟨(R u117 Z2843 117),Z7132,(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R Z3984 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4008 u78 78) u103 103),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1023,(R Z4887 u78 78),Z1023,Z1023⟩,⟨Z1967,(R Z6086 u46 46),Z1967,Z1967⟩,⟨Z2865,(R Z7141 u46 46),Z2865,Z2865⟩⟩,⟨⟨(R u68 Z171 68),(R (R Z4392 u29 29) u109 109),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u86 Z1221 86),(R Z5381 u106 106),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2230,Z6366,Z2230,Z2230⟩,⟨Z3098,Z7368,Z3098,Z3098⟩⟩,⟨⟨(R u65 Z424 65),(R Z4576 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z5574 u29 29),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2498,(R (R Z6710 u64 64) u128 128),Z2498,Z2498⟩,⟨Z3460,(R (R Z7696 u64 64) u128 128),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z706 15),Z4713,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1735,(R Z5787 u106 106),Z1735,Z1735⟩,⟨Z2707,(R (R Z6945 u64 64) u128 128),Z2707,Z2707⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4048 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u86 Z1116 86),(R (R Z5227 u29 29) u109 109),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z2033,Z6150,Z2033,Z2033⟩,⟨(R u57 Z2914 57),Z7179,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4416 u29 29),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5524 u29 29) u109 109),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2266,Z6450,Z2266,Z2266⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7440 u46 46),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z493,Z4606,Z493,Z493⟩,⟨Z1500,(R Z5668 u106 106),Z1500,Z1500⟩,⟨Z2582,(R Z6760 u46 46),Z2582,Z2582⟩,⟨Z3570,(R Z7783 u46 46),Z3570,Z3570⟩⟩,⟨⟨(R u96 Z803 96),(R Z4772 u78 78),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R Z1814 u103 103),(R Z5833 u109 109),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2738 117),Z7004,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3786⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4250,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1141,(R Z5277 u109 109),Z1141,Z1141⟩,⟨(R Z2079 u103 103),Z6226,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u57 Z2947 57),Z7260,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z4505,(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨Z1329,(R (R Z5540 u29 29) u103 103),Z1329,Z1329⟩,⟨(R (R Z2316 u46 46) u47 47),(R (R Z6530 u64 64) u128 128),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R (R Z3260 u123 123) u128 128),(R (R Z7482 u64 64) u128 128),(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4642 u109 109),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R Z5721 u103 103),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2635,(R Z6845 u47 47),Z2635,Z2635⟩,⟨Z3645,(R (R (R Z7831 u47 47) u64 64) u128 128),Z3645,Z3645⟩⟩,⟨⟨Z914,(R (R Z4819 u29 29) u78 78),Z914,Z914⟩,⟨(R u68 Z1851 68),Z5863,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2758 53),Z7038,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3837⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4303,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1178,(R (R Z5329 u29 29) u103 103),Z1178,Z1178⟩,⟨(R Z2159 u46 46),Z6294,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z3000 57),(R Z7304 u47 47),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4545 u103 103),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u91 Z1379 91),(R Z5558 u29 29),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2454,Z6654,Z2454,Z2454⟩,⟨Z3375,Z7610,Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z4680,(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5759 u106 106),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2678,Z6908,Z2678,Z2678⟩,Z3708⟩,⟨⟨(R u4 Z982 4),(R (R Z4852 u78 78) u103 103),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1907 117),Z5994,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2809 53),(R Z7078 u46 46),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4018 u78 78) u109 109),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z4894 u78 78),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1972,(R (R Z6100 u64 64) u128 128),Z1972,Z1972⟩,⟨(R Z2881 u64 64),(R Z7149 u47 47),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z175,(R Z4396 u29 29),Z175,Z175⟩,⟨(R u96 Z1226 96),Z5403,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2239 u123 123),Z6394,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R Z3102 u123 123),(R Z7385 u47 47),(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4581 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1431 96),(R Z5578 u29 29),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2505 u128 128),(R Z6727 u46 46),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3488,(R (R (R Z7729 u46 46) u64 64) u128 128),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z711 15),Z4719,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R Z1760 u106 106),Z5802,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2714,Z6964,Z2714,Z2714⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4206,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 Z1123 86),(R Z5231 u29 29),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2044,(R (R Z6166 u64 64) u128 128),Z2044,Z2044⟩,⟨(R u121 Z2931 121),Z7186,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z249 u22 22),(R Z4470 u103 103),(R Z249 u22 22),(R Z249 u22 22)⟩,⟨Z1291,(R Z5528 u29 29),Z1291,Z1291⟩,⟨Z2274,Z6474,Z2274,Z2274⟩,⟨(R Z3206 u128 128),(R Z7450 u47 47),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u91 Z535 91),Z4613,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u96 (R u86 Z1528 86) 96),(R Z5683 u109 109),(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨Z2600,Z6774,Z2600,Z2600⟩,⟨Z3585,(R (R Z7796 u64 64) u128 128),Z3585,Z3585⟩⟩,⟨⟨(R u1 Z817 1),(R Z4782 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1818,Z5838,Z1818,Z1818⟩,⟨(R u117 Z2742 117),(R (R Z7008 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3799⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4270 u103 103),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1155,(R Z5288 u109 109),Z1155,Z1155⟩,⟨Z2083,Z6238,Z2083,Z2083⟩,⟨(R u57 Z2951 57),(R (R Z7264 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4513 u103 103) u106 106),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1335,(R (R Z5544 u29 29) u106 106),Z1335,Z1335⟩,⟨Z2388,(R (R Z6568 u64 64) u128 128),Z2388,Z2388⟩,⟨Z3331,(R (R Z7488 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R u68 Z583 68),(R Z4647 u109 109),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1592 91),(R (R Z5730 u103 103) u109 109),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2658,Z6861,Z2658,Z2658⟩,⟨Z3671,(R (R Z7842 u64 64) u128 128),Z3671,Z3671⟩⟩,⟨⟨(R Z941 u27 27),(R (R Z4823 u29 29) u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1859 68),Z5867,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2781 117),(R (R Z7052 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3858⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4310,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1189,(R Z5335 u29 29),Z1189,Z1189⟩,⟨Z2189,Z6310,Z2189,Z2189⟩,⟨(R u57 Z3011 57),(R (R Z7342 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4551 u103 103),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R u91 Z1390 91) u123 123),(R (R Z5562 u29 29) u109 109),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R Z6670 u64 64) u128 128),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3412,(R (R Z7651 u64 64) u128 128),Z3412,Z3412⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z4685,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5773 u106 106),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2684,Z6917,Z2684,Z2684⟩,Z3718⟩,⟨⟨(R u4 Z989 4),(R (R Z4858 u78 78) u103 103),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1931,Z6022,Z1931,Z1931⟩,⟨(R u53 Z2819 53),Z7093,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4032 u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1067 117),(R Z4901 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1976,Z6114,Z1976,Z1976⟩,⟨Z2901,Z7165,Z2901,Z2901⟩⟩,⟨⟨Z199,(R Z4402 u29 29),Z199,Z199⟩,⟨(R u57 Z1245 57),Z5408,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2243,Z6414,Z2243,Z2243⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7392 u46 46) u47 47),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z461,(R Z4588 u106 106),Z461,Z461⟩,⟨(R u96 Z1439 96),(R Z5582 u29 29),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6733,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3505,Z7746,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z719 15),Z4725,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R Z1764 u106 106),Z5813,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2718,Z6980,Z2718,Z2718⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4226,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1127 86),(R Z5259 u103 103),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2056,Z6178,Z2056,Z2056⟩,⟨(R u121 Z2939 121),Z7196,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u86 Z264 86),(R Z4482 u109 109),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1305,(R (R (R Z5532 u29 29) u103 103) u106 106),Z1305,Z1305⟩,⟨Z2285,(R (R Z6492 u64 64) u128 128),Z2285,Z2285⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7458 u47 47),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4626 u109 109),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 (R u86 Z1537 86) 96),Z5701,(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨Z2607,Z6783,Z2607,Z2607⟩,⟨Z3620,Z7806,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4791 u78 78) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1828 4),Z5848,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2748 117),(R (R Z7021 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3808⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4278,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1162,Z5296,Z1162,Z1162⟩,⟨(R u121 Z2123 121),Z6254,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2955 57),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4521 u103 103) u109 109),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1339,(R (R Z5548 u29 29) u106 106),Z1339,Z1339⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),Z6623,(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨Z3352,Z7522,Z3352,Z3352⟩⟩,⟨⟨(R u68 Z590 68),Z4658,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1637 96),(R Z5745 u103 103),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2666,(R (R Z6883 u64 64) u128 128),Z2666,Z2666⟩,⟨Z3683,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),Z3683,Z3683⟩⟩,⟨⟨(R u91 Z958 91),(R (R Z4839 u78 78) u106 106),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1864 68),Z5958,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2785 117),Z7063,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4378 u29 29) u103 103),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u96 (R u86 Z1210 86) 96),(R Z5339 u29 29),(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨Z2213,(R Z6334 u46 46),Z2213,Z2213⟩,⟨Z3072,Z7356,Z3072,Z3072⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4558 u106 106) u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1394,(R Z5566 u29 29),Z1394,Z1394⟩,⟨Z2482,(R (R Z6686 u64 64) u128 128),Z2482,Z2482⟩,⟨Z3418,(R (R Z7677 u64 64) u128 128),Z3418,Z3418⟩⟩,⟨⟨Z657,Z4692,Z657,Z657⟩,⟨(R u65 Z1692 65),(R Z5778 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2695,(R Z6928 u46 46),Z2695,Z2695⟩,Z3725⟩,⟨⟨(R u68 Z1004 68),(R (R Z4865 u78 78) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1949 u46 46),Z6038,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2833 117),(R Z7124 u46 46),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4040 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u86 Z1110 86),(R Z5223 u29 29),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R Z2001 u47 47),Z6130,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2908,(R (R (R Z7169 u46 46) u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z208 65),(R Z4409 u29 29),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1270 121),Z5417,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2254,Z6426,Z2254,Z2254⟩,⟨Z3158,(R (R Z7410 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4598,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1495,(R Z5586 u29 29),Z1495,Z1495⟩,⟨Z2560,Z6743,Z2560,Z2560⟩,⟨Z3546,(R (R Z7762 u64 64) u128 128),Z3546,Z3546⟩⟩,⟨⟨(R u15 Z762 15),Z4730,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1788,(R Z5828 u109 109),Z1788,Z1788⟩,⟨(R u53 Z2728 53),(R Z6997 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4242,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1132,(R Z5266 u103 103),Z1132,Z1132⟩,⟨Z2073,Z6210,Z2073,Z2073⟩,⟨(R u121 Z2943 121),(R (R Z7201 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u15 Z301 15),Z4496,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1325,(R (R Z5536 u29 29) u103 103),Z1325,Z1325⟩,⟨(R Z2291 u106 106),Z6510,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3237 u47 47),(R Z7470 u46 46),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4633 u109 109),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u15 Z1573 15),(R (R Z5715 u103 103) u106 106),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2611,(R Z6790 u47 47),Z2611,Z2611⟩,⟨Z3637,(R (R Z7817 u64 64) u128 128),Z3637,Z3637⟩⟩,⟨⟨(R Z890 u22 22),(R (R (R Z4815 u29 29) u78 78) u103 103),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u4 Z1836 4),Z5858,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2753,(R (R Z7030 u64 64) u128 128),Z2753,Z2753⟩,Z3829⟩⟩,⟨⟨⟨(R u4 Z150 4),Z4291,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1172,Z5308,Z1172,Z1172⟩,⟨Z2145,(R Z6278 u46 46),Z2145,Z2145⟩,⟨(R u121 Z2976 121),Z7298,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4534 u103 103),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u91 Z1372 91),(R Z5553 u29 29),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R Z2450 u79 79) u109 109),(R Z6638 u46 46),(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨Z3359,(R (R Z7577 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z603 15),Z4676,(R u15 Z603 15),(R u15 Z603 15)⟩,⟨(R u96 Z1644 96),(R Z5752 u103 103),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2671,Z6899,Z2671,Z2671⟩,Z3691⟩,⟨⟨(R u4 Z973 4),(R Z4845 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1879 53),Z5974,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 (R u86 Z2789 86) 117),Z7071,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4384 u29 29) u106 106),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u96 Z1216 96),(R Z5373 u106 106),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2220,Z6350,Z2220,Z2220⟩,⟨(R Z3078 u64 64),(R (R Z7361 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4568 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5570 u29 29),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2489,(R (R (R Z6700 u46 46) u64 64) u128 128),Z2489,Z2489⟩,⟨Z3427,(R (R (R Z7686 u47 47) u64 64) u128 128),Z3427,Z3427⟩⟩,⟨⟨Z664,Z4702,Z664,Z664⟩,⟨Z1720,(R Z5782 u106 106),Z1720,Z1720⟩,⟨Z2701,Z6940,Z2701,Z2701⟩,Z3732⟩,⟨⟨(R u68 Z1012 68),(R Z4872 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1961,Z6074,Z1961,Z1961⟩,⟨(R u117 Z2845 117),(R Z7133 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R Z3988 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4012 u78 78) u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u53 Z1039 53),(R Z4889 u78 78),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1968,(R Z6090 u47 47),Z1968,Z1968⟩,⟨Z2871,(R (R Z7144 u64 64) u128 128),Z2871,Z2871⟩⟩,⟨⟨(R u68 Z172 68),(R Z4393 u29 29),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u96 (R u86 Z1222 86) 96),(R Z5396 u109 109),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨Z2233,Z6377,Z2233,Z2233⟩,⟨(R (R Z3099 u123 123) u128 128),(R (R Z7369 u64 64) u128 128),(R (R Z3099 u123 123) u128 128),(R (R Z3099 u123 123) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4577 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z5575 u29 29),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2502,Z6716,Z2502,Z2502⟩,⟨Z3470,(R (R Z7704 u64 64) u128 128),Z3470,Z3470⟩⟩,⟨⟨(R u15 Z707 15),Z4714,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1736,(R Z5788 u106 106),Z1736,Z1736⟩,⟨Z2709,Z6953,Z2709,Z2709⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4190,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 Z1118 86),(R Z5228 u29 29),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2036,(R Z6158 u47 47),Z2036,Z2036⟩,⟨(R u57 Z2917 57),Z7183,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4418 u29 29),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1279 121),(R Z5525 u29 29),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2267,Z6462,Z2267,Z2267⟩,⟨Z3201,Z7442,Z3201,Z3201⟩⟩,⟨⟨(R Z517 u27 27),Z4608,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1519,Z5675,Z1519,Z1519⟩,⟨Z2583,Z6764,Z2583,Z2583⟩,⟨Z3581,(R (R Z7791 u46 46) u47 47),Z3581,Z3581⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4774 u78 78) u106 106),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1815,(R Z5834 u109 109),Z1815,Z1815⟩,⟨(R u117 Z2739 117),(R Z7005 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4258 u29 29),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1146,Z5283,Z1146,Z1146⟩,⟨(R Z2080 u103 103),(R (R Z6230 u64 64) u128 128),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u57 Z2948 57),(R Z7261 u46 46),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z4506,(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨Z1330,(R (R Z5541 u29 29) u103 103),Z1330,Z1330⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z6554 u46 46),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R Z3263 u123 123),(R (R Z7483 u46 46) u47 47),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4643 u109 109),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 (R u91 Z1586 91) 96),(R Z5723 u103 103),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2639,(R (R Z6847 u64 64) u128 128),Z2639,Z2639⟩,⟨Z3647,(R (R Z7832 u64 64) u128 128),Z3647,Z3647⟩⟩,⟨⟨Z917,(R (R Z4820 u29 29) u78 78),Z917,Z917⟩,⟨(R u68 Z1853 68),Z5864,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2759 53),Z7042,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3839⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4305,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1179,(R (R Z5330 u29 29) u106 106),Z1179,Z1179⟩,⟨Z2160,Z6298,Z2160,Z2160⟩,⟨(R u57 Z3001 57),(R (R Z7306 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4546 u103 103),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u91 Z1381 91),(R (R Z5559 u29 29) u109 109),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2472,(R Z6658 u46 46),Z2472,Z2472⟩,⟨Z3376,(R (R (R Z7629 u46 46) u64 64) u128 128),Z3376,Z3376⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),Z4681,(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R (R u96 Z1655 96) u128 128),(R (R Z5765 u106 106) u109 109),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2680,(R Z6913 u46 46),Z2680,Z2680⟩,Z3710⟩,⟨⟨(R u4 Z984 4),(R (R Z4855 u78 78) u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R (R Z1919 u103 103) u109 109),Z6002,(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R u53 Z2810 53),(R Z7079 u47 47),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4020 u78 78) u109 109),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z4895 u78 78),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1973,Z6102,Z1973,Z1973⟩,⟨(R Z2883 u64 64),Z7150,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4397 u29 29),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 Z1228 96),Z5404,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2240 u123 123),(R (R Z6398 u64 64) u128 128),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R (R Z3103 u123 123) u128 128),(R (R Z7387 u64 64) u128 128),(R (R Z3103 u123 123) u128 128),(R (R Z3103 u123 123) u128 128)⟩⟩,⟨⟨Z436,(R Z4582 u106 106),Z436,Z436⟩,⟨(R u96 Z1432 96),(R Z5579 u29 29),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R Z2506 u128 128),(R Z6728 u47 47),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3489,(R (R (R Z7731 u47 47) u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z713 15),Z4720,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1761,Z5804,Z1761,Z1761⟩,⟨Z2715,Z6965,Z2715,Z2715⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4210 u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1124 86),(R Z5232 u29 29),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2052,(R (R Z6168 u64 64) u128 128),Z2052,Z2052⟩,⟨(R u121 Z2932 121),(R (R Z7187 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z250,(R Z4472 u103 103),Z250,Z250⟩,⟨Z1299,(R Z5529 u29 29),Z1299,Z1299⟩,⟨Z2275,(R Z6478 u46 46),Z2275,Z2275⟩,⟨(R Z3207 u128 128),(R (R Z7452 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z541 u79 79),Z4615,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u96 Z1530 96),(R Z5686 u109 109),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2601,(R Z6775 u46 46),Z2601,Z2601⟩,⟨Z3586,(R Z7800 u47 47),Z3586,Z3586⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4785 u29 29) u78 78),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u4 Z1822 4),Z5839,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2744 117),(R Z7013 u47 47),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3800⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4274 u106 106),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1158,(R Z5289 u109 109),Z1158,Z1158⟩,⟨(R u57 Z2086 57),Z6242,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2952 57),(R Z7274 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4514 u103 103) u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1336,(R (R Z5545 u29 29) u106 106),Z1336,Z1336⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),Z6577,(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨Z3337,Z7495,Z3337,Z3337⟩⟩,⟨⟨(R u68 Z586 68),(R Z4648 u109 109),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1633 96),(R (R Z5731 u103 103) u109 109),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R Z2660 u123 123),(R (R Z6873 u64 64) u128 128),(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3675,(R Z7844 u46 46),Z3675,Z3675⟩⟩,⟨⟨(R u91 Z948 91),(R (R Z4824 u29 29) u78 78),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u68 Z1860 68),Z5868,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2782 117),Z7053,(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3859⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4311,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z5336 u29 29),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2198,Z6322,Z2198,Z2198⟩,⟨(R u57 Z3013 57),(R Z7349 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4553 u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R u91 Z1391 91) u123 123),(R (R Z5563 u29 29) u109 109),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z6674 u46 46),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3413,(R (R Z7659 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨Z653,Z4686,Z653,Z653⟩,⟨Z1659,(R Z5774 u106 106),Z1659,Z1659⟩,⟨Z2690,Z6922,Z2690,Z2690⟩,Z3719⟩,⟨⟨(R u4 Z990 4),(R (R Z4859 u78 78) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1937,(R (R Z6026 u64 64) u128 128),Z1937,Z1937⟩,⟨(R u53 Z2820 53),(R (R Z7094 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4034 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1069 117),(R Z4903 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1984,Z6118,Z1984,Z1984⟩,⟨Z2904,(R (R Z7166 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u65 Z202 65),(R Z4404 u29 29),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R Z1256 u27 27) u29 29),Z5409,(R (R Z1256 u27 27) u29 29),(R (R Z1256 u27 27) u29 29)⟩,⟨Z2245,Z6418,Z2245,Z2245⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z462,(R Z4590 u109 109),Z462,Z462⟩,⟨Z1476,(R Z5583 u29 29),Z1476,Z1476⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6738,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3517,(R (R Z7747 u64 64) u128 128),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z722 15),Z4726,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1765,(R Z5821 u109 109),Z1765,Z1765⟩,⟨(R u53 Z2721 53),(R (R Z6981 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3775⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4230,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u86 Z1128 86),(R (R Z5260 u103 103) u109 109),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2070,Z6182,Z2070,Z2070⟩,⟨(R u121 Z2940 121),Z7197,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u86 Z270 86),(R Z4484 u109 109),(R u86 Z270 86),(R u86 Z270 86)⟩,⟨Z1312,(R (R Z5533 u29 29) u103 103),Z1312,Z1312⟩,⟨Z2287,Z6494,Z2287,Z2287⟩,⟨(R Z3233 u64 64),(R (R Z7460 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4628 u109 109),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1539 96),Z5704,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2608,Z6787,Z2608,Z2608⟩,⟨Z3632,(R (R Z7807 u64 64) u128 128),Z3632,Z3632⟩⟩,⟨⟨(R u65 Z849 65),(R Z4797 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1831 4),Z5853,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2749 117),(R Z7023 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4282 u109 109),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1163,Z5302,Z1163,Z1163⟩,⟨(R u121 Z2125 121),Z6266,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2956 57),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4522 u103 103) u109 109),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1340,(R (R Z5549 u29 29) u106 106),Z1340,Z1340⟩,⟨(R (R Z2400 u78 78) u106 106),(R (R Z6626 u64 64) u128 128),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3353,(R (R Z7530 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u68 Z592 68),Z4660,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1638 96),(R Z5746 u103 103),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2667,Z6886,Z2667,Z2667⟩,⟨Z3684,(R (R (R Z7851 u46 46) u64 64) u128 128),Z3684,Z3684⟩⟩,⟨⟨(R u91 Z961 91),(R Z4840 u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1865,Z5962,Z1865,Z1865⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z7064 u46 46),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,Z3868⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4380 u29 29) u103 103),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u86 Z1212 86),Z5362,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R Z2215 u47 47),(R Z6338 u47 47),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R Z3073 u64 64),Z7357,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4560 u106 106) u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1409,(R Z5567 u29 29),Z1409,Z1409⟩,⟨Z2484,(R (R Z6690 u46 46) u47 47),Z2484,Z2484⟩,⟨Z3420,(R (R Z7681 u64 64) u128 128),Z3420,Z3420⟩⟩,⟨⟨Z658,Z4694,Z658,Z658⟩,⟨(R u65 Z1698 65),(R Z5779 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2697,(R Z6929 u47 47),Z2697,Z2697⟩,Z3726⟩,⟨⟨(R u68 Z1006 68),(R (R Z4866 u78 78) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1950 u46 46),Z6042,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2834 117),(R (R Z7127 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4042 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z1113 86),(R (R Z5224 u29 29) u103 103),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R Z2003 u47 47),Z6142,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R Z2909 u128 128),(R (R (R Z7171 u47 47) u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4410 u29 29),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1271 121),(R (R Z5521 u29 29) u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2256,Z6430,Z2256,Z2256⟩,⟨(R (R Z3179 u46 46) u64 64),Z7412,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R Z490 u106 106),Z4600,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1497,(R (R Z5653 u103 103) u106 106),Z1497,Z1497⟩,⟨Z2572,(R Z6744 u46 46),Z2572,Z2572⟩,⟨Z3548,(R (R (R Z7765 u46 46) u64 64) u128 128),Z3548,Z3548⟩⟩,⟨⟨(R u15 Z765 15),Z4731,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1789,(R Z5829 u109 109),Z1789,Z1789⟩,⟨(R u53 Z2735 53),Z6999,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3782⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4243,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1134,(R Z5267 u103 103),Z1134,Z1134⟩,⟨Z2076,Z6214,Z2076,Z2076⟩,⟨(R u121 Z2944 121),Z7220,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z304,Z4498,Z304,Z304⟩,⟨Z1326,(R (R Z5537 u29 29) u103 103),Z1326,Z1326⟩,⟨(R Z2292 u106 106),Z6514,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3257,(R (R Z7473 u64 64) u128 128),Z3257,Z3257⟩⟩,⟨⟨(R u4 Z563 4),(R Z4634 u109 109),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R (R Z5716 u103 103) u106 106),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2613,(R (R Z6792 u64 64) u128 128),Z2613,Z2613⟩,⟨Z3641,Z7821,Z3641,Z3641⟩⟩,⟨⟨(R u86 Z901 86),(R (R (R Z4816 u29 29) u78 78) u106 106),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u4 Z1837 4),Z5859,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2754 53),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3830⟩⟩,⟨⟨⟨(R u4 Z151 4),Z4294,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1175,Z5309,Z1175,Z1175⟩,⟨Z2151,Z6286,Z2151,Z2151⟩,⟨(R u121 Z2977 121),Z7301,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4537 u103 103),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 Z1373 91),(R Z5554 u29 29),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u109 109),(R Z6642 u47 47),(R (R (R Z2451 u79 79) u103 103) u109 109),(R (R (R Z2451 u79 79) u103 103) u109 109)⟩,⟨Z3370,(R (R Z7587 u64 64) u128 128),Z3370,Z3370⟩⟩,⟨⟨(R u15 Z612 15),Z4677,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R u96 Z1646 96),(R Z5755 u106 106),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2672,(R (R Z6900 u64 64) u128 128),Z2672,Z2672⟩,Z3692⟩,⟨⟨(R u4 Z976 4),(R (R (R Z4849 u78 78) u103 103) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1885 53),Z5978,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2806,Z7072,Z2806,Z2806⟩,Z3876⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4385 u29 29),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u96 Z1217 96),(R (R Z5374 u106 106) u109 109),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2222,Z6354,Z2222,Z2222⟩,⟨Z3092,Z7365,Z3092,Z3092⟩⟩,⟨⟨(R u65 Z418 65),(R Z4570 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1420 u32 32),(R Z5571 u29 29),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2491,(R Z6702 u47 47),Z2491,Z2491⟩,⟨Z3428,(R (R Z7687 u64 64) u128 128),Z3428,Z3428⟩⟩,⟨⟨Z666,Z4703,Z666,Z666⟩,⟨Z1726,(R Z5783 u106 106),Z1726,Z1726⟩,⟨Z2703,Z6941,Z2703,Z2703⟩,Z3733⟩,⟨⟨(R u68 Z1013 68),(R Z4874 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1963,Z6077,Z1963,Z1963⟩,⟨(R u117 Z2847 117),(R Z7134 u47 47),(R u117 Z2847 117),(R u117 Z2847 117)⟩,(R (R Z3996 u29 29) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4014 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1044 u22 22) u29 29),(R Z4890 u78 78),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z1970,Z6094,Z1970,Z1970⟩,⟨Z2878,Z7147,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z173 68),(R Z4394 u29 29),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u96 (R u86 Z1223 86) 96),Z5401,(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨(R Z2236 u123 123),Z6378,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R (R Z3100 u123 123) u128 128),(R (R Z7376 u64 64) u128 128),(R (R Z3100 u123 123) u128 128),(R (R Z3100 u123 123) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4578 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R Z5576 u29 29),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨(R Z2503 u128 128),Z6722,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3471,(R (R Z7722 u64 64) u128 128),Z3471,Z3471⟩⟩,⟨⟨(R u15 Z708 15),Z4717,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1738,(R Z5791 u109 109),Z1738,Z1738⟩,⟨Z2710,Z6957,Z2710,Z2710⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4198 u29 29),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1119 86),(R Z5229 u29 29),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2038,Z6162,Z2038,Z2038⟩,⟨(R u57 Z2921 57),(R Z7184 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z225,(R Z4420 u29 29),Z225,Z225⟩,⟨(R u121 Z1280 121),(R Z5526 u29 29),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2268,Z6466,Z2268,Z2268⟩,⟨Z3203,(R (R Z7443 u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨Z523,Z4609,Z523,Z523⟩,⟨(R (R (R Z1521 u22 22) u29 29) u32 32),(R Z5681 u109 109),(R (R (R Z1521 u22 22) u29 29) u32 32),(R (R (R Z1521 u22 22) u29 29) u32 32)⟩,⟨Z2584,Z6769,Z2584,Z2584⟩,⟨Z3582,(R (R (R Z7793 u46 46) u64 64) u128 128),Z3582,Z3582⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4776 u78 78) u109 109),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R Z1816 u103 103),(R Z5836 u109 109),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2740 117),(R Z7006 u47 47),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4260 u29 29),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1151,(R Z5285 u109 109),Z1151,Z1151⟩,⟨(R Z2081 u103 103),(R (R Z6232 u64 64) u128 128),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u57 Z2949 57),(R Z7262 u47 47),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z334,Z4510,Z334,Z334⟩,⟨Z1331,(R (R Z5542 u29 29) u106 106),Z1331,Z1331⟩,⟨(R (R Z2319 u46 46) u47 47),Z6562,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3317,(R (R (R Z7485 u46 46) u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u68 Z580 68),(R Z4645 u109 109),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1588 96),(R (R Z5727 u103 103) u109 109),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2646,(R Z6852 u46 46),Z2646,Z2646⟩,⟨Z3649,(R (R (R Z7839 u46 46) u64 64) u128 128),Z3649,Z3649⟩⟩,⟨⟨Z924,(R (R Z4821 u29 29) u78 78),Z924,Z924⟩,⟨(R u68 Z1854 68),Z5865,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2761 53),Z7048,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3840⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4306,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1180,(R (R Z5332 u29 29) u109 109),Z1180,Z1180⟩,⟨(R Z2161 u46 46),Z6302,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3002 57),Z7310,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4549 u103 103),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 Z1384 91),(R (R Z5560 u29 29) u109 109),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6662 u47 47),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3380,(R (R Z7632 u64 64) u128 128),Z3380,Z3380⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z4682,(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R (R u96 Z1656 96) u128 128),(R (R Z5766 u106 106) u109 109),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2681,(R Z6914 u47 47),Z2681,Z2681⟩,Z3713⟩,⟨⟨(R u4 Z986 4),(R (R Z4856 u78 78) u103 103),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1924,Z6006,Z1924,Z1924⟩,⟨(R u53 Z2817 53),(R (R Z7081 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4028 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z4896 u78 78),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1974,Z6106,Z1974,Z1974⟩,⟨Z2895,(R (R Z7151 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u1 Z180 1),(R Z4398 u29 29),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1235,Z5405,Z1235,Z1235⟩,⟨(R Z2241 u123 123),Z6402,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7389 u47 47),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z440,(R Z4585 u106 106),Z440,Z440⟩,⟨(R u96 Z1433 96),(R Z5580 u29 29),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6730 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3495,(R Z7737 u46 46),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z716 15),Z4721,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R Z1762 u106 106),Z5808,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2716,Z6969,Z2716,Z2716⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4214 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1125 86),(R Z5233 u29 29),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2053,Z6170,Z2053,Z2053⟩,⟨(R u121 Z2933 121),Z7191,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z251 u22 22),(R Z4474 u106 106),(R Z251 u22 22),(R Z251 u22 22)⟩,⟨Z1300,(R Z5530 u29 29),Z1300,Z1300⟩,⟨Z2276,Z6486,Z2276,Z2276⟩,⟨(R Z3208 u128 128),Z7456,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u4 Z548 4),Z4617,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u86 Z1531 86),Z5691,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2602,(R Z6776 u47 47),Z2602,Z2602⟩,⟨Z3601,(R (R Z7802 u64 64) u128 128),Z3601,Z3601⟩⟩,⟨⟨(R u65 Z840 65),(R Z4787 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1825 4),Z5841,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2745 117),Z7014,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4275 u106 106),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1160,(R Z5291 u109 109),Z1160,Z1160⟩,⟨(R u57 Z2089 57),Z6246,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2953 57),(R Z7279 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4516 u103 103) u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1337,(R (R Z5546 u29 29) u106 106),Z1337,Z1337⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),Z6594,(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨Z3341,(R (R Z7511 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R u68 Z587 68),Z4652,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1634 96),(R Z5736 u103 103),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R Z2661 u123 123),(R (R (R Z6880 u46 46) u64 64) u128 128),(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3677,(R (R (R Z7845 u46 46) u64 64) u128 128),Z3677,Z3677⟩⟩,⟨⟨(R u91 Z952 91),(R (R Z4825 u29 29) u78 78),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u68 Z1862 68),Z5871,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 (R u86 Z2783 86) 117),Z7058,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩,Z3860⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4374 u29 29),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1207 u32 32),(R Z5337 u29 29),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2210 u47 47),Z6326,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3052,(R Z7350 u47 47),Z3052,Z3052⟩⟩,⟨⟨(R u68 Z379 68),(R Z4554 u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R u91 Z1392 91) u123 123),(R (R Z5564 u29 29) u109 109),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6678 u47 47),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3415,(R (R Z7666 u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨Z654,Z4689,Z654,Z654⟩,⟨(R u1 Z1663 1),(R Z5775 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2692,Z6923,Z2692,Z2692⟩,Z3721⟩,⟨⟨(R u68 Z999 68),(R (R Z4861 u78 78) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1945 u46 46),Z6030,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2821 53),(R (R Z7117 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4038 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 Z1103 86),(R Z5194 u29 29),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R Z1998 u47 47),Z6122,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R Z2906 u128 128),(R (R Z7167 u46 46) u47 47),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4406 u29 29),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5412,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2247,Z6422,Z2247,Z2247⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z464,Z4596,Z464,Z464⟩,⟨Z1479,(R Z5584 u29 29),Z1479,Z1479⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6740,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3540,(R (R Z7753 u64 64) u128 128),Z3540,Z3540⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),Z4727,(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨Z1782,(R Z5824 u109 109),Z1782,Z1782⟩,⟨(R u53 Z2724 53),Z6990,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4234,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1129,(R Z5261 u103 103),Z1129,Z1129⟩,⟨Z2071,Z6186,Z2071,Z2071⟩,⟨(R u121 Z2941 121),(R Z7198 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z276 u78 78),Z4490,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1316,(R (R (R Z5534 u29 29) u103 103) u109 109),Z1316,Z1316⟩,⟨(R Z2289 u106 106),Z6506,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7464 u46 46),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4630 u109 109),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 (R u86 Z1541 86) 96),Z5707,(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨Z2609,Z6788,Z2609,Z2609⟩,⟨Z3633,(R (R (R Z7814 u46 46) u64 64) u128 128),Z3633,Z3633⟩⟩,⟨⟨Z864,(R Z4798 u78 78),Z864,Z864⟩,⟨(R u4 Z1833 4),Z5854,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2751 117),(R (R Z7026 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3827⟩⟩,⟨⟨⟨(R u4 Z148 4),Z4286,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1165,Z5303,Z1165,Z1165⟩,⟨(R (R Z2131 u106 106) u109 109),Z6270,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u121 Z2973 121),(R (R Z7292 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4529 u103 103),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u91 Z1368 91),(R (R Z5550 u29 29) u106 106),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2433,Z6630,Z2433,Z2433⟩,⟨Z3355,(R (R Z7538 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨Z595,Z4670,Z595,Z595⟩,⟨(R u96 Z1640 96),(R Z5749 u103 103),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2668,Z6891,Z2668,Z2668⟩,⟨Z3686,(R (R (R Z7852 u47 47) u64 64) u128 128),Z3686,Z3686⟩⟩,⟨⟨Z966,(R Z4842 u78 78),Z966,Z966⟩,⟨Z1871,Z5966,Z1871,Z1871⟩,⟨(R u117 Z2787 117),(R Z7065 u47 47),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3873⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4381 u29 29) u106 106),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u96 Z1213 96),(R (R Z5363 u103 103) u106 106),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2216,Z6342,Z2216,Z2216⟩,⟨(R Z3074 u64 64),(R Z7358 u46 46),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4565 u106 106),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5568 u29 29),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2485,(R Z6694 u46 46),Z2485,Z2485⟩,⟨Z3422,(R (R Z7682 u46 46) u47 47),Z3422,Z3422⟩⟩,⟨⟨Z660,Z4696,Z660,Z660⟩,⟨(R u65 Z1700 65),(R Z5780 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2699,(R (R Z6931 u64 64) u128 128),Z2699,Z2699⟩,Z3727⟩,⟨⟨(R u68 Z1008 68),(R (R Z4867 u78 78) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1955,Z6050,Z1955,Z1955⟩,⟨(R u117 Z2836 117),Z7128,(R u117 Z2836 117),(R u117 Z2836 117)⟩,(R Z3982 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4044 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1114 86),(R (R Z5225 u29 29) u106 106),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2030,Z6145,Z2030,Z2030⟩,⟨(R Z2910 u128 128),(R (R Z7172 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4413 u29 29),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5522 u29 29) u106 106),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2258,Z6442,Z2258,Z2258⟩,⟨(R Z3180 u64 64),Z7421,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4604,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1498,(R Z5654 u103 103),Z1498,Z1498⟩,⟨Z2576,(R Z6745 u47 47),Z2576,Z2576⟩,⟨Z3550,(R (R (R Z7767 u47 47) u64 64) u128 128),Z3550,Z3550⟩⟩,⟨⟨(R u15 Z767 15),(R Z4768 u78 78),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1799,(R Z5830 u109 109),Z1799,Z1799⟩,⟨(R u53 Z2736 53),(R (R Z7000 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3783⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4245,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1135,(R Z5273 u106 106),Z1135,Z1135⟩,⟨(R Z2077 u103 103),(R Z6218 u46 46),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R (R u121 Z2945 121) u123 123),(R (R Z7237 u64 64) u128 128),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R Z328 u79 79),Z4501,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1327,(R (R Z5538 u29 29) u103 103),Z1327,Z1327⟩,⟨Z2293,(R Z6522 u47 47),Z2293,Z2293⟩,⟨(R (R Z3258 u123 123) u128 128),(R Z7475 u46 46),(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4637 u109 109),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1581 96),(R (R Z5717 u103 103) u109 109),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2623,(R (R Z6828 u64 64) u128 128),Z2623,Z2623⟩,⟨Z3642,(R (R Z7822 u64 64) u128 128),Z3642,Z3642⟩⟩,⟨⟨(R u86 Z903 86),(R (R Z4817 u29 29) u78 78),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u4 Z1838 4),Z5860,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2755 53),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3831⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4298,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1176,Z5310,Z1176,Z1176⟩,⟨(R Z2157 u46 46),(R (R Z6290 u64 64) u128 128),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2979 121),Z7302,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4538 u103 103),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u91 Z1375 91),(R Z5555 u29 29),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R Z2452 u79 79) u103 103),Z6646,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3372,(R (R Z7596 u64 64) u128 128),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z614 15),Z4678,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R u96 Z1649 96),(R Z5756 u106 106),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2675,Z6901,Z2675,Z2675⟩,Z3696⟩,⟨⟨(R u4 Z978 4),(R (R Z4850 u78 78) u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1888 53),Z5986,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2807 53),Z7076,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3877⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4386 u29 29),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1218,(R Z5379 u106 106),Z1218,Z1218⟩,⟨Z2224,Z6358,Z2224,Z2224⟩,⟨Z3093,(R Z7366 u46 46),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z421 65),(R Z4572 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z5572 u29 29),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2493,(R (R (R Z6706 u47 47) u64 64) u128 128),Z2493,Z2493⟩,⟨Z3430,Z7688,Z3430,Z3430⟩⟩,⟨⟨Z669,Z4705,Z669,Z669⟩,⟨Z1729,(R Z5785 u106 106),Z1729,Z1729⟩,⟨Z2704,(R Z6942 u46 46),Z2704,Z2704⟩,Z3735⟩,⟨⟨(R u68 Z1015 68),(R (R Z4880 u78 78) u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1964,Z6078,Z1964,Z1964⟩,⟨(R Z2857 u103 103),Z7135,(R Z2857 u103 103),(R Z2857 u103 103)⟩,(R Z4002 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25036 ok25036)
