import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s35251 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3457357) (lf 990888685782564896) (lf 155653)) (node (lf 1400971) (lf 1144034161180262490) (lf 1400971) (lf 1400971)) (node (lf 12249124496039062568972) (lf 1117019159478976590) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 893027) (lf 2056412) (lf 893027) (lf 893027))) (node (node (lf 9597722763) (lf 3408249) (lf 103366441533496) (lf 9597722763)) (node (lf 16174686353) (lf 9297969756748374245422) (lf 16174686353) (lf 16174686353)) (node (lf 48933972254741) (lf 9371981935014948159574) (lf 48933972254741) (lf 48933972254741)) (node (lf 13577312605488510992464) (lf 882790198889971726) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5704687637) (lf 1035926877187244037) (lf 15571058792) (lf 5704687637)) (node (lf 1515701) (lf 7896125296833490157620) (lf 1515701) (lf 1515701)) (node (lf 122610379350219) (lf 1022398488668962828) (lf 122610379350219) (lf 122610379350219)) (node (lf 8523800679) (lf 855768601528352788) (lf 8523800679) (lf 8523800679))) (node (node (lf 6509830169) (lf 117656670355540) (lf 6509830169) (lf 6509830169)) (node (lf 55531042086981) (lf 1117004865827668044) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076773038304280612) (lf 1022407286104293408) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3547567) (lf 7674674279463350894614) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204363) (lf 3424599) (lf 107762877497376) (lf 1204363)) (node (lf 15906349197) (lf 1080989263955099748) (lf 15906349197) (lf 15906349197)) (node (lf 8707854109071898132620) (lf 1144031961552699476) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056431) (lf 720660612170121228) (lf 2056431) (lf 2056431))) (node (node (lf 13758505101) (lf 3408255) (lf 14765490236) (lf 13758505101)) (node (lf 31339638464533) (lf 1080959575597367342) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110881991) (lf 9298185953719744233562) (lf 122610110881991) (lf 122610110881991)) (node (lf 958563) (lf 7305658328797149446158) (lf 958563) (lf 958563))) (node (node (lf 3825410071) (lf 112155823800325) (lf 3825410071) (lf 3825410071)) (node (lf 172627352502314) (lf 1026919677798547508) (lf 172627352502314) (lf 172627352502314)) (node (lf 123160135155916) (lf 1022405085873045518) (lf 123160135155916) (lf 123160135155916)) (node (lf 13872496543863466164312) (lf 90169885884436) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10773348921001831055364) (lf 136348368306260) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 127008023044291) (lf 8855446073854818779212) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214782563847118798918) (lf 1022421580024102948) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490077) (lf 972865490777735200) (lf 3490077) (lf 3490077)))) (node (node (node (lf 122887) (lf 3473761) (lf 6789194542823244169252) (lf 122887)) (node (lf 91277957880799342247591950) (lf 1117019160351539302) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 62128917192783) (lf 1117018059967332436) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980517101) (lf 990895281510252556) (lf 16980517101) (lf 16980517101))) (node (node (lf 3288473613) (lf 95666437783598) (lf 7674737355146901635140) (lf 3288473613)) (node (lf 9002857885867424759972) (lf 9150548926545760272430) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106603593) (lf 9371972933313251541088) (lf 48934106603593) (lf 48934106603593)) (node (lf 2023651) (lf 7969849201842958352398) (lf 2023651) (lf 2023651))) (node (node (lf 14563942553) (lf 1117004865827602437) (lf 14563942553) (lf 14563942553)) (node (lf 1564847) (lf 8486511179185817124916) (lf 1564847) (lf 1564847)) (node (lf 193520556769360) (lf 1130511268542185492) (lf 193520556769360) (lf 193520556769360)) (node (lf 2072827) (lf 999903580813508628) (lf 2072827) (lf 2072827))) (node (node (lf 11745419427) (lf 1026938371845161046) (lf 11745419427) (lf 11745419427)) (node (lf 7047159881) (lf 117653516222542) (lf 7047159881) (lf 7047159881)) (node (lf 66527500755045) (lf 1022420481854636088) (lf 66527500755045) (lf 66527500755045)) (node (lf 3522863) (lf 882808891392950332) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1106053) (lf 3457387) (lf 990896382766727206) (lf 1106053)) (node (lf 8781505959233624260750) (lf 1135043453861691397) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1080978823225868432) (lf 9150566962934502342742) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 7449927727) (lf 7305577264003856629774) (lf 7449927727) (lf 7449927727))) (node (node (lf 1543675923) (lf 1135002772669693998) (lf 8560226107782356140102) (lf 1543675923)) (node (lf 12013854871) (lf 8486529190285791756334) (lf 12013854871) (lf 12013854871)) (node (lf 136903762043033) (lf 9298240002412830916708) (lf 136903762043033) (lf 136903762043033)) (node (lf 8389566549) (lf 118756785979406) (lf 8389566549) (lf 8389566549))) (node (node (lf 1279055281669701644) (lf 125353386082382) (lf 1279055281669701644) (lf 1279055281669701644)) (node (lf 104466222612640) (lf 9372062981116543303732) (lf 104466222612640) (lf 104466222612640)) (node (lf 1013431976714764496) (lf 15234940950) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 210015244697710) (lf 720660612841209878) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 11342766245) (lf 1008926172224684122) (lf 11342766245) (lf 11342766245)) (node (lf 6107553867) (lf 1035947767908483150) (lf 6107553867) (lf 6107553867)) (node (lf 136904835915977) (lf 124809335324742) (lf 136904835915977) (lf 136904835915977)) (node (lf 3440955) (lf 972891879056801872) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 286731) (lf 3457359) (lf 7674674284960909033504) (lf 286731)) (node (lf 11879669901) (lf 1080987064797626464) (lf 11879669901) (lf 11879669901)) (node (lf 121509793849541) (lf 1135039055815114830) (lf 121509793849541) (lf 121509793849541)) (node (lf 909387) (lf 15571116136) (lf 909387) (lf 909387))) (node (node (lf 10403045515) (lf 3506553) (lf 114361557975096) (lf 10403045515)) (node (lf 434227) (lf 7896125293534955274286) (lf 434227) (lf 434227)) (node (lf 102762974708232082422267924) (lf 9298276023513268551766) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507192074449) (lf 122056126611470) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 98966046916740) (lf 1116991671687872519) (lf 98966046916740) (lf 98966046916740)) (node (lf 2039993) (lf 8855355988668131672116) (lf 2039993) (lf 2039993)) (node (lf 122610245066907) (lf 1022407284762116108) (lf 122610245066907) (lf 122610245066907)) (node (lf 16712130791) (lf 122056126660628) (lf 16712130791) (lf 16712130791))) (node (node (lf 123156108083344) (lf 123151745449989) (lf 123156108083344) (lf 123156108083344)) (node (lf 125907840344261) (lf 8265105227498765598796) (lf 125907840344261) (lf 125907840344261)) (node (lf 130307766132901) (lf 1022420480244023328) (lf 130307766132901) (lf 130307766132901)) (node (lf 3227913) (lf 104463671476246) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597587) (lf 3277145) (lf 990906277968871456) (lf 1597587)) (node (lf 1062952877965000844) (lf 1135032458745249797) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 44535523106831) (lf 1080983764853276756) (lf 44535523106831) (lf 44535523106831)) (node (lf 1859755) (lf 846761401736724492) (lf 1859755) (lf 1859755))) (node (node (lf 5301985295) (lf 3539327) (lf 7969885257028256448574) (lf 5301985295)) (node (lf 93091568007182266614972436) (lf 963865983540953134) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 122609976631447) (lf 9298194960918998990938) (lf 122609976631447) (lf 122609976631447)) (node (lf 974931) (lf 7674638246268285353998) (lf 974931) (lf 974931))) (node (node (lf 5972893717) (lf 963882479369502796) (lf 5972893717) (lf 5972893717)) (node (lf 8389107765) (lf 1144013269855010868) (lf 8389107765) (lf 8389107765)) (node (lf 138553499295948) (lf 124809334865934) (lf 138553499295948) (lf 138553499295948)) (node (lf 13872496542763149099064) (lf 7010555462912068419604) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 12148088997) (lf 138547391594580) (lf 12148088997) (lf 12148088997)) (node (lf 1035945575462789254) (lf 8855464088253328293964) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 108203214782563297027211302) (lf 15235055652) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3490079) (lf 828752501724872740) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1171591) (lf 3391845) (lf 8560118002699601379364) (lf 1171591)) (node (lf 105015240155303) (lf 1135033558995271782) (lf 105015240155303) (lf 105015240155303)) (node (lf 101553310987325458780586000) (lf 1117019159478976596) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 15906676941) (lf 999903580276637708) (lf 15906676941) (lf 15906676941))) (node (node (lf 5436219409) (lf 981880385204600878) (lf 108864805060676) (lf 5436219409)) (node (lf 9002857885867424645268) (lf 8412697177994545545262) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 66526426882073) (lf 9371981940512506298464) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056403) (lf 104463134605326) (lf 2056403) (lf 2056403))) (node (node (lf 119857170497674) (lf 1144026464464650316) (lf 119857170497674) (lf 119857170497674)) (node (lf 12819341497) (lf 9371954894725486215220) (lf 12819341497) (lf 12819341497)) (node (lf 1585320401054597152) (lf 120956211978260) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 208915598835820) (lf 999906879348441108) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 8486285992611741450374) (lf 1080981565829988357) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638012103) (lf 131948912214094) (lf 15638012103) (lf 15638012103)) (node (lf 66527500754985) (lf 15235219512) (lf 66527500754985) (lf 66527500754985)) (node (lf 3375413) (lf 122058408411196) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1646727) (lf 3375473) (lf 14765309990) (lf 1646727)) (node (lf 1369121227842846736) (lf 1144050653720461432) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1728595) (lf 8855446079352376918102) (lf 1728595) (lf 1728595)) (node (lf 16175194343) (lf 693636815516778510) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161191059) (lf 918833288956182580) (lf 14899789894) (lf 14161191059)) (node (lf 855785096216887446) (lf 9371972905825460846638) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1008925627905540248) (lf 9372081021903331885156) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 7852433461) (lf 127552879132686) (lf 7852433461) (lf 7852433461))) (node (node (lf 4228046863) (lf 131948912164869) (lf 4228046863) (lf 4228046863)) (node (lf 1597507) (lf 1008918473160114252) (lf 1597507) (lf 1597507)) (node (lf 1013431976446263456) (lf 124806919045176) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 1720444884563640382) (lf 855768601662570518) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 11879653541) (lf 1035947767908483077) (lf 11879653541) (lf 11879653541)) (node (lf 14698520779) (lf 1144034160575987790) (lf 14698520779) (lf 14698520779)) (node (lf 132506789388457) (lf 1022435876628267088) (lf 132506789388457) (lf 132506789388457)) (node (lf 3350935) (lf 14496776280) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3342673) (lf 990895282852429856) (lf 1138821)) (node (lf 12685025445) (lf 1144037459110920199) (lf 12685025445) (lf 12685025445)) (node (lf 130306960662733) (lf 1144052852273938510) (lf 130306960662733) (lf 130306960662733)) (node (lf 614443) (lf 693635715870916620) (lf 614443) (lf 614443))) (node (node (lf 13624369291) (lf 3391869) (lf 990896384243122236) (lf 13624369291)) (node (lf 12148170915) (lf 9150503890549486485550) (lf 12148170915) (lf 12148170915)) (node (lf 48934106587207) (lf 8486511200076538052698) (lf 48934106587207) (lf 48934106587207)) (node (lf 132506789224625) (lf 7674566188674247294990) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10256777027746147745798) (lf 1135006071204577332) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12416622745) (lf 1008905279020580916) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956933029609626) (lf 1022431474018287628) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17114783959) (lf 7305631310497920057364) (lf 17114783959) (lf 17114783959))) (node (node (lf 11208532131) (lf 125353251864660) (lf 11208532131) (lf 11208532131)) (node (lf 1026932878448541828) (lf 9150548943038434689100) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 134705543946405) (lf 124809335013408) (lf 134705543946405) (lf 134705543946405)) (node (lf 3244301) (lf 14765178902) (lf 3244301) (lf 3244301)))) (node (node (node (lf 106501) (lf 3440987) (lf 999917875270189088) (lf 106501)) (node (lf 26941189349415) (lf 1144039658134208517) (lf 26941189349415) (lf 26941189349415)) (node (lf 12322920481182758518798) (lf 1026943867054456916) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1941613) (lf 10335911948) (lf 1941613) (lf 1941613))) (node (node (lf 95667176464518) (lf 138547525812229) (lf 114361960628286) (lf 95667176464518)) (node (lf 103916265447573) (lf 1080959575597416494) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798002144061571270) (lf 9372026973210245202010) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 679987) (lf 7305739393590442262542) (lf 679987) (lf 679987))) (node (node (lf 10268893333) (lf 981896878013235276) (lf 10268893333) (lf 10268893333)) (node (lf 16980091061) (lf 9150548929844295155764) (lf 16980091061) (lf 16980091061)) (node (lf 140202699612375) (lf 1022399588717477908) (lf 140202699612375) (lf 140202699612375)) (node (lf 136905641107641) (lf 990893083023835156) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 8412526037914533249156) (lf 139646903238740) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436416071) (lf 9298194953222417596492) (lf 5436416071) (lf 5436416071)) (node (lf 128108608413863) (lf 1022425978204897318) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227941) (lf 11141333030) (lf 3227941) (lf 3227941)))) (node (node (node (lf 139269) (lf 3539301) (lf 14899511332) (lf 139269)) (node (lf 105015105904783) (lf 1144040758250029158) (lf 105015105904783) (lf 105015105904783)) (node (lf 132505178579145) (lf 1135039055815114836) (lf 132505178579145) (lf 132505178579145)) (node (lf 1941709) (lf 114358605185036) (lf 1941709) (lf 1941709))) (node (node (lf 14026940559) (lf 1035923580733145134) (lf 8560226106682844512324) (lf 14026940559)) (node (lf 12819308711) (lf 9298140893534214635566) (lf 12819308711) (lf 12819308711)) (node (lf 66526963769417) (lf 9298276029010826690656) (lf 66526963769417) (lf 66526963769417)) (node (lf 1728691) (lf 107761669537806) (lf 1728691) (lf 1728691))) (node (node (lf 2214764557) (lf 9060384846) (lf 2214764557) (lf 2214764557)) (node (lf 12819308705) (lf 9371972909123995729972) (lf 12819308705) (lf 12819308705)) (node (lf 123710025212065) (lf 15234924564) (lf 123710025212065) (lf 123710025212065)) (node (lf 1711436585663037500) (lf 990906277163565076) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 3825541159) (lf 1117010364392734806) (lf 3825541159) (lf 3825541159)) (node (lf 14564335817) (lf 981902372551442510) (lf 14564335817) (lf 14564335817)) (node (lf 66527500738601) (lf 15235252284) (lf 66527500738601) (lf 66527500738601)) (node (lf 3522869) (lf 120959031001150) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1646725) (lf 3482023) (lf 990896383437815856) (lf 1646725)) (node (lf 16174686383) (lf 1144052852743716988) (lf 16174686383) (lf 16174686383)) (node (lf 6107586579) (lf 8486529212276024311894) (lf 6107586579) (lf 6107586579)) (node (lf 16040911023) (lf 990874390923231246) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013756563) (lf 98961684070407) (lf 14765654096) (lf 12013756563)) (node (lf 1107989974287171734) (lf 9150666020136072118318) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1117015867454455960) (lf 9298276032309361573990) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 16980549861) (lf 7969669061156398088212) (lf 16980549861) (lf 16980549861))) (node (node (lf 1288063580436086798) (lf 138546787237893) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 13624729795) (lf 1135019264605536332) (lf 13624729795) (lf 13624729795)) (node (lf 1876195) (lf 124808529657936) (lf 1876195) (lf 1876195)) (node (lf 1148555360443678942) (lf 122056126677014) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 15637815465) (lf 1080983766262743130) (lf 15637815465) (lf 15637815465)) (node (lf 981896882577490058) (lf 1117015860944044110) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 136905372803241) (lf 15235416144) (lf 136905372803241) (lf 136905372803241)) (node (lf 3162439) (lf 15570518120) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138823) (lf 3473749) (lf 999903581618815008) (lf 1138823)) (node (lf 15906250893) (lf 1035953267681312868) (lf 15906250893) (lf 15906250893)) (node (lf 130306960629901) (lf 1035945568885194836) (lf 130306960629901) (lf 130306960629901)) (node (lf 2056429) (lf 999880490532110348) (lf 2056429) (lf 2056429))) (node (node (lf 5167521805) (lf 3506557) (lf 8560172059089269456956) (lf 5167521805)) (node (lf 1482805) (lf 963865983540903982) (lf 1482805) (lf 1482805)) (node (lf 103367511405016791359471638) (lf 9371954915616207143002) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1085498367919390896) (lf 7305649321597894688782) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 963853893275631750) (lf 1144013270459334708) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4094058539) (lf 1144013269854961716) (lf 4094058539) (lf 4094058539)) (node (lf 139103322218715) (lf 1044959917515800588) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023639) (lf 999887088138846228) (lf 2023639) (lf 2023639))) (node (node (lf 8338730055520019054755) (lf 126452897726548) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630687948871) (lf 8855419052257054507084) (lf 56630687948871) (lf 56630687948871)) (node (lf 9003056068993060733092) (lf 1022408385884373028) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3326231) (lf 828750302701617184) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1155205) (lf 3318163) (lf 14899478560) (lf 1155205)) (node (lf 34637904994319) (lf 1080990361923141637) (lf 34637904994319) (lf 34637904994319)) (node (lf 53331750412365) (lf 1135030259721961556) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389501029) (lf 999887087601975308) (lf 8389501029) (lf 8389501029))) (node (node (lf 2214731791) (lf 918829990421299246) (lf 14765506622) (lf 2214731791)) (node (lf 134702591025301) (lf 8043744282121173909550) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061472918) (lf 8486529217773582450784) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007267) (lf 999902480899211278) (lf 2007267) (lf 2007267))) (node (node (lf 10805780629) (lf 1035940071326973957) (lf 10805780629) (lf 10805780629)) (node (lf 516143) (lf 9150566944242804670516) (lf 516143) (lf 516143)) (node (lf 139653010940118) (lf 1022413882368851988) (lf 139653010940118) (lf 139653010940118)) (node (lf 1121531563521802424) (lf 999902481301864468) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10847144904496058220550) (lf 981902375437156438) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5973286981) (lf 9372026965513663807564) (lf 5973286981) (lf 5973286981)) (node (lf 9076870068535266394278) (lf 1022431476434206768) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3408175) (lf 846777895350665272) (lf 3408175) (lf 3408175)))) (node (node (node (lf 204817) (lf 3457383) (lf 8560081975002093977638) (lf 204817)) (node (lf 8781505959783715651750) (lf 1144046255204073477) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132506252353737) (lf 1144052852273938516) (lf 132506252353737) (lf 132506252353737)) (node (lf 7584211023) (lf 693635716005134350) (lf 7584211023) (lf 7584211023))) (node (node (lf 11879587985) (lf 1116988373152940039) (lf 122060556238916) (lf 11879587985)) (node (lf 16577405095) (lf 8855446057362144362542) (lf 16577405095) (lf 16577405095)) (node (lf 123709622509769) (lf 9150621013826612281444) (lf 123709622509769) (lf 123709622509769)) (node (lf 8121131109) (lf 999913476015652878) (lf 8121131109) (lf 8121131109))) (node (node (lf 156132798791692) (lf 119855693643854) (lf 156132798791692) (lf 156132798791692)) (node (lf 12685025441) (lf 9150666023434607001652) (lf 12685025441) (lf 12685025441)) (node (lf 123709890961617) (lf 1022425977131155478) (lf 123709890961617) (lf 123709890961617)) (node (lf 1139548161054572732) (lf 1044956069761974292) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 7046766629) (lf 1135024762902249558) (lf 7046766629) (lf 7046766629)) (node (lf 1663051) (lf 1117010363385823310) (lf 1663051) (lf 1663051)) (node (lf 136904835916005) (lf 12751495230) (lf 136904835916005) (lf 136904835916005)) (node (lf 3277113) (lf 122058945282116) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1384601) (lf 3506547) (lf 118759067680816) (lf 1384601)) (node (lf 1450153) (lf 8043591159733843034158) (lf 1450153) (lf 1450153)) (node (lf 14698569923) (lf 9371972927815693402198) (lf 14698569923) (lf 14698569923)) (node (lf 62129856913489) (lf 792718206342397966) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3556941843) (lf 1008905281503756340) (lf 14765719640) (lf 3556941843)) (node (lf 1405154423310975000) (lf 9372062977818008420398) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 23220412490) (lf 9372063014101892137072) (lf 23220412490) (lf 23220412490)) (node (lf 2023543) (lf 747682210471264276) (lf 2023543) (lf 2023543))) (node (node (lf 270353) (lf 139646903238734) (lf 270353) (lf 270353)) (node (lf 55530505150531) (lf 1008918473160163404) (lf 55530505150531) (lf 55530505150531)) (node (lf 1876069) (lf 127558583795816) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 7969714098252183502870) (lf 3162371) (lf 3162371))) (node (node (lf 352291) (lf 1135026961187028999) (lf 352291) (lf 352291)) (node (lf 44535388872717) (lf 1117018059967332430) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150634525732254580904) (lf 15235481688) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3342663) (lf 7674584212968361459744) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 286725) (lf 3490125) (lf 999895885037305888) (lf 286725)) (node (lf 11745452195) (lf 1026943869403299936) (lf 11745452195) (lf 11745452195)) (node (lf 12249124497688531337228) (lf 1135033558256894030) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 893003) (lf 127558584352872) (lf 893003) (lf 893003))) (node (node (lf 10403029131) (lf 3424633) (lf 999903583229427768) (lf 10403029131)) (node (lf 16174686377) (lf 9371756733043346669614) (lf 16174686377) (lf 16174686377)) (node (lf 12544308436063486623812) (lf 9150666042126304673878) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 13577312605488510992432) (lf 936833394418515982) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 810731505810817156) (lf 1035926879268028468) (lf 15571075176) (lf 810731505810817156)) (node (lf 16711622837) (lf 8043699249423435006004) (lf 16711622837) (lf 16711622837)) (node (lf 122610379350171) (lf 1022399588180606988) (lf 122610379350171) (lf 122610379350171)) (node (lf 8523800663) (lf 936833394821169172) (lf 8523800663) (lf 8523800663))) (node (node (lf 6509830161) (lf 119852807913477) (lf 6509830161) (lf 6509830161)) (node (lf 97926090784102505085681668) (lf 1135019264605585484) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598382910851810972958756) (lf 1022408385615937568) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3383707) (lf 101165136543766) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335435) (lf 3473751) (lf 990900780410650656) (lf 1335435)) (node (lf 846773498378748044) (lf 1117018059967332357) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 8707854107422429315212) (lf 1008926169741606996) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958091) (lf 747682209934393356) (lf 1958091) (lf 1958091))) (node (node (lf 918813498284261508) (lf 3441023) (lf 14899707964) (lf 918813498284261508)) (node (lf 33538661720085) (lf 1116988373153202222) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804653084887) (lf 9371972930014716657754) (lf 135804653084887) (lf 135804653084887)) (node (lf 958547) (lf 990883187016384526) (lf 958547) (lf 958547))) (node (node (lf 5972893719) (lf 112159112200268) (lf 5972893719) (lf 5972893719)) (node (lf 172627486720042) (lf 1080962874132299828) (lf 172627486720042) (lf 172627486720042)) (node (lf 138553499295962) (lf 1022413881966198798) (lf 138553499295962) (lf 138553499295962)) (node (lf 13872496543863466164280) (lf 6494001592850987663380) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12148056227) (lf 136347495596039) (lf 12148056227) (lf 12148056227)) (node (lf 963880284776317062) (lf 9150593979034708475980) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 108203214782563847118798886) (lf 1022435873675477028) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522845) (lf 120957017735200) (lf 3522845) (lf 3522845)))) (node (node (node (lf 188423) (lf 3490145) (lf 990888686051000356) (lf 188423)) (node (lf 91277957943850287122169870) (lf 1135033558256893957) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62127843434513) (lf 1135032458745249876) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175177933) (lf 999902480764993548) (lf 16175177933) (lf 16175177933))) (node (node (lf 5435957261) (lf 963865983540641797) (lf 7969885260326791331908) (lf 5435957261)) (node (lf 9002857885867424759956) (lf 9298122879135705120814) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526426882133) (lf 8855473106447699329120) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023635) (lf 990896381156114446) (lf 2023635) (lf 2023635))) (node (node (lf 14564139161) (lf 1117004866700378188) (lf 14564139161) (lf 14564139161)) (node (lf 2089151) (lf 8855446060660679245876) (lf 2089151) (lf 2089151)) (node (lf 1585320401054597152) (lf 1022425976996937748) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 2089211) (lf 104463537258516) (lf 2089211) (lf 2089211))) (node (node (lf 127005338427555) (lf 1035945568885194757) (lf 127005338427555) (lf 127005338427555)) (node (lf 13490512069) (lf 119852807913550) (lf 13490512069) (lf 13490512069)) (node (lf 66528037642343) (lf 1022421581366280248) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244337) (lf 936852086921494588) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1187975) (lf 3506539) (lf 104464745218086) (lf 1187975)) (node (lf 1450033) (lf 1135043454465704056) (lf 1450033) (lf 1450033)) (node (lf 1080987069898653840) (lf 9298140915524447191126) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 8523735119) (lf 7674512145478718750734) (lf 8523735119) (lf 8523735119))) (node (node (lf 10134659219) (lf 1144009971790233646) (lf 999917877820325958) (lf 10134659219)) (node (lf 12819161239) (lf 8855464071760653877294) (lf 12819161239) (lf 12819161239)) (node (lf 136904298930377) (lf 9372026978707803340900) (lf 136904298930377) (lf 136904298930377)) (node (lf 8389566517) (lf 122060555796494) (lf 8389566517) (lf 8389566517))) (node (node (lf 2214780943) (lf 126450682937349) (lf 2214780943) (lf 2214780943)) (node (lf 104466222547104) (lf 9372080995515052818484) (lf 104466222547104) (lf 104466222547104)) (node (lf 8302034753247350751392) (lf 124805308432416) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 1720444884563640382) (lf 792718206879268886) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 11879653543) (lf 1026940568519524357) (lf 11879653543) (lf 11879653543)) (node (lf 5302214667) (lf 1080983764853276750) (lf 5302214667) (lf 5302214667)) (node (lf 136904835915945) (lf 124809469542470) (lf 136904835915945) (lf 136904835915945)) (node (lf 3473723) (lf 122059750588496) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 286739) (lf 3490127) (lf 7969822190140798730272) (lf 286739)) (node (lf 12684976293) (lf 1080987064931844192) (lf 12684976293) (lf 12684976293)) (node (lf 121509793849485) (lf 1144046255204073550) (lf 121509793849485) (lf 121509793849485)) (node (lf 909355) (lf 7674485122781442850828) (lf 909355) (lf 909355))) (node (node (lf 11476787339) (lf 3187075) (lf 14765457464) (lf 11476787339)) (node (lf 417827) (lf 8043699246124900122670) (lf 417827) (lf 417827)) (node (lf 12544308434414017740820) (lf 9372062999808240975958) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 132507191877809) (lf 1044919785475604494) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 98966248267908) (lf 1116991672695062580) (lf 98966248267908) (lf 98966248267908)) (node (lf 16711622825) (lf 9150503893848021368884) (lf 16711622825) (lf 16711622825)) (node (lf 122610245001371) (lf 1022418279878557708) (lf 122610245001371) (lf 122610245001371)) (node (lf 16712130775) (lf 10335977492) (lf 16712130775) (lf 16712130775))) (node (node (lf 2617548835) (lf 123151745449991) (lf 2617548835) (lf 2617548835)) (node (lf 918844288368394372) (lf 8412679180088710447180) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 134705812644037) (lf 1022425977802244128) (lf 134705812644037) (lf 134705812644037)) (node (lf 3260681) (lf 999907978994302998) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597603) (lf 3293529) (lf 999913477223612448) (lf 1597603)) (node (lf 1062952877562298508) (lf 1135032459349426276) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 12322920481182758551622) (lf 1117012562409111636) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2056395) (lf 972862191303327756) (lf 2056395) (lf 2056395))) (node (node (lf 96216999387275) (lf 98965106622469) (lf 990900782423916606) (lf 96216999387275)) (node (lf 93091568025196665124454420) (lf 981880382318870574) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 118211661586583) (lf 9371981937213971415130) (lf 118211661586583) (lf 118211661586583)) (node (lf 974899) (lf 990888684574605326) (lf 974899) (lf 974899))) (node (node (lf 3825475609) (lf 963882476215304199) (lf 3825475609) (lf 3825475609)) (node (lf 1024061) (lf 8043744285419708792884) (lf 1024061) (lf 1024061)) (node (lf 123710025195735) (lf 124809469083662) (lf 123710025195735) (lf 123710025195735)) (node (lf 136905775456473) (lf 8560081965106489327636) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 15369314469) (lf 138546787287047) (lf 15369314469) (lf 15369314469)) (node (lf 1035945575395639430) (lf 9371972922318135263308) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131407277777095) (lf 1022413883576811558) (lf 131407277777095) (lf 131407277777095)) (node (lf 3522847) (lf 846766900234387492) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1237127) (lf 3424613) (lf 101166076067876) (lf 1237127)) (node (lf 97318524477583) (lf 1144040757645852677) (lf 97318524477583) (lf 97318524477583)) (node (lf 101553901350691461298454544) (lf 1135033558256894036) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1941733) (lf 104463000387596) (lf 1941733) (lf 1941733))) (node (node (lf 9731956877) (lf 1008901982968873006) (lf 7969930296323065118788) (lf 9731956877)) (node (lf 12819308723) (lf 8486484154289517969454) (lf 12819308723) (lf 12819308723)) (node (lf 66526963769429) (lf 9150666047623862812768) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056371) (lf 990899679691046926) (lf 2056371) (lf 2056371))) (node (node (lf 14631002258) (lf 1144026464598868044) (lf 14631002258) (lf 14631002258)) (node (lf 12819341489) (lf 8486529193584326639668) (lf 12819341489) (lf 12819341489)) (node (lf 1585320401054597152) (lf 124809334915092) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 1711436585663037500) (lf 8560172037099036901396) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1384489) (lf 1080981567239487574) (lf 1384489) (lf 1384489)) (node (lf 14027399365) (lf 136347495596110) (lf 14027399365) (lf 14027399365)) (node (lf 66528037642341) (lf 972880880249536572) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391797) (lf 12617728060) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1187973) (lf 3408241) (lf 127554489745446) (lf 1187973)) (node (lf 11216124826914795094032) (lf 1144050653250650119) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 5839167571) (lf 9150593984532266614870) (lf 5839167571) (lf 5839167571)) (node (lf 17114734831) (lf 5903633721598635327502) (lf 17114734831) (lf 17114734831))) (node (node (lf 10403111059) (lf 98964972617780) (lf 999917878491414608) (lf 10403111059)) (node (lf 1107989974287270054) (lf 9150620984139798331438) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1117015867454570648) (lf 9150666050922397696102) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16980582645) (lf 693636815919431700) (lf 16980582645) (lf 16980582645))) (node (node (lf 157232310435854) (lf 131950321729614) (lf 157232310435854) (lf 157232310435854)) (node (lf 4765294659) (lf 1035940071326990412) (lf 4765294659) (lf 4765294659)) (node (lf 1013430876934635680) (lf 124807187480636) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 140204310388959) (lf 936833394955386902) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 12416524453) (lf 1035947769988956250) (lf 12416524453) (lf 12416524453)) (node (lf 13758980235) (lf 1026943867054456910) (lf 13758980235) (lf 13758980235)) (node (lf 136904835899593) (lf 124809335406672) (lf 136904835899593) (lf 136904835899593)) (node (lf 3547567) (lf 14899970202) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 999902482107170848) (lf 1204357)) (node (lf 11879620749) (lf 1144037459715145824) (lf 11879620749) (lf 11879620749)) (node (lf 121510062301325) (lf 981902372551442516) (lf 121510062301325) (lf 121510062301325)) (node (lf 13355938164704931299370) (lf 6051198665889813790732) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 7453250302387237781643) (lf 3416479) (lf 999903583497863228) (lf 7453250302387237781643)) (node (lf 12148170899) (lf 9298077843139431333934) (lf 12148170899) (lf 12148170899)) (node (lf 48934106488855) (lf 8855446081551400173658) (lf 48934106488855) (lf 48934106488855)) (node (lf 1085498367919587536) (lf 990879888481452046) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 118207768879251) (lf 1144013269854748677) (lf 118207768879251) (lf 118207768879251)) (node (lf 16711622837) (lf 1080962874132250676) (lf 16711622837) (lf 16711622837)) (node (lf 9224362949183415074970) (lf 1022435872064864268) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2089207) (lf 7674566191972782178324) (lf 2089207) (lf 2089207))) (node (node (lf 11476967587) (lf 125353386082388) (lf 11476967587) (lf 11476967587)) (node (lf 1026932878649892996) (lf 9298122895628379537484) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9003074085041039229124) (lf 124809469231136) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3162391) (lf 14899396630) (lf 3162391) (lf 3162391)))) (node (node (node (lf 172037) (lf 3473755) (lf 118757993938976) (lf 172037)) (node (lf 26941189349391) (lf 1144039658604183652) (lf 26941189349391) (lf 26941189349391)) (node (lf 12322920480632667160590) (lf 1035951066443415636) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7584194661) (lf 6493974566855176880140) (lf 7584194661) (lf 7584194661))) (node (node (lf 95667109314694) (lf 138547391594503) (lf 999917877283455038) (lf 95667109314694)) (node (lf 134702859493557) (lf 1116988373153251374) (lf 134702859493557) (lf 134702859493557)) (node (lf 8191327264458147414166) (lf 9298276025712291807322) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13651122103079349665842) (lf 7674674275065304383502) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 10805780631) (lf 1008918475643289676) (lf 10805780631) (lf 10805780631)) (node (lf 2072765) (lf 9298122882434240004148) (lf 2072765) (lf 2072765)) (node (lf 123160269373654) (lf 124804905730068) (lf 123160269373654) (lf 123160269373654)) (node (lf 136904835801273) (lf 101165002326036) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1368103) (lf 139646433132551) (lf 1368103) (lf 1368103)) (node (lf 5973286983) (lf 9371981929517390020684) (lf 5973286983) (lf 5973286983)) (node (lf 131407143297191) (lf 1044959919260631078) (lf 131407143297191) (lf 131407143297191)) (node (lf 3309861) (lf 972874286870757424) (lf 3309861) (lf 3309861)))) (node (node (node (lf 204805) (lf 3359079) (lf 127554355527716) (lf 204805)) (node (lf 105015105872015) (lf 1135039055815114757) (lf 105015105872015) (lf 105015105872015)) (node (lf 132506252353741) (lf 1144046255204073556) (lf 132506252353741) (lf 132506252353741)) (node (lf 1957999) (lf 14765096972) (lf 1957999) (lf 1957999))) (node (node (lf 10805715085) (lf 1080959575597105157) (lf 114362363281476) (lf 10805715085)) (node (lf 12819308695) (lf 9371927869829187059758) (lf 12819308695) (lf 12819308695)) (node (lf 103971162662587912732344344) (lf 9372063005305799114848) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 9224480056518695862450) (lf 999907978457432078) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 4093911061) (lf 117653516173317) (lf 4093911061) (lf 4093911061)) (node (lf 12819243169) (lf 8855473082258443518004) (lf 12819243169) (lf 12819243169)) (node (lf 123710025179345) (lf 16845537300) (lf 123710025179345) (lf 123710025179345)) (node (lf 139104664395965) (lf 114359142055956) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 7046766631) (lf 1135024762163740677) (lf 7046766631) (lf 7046766631)) (node (lf 15638077641) (lf 1008923970718318670) (lf 15638077641) (lf 15638077641)) (node (lf 66528037642313) (lf 1022425979815510078) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178809) (lf 122058542628926) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1253521) (lf 3506545) (lf 999903582692556848) (lf 1253521)) (node (lf 11879702697) (lf 1144052852273938439) (lf 11879702697) (lf 11879702697)) (node (lf 14698602707) (lf 8855464093750886432854) (lf 14698602707) (lf 14698602707)) (node (lf 17114718383) (lf 999881590177972238) (lf 17114718383) (lf 17114718383))) (node (node (lf 14161240211) (lf 963869282075574277) (lf 14899871824) (lf 14161240211)) (node (lf 1107989973884518550) (lf 9298239972726016966702) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1794139) (lf 9372063008604333998182) (lf 1794139) (lf 1794139)) (node (lf 16980549813) (lf 990874391325884436) (lf 16980549813) (lf 16980549813))) (node (node (lf 157234323701774) (lf 138547391594574) (lf 157234323701774) (lf 157234323701774)) (node (lf 14161600707) (lf 1144026463994495052) (lf 14161600707) (lf 14161600707)) (node (lf 1892579) (lf 124809066528856) (lf 1892579) (lf 1892579)) (node (lf 1148555360443678910) (lf 10335993878) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 15637881001) (lf 1117012562409111557) (lf 15637881001) (lf 15637881001)) (node (lf 1679437) (lf 1135030259721961550) (lf 1679437) (lf 1679437)) (node (lf 9150666052579048063176) (lf 124809335472216) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3211591) (lf 6493992592248802672672) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204359) (lf 3490133) (lf 104464342564896) (lf 1204359)) (node (lf 12684927117) (lf 1080989262411497477) (lf 12684927117) (lf 12684927117)) (node (lf 8707854109071898132676) (lf 1080981565829988436) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941707) (lf 81373255860236) (lf 1941707) (lf 1941707))) (node (node (lf 9887797105876965343236) (lf 3539325) (lf 107764756545596) (lf 9887797105876965343236)) (node (lf 31339638579237) (lf 981880382318821422) (lf 31339638579237) (lf 31339638579237)) (node (lf 12618104419007622332438) (lf 8486529214475047567450) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1085498367650955440) (lf 7674584203072756809742) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1253401) (lf 112155421147141) (lf 1253401) (lf 1253401)) (node (lf 1414164371881738282) (lf 963869282075836468) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 139103053766861) (lf 15234859020) (lf 139103053766861) (lf 139103053766861)) (node (lf 2039929) (lf 8560009907512451268628) (lf 2039929) (lf 2039929))) (node (node (lf 1351717) (lf 131950321729620) (lf 1351717) (lf 1351717)) (node (lf 98530627489893313900199942) (lf 9150566957436944203852) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003074083391570215076) (lf 1022413883442593828) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375389) (lf 846764701211131936) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1220741) (lf 3375457) (lf 127554087092256) (lf 1220741)) (node (lf 25841409253391) (lf 1080990363332509798) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843434573) (lf 1144037459110920276) (lf 62127843434573) (lf 62127843434573)) (node (lf 7315693645) (lf 87970325725196) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288473615) (lf 95662746484741) (lf 1044957172092174398) (lf 3288473615)) (node (lf 134702859460773) (lf 8265105211006091182126) (lf 134702859460773) (lf 134702859460773)) (node (lf 9076798001593970114710) (lf 8855464099248444571744) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007251) (lf 8560136005003482988558) (lf 2007251) (lf 2007251))) (node (node (lf 12416393365) (lf 1035940073407561804) (lf 12416393365) (lf 12416393365)) (node (lf 8523341871) (lf 9298140896832749518900) (lf 8523341871) (lf 8523341871)) (node (lf 139652943790294) (lf 1022418280415428628) (lf 139652943790294) (lf 139652943790294)) (node (lf 9187586568371679461560) (lf 8560136008302017871892) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10847144907794660253702) (lf 1008923973335646294) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 7047028805) (lf 9298276018015710412876) (lf 7047028805) (lf 7047028805)) (node (lf 9076870067985174806694) (lf 124809335144496) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440943) (lf 120958628347960) (lf 3440943) (lf 3440943)))) (node (node (node (lf 335889) (lf 3342697) (lf 96768163708966) (lf 335889)) (node (lf 8781442908838841073806) (lf 1144046255673950320) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 132506252353681) (lf 8412697199984778100822) (lf 132506252353681) (lf 132506252353681)) (node (lf 7584210991) (lf 6124985643284297842702) (lf 7584210991) (lf 7584210991))) (node (node (lf 14027071633) (lf 1135002771930857477) (lf 14765555780) (lf 14027071633)) (node (lf 16577405079) (lf 9150593962542034059310) (lf 16577405079) (lf 16577405079)) (node (lf 136904298930391) (lf 9298194966416557129828) (lf 136904298930391) (lf 136904298930391)) (node (lf 8121131093) (lf 114358739402766) (lf 8121131093) (lf 8121131093))) (node (node (lf 156134677938196) (lf 123154362794062) (lf 156134677938196) (lf 156134677938196)) (node (lf 12416589985) (lf 9298239976024551850036) (lf 12416589985) (lf 12416589985)) (node (lf 123709890961569) (lf 124809334931478) (lf 123709890961569) (lf 123709890961569)) (node (lf 1139548160517701820) (lf 14765162516) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 3825606697) (lf 1144031961552699397) (lf 3825606697) (lf 3825606697)) (node (lf 5302231115) (lf 1135024762163740750) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803303) (lf 16845881406) (lf 136905372803303) (lf 136905372803303)) (node (lf 3309881) (lf 13154598980) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1646745) (lf 3539315) (lf 14765391920) (lf 1646745)) (node (lf 16174686377) (lf 8264952088618760306734) (lf 16174686377) (lf 16174686377)) (node (lf 14698569875) (lf 8855473100950141190230) (lf 14698569875) (lf 14698569875)) (node (lf 62129722695761) (lf 828747003361427470) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5704425491) (lf 1026919677798285317) (lf 14899937368) (lf 5704425491)) (node (lf 11511308765289616048152) (lf 9372080992216517935150) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 190221619183690) (lf 9372081028500401651824) (lf 190221619183690) (lf 190221619183690)) (node (lf 8523817079) (lf 792718206745051156) (lf 8523817079) (lf 8523817079))) (node (node (lf 794657) (lf 139646433083399) (lf 794657) (lf 794657)) (node (lf 55531042021443) (lf 1026932871938080844) (lf 55531042021443) (lf 55531042021443)) (node (lf 59930430971941) (lf 1261667) (lf 59930430971941) (lf 59930430971941)) (node (lf 3195139) (lf 990879889018322966) (lf 3195139) (lf 3195139))) (node (node (lf 352267) (lf 1144034160575987717) (lf 352267) (lf 352267)) (node (lf 12249124497688531386436) (lf 1135032458745249870) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9150666052579047833768) (lf 15235530972) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3375437) (lf 90170691190816) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 548869) (lf 3359055) (lf 96767761055776) (lf 548869)) (node (lf 11745452171) (lf 1035951066443415557) (lf 11745452171) (lf 11745452171)) (node (lf 121510062301387) (lf 1144040757645852750) (lf 121510062301387) (lf 121510062301387)) (node (lf 892971) (lf 1859806) (lf 892971) (lf 892971))) (node (node (lf 11476770955) (lf 3449251) (lf 104465953177656) (lf 11476770955)) (node (lf 16174686353) (lf 918829986730311726) (lf 16174686353) (lf 16174686353)) (node (lf 12544182333624451366932) (lf 9298239994716249522262) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 13577312605488510795824) (lf 972862191437545486) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 83572884127876) (lf 1080962875541815348) (lf 83572884127876) (lf 83572884127876)) (node (lf 1515689) (lf 8265060178308352278580) (lf 1515689) (lf 1515689)) (node (lf 121510733439131) (lf 124804905664524) (lf 121510733439131) (lf 121510733439131)) (node (lf 7986798679) (lf 972862191840198676) (lf 7986798679) (lf 7986798679))) (node (node (lf 15100813465) (lf 119855693643860) (lf 15100813465) (lf 15100813465)) (node (lf 97926681079912863791333380) (lf 1144026463994544204) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678058756990325784612) (lf 1022413883174158368) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3178761) (lf 990896381692985366) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597579) (lf 3490135) (lf 999907979665391648) (lf 1597579)) (node (lf 1062952877965000868) (lf 1117018060839911524) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 8707854109071898083468) (lf 1026940568519524436) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958059) (lf 792718206208180236) (lf 1958059) (lf 1958059))) (node (node (lf 1171471) (lf 3473791) (lf 127555966140476) (lf 1171471)) (node (lf 93091568025198314593337380) (lf 1135002771931119662) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122610110881943) (lf 8855473103149164445786) (lf 122610110881943) (lf 122610110881943)) (node (lf 958515) (lf 8560036925811680657422) (lf 958515) (lf 958515))) (node (node (lf 2214797333) (lf 112155823800327) (lf 2214797333) (lf 2214797333)) (node (lf 1548349) (lf 1116991671688134708) (lf 1548349) (lf 1548349)) (node (lf 1135030266232520908) (lf 1022425976594284558) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 13872496543863466033208) (lf 6789149498030877360148) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 15369281699) (lf 136348502523988) (lf 15369281699) (lf 15369281699)) (node (lf 1035937878814244998) (lf 9298167931624653324364) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 108202919607636519910162470) (lf 124809335046180) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3359007) (lf 122056529362976) (lf 3359007) (lf 3359007)))) (node (node (node (lf 319495) (lf 3514795) (lf 8560081973902582349860) (lf 319495)) (node (lf 91277957943849737030778894) (lf 1135033558861054054) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62128917192781) (lf 1144039658134208596) (lf 62128917192781) (lf 62128917192781)) (node (lf 1974509) (lf 103363488743436) (lf 1974509) (lf 1974509))) (node (node (lf 3288604689) (lf 963865986829303854) (lf 990900782826569796) (lf 3288604689)) (node (lf 9002839869819446395028) (lf 9371909855430677545006) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526963769431) (lf 9150621011627589025888) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023603) (lf 999903580410855438) (lf 2023603) (lf 2023603))) (node (node (lf 7969822190145161576596) (lf 1135019264605519877) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 17114325167) (lf 9150593965840568942644) (lf 17114325167) (lf 17114325167)) (node (lf 193520556769312) (lf 1022431474555158548) (lf 193520556769312) (lf 193520556769312)) (node (lf 2056411) (lf 7969876226739257507860) (lf 2056411) (lf 2056411))) (node (node (lf 15503515811) (lf 1035945570965700694) (lf 15503515811) (lf 15503515811)) (node (lf 14027399367) (lf 123151745450062) (lf 14027399367) (lf 14027399367)) (node (lf 62129454243913) (lf 1022435875017654328) (lf 62129454243913) (lf 62129454243913)) (node (lf 3260721) (lf 972880883940524092) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1253511) (lf 3539307) (lf 8560172046994641551398) (lf 1253511)) (node (lf 62125695688745) (lf 1135043454599921784) (lf 62125695688745) (lf 62125695688745)) (node (lf 1080987069898621072) (lf 8412724221582542372950) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 8523735087) (lf 8559955861018387841038) (lf 8523735087) (lf 8523735087))) (node (node (lf 10403094675) (lf 1144009971319816199) (lf 118760544075846) (lf 10403094675)) (node (lf 16577454231) (lf 9150611976940543574062) (lf 16577454231) (lf 16577454231)) (node (lf 136904298930329) (lf 9298276031209849946212) (lf 136904298930329) (lf 136904298930329)) (node (lf 7852564565) (lf 14765113358) (lf 7852564565) (lf 7852564565))) (node (node (lf 4228128791) (lf 126452763508814) (lf 4228128791) (lf 4228128791)) (node (lf 104465954111648) (lf 112155823816780) (lf 104465954111648) (lf 104465954111648)) (node (lf 1013431976714764448) (lf 124805576867876) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 210015244697662) (lf 828747003898298390) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 12416524455) (lf 1026940570734198874) (lf 12416524455) (lf 12416524455)) (node (lf 6107521091) (lf 1117012562409111630) (lf 6107521091) (lf 6107521091)) (node (lf 136905372803301) (lf 1044959921408114758) (lf 136905372803301) (lf 136905372803301)) (node (lf 3506491) (lf 13959905360) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 548883) (lf 3244369) (lf 8560118000500578123808) (lf 548883)) (node (lf 11476967565) (lf 1144037459110920197) (lf 11476967565) (lf 11476967565)) (node (lf 121510062301381) (lf 1135043453861691470) (lf 121510062301381) (lf 121510062301381)) (node (lf 811083) (lf 999877191997177868) (lf 811083) (lf 811083))) (node (node (lf 13624270987) (lf 3219847) (lf 14899675192) (lf 13624270987)) (node (lf 417811) (lf 8265060175009817395246) (lf 417811) (lf 417811)) (node (lf 12544308436063486509076) (lf 9372081014206750490710) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 132507057856721) (lf 10335928334) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1237015) (lf 1135006070465789957) (lf 1237015) (lf 1237015)) (node (lf 16711622809) (lf 9298077846437966217268) (lf 16711622809) (lf 16711622809)) (node (lf 9224371956933029675210) (lf 1022420478901846028) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2040055) (lf 6051252713483388846100) (lf 2040055) (lf 2040055))) (node (node (lf 2885984291) (lf 123154362794068) (lf 2885984291) (lf 2885984291)) (node (lf 8412634141899923931268) (lf 8486466156383682871372) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 134705812644005) (lf 1022431475360464928) (lf 134705812644005) (lf 134705812644005)) (node (lf 3293449) (lf 990906277297782806) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 114359947362336) (lf 7158066364012550996100)) (node (lf 1062952877964951692) (lf 1135032458745249799) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 100949364581849158054887438) (lf 1135026961187029076) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1663147) (lf 120956614967308) (lf 1663147) (lf 1663147))) (node (node (lf 783705509597364358) (lf 9060335621) (lf 999907981678657598) (lf 783705509597364358)) (node (lf 101716973740197) (lf 1008901980485746734) (lf 101716973740197) (lf 101716973740197)) (node (lf 122609976533143) (lf 9150666044325327929434) (lf 122609976533143) (lf 122609976533143)) (node (lf 811091) (lf 8560081961807954444302) (lf 811091) (lf 811091))) (node (node (lf 5972959257) (lf 963882479503720524) (lf 5972959257) (lf 5972959257)) (node (lf 8389107765) (lf 8265105214304626065460) (lf 8389107765) (lf 8389107765)) (node (lf 140202833862875) (lf 15234875406) (lf 140202833862875) (lf 140202833862875)) (node (lf 136905641238745) (lf 96766955749396) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 125906229469349) (lf 138547525812308) (lf 125906229469349) (lf 125906229469349)) (node (lf 1646665) (lf 8855473095452583051340) (lf 1646665) (lf 1646665)) (node (lf 131407277777063) (lf 1022418281623388198) (lf 131407277777063) (lf 131407277777063)) (node (lf 3178789) (lf 828753601236500518) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1368199) (lf 3457381) (lf 8560181053094384680996) (lf 1368199)) (node (lf 131403519221927) (lf 1144040758115811430) (lf 131403519221927) (lf 131403519221927)) (node (lf 101553901350691461164236816) (lf 1144040757645852756) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16980484301) (lf 8560172032700990390284) (lf 16980484301) (lf 16980484301))) (node (node (lf 10805715087) (lf 1026916381478387758) (lf 990906280384790596) (lf 10805715087)) (node (lf 12416606375) (lf 8855419035764380090414) (lf 12416606375) (lf 12416606375)) (node (lf 66526426865737) (lf 9298240000213807661152) (lf 66526426865737) (lf 66526426865737)) (node (lf 1859795) (lf 999906878945787918) (lf 1859795) (lf 1859795))) (node (node (lf 14631002250) (lf 5637783557) (lf 14631002250) (lf 14631002250)) (node (lf 12819341473) (lf 8855464075059188760628) (lf 12819341473) (lf 12819341473)) (node (lf 123710025212121) (lf 124809469132820) (lf 123710025212121) (lf 123710025212121)) (node (lf 208915598835772) (lf 107762072190996) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 2751782949) (lf 1080981567373705302) (lf 2751782949) (lf 2751782949)) (node (lf 14564270277) (lf 138546787287118) (lf 14564270277) (lf 14564270277)) (node (lf 62129454227529) (lf 124809335242812) (lf 62129454227529) (lf 62129454227529)) (node (lf 3424565) (lf 936853186433122366) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1253509) (lf 3441009) (lf 8560118009296671146032) (lf 1253509)) (node (lf 1369155862660448272) (lf 1144050653854679160) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 6107603027) (lf 9298167937122211463254) (lf 6107603027) (lf 6107603027)) (node (lf 16175194287) (lf 6124994650483552600078) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013723795) (lf 98961684070405) (lf 8560262142076933308496) (lf 12013723795)) (node (lf 1107989974287270038) (lf 9298194936729743179822) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1117012018962432152) (lf 9298240003512342544486) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16712114405) (lf 5903633724897170210836) (lf 16712114405) (lf 16712114405))) (node (node (lf 157234323783702) (lf 131950455947342) (lf 157234323783702) (lf 157234323783702)) (node (lf 13356277955) (lf 1080976068271784012) (lf 13356277955) (lf 13356277955)) (node (lf 827491) (lf 124807858569286) (lf 827491) (lf 827491)) (node (lf 140204310257855) (lf 972862191974416406) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 15637749925) (lf 1035947770123173978) (lf 15637749925) (lf 15637749925)) (node (lf 14698504387) (lf 1035951066443415630) (lf 14698504387) (lf 14698504387)) (node (lf 136904835899561) (lf 124809469624400) (lf 136904835899561) (lf 136904835899561)) (node (lf 3195205) (lf 1802394) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 103364830920736) (lf 1335429)) (node (lf 12685025421) (lf 1035953265466703877) (lf 12685025421) (lf 12685025421)) (node (lf 130306960629957) (lf 1008923970718318676) (lf 130306960629957) (lf 130306960629957)) (node (lf 1958125) (lf 7231790286609372577804) (lf 1958125) (lf 1958125))) (node (node (lf 1155085) (lf 3441021) (lf 7969876248729490063420) (lf 1155085)) (node (lf 1466531) (lf 9371864819434403758126) (lf 1466531) (lf 1466531)) (node (lf 12618104419557713788998) (lf 9150593986731289870426) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1085498367919587504) (lf 999887087736193038) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14429659287) (lf 1144013270325116980) (lf 14429659287) (lf 14429659287)) (node (lf 16711622825) (lf 1116991671688085556) (lf 16711622825) (lf 16711622825)) (node (lf 9224371956382669815962) (lf 124809334849548) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16577781975) (lf 7969714097152671875092) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013838499) (lf 126450682986501) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 9371909871923351961676) (lf 1630279) (lf 1630279)) (node (lf 9003074085041039229092) (lf 1044959918857977888) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3277079) (lf 747685509408800800) (lf 3277079) (lf 3277079)))) (node (node (node (lf 303109) (lf 3490139) (lf 122060555943968) (lf 303109)) (node (lf 34637904994343) (lf 1144039658134208519) (lf 34637904994343) (lf 34637904994343)) (node (lf 1712209) (lf 1080987063388209236) (lf 1712209) (lf 1712209)) (node (lf 8389533805) (lf 7674566187574735667212) (lf 8389533805) (lf 8389533805))) (node (node (lf 1187857) (lf 139647037456389) (lf 118760007204926) (lf 1187857)) (node (lf 101716973625493) (lf 1135002771931168814) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061571222) (lf 9372063002007264231514) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023669) (lf 8560117990604973473806) (lf 2023669) (lf 2023669))) (node (node (lf 12416393367) (lf 1008918475777507404) (lf 12416393367) (lf 12416393367)) (node (lf 16980091061) (lf 8265123228703135580212) (lf 16980091061) (lf 16980091061)) (node (lf 1144037465621479638) (lf 1022405086275698708) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 1121531563521933528) (lf 7969840197942238478356) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 56628003282983) (lf 139647037456468) (lf 56628003282983) (lf 56628003282983)) (node (lf 7047028807) (lf 9150666036628746534988) (lf 7047028807) (lf 7047028807)) (node (lf 135805189808295) (lf 15235072038) (lf 135805189808295) (lf 135805189808295)) (node (lf 3162407) (lf 1044931880908816432) (lf 3162407) (lf 3162407)))) (node (node (node (lf 335877) (lf 3408231) (lf 6789194543922755797030) (lf 335877)) (node (lf 131404458745999) (lf 1135039056419192944) (lf 131404458745999) (lf 131404458745999)) (node (lf 123709085556881) (lf 1135043453861691476) (lf 123709085556881) (lf 123709085556881)) (node (lf 7584211047) (lf 14899314700) (lf 7584211047) (lf 7584211047))) (node (node (lf 11879456909) (lf 1080959577006932014) (lf 8560262135479863541828) (lf 11879456909)) (node (lf 16577454265) (lf 8412724199592309817390) (lf 16577454265) (lf 16577454265)) (node (lf 103972048137830297584074776) (lf 9372081019704308629600) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2007157) (lf 108861181181966) (lf 2007157) (lf 2007157))) (node (node (lf 4093911053) (lf 117656804573262) (lf 4093911053) (lf 4093911053)) (node (lf 12685090993) (lf 9150620987438333214772) (lf 12685090993) (lf 12685090993)) (node (lf 123710025179297) (lf 124804905746454) (lf 123710025179297) (lf 123710025179297)) (node (lf 1139548161054703836) (lf 8560262109091584475156) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 3288670245) (lf 1135024762768031830) (lf 3288670245) (lf 3288670245)) (node (lf 15638143177) (lf 1035945568885194830) (lf 15638143177) (lf 15638143177)) (node (lf 108807751456828358694338600) (lf 972881979761164350) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3211577) (lf 1044939577490210878) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1384593) (lf 3359091) (lf 104465416306736) (lf 1384593)) (node (lf 11879702673) (lf 1144052852877934716) (lf 11879702673) (lf 11879702673)) (node (lf 14430134467) (lf 9150611998930776129622) (lf 14430134467) (lf 14430134467)) (node (lf 1144046262788341934) (lf 82472901722126) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 7748434236364146507923) (lf 963869285229969460) (lf 127557308317776) (lf 7748434236364146507923)) (node (lf 1515577) (lf 9372026949020989390894) (lf 1515577) (lf 1515577)) (node (lf 190221619183690) (lf 9372081023002843512934) (lf 190221619183690) (lf 190221619183690)) (node (lf 16443547829) (lf 82473304375316) (lf 16443547829) (lf 16443547829))) (node (node (lf 1318945) (lf 138547525812302) (lf 1318945) (lf 1318945)) (node (lf 8338874188302428700867) (lf 963882476215369804) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859779) (lf 15235514522) (lf 1859779) (lf 1859779)) (node (lf 1148555360443547838) (lf 6789122477532624715798) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1400875) (lf 1135026961187028997) (lf 1400875) (lf 1400875)) (node (lf 44535388921925) (lf 1144037459110920270) (lf 44535388921925) (lf 44535388921925)) (node (lf 9150666052579048063144) (lf 124809469689944) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3260743) (lf 6789140497428692369440) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1335431) (lf 3359063) (lf 990899680899006496) (lf 1335431)) (node (lf 15906349221) (lf 1080989263820882020) (lf 15906349221) (lf 15906349221)) (node (lf 8117504253868195217548) (lf 1117010363385823316) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941675) (lf 990874390789013516) (lf 1941675) (lf 1941675))) (node (node (lf 9731940491) (lf 3359103) (lf 114361826410556) (lf 9731940491)) (node (lf 33538930286629) (lf 1026916379263615022) (lf 33538930286629) (lf 33538930286629)) (node (lf 122610110882003) (lf 8855464095949909688410) (lf 122610110882003) (lf 122610110882003)) (node (lf 1085497268139327664) (lf 8560027918612425900046) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1677910037) (lf 112159112151116) (lf 1677910037) (lf 1677910037)) (node (lf 172627486801970) (lf 981883680853753908) (lf 172627486801970) (lf 172627486801970)) (node (lf 139103322218701) (lf 1022398488803180558) (lf 139103322218701) (lf 139103322218701)) (node (lf 66528440164409) (lf 87970862596116) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 55528894308389) (lf 131950455947348) (lf 55528894308389) (lf 55528894308389)) (node (lf 98531217821732469624815622) (lf 9371927886321861476428) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 1022418281489170468) (lf 1892455) (lf 1892455)) (node (lf 3391773) (lf 855771900465889312) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1351813) (lf 3408225) (lf 7674593222366639472676) (lf 1351813)) (node (lf 34637770711055) (lf 1080990363466727526) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535523155985) (lf 1035953265466703956) (lf 44535523155985) (lf 44535523155985)) (node (lf 8389501005) (lf 7674638245168773726220) (lf 8389501005) (lf 8389501005))) (node (node (lf 5435957263) (lf 95666437734446) (lf 14899724350) (lf 5435957263)) (node (lf 134702322458773) (lf 8412679163596036030510) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777753) (lf 9150612004428334268512) (lf 1777753) (lf 1777753)) (node (lf 2007219) (lf 103363622961166) (lf 2007219) (lf 2007219))) (node (node (lf 14563877013) (lf 1035940073541779532) (lf 14563877013) (lf 14563877013)) (node (lf 1040447) (lf 9371927873127721943092) (lf 1040447) (lf 1040447)) (node (lf 1843297) (lf 1022420479438716948) (lf 1843297) (lf 1843297)) (node (lf 1121531562716496056) (lf 103364025614356) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 11745435815) (lf 1026938369496236037) (lf 11745435815) (lf 11745435815)) (node (lf 5973352521) (lf 9372062994310682837068) (lf 5973352521) (lf 5973352521)) (node (lf 1908841) (lf 1044959919931719728) (lf 1908841) (lf 1908841)) (node (lf 3457327) (lf 12349292600) (lf 3457327) (lf 3457327)))) (node (node (node (lf 598033) (lf 3359083) (lf 8560118003799113007142) (lf 598033)) (node (lf 8781505959783715651726) (lf 1144046255204073479) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1080987069898653896) (lf 8486484176279750525014) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 8523735143) (lf 6493920524759159963662) (lf 8523735143) (lf 8523735143))) (node (node (lf 14027202705) (lf 1135002772535476270) (lf 14899773508) (lf 14027202705)) (node (lf 12819259559) (lf 9298167915131978907694) (lf 12819259559) (lf 12819259559)) (node (lf 123709622509721) (lf 9371981942711529554020) (lf 123709622509721) (lf 123709622509721)) (node (lf 8121131061) (lf 990910674807488526) (lf 8121131061) (lf 8121131061))) (node (node (lf 156134677938188) (lf 125351037091845) (lf 156134677938188) (lf 156134677938188)) (node (lf 855787295642878112) (lf 9372026952319524274228) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 123709890896033) (lf 124809469149206) (lf 123709890896033) (lf 123709890896033)) (node (lf 9335178535360133824700) (lf 14899380244) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 7046832169) (lf 1144031961552699399) (lf 7046832169) (lf 7046832169)) (node (lf 6107537483) (lf 1144031961552699470) (lf 6107537483) (lf 6107537483)) (node (lf 132506789404873) (lf 15235317828) (lf 132506789404873) (lf 132506789404873)) (node (lf 3359035) (lf 972886381498662982) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1646761) (lf 3252619) (lf 14899609648) (lf 1646761)) (node (lf 1450129) (lf 8855247898978539700270) (lf 1450129) (lf 1450129)) (node (lf 981902380672499858) (lf 9150621006130030886998) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 62129722499121) (lf 846761401870942222) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3556974613) (lf 1026919680013271092) (lf 127557845188696) (lf 3556974613)) (node (lf 1405189058262794264) (lf 918833285265195060) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 190221619183690) (lf 9372081032898448162936) (lf 190221619183690) (lf 190221619183690)) (node (lf 8121147495) (lf 828747003764080660) (lf 8121147495) (lf 8121147495))) (node (node (lf 6509830169) (lf 139647037456462) (lf 6509830169) (lf 6509830169)) (node (lf 55530505183301) (lf 1035940071327039564) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731139018789) (lf 1859738) (lf 57731139018789) (lf 57731139018789)) (node (lf 3416479) (lf 999887088273063958) (lf 3416479) (lf 3416479))) (node (node (lf 1433771) (lf 1144034161046044762) (lf 1433771) (lf 1433771)) (node (lf 12248998395249496195084) (lf 1144039658134208590) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 9150666052578913616040) (lf 127558584336488) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3391821) (lf 6789194540624220913696) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 286727) (lf 3408207) (lf 7305739403486046912544) (lf 286727)) (node (lf 12685025451) (lf 1035951068658057312) (lf 12685025451) (lf 12685025451)) (node (lf 114912724082829) (lf 1117024657037197390) (lf 114912724082829) (lf 114912724082829)) (node (lf 909411) (lf 2056414) (lf 909411) (lf 909411))) (node (node (lf 13624254603) (lf 3473785) (lf 107764488110136) (lf 13624254603)) (node (lf 1466419) (lf 918829987132964910) (lf 1466419) (lf 1466419)) (node (lf 12544308436063486623764) (lf 9372026971011221946454) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 13577312605488242360368) (lf 120956614983694) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 810731505810817156) (lf 1116991672560844852) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1515673) (lf 8412634130898297126964) (lf 1515673) (lf 1515673)) (node (lf 121510733373595) (lf 1022405085738827788) (lf 121510733373595) (lf 121510733373595)) (node (lf 17114800375) (lf 120956615032852) (lf 17114800375) (lf 17114800375))) (node (node (lf 15100813457) (lf 119855827861588) (lf 15100813457) (lf 15100813457)) (node (lf 125907840311491) (lf 8043744298613848326220) (lf 125907840311491) (lf 125907840311491)) (node (lf 107598678076771388835266596) (lf 1022418281220735008) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211529) (lf 999903580947726358) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335443) (lf 3178841) (lf 108862389141536) (lf 1335443)) (node (lf 1062946280492531852) (lf 1117018059967332359) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 44535523139655) (lf 1035947767908483156) (lf 44535523139655) (lf 44535523139655)) (node (lf 1859787) (lf 828747003227209740) (lf 1859787) (lf 1859787))) (node (node (lf 3154255887) (lf 3506559) (lf 999906882167013438) (lf 3154255887)) (node (lf 93091568025198314593337364) (lf 1144009971320078382) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441649815) (lf 9150621008329054142554) (lf 119311441649815) (lf 119311441649815)) (node (lf 974947) (lf 91268994875406) (lf 974947) (lf 974947))) (node (node (lf 3825410069) (lf 963882476215304197) (lf 3825410069) (lf 3825410069)) (node (lf 499765) (lf 1135006070466052148) (lf 499765) (lf 499765)) (node (lf 138553297944780) (lf 1022431474152505358) (lf 138553297944780) (lf 138553297944780)) (node (lf 113643491687329514818043960) (lf 7010510426915794632724) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 125906229436579) (lf 138546787287045) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486466154191170060422) (lf 9371954907919625748556) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108203214755541699262988326) (lf 1044959919126413348) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3408159) (lf 10738679840) (lf 3408159) (lf 3408159)))) (node (node (node (lf 581639) (lf 3375461) (lf 96768029491236) (lf 581639)) (node (lf 97318524510375) (lf 1135033558256893959) (lf 97318524510375) (lf 97318524510375)) (node (lf 62128917192777) (lf 1080990361923141716) (lf 62128917192777) (lf 62128917192777)) (node (lf 16980484325) (lf 990896381021896716) (lf 16980484325) (lf 16980484325))) (node (node (lf 5436088337) (lf 981880382318559237) (lf 999907982081310788) (lf 5436088337)) (node (lf 9002857884217955877012) (lf 8265123225404600696878) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526426882121) (lf 9298194964217533874272) (lf 66526426882121) (lf 66526426882121)) (node (lf 2056419) (lf 8560145012202737745934) (lf 2056419) (lf 2056419))) (node (node (lf 10403070090) (lf 1135019265209892940) (lf 10403070090) (lf 10403070090)) (node (lf 17114325167) (lf 9298167918430513791028) (lf 17114325167) (lf 17114325167)) (node (lf 193520556703776) (lf 1022435872601735188) (lf 193520556703776) (lf 193520556703776)) (node (lf 2072701) (lf 990899680093700116) (lf 2072701) (lf 2072701))) (node (node (lf 15503581351) (lf 1035945571099918422) (lf 15503581351) (lf 15503581351)) (node (lf 14564270279) (lf 126450682986574) (lf 14564270279) (lf 14564270279)) (node (lf 66527500755017) (lf 1044959920468590648) (lf 66527500755017) (lf 66527500755017)) (node (lf 3309873) (lf 120958896783420) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1384583) (lf 3285391) (lf 118758396592166) (lf 1384583)) (node (lf 62125695688721) (lf 1144050653250650117) (lf 62125695688721) (lf 62125695688721)) (node (lf 8855446076609772716176) (lf 8486511197877514797142) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 7449731119) (lf 81373390077966) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013707411) (lf 1144009971924451374) (lf 14765572166) (lf 12013707411)) (node (lf 16577257623) (lf 9298185929530488422446) (lf 16577257623) (lf 16577257623)) (node (lf 1117015867454570696) (lf 9372063007504822370404) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 7852564533) (lf 14899331086) (lf 7852564533) (lf 7852564533))) (node (node (lf 4228128783) (lf 126452897726542) (lf 4228128783) (lf 4228128783)) (node (lf 103366442483872) (lf 963882476215320652) (lf 103366442483872) (lf 103366442483872)) (node (lf 1013431976714698912) (lf 124806382174256) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 210015244632126) (lf 846761402407813142) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 15637749927) (lf 1026940570868416602) (lf 15637749927) (lf 15637749927)) (node (lf 13758980291) (lf 1135026961187029070) (lf 13758980291) (lf 13758980291)) (node (lf 132506789388489) (lf 15235334214) (lf 132506789388489) (lf 132506789388489)) (node (lf 3522875) (lf 122060287459416) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260753) (lf 101165807632416) (lf 77978150488493595035746308)) (node (lf 12684976269) (lf 1144037459580928096) (lf 12684976269) (lf 12684976269)) (node (lf 114912724033677) (lf 1144050653250650190) (lf 114912724033677) (lf 114912724033677)) (node (lf 811051) (lf 78074720927756) (lf 811051) (lf 811051))) (node (node (lf 11476885643) (lf 3375485) (lf 7305766440476973973564) (lf 11476885643)) (node (lf 1482931) (lf 8855355985369596788782) (lf 1482931) (lf 1482931)) (node (lf 1761367) (lf 8412724223781565628506) (lf 1761367) (lf 1761367)) (node (lf 132507057660081) (lf 6493974567954688507918) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5838675991) (lf 1135006071070359604) (lf 5838675991) (lf 5838675991)) (node (lf 12416622761) (lf 9371864822732938641460) (lf 12416622761) (lf 12416622761)) (node (lf 9224371956933029675162) (lf 1022425976460066828) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114783975) (lf 6789122476433113088020) (lf 17114783975) (lf 17114783975))) (node (node (lf 3422855203) (lf 125351037140997) (lf 3422855203) (lf 3422855203)) (node (lf 1026930679425286276) (lf 8855401037858544992332) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108474179749) (lf 1022435873407041568) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326217) (lf 999913476552523798) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1089541) (lf 3391835) (lf 990910676015448096) (lf 1089541)) (node (lf 1433647) (lf 1135032459483644004) (lf 1433647) (lf 1433647)) (node (lf 12322920481182758551566) (lf 1144034160575987796) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 9224444023323630321834) (lf 122056126595084) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 79174434898054) (lf 117656804573189) (lf 990906279982137406) (lf 79174434898054)) (node (lf 103916265447589) (lf 1026916379263664174) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804116066455) (lf 9298239996915272777818) (lf 135804116066455) (lf 135804116066455)) (node (lf 811059) (lf 96766553096206) (lf 811059) (lf 811059))) (node (node (lf 5973155865) (lf 981896877879017548) (lf 5973155865) (lf 5973155865)) (node (lf 1548469) (lf 8486466143189543338036) (lf 1548469) (lf 1548469)) (node (lf 140202833862871) (lf 16845488142) (lf 140202833862871) (lf 140202833862871)) (node (lf 136905641238713) (lf 7969822183543728963604) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 15369412773) (lf 139646433132549) (lf 15369412773) (lf 15369412773)) (node (lf 4899528773) (lf 9150621000632472748108) (lf 4899528773) (lf 4899528773)) (node (lf 135805324288199) (lf 1022424878693253158) (lf 135805324288199) (lf 135805324288199)) (node (lf 3195173) (lf 1044926383350677542) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1630343) (lf 3506533) (lf 14765293604) (lf 1630343)) (node (lf 105015240155279) (lf 1144040757645852679) (lf 105015240155279) (lf 105015240155279)) (node (lf 123709085556937) (lf 1117024657037197396) (lf 123709085556937) (lf 123709085556937)) (node (lf 2072813) (lf 999907978323214348) (lf 2072813) (lf 2072813))) (node (node (lf 11879456911) (lf 1035923578652311557) (lf 999913479639531588) (lf 11879456911)) (node (lf 12416606359) (lf 9150566940944269787182) (lf 12416606359) (lf 12416606359)) (node (lf 66526426865689) (lf 9372026976508780085344) (lf 66526426865689) (lf 66526426865689)) (node (lf 1859763) (lf 8560172033800502018062) (lf 1859763) (lf 1859763))) (node (node (lf 119857170497674) (lf 8926167118) (lf 119857170497674) (lf 119857170497674)) (node (lf 12819308721) (lf 9150611980239078457396) (lf 12819308721) (lf 12819308721)) (node (lf 123710025212113) (lf 1044959918052671508) (lf 123710025212113) (lf 123710025212113)) (node (lf 208915598770236) (lf 8560181044298291658772) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 3288670247) (lf 1117010363385823237) (lf 3288670247) (lf 3288670247)) (node (lf 15638012101) (lf 139646433132622) (lf 15638012101) (lf 15638012101)) (node (lf 66527500738633) (lf 1044959920737026108) (lf 66527500738633) (lf 66527500738633)) (node (lf 3506485) (lf 972881983452151870) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1384581) (lf 3457393) (lf 101166881374256) (lf 1384581)) (node (lf 1450159) (lf 1144052852273938437) (lf 1450159) (lf 1450159)) (node (lf 6107619411) (lf 9371954913417183887446) (lf 6107619411) (lf 6107619411)) (node (lf 17114718439) (lf 7305586271203111387150) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161207443) (lf 98964972666932) (lf 118761215164496) (lf 14161207443)) (node (lf 1107986675349635222) (lf 9371981913024715604014) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 9150593986187843141784) (lf 9372026979807314968678) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16712114357) (lf 6789077440436839301140) (lf 16712114357) (lf 16712114357))) (node (node (lf 157234323783694) (lf 136347495546885) (lf 157234323783694) (lf 157234323783694)) (node (lf 13624713411) (lf 1117004865827618892) (lf 13624713411) (lf 13624713411)) (node (lf 843875) (lf 114359544864848) (lf 843875) (lf 843875)) (node (lf 140203773386943) (lf 120956615049238) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12416589993) (lf 1080983764853276677) (lf 12416589993) (lf 12416589993)) (node (lf 14698504331) (lf 1080987063388209230) (lf 14698504331) (lf 14698504331)) (node (lf 136905372803273) (lf 1044959922079203408) (lf 136905372803273) (lf 136905372803273)) (node (lf 3342661) (lf 1818778) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597573) (lf 3424597) (lf 990896382364074016) (lf 1597573)) (node (lf 15906349233) (lf 1035953267547095140) (lf 15906349233) (lf 15906349233)) (node (lf 121509793800333) (lf 1026938369496236116) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941731) (lf 990873291277369356) (lf 1941731) (lf 1941731))) (node (node (lf 1140957195) (lf 3473789) (lf 999906882032795708) (lf 1140957195)) (node (lf 1466515) (lf 95663149400110) (lf 1466515) (lf 1466515)) (node (lf 12618104419557713788950) (lf 9298167939321234718810) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8892402629997261095088) (lf 87970459942926) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14429642899) (lf 1144013269854748679) (lf 14429642899) (lf 14429642899)) (node (lf 16711622809) (lf 1135006070466002996) (lf 16711622809) (lf 16711622809)) (node (lf 123709890977997) (lf 124809469067276) (lf 123709890977997) (lf 123709890977997)) (node (lf 2023655) (lf 990879888884105236) (lf 2023655) (lf 2023655))) (node (node (lf 11476983971) (lf 126452763508820) (lf 11476983971) (lf 11476983971)) (node (lf 56630151028807) (lf 8486484170782192386124) (lf 56630151028807) (lf 56630151028807)) (node (lf 8707908163813707907236) (lf 15235022880) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3293463) (lf 792721505682587680) (lf 3293463) (lf 3293463)))) (node (node (node (lf 565253) (lf 3539291) (lf 14765260832) (lf 565253)) (node (lf 26941189316623) (lf 1144039658738401380) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535523156041) (lf 1117015860944044116) (lf 44535523156041) (lf 44535523156041)) (node (lf 7584194637) (lf 990879888347234316) (lf 7584194637) (lf 7584194637))) (node (node (lf 1140973581) (lf 810743599364210734) (lf 1044956072580546622) (lf 1140973581)) (node (lf 134702591025317) (lf 1144009971320127534) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076770979996205891734) (lf 9372081016405773746266) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056437) (lf 101164599672846) (lf 2056437) (lf 2056437))) (node (node (lf 14563877015) (lf 1026932874152804428) (lf 14563877015) (lf 14563877015)) (node (lf 1564735) (lf 8855419039062914973748) (lf 1564735) (lf 1564735)) (node (lf 139653010940122) (lf 1022407285298987028) (lf 139653010940122) (lf 139653010940122)) (node (lf 1121531563521933496) (lf 990895282047123476) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10846892702916925472774) (lf 981902372551442437) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5436416069) (lf 9298239989218691383372) (lf 5436416069) (lf 5436416069)) (node (lf 9076870068535266394310) (lf 1022418282294476848) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3309863) (lf 11812421680) (lf 3309863) (lf 3309863)))) (node (node (node (lf 598021) (lf 3424615) (lf 990888686185218086) (lf 598021)) (node (lf 7010555477762724118670) (lf 1135039055815114759) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 132505178579089) (lf 1144050653250650196) (lf 132505178579089) (lf 132505178579089)) (node (lf 8523751535) (lf 127552744914956) (lf 8523751535) (lf 8523751535))) (node (node (lf 14026940557) (lf 1116988374025961518) (lf 118760409858116) (lf 14026940557)) (node (lf 12416508055) (lf 8486511175887282241582) (lf 12416508055) (lf 12416508055)) (node (lf 103972048137830297449857048) (lf 8855473108646722584676) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8389599349) (lf 990906276760911886) (lf 8389599349) (lf 8389599349))) (node (node (lf 4093812749) (lf 119852807864325) (lf 4093812749) (lf 4093812749)) (node (lf 12685090977) (lf 9298194940028278063156) (lf 12685090977) (lf 12685090977)) (node (lf 123710025113761) (lf 1022405086409916438) (lf 123710025113761) (lf 123710025113761)) (node (lf 1139548161054703804) (lf 118757188632596) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 3825541157) (lf 1135024762163740679) (lf 3825541157) (lf 3825541157)) (node (lf 8560262142083443769540) (lf 1080981565829988430) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789404901) (lf 1044959920871243838) (lf 132506789404901) (lf 132506789404901)) (node (lf 3227961) (lf 12751945790) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1646737) (lf 3424627) (lf 107763951239216) (lf 1646737)) (node (lf 16174686383) (lf 810743596075876398) (lf 16174686383) (lf 16174686383)) (node (lf 14430134419) (lf 9298185951520720978006) (lf 14430134419) (lf 14430134419)) (node (lf 1974385) (lf 720660612304338958) (lf 1974385) (lf 1974385))) (node (node (lf 1220629) (lf 981883683739484212) (lf 1044956074325377112) (lf 1220629)) (node (lf 66524279119897) (lf 9298276001523035996206) (lf 66524279119897) (lf 66524279119897)) (node (lf 23220412498) (lf 9298276037806919712880) (lf 23220412498) (lf 23220412498)) (node (lf 1135043461982748852) (lf 720660612706992148) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 270361) (lf 139646433083397) (lf 270361) (lf 270361)) (node (lf 1613893) (lf 981896874993287244) (lf 1613893) (lf 1613893)) (node (lf 1859747) (lf 16846143642) (lf 1859747) (lf 1859747)) (node (lf 9408965512754617893054) (lf 7305631311597431685142) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 385067) (lf 1135026961791287386) (lf 385067) (lf 385067)) (node (lf 44535388921869) (lf 1035953265466703950) (lf 44535388921869) (lf 44535388921869)) (node (lf 8855486620552901755048) (lf 1044959922616074328) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3293511) (lf 7305649331493499338784) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597575) (lf 3408215) (lf 999906880153747488) (lf 1597575)) (node (lf 15906152589) (lf 1080989262411497479) (lf 15906152589) (lf 15906152589)) (node (lf 8707800064226900869260) (lf 1135024762163740756) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958115) (lf 82472767504396) (lf 1958115) (lf 1958115))) (node (node (lf 13758472331) (lf 3383707) (lf 118759872987196) (lf 13758472331)) (node (lf 33538930286613) (lf 1035923578652573742) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311441748119) (lf 9150612001129799385178) (lf 119311441748119) (lf 119311441748119)) (node (lf 974965) (lf 90169483231246) (lf 974965) (lf 974965))) (node (node (lf 2214797335) (lf 112159246368844) (lf 2214797335) (lf 2214797335)) (node (lf 172627486801962) (lf 1008905279020630068) (lf 172627486801962) (lf 172627486801962)) (node (lf 1135030266232520908) (lf 124804905680910) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 66527500640313) (lf 7231862348601457147924) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10773132748219717271556) (lf 136347495596037) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 127008023060679) (lf 8412724216084984234060) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731273252903) (lf 1022420480512458788) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440925) (lf 936836693758705696) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1613957) (lf 3440993) (lf 8560036937906308562980) (lf 1613957)) (node (lf 91277957943850287122169894) (lf 1117019159478976517) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53331750412361) (lf 1080989262411497556) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175177957) (lf 96766418878476) (lf 16175177957) (lf 16175177957))) (node (node (lf 2214731789) (lf 95666571952174) (lf 127556100358206) (lf 2214731789)) (node (lf 6936804533563976614036) (lf 8855401021365870575662) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287348821) (lf 9298185957018279116896) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056439) (lf 7305766415188206534670) (lf 2056439) (lf 2056439))) (node (node (lf 12416458905) (lf 1080976069681348684) (lf 12416458905) (lf 12416458905)) (node (lf 8523341871) (lf 8412724202890844700724) (lf 8523341871) (lf 8523341871)) (node (lf 53332287299617) (lf 1022421578950361108) (lf 53332287299617) (lf 53332287299617)) (node (lf 1121530463204868280) (lf 990896381558767636) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 15503532199) (lf 1026938371710943318) (lf 15503532199) (lf 15503532199)) (node (lf 7047094345) (lf 9372081008709192351820) (lf 7047094345) (lf 7047094345)) (node (lf 62129454243941) (lf 15235153968) (lf 62129454243941) (lf 62129454243941)) (node (lf 3506479) (lf 855787293628678204) (lf 3506479) (lf 3506479)))) (node (node (node (lf 79791760605869320014184452) (lf 3391851) (lf 101166210285606) (lf 79791760605869320014184452)) (node (lf 8781505959783715618958) (lf 1144046255808168048) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1008921229187940496) (lf 8855419057754612645974) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7449927759) (lf 7010429358823966933006) (lf 7449927759) (lf 7449927759))) (node (node (lf 7674638256168252850316) (lf 1135002771930857479) (lf 127556503011396) (lf 7674638256168252850316)) (node (lf 12819259543) (lf 9371954891426951331886) (lf 12819259543) (lf 12819259543)) (node (lf 136903762043081) (lf 9150666049822886068324) (lf 136903762043081) (lf 136903762043081)) (node (lf 8389566565) (lf 999917874062229518) (lf 8389566565) (lf 8389566565))) (node (node (lf 156134677839884) (lf 125353251864654) (lf 156134677839884) (lf 156134677839884)) (node (lf 104466222612656) (lf 9298276004821570879540) (lf 104466222612656) (lf 104466222612656)) (node (lf 123709622460577) (lf 1044959918186889238) (lf 123709622460577) (lf 123709622460577)) (node (lf 2089087) (lf 127553281785876) (lf 2089087) (lf 2089087))) (node (node (lf 7046897705) (lf 1144031962157006934) (lf 7046897705) (lf 7046897705)) (node (lf 5302214723) (lf 1008926169741606990) (lf 5302214723) (lf 5302214723)) (node (lf 132506789404841) (lf 1022435875957178438) (lf 132506789404841) (lf 132506789404841)) (node (lf 3391803) (lf 122059079499846) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7379454317793767374980) (lf 3375481) (lf 127555160834096) (lf 7379454317793767374980)) (node (lf 1974449) (lf 9150395804158429397038) (lf 1974449) (lf 1974449)) (node (lf 48933972369477) (lf 9298194958719975735382) (lf 48933972369477) (lf 48933972369477)) (node (lf 62129454063665) (lf 855768601125699598) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5704458261) (lf 1026919677798285319) (lf 1818844) (lf 5704458261)) (node (lf 11511308765289616048152) (lf 918833285667848244) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 122610379350227) (lf 1022395190134030348) (lf 122610379350227) (lf 122610379350227)) (node (lf 8121147479) (lf 846761402273595412) (lf 8121147479) (lf 8121147479))) (node (node (lf 6509830161) (lf 117653516222469) (lf 6509830161) (lf 6509830161)) (node (lf 55531042054213) (lf 1080976068271833164) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678076773038304280644) (lf 2056346) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3514795) (lf 87970996813846) (lf 3514795) (lf 3514795))) (node (node (lf 1400995) (lf 1144034160575987719) (lf 1400995) (lf 1400995)) (node (lf 12249124497688531386380) (lf 1080990361923141710) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 909421) (lf 1859804) (lf 909421) (lf 909421)) (node (lf 3440973) (lf 7674638256163890004000) (lf 3440973) (lf 3440973)))))))
set_option maxRecDepth 524288 in
private def p35251 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ce49228e0709b6490a703c4e91c02153470352458d6e1afc184873909ca490e70092418e8a148a91fc813090d48f63d7878689af135c3c5c05f0f1620a291dc78910fa20323d8c87d0f6148e65198a3700fd48de068807ea46b06cc177414d828601fa0a5c14d0042052a141c285050601fa919c271246319b412e522fa21a1b84301874889fb0c7c90584fca45b11cc1b983a2a4570bcc17580eb026a0462914d2030a2618bc23d8479040207fc016522782f6151a905c7e70fd620da8a1c7430e1e19bc3b9482da28620b2410c8851041216642c920aa437196421d861310be10aa405c845101547f60a181ef01ba01fa8f7c7eb0fcd216642c8651161619148f78b6123fa223c44f882d24362ce490ec3dd09f1486e585852d168a117458a843921e2140c7f251ef8c962d3c36f864516b218c432b91ef24271d848d1c89d113e468a8f7c64516b2195c8f7921d0ecd47be3808b550c3a185491348598c3a18548f78b6123fa225c4478871113e216444e921b0d561c041958b552426489e19b833b14fe071c912c26f04b1486e3228b590cae192c5a7856d0c3a18543b18337067629fc137921b04b1488e1ee84f4a44309bc12e521da43a22728f7c6190c2a47ba90fc87110b1487644f888f23f9486e0d981c723922d5290cc89d0fba485e3b186ab0635485641e8544a42747f4908c31d241f451c447520d8d06098c12c51fd8c6247f43a4520b8c9e2d7a904c8931079201644f8804a35b15bc8d652078e0219743b05205819e02ba901c6270d9a144a8eec3990b41139e27391dca40319043ab51ff821a05ca8fec6df0c962d3a8fdc3cf00fd47e621a85bd0d2547de3c5805e8faf21f43eb51f581523b9a8f9c613085e217e42f8893100d1f6e41c87daa3e311bc24b51ef8e261dc28f6c5b10bf11e0e32b8782a3d7195c3b051e98cda1a62430c8610c25479e3358770a3cb1c443b8477d8efa22428f1c6030e9d47868e7862e8f07139c8ee882d0ec21e0c34f91a2a3bf227c41651dd89f213dc30491c4908701dc03d81888eff198c3b344e7913a22843c1877d111e20bc27344eb8efe210a273c4f909ee180c35187488973139c03d84ea896712e436184b2a3b71c0432e87628b5315bc2d451d983ce07842ca51d78ae615dc0e4485d8f06217430947518ea24756309888f113e217241ac77f106944d68ea8749111e1e0c416889d226947561f086630d3e1a8c3b091d388c613d28e8c893105d473e1f583e7005947363b0846388c620ba8e5c64f044947262df85a2a38f215c45151c58d521d828e1c5750aee00b28e0c7030ec120064388800a37f1474326875aa37b1a0c8ddc891112621aa8dcd10910d146de32b8762a36b223c8d9c783113a1d828d8d19d11391f0605482448f031e043e04857910a215a8d7c33322b546b61cc85a8a35721644388822a3331da48cc823ea353184c419887110c11a1613f8224846718143088685046610ba8d3c46b0929469631a8748a347223c3a451a1913a227c3fd519f905a467644f888e8f7b21c43de519b83ee0cec122876923331ef443888a4a32f02cc058802100e604628cac2fd00be1f643c5c8670f15464e14b86d301de0bb28c8c36d0749093602685ad049a0722164c03d03c206440d842bf857e1af4164518f88e6143a074c0e901ce1b4a8c6c7190231462e14782eca31300ec377810aa20b1c5c88251878d8a1b4425851858aae1a622d9c5730b6618ba8c1c2c3057e1bbc37a81ed0bf1460602681fd03fe07228bfc1e303c208921b8c371075245f61e183c50835040e0728102a2f7076c17c51798a1618ba8bbc0e50276040a8bac1fd0ca245ce1f4862ea2e3013c1e4807ea2df40ec33f902ca2db15cc3a1870f0da545ae051865104491ebe44687ae8fe3222c3f851698e861c1c8af5167889e01fa8b2c32302e61f7e3ef88930f4d458e3c1888f0ea145863ee87e50f061dfc447883509ee13e435186030ea1457e33983450ee5457619c80a902dd456e3a086470de21d5a8acc315062e01fa8abc3d300fd45568aa8751111e1e0c3ee88750636183c35951558c021814359831b22a721dc44287e0a2a3038c084514f80e613a28a6c8030c261dfc431514b88d612fc24a514988e61d1428a83ed0749451e44f87dca28b44442a05143913e20ea231c77d1141117622e807708c5450621c83db07fd441e8838514a27f193c1998228a27b12fc2a0513b8ae2164a89cc7190da544de3a283e90a2544d633183e10ec21aa427a51338e8219341f4875d0d76144a898c3cd0e694446884883a97ff44446758cef17fe44b467686eb225f1d0489747598e821d62897c64f0ead44b619e832b22452ffe677833d19de0c945ff912319d944ae3b287670d3e17fc3a55123a2461e0c447874d0d3e1a943b29129863a449e450912591261f7a891c7dd113a447e18e86ab0ec92ffe88f87df0efa22843b3866317fd4486144831aa23f0c9418e8289066a2d4a888ccef0df60cf43b2889d0f0620ec888511d911e1e0c44e911b867a1d9288cc3cf0bf5445e416882f0f061df444788a1222b1d242ff8760a22707dc27b86b10645444662384cb221f05ec2a2510d88da13d2885c36d07861bb41c75109913e2272883c47908f600b2882c5730ce2071c2dd437186e20eaa2fac7130eed17ce2f9807d0be9) (ReplayFast.packedGroup 6 0x6ee02281ba873b011c1ce439b808e0e6a2d1c56f0b451e76449879c8ffb224c3fe481591262052422c89310911e3e44f878e903b227c429480f913e20723d2c89f0f491f1643387c48feb219c40747eb90ce1fd23e8c7eb0fa11eae3f587aa8f471fac3d14825908a209240dc8451035200e42288028f5321143d447a1908a1e82430c87110c1216e438886e9097221444147cd910a1f3240bc885102d1fbe442884a8fd31fa43f748398fd2216a408c7e910211fe63f487f88f8f20e43e347b790721eda3d9c8390f65003e446800e8fdb22343f6477991161de23dac88b0f691ace43d86b290c721e4359478f90ea1aca309c8650c251e36431861280bf1e3c02f47878f1a017a3c2c78700bd1dee3c2805e801f1dec00752d7870218ec3728401012a08ac0cd85868fcf1f9c3f588a90ec5472632a856f2391474e19e831d0d620c7c30886ab0c16474c3b1482f912620bc27d45818ada16022c2c56d0b09160e2b685828b0f15b42c352c180924b02958c57525614a7e3a1929ea4ff1d0c93f52058092481293dc57324f54a76321929c9c0f1d04703522d809e48b2919c1fd246548063a09200a3cf1d0c8f351e58e8647928c6c04b231909360f1824ca3b315c48ec5191809e46428dfc741237d4b5633191c0a31f1d148c75177807645da081c03b0205457e3a1915e839301340e443a7809e0e9a1d5c04f07550e9602783a48747013c1d143a9809e0ea23bac7430ee91dce3a187728ee31d0c3b847778e861dda2fac7430be914463a285108a1f1d1428745158e8a1452286c7450a19144e3a28512a267146c89940a38072028a0ccc57703310dd62ba8374821300ec084410580760412059c049016516ee2b985baa2a300ec8a8411980960462058c049016102b602480ac815f012405741078076041a969c03b021516562b885948b3315c42cc45b98ae616e22dbc5730b6d06c601e81b0871b00fc1c6438b807e0e2a1c8c03f07210e3e01f838e872700fc1c945978ae2165a2cdc5710b351d763a0875c8eb71d043ad47578e821d5a3aac7410ea94b0e02492c2a4db18fc936528b8c8a4a2a901c7452405475e02691d6a21700fc885485f90be184a968c32506cd4b3e19f8768a59b02a41cc8ed48ef31de4007526981920ec493452cb815a022c046862ea59314b40a5507f8a06052a83cd07f20f21c7c83752c7874e15d41b986d288eb11d423b802ca58b19742d152c381a24b0604680aea57f0124026825aa53315cc0e39298a57b1bb42f28734a577013c25947698cc21c043b452b98aee18a40d88226a56f15b42b78cdaa56b0f6c21c842ea2631c043818c7ea0c73b2411b9062861b0c3408a82ee8b271bb48988592a5671c2c25a86bb0e711cfe332865d15d91cf639e86b50e7d3cfe92f856a9c8f391c79f8151202d4ac61e383cd06e9497e271925ea557054471652a3826e04d439c529189c212da915d251004e03ac0e482f286171c3492882f305d648ac08a830b00fd49ce00c801b0291232e3f387eb25210186945926b1c0e018401f926d255e4a8c94f88cb116e23f448a86390dbe48260fb833b2555232e7038061255e4a8c94f803f24da232c4668a330676448a465c6390dc600e401e806f24e609fc113870d06124a5c312918106ca1a641758175086a1af439c84bd0abe232c3a5854b112348244485273867218e4371929f007200f4939866504fe089c0fa9218a547018495192af807200f419292ad84fe08b2955c66524314a9e0939194a5474a9c95152a98fba0c7a953c33722454a9635d849f0e71227644f889d23b54a8e951834312294a8e19b834324e700fc936927314654a8636f86390e954a7e383927ea53b00e401f845308494a6e1f0910ca24307dc89052998bb61c2493d4207840e18ba94bc5db252b19a434a529388de13da90cc74b233b467490c480990e22022940cf9b1c53054471452738c721b8c47181f70512458e18d87dda2c61f72030d28b24e60c24386806f00c24a042ed801503924a4c17586bd0e7201b40358039007a09fc11386250d32157c0c45293807200f41a9834d04594a4645491daa4e749cc947c27706824a361848364a51700e401e827103fa089a939d27311b949ae377926aa4e74a042ed8a4504fe19841848365068629c43809272a513189434c52878f7a1f8a8a9d1530d6549ae01d803d051e49aa942c1cd1b654a0e01f90dea50309fc93e527f8cd61dca93ec039007a1a543128226a4f719a42dc52798e16136c39a52778cda09dc34a527586121c3439b526d8ae249b2939c039007a08b4192832f121e089c0fa833b0ed20a24938c8a1224a0c6a937c27f0d2949b637685e50b252136438884ca4d70c24162487d8cba16823c4c87d0f12017a934c44b247748ec02f523d80be48f40cf526785920bba932c6df0c7215b416282c303360c942c092638e96498642588851129492e09a807e849309240e45249a496492439c479391161e4a92fc4e500fd492609f9248a4bb124c4aa525b8256465292cc37f2329495e3eb87c2a4ab1394929c45b00fd4946025804d05e521de44288770d651f2e44987caa49f1c0432e84b7072a1da48e385a0a49b0c2439c51ab8e0a12548d585a0a4970504924c0d900fd491e025804d05dd491606d807ea4870cdc1b24e078d6e1afc18487370bde)) (q (ReplayFast.packedGroup 6 0xe6a6a0c033006e3502a31c58f072551864258722904b2094444545fa2a64482a2ec78f10fd516e930857ea8b302ec05c8ffe9d1f031c05e8e8e9e3f00cc01b80351e3d515e38b85baa8ab0ef46f753618f661e1a23ac4750969471e371936090df1c048ed91c710dd514e1c7841ea8a3212c451544f8316067aa26c38f0835512e19c81f722ba1f7c18f54498ece511e8888546a88b04f49695443828213a403b8188a88311ac24352ada55a0972a1fc0cd016150f60418148a87702240a454398cca1d8aa1bc7cd054d50d608082a6a86713ac2a254318dae1d32a17c6250ee550b625f8544a85718ec9ec542987ba1002a13c1010915509637d8764a847508460d84cb1905508626284bf189d507e3758734a83b1c349d9541b838e0bcaa0cc0eb0231227e44f81c90046052298dc3032635505e0fb831ea82b0c943a65367897a4d9aa09c6fb27a5504641b883523de229ca04540f8c9e4fc28ccc665233150360cd8580a8170cfc3b25409867a1d9c3b2860b0d560c8aa00c33f2801501e3558762a80b18e43a4540386524482a00c6650ecd4c6e147931aa7ff4e9c3a653fd8dc21d329fdc5bd0b014fe6389915ea7ef1bf443b53f581b206229f9c6f306621d5a9f8c3330ead4fbe14a81c8a7db0ce491453eb8c0a0c829f4c6050e954f9e147830305814f960fe8228a7c707f412e53e18dea1b4a9efc1fd0c5d4f76054839908654f6e23684f6a7b30e042c353d7961210e4589478187c2199c219461381520f6c12287810c254f5637192fca6471bd499153d38e924f468d88764a79f121c9e6c81511414f2e1959398a77f136c9df53c98e2a1b4a9e3c60d09e9207e40a881ea78b1c1c3ba53c3810200b29c5c67327154f0638485baa77f1c2c9d9534f8dc64d3a9dec32b277745848e953b98e0e4eca9dbc4c3092d4ed62618482a7671bbc1898738a76306bc2ca53af8b7a16e220ac4150c5d4eb613193a8a7570cb4371874ca75302a43338242a74f1b5c3708c4ea74b1e3c44753a380fa01e427853a18152199c95a539f8dae4bf29cec62d04514e6e1f080a90cce10ba9ccd16106394e5e069841ea72b0cac1938b5aa72701d403c8188a723184427d538fa33e13e29c6c4eb1111495e92b826c843b0874317538b868a1dda9a4c46b26914e260d793878c96166a9c2c649071d4e0e37092fd233e466a9c0c28906414dfe2358482a6fb22442a2537b8df61b5c90953798efa1d229bbc6390dbe1d229bac08b01654dce0d18224a6d311b49b452e587d24b9288ad1150a894dc6387936f8cde1dc2909d11709ea180c3049212a6d31b84917911709ea22849b4536d898a151288ac83d10761df48849114a6d7442427a93698c121d829b3c5bd0e6920661c0863b0dca11ac241881910262134407857f092a4d962de83950b6d4d8e8d8874aa6c30404196848b26bf1d2c9aec81b11314ba69748898a42348443a5535b8c7612fc372846b0702120c1fd9359900220629abc6d908de130c96c53198a3a4c6289ac63922694d56816902708523a5a9a9c7ed07094d46075918ca69f0cb43a5534d8dc24bf29a5c17b20711fa61c187e900bd4d262618494a68f191c3788754a68b10e41c090d2a687220c3909341903a21fa99fc77d103d164e2f58592a67b19241c4913aa6770c943a5533985ea0b0296cc38125b14cde04480aca66b1df4440533381523b4a998c3db0ea14cbe36c85c10e4520be1f0846f105e21523e3c7c70f0d4cb609d8106a6574c7c27c5329867a1f9c8e95327811202ca81dd03b20661c7c807426b8f0e1f1c13553258b82495631d9254a5b34b648cd5323835e0b02990c8a123a2466a8eed1dd22054c7e8cf874aa63b077c0e88878a60f05ec983522fa3a21df4917531b8dde0b0a3c9c1110f261dea98cc64d0ea94c5e0449204a62b0224057531381d6051a988c5c121754c3638288a5261a228a987c27504e601fa986d21f104221bc24a85bd097a1cf2985c3450ce617d2984c28906454c1e27b9305905a1512981c57f2603120c97fc81b109d4bf631e8748a5f7193428d8754a55307dc95452e78c7a4b9c97cd19f0e914aa619592a8a5ef483c18f52f581a202c2979c80910654bc63268756a5df131487d52ed89961502975c0db03114ba62758540a5cf11bc91152e58a2e14323a8c1f706561d42971ce9702ca39d2970c1db23294b7e0f885f6a5bb0f8427a52db84fa09e403f52d989064b2e40b8830a58b1b6c2658720a5731e1c3e3826ca55b033403f52a58a5611cc286529183e249a637685f6a4ab0e042bf522b898a1c82914c1f70645486e0b19038a1cb033c0585067a0ce167c87251dda11a1c7c87d51ab89861c828cdc3dd2219465e0239268a2d71d14914514987b6486a119c6670465444e19c9112a20f01249654e298ae24ae244fc2972455224e2b791aa911b116492a488b8e8a441a442c03922d5164e2b8859291071c148ee487d8cca466a1b8c04f06e121ee027914890f315bc962430d8e160c3243ac6c3254921c60a98e2890df15bc43e48678c8a4ab2124c04d04912196385929090a7012c8cb410b8072042a424c083028d169e2b785a68b4b15bc2d2457f8ada15fa2d0c56f0b41068601a81a0833f00d40cf4385806e0e121c1c0370705026e018809a8223010c08841b9808a06e20dbc045036d) (q (ReplayFast.packedGroup 6 0x74c6d5555d878e5572ac5cd470a7e3512698cd43092634c2ac4c8610fc60c828dcc6332371561e2ae8754ab0b04e49695583863a56060ad957f8f421f92abecc410b7e3122abdc0e5021155e62df8b58aaef15c42bb8d86aaeb55d465c85cb198555d62e085c3197555ce06292b89ab3011c0218d58aae315c42b98c190b82305aab7c6c10d9a15cc2ba83a5096d55b67048df90e3e37229c8d39106414b1e36086cf258d55ae2b885772ad307b40d8556783da089aab2d2cb090d4c0e31d83812605558e6ee84811bf155862b88575071d557e035807501ae0374714555d8ae615d425083a6aab708dc13555599bf237c429f8d96aaaf10341e5838caaab09ec0f98694a48f1b043679246a3db00ec8f6555382764b4aa52c5710ae601a403385f691970cec46591209a2b34540a88d4aa903035ca5247c78f8e09a29d8c2c904b14b1e08b82ee9beb035c22f4d8783d606c26c0cd871b020a8469a4d5d9bc637d42498d5ca32f10a48cb51ed81ca020c8e1510b8ae215cc697c07b00f217da535c83723de0c72513c3e109f1268e06e846492131bc43ae48ff8cae1bec3b148f18dea4ec2170c04305c239d23c5c78b09a523663c387db22f516d630a861d04b9164615084ab820e399a1b9c64b22750b860228ea7008e3b5417082d71d6e0dcc37786f509563b842da83c907863ba42c88ed08b6b1bd437780451d4e011c76a84af1da216d477485918e3e16444d18e9f09020af473344ab826e129c1e384ec86e7011475382d71d6e0b840238ed522a2399c2558ee1026e129c1e384ed22161bb43968ed105920dcc77444aba2a2399c0228ea705ae3adc17080471daa23642408ed1078612aa46cc0451d4e23c41508e9f059216343768ee90e3e268a255d1511cce0b840238ed522160db4257858b09563ba22dac1e723d9164638f857d144d12be1b6838e89570b840228ea705ae3adc38f89a3121212041508ed11d3e16441c743739d3e0a842be88fe85c3011475380471daa34bc1b98137094e0f1c276804b05ce0b8416b87370b624b1a1b9c0451d4e011c76a8d2f1a5a0dcc25584af29010dce77080451d4e011c76a83730b6216d477482e305ae071c76491431d6e1c7c46c833f14d50dce0228ea7008e3b546978d2d06e60b8c17382d7232604621b9c07b074e0dcc17394808b6b16c42da8734a31b4634a4055518b3607b489d554f8ca208aaa68c6d929a14e5e06d9396a223132c37d91110a891a3e06693368d171a3c345862eaa9b0fa428b8510aa971a6c1ad873caa93456403f85f10e7946ce8d9887eaa8f0fa428655458cd2176c3495543a5d253129fdc69b03364feaaa0c6390b824ce2a9fc87f0e4954f638682eca4271c0c2379212aa6711bca99553baa761cf427184e50d3b0a0c34dc69d0c2a1a6aa9dc45b0aa611648ac873caa73190c2298692aa6f15bc441553582660462a99c749233e4b72416c82d25d954c63a493350e4154be1f08635271e1d22a96c7110ee91dde2988776aa571bac97d53438cb215bc2e19342aa5320744475527912e216c340552588e612c28dad1b50e95548e2e58720a67f18d48d14497a67e125aa90c3432285547e2ed9274aa3b1bd40d7951b865e0b02a8cc1c905d5545e29592e4aa2b0a3c38c82eca99f533c39055138e424d042d055118666193c3ad550f8ec6182c18d550d909621b2a85c3fb086a1a4aa84c5d72a0f19a434955058e26479aa81c66b23c954062979370a9ff51443b154fd89b61ce2a7dc3dd08da53daa7cc84d106553de42391df09e953d61ad8738a9e71004a78c803109d53be3278754a9db14b43b854eb879e0e4aa74c5d90e75539e8cf84f6a9cb0d0c3b954e38732224aa70c7430e265222a6fc64d27e553762de82630d05536e38b86d2a373195c37d85cb23721d8aa6cc225045609f40515339914a228c426884b0b021c8c0cd9338a993532445254d78a5612c2a6ac7a902d9534e0d7864b04492116422886aa8c3518445154d18b9615faa67c84511015036426940ca99b44243b154cb86561d3aa64c85b0d05531e3868303231544468888760a763192c9d851b9a3721a02a62c6e10e91530e5ff8cc2a98352f409b8119093e0b7ca5d54bf8be2018403f54bd81da03bca5dc72d0e561b4a089c0270042044c23a54b381d252caa5cc2a1033d52de07780ed0da552d63388258a7831854311841e884b17dc9e085fc883b109430d841c88331064205862ea96704e408254b1804e008c0a354af8e66525ca56c63f0bf152ae2ac86988f331fe43cc54a98cde1ddaa53c53f21f552962098466a947035c23254a187920ea2a4fc6150c461082a4ec65127bd526e33f9102a93301f403a8464870b16fc1c254978e6617eaa33c63528cd52561479464a9271c4c3ba54918e2e19c40e385b8a91f186c3168224a91b193c178c6f30eb90ba617886c505d1522e07886d2a9130a3c3694195832a06c2a43c55909d152162c681b0a907163c2fe42db81ca0412167c2db059e1b4aa40c2e10da551fe2c7838ea8fb10341c5547b8106028aa3cc297005951de04080cb015d485e8849147242d51d636786c105dd51cea37947190c21f8c4529216a8df1a9c357946da4e21d8aa35c08501ae028aa34c1e90361519e8de8748a8cb1c3417551fb807e47ea006d1f700be1e543fc8111001a) (ReplayFast.packedGroup 6 0x1a6ab41d3630ec5494e22c9252a41f4d3c9079402ac530a24b14566585ea0d7aad0c5cb2b41184e3338612a97f17bca5f524f8ade493a000c3b30001575e1d795d6ab4f185cad34005808e00128a4c63722914dfe370937ea9b7475ca6d50eb8df643aa089c06d022551be303946ea5b31b9496c4e298c2e38a2922c04b2489594e18096528137030404d53e18ae24f82b06c1e72c1958be1f6962eabb7101caed55558c8a5552a5cc1d7297152be1ea94aea92f07cca4b532f8dfa4cbab05c1ed2c1557c61e496648b1f07b42c7548583da5212af5c1412bd504c609895f0a90707b4a4155dd8abe5772a27c1cd289d557e30b955ea9a318cca684dc18c2e3702a4ac303292954de32f9536aa1318fca845459817a5162747c0c91d1d4c76380931c90f31c0443c424983c60922085c139021512be09c82da85c3010417043c3878612baa54c3cd2ac14e2638794a8a3231bd49c4429387864642148c29305215a068f7889b0e9959f638391e6acf7451c18d533d8bce4cf2b3cc36d0b6d59de41a84f89107220c3f19679186259ec61c8635186a59dc61d866b0c0a0cacb3e831b066e59fe3898772910759ec61c8635186a59e4618863104fe59dc61d866b0d2a175c6198bc50b7a1a6421a86010bfe202490f8883182a1c44a81853122be308c9cd8aacacef59ecb3b8c38acfb0a24b398b1eacf759e48d78c30acf318ec5bc8639187218c4199875b0a36308c9f98b1f0c061814144832709f2482c19056778c7230c431a8c352ce230dc37d9673163e0a24194833d2ceb17fc302946cace70a3c180951cace31794b37c6ed24e959b62098698acd702a4333833f0ec622943de8809048a1844219566987aa13c20a6c1ef0299003609d800cac2b0ef4064877aac170f3cb05400d9c22578a000c0470926003400280012c29062e0c581a0accf1bb42ca56658b620e92b31c0d12629518e1e794628b1f163c0d856618c8a1a5ab2fc0cf266d0936011824d010d597606b841328f5596e30a86250449455e38584ba812307c48ab408f8122023c317565981b6119a207c0d7081d0a46148802cacaf190c317524582664912b2ac3db07f5594e147951aaca31bac98c564f8d761b0c39c564d89661c2c43a84b084bf0f141d2425784be189412b4a9f8ce619bc54f564b8ade195442e49098c8e2422b24c1fd04de16d411456258e1a5892b23c5110a2611cc29c564584de0d7ab21c5db0e795906328841aac7f0d0c3ba563d868649fa9c2d385084158ee44b884d0b0d58ceb19816eac73033498a563789525064289563588e614c428656338f52229ab18c6c305d9462e180918aac5f00940148479028e144ab16c4412c4d58ae35e82ecac530c9c18e562781523b6a9a1c70509864d0ab12c30905d9588e31a934ea1d71b5c8da50e39dbe43ac21490e2ac4319a42db561f873216fc449561d87321704449561ba3ee20a426a5619852e03d2a45c0f32915585e106862eac2b1e540885613806e0edc8fb440f881e028aad1c0d72b450bfe15082feab830a84ae056118ab608b60a084f08447088c30e822c8f3304443cc839cac1f05043f954db804e072414b94daac1b16b40e4866d0bf5582e2c785f8ac130f141d156078a06148ab02c3cf071d0dce1b981b0ac07034cb00c417014557fe0a1873307aa13b2afec0d301454f8614793e086db0db41e1838a87370ec41cd55fb83e601faafcc5e50c7e1a52afbd4b702310b9616f82e50da557d61e383a2abe7020406580a2abe3038c08c42cb85aa0b2c36955ef83da45c2af6c091028d57ae1e8855f09dd57a60418884a29f03948a755e78026006c03f55e58022006403f5189a3120412af1c0e902090ab615b82ad0da55786039807709e1577ea5b95caabbb0f4406d845eabb7155c6fa55d9820e46268c480e8abaf011c1b587e8abab07cc2fc4087810a021c31755d3894a5742a3fc3cf28fd574609b94188fe700e4069807e87070ebc1b5839b07061fb43f9548d8dae1d2a19ac3352919573e03c807b0b6217eaa41c3cf290557362a88188ab9704dc2528118ab930114ae3c7872b8b1f6c17c41b98f6e06e2ae1c07700ea0e3c01581b0895312a40778118ab83075c17c55bf87520eac03b80250159453e09e81048fd701dc8a740058fd647dc002839aa2af03748ab55bd8392008c05655bb806e0ee48fb547d879651f2708c2b92aa521c64388e10ab731bcc37881b09ad735ac0aa8d04ab6f124c6af517fa2fe092417655b59ae614fc6b84dc18c5256d269ecd3d1b3a37041518d3a9a4f02e469353f18c9e1ae49f855b5845651a411455b39a6a04a46c755a18b8630f25a5c5710ae62d2c5a785c316994a16ad092851b4d56c609681251a8d563e065958eab5f00f401c822aab4f18a436785710aee1ae4114822523da569aa34c5710aee51a2ad6c13d09e156ae06480bb1a4d56a61e6838eab4b569416155a7858606c2ad2c2ed2af304c407181049b3f55e45aa4d3d9b3e34f414e8d369b3f0a7c1508d9eab47104c05155a183b2074c6cc559f831648f2acecd6b02a634caacdc0bf018e3442accc417072155c6ab88c1c9a1b563468681511a7956360a9958c83030604ab955978032018c0515595844a564e15a9576ab2308941809576ab1f0204056558d82aa34026d5cdab1b7a073c6d94dab83ba)))) (q (q (ReplayFast.packedGroup 6 0x9c49ef92bf044a08a4bd382c928ee096abd3d3f10c9e1d1437881a50da60a5cbd356b783fa5ada852d4770451427e84f90a50e3e4202bd3c62d07da0fbcad7802c96232d0c21d8b10af4b1c44369578f8c821d525e9cbd318ce5e3c63257a388e614c428a57018e8a11cc38c9700af4300f401d82c6a8e7198c1ed9472ae031bcca4456798ce61dde3888776a6434c843b247ad8cd21eb28e6c801109a15b431d970125ad06b68e6919a834f06b40d381c88f5b175cb3c913a851b0a3414587790f5a067abcfc63b070219043a0866d04e24f7c0fe83d9291e08a40cd809529e64f62bced41109ed542e31d838107ba19ac320919b10662134400950b24a95e6ea75839307961a4aa85c5bd2a155e667ad90f90902436a3aec51b0eb94f1e43b91d1278d5e5e56c85cb15a95e564508762af275334447578f8dfa197cbc757918e8a19b48ba550f88c64b72a37c7e12a1d1acea3786b310ee47bca87c8a32a1d51be307946eaf1f17042d1578da8224f6abc5c46327b55e26a08929aad035a048905787a13e426c2408f3cad3719b4b4d5785811e5c92bc1c7112f0314c43ba577f8e8619cc8ba577da06e3d6c0a88e52a5f34be494d52fb8de64bea8f2c53123c948d60869234aec7175c34b4b41965a2c445a0846b09861bfcbb1577ba4164f6abbcc3950732441466350179d863e140b19016aeef0f2c1c9577583665cd2710c1571c414c1698293daaee721042a55771a43e5cd2416c441105a4a6abb7d6c12e295c36b3483d52e195db633785b6a8bb1bfca2e91aaa7bf193c9f893deaed70f341c9514da29a5952420c85b10814c0626586db2e2e172c980884d0d52221c3905769807e00f42cd53018db60e049809716aecf033488352d988da4b62bb2c06300595c0e2359702aec70e6424a53b788d64edabb0c1fd27c65b14a3b975f8322089abaec3e9084111de08b847701e95d6e2eb9490a7ef15bc9fb57598fa2226ababd19f26ed113e210844f08455d5631386d2aea72b4c0e38caaa9bb0a4436941c383865372ba8c3812ca95d3e0808914ae9b0ee4b0d574b8e1216daba4c127090d5d1e1ed8860a66318f43339330ae8b199c43057438e4211fca6857418e420e5425e9732ae7f013402785baae7b18b4113573bae622332b72c6552dc95ce62e191aaae6f06440e457358caa170c37e85a2ae671c44a9257318c96165ab97c0370062100ab96c64922755cae019803709155ca62e186fd0e454ebe2b793ae81d303a408456b5852a5ad2b93c43b2ca95c96a4581468cf30e04372856d07ba18dc426880110c2495433c83fa83470fbc1f68291005a068c16053e78dde4f9ab91c0f7090d40be240902ea9e353c4a14572188e61b4ab8fc52b2a495c7632f885ca3571b6c8d556d58db65b529dac46b27695c6e32c970aae331844190571787025342b8ac1c705d55c4e38b81c705dd5b06a4896c122094e468ef914727215c463d1815aae1f0fe47a851ab8dfe46aab86c0790bf90b5616a800ca5ff4bfc245570b88761a02422c6590b9618cc1c0843b29a221143404f37aaa63cda798cfbb2af63cc2b84c39508595c1e2618c84a75f1c1443b423f8f7a216c11f868303664ebab82c1b305ea0baa808c46d0cb607dc31b919b20221a9c35796feae07130c243570183ea2182b7fc831106e21dc8f7860f06455bf64179536a0230f7480856fb8c3618b411556f98a5a4c2ab7bc03d0072088ab7ac3dd09f95bce0128029028d4ede37f93b687eb0fd4245444f889e0e3ab78d19111e20f3c1c551738c8645cab77c3db080140468d4919a9c833cdc720815120215bb62618c8cadd74ea494d91d10f715ba60ab9010adcf04ec16d56e58b861a0ab71cce10b8233b2b70c84d10024b5ab6fc6330b961602b6ec08701455b6ea8b8148a9b35364041822aadb31854311841a86df0dbc1c854f78dca18cc2e5846d07020f74a7b857eadaf00a408456d58dfe130c39256d3809e0e8401656d183ca072287bc4c321ed5b3e8d484faad9b207443456cba62a095aa5ac1c72969506e38b941aad93170c66e56c782022d72b62c259240a0982aa8d5510bf644ea8ecd1d9039116562ca91190b354d0e36d9342ad871bcca07540d8b961b6431994c911fe098c452940d04495b060f983c90bf95afe13f96bd8c8a1a629b9c1ff26e55aee0e3969505e60bac014813502315ae60e3871729220bac2de82f50e455376338825929ba16e2b5bc66d04e2191434a82250b7a066cb5856b5840607040cc56b3863e1aac3058762ad6318e436f8580ad5f0fbc01656ad838a0662b55c47907da1432b54c65108454e3e1ee938f26ed459e22a9166ab77532447f826504ce2294add87bd008a010412256a7a24a0c8aaddc8ff114a2134a6888a3109653242e586fb2d4a1c8409795bb0fb245eab52c5cb28c3518447f56a38db21b7c62a56a183ee1984ac4569f8c8249fc35a8756a993195c31988ff0b965322b4ec7070ee548363389491038e16f4906567b911e182cb3d569b83fa5a66322862ead2f1d9c3b2860b0c121aa427e5695a20a5244b49c3c9074558ce33280a92c661d8aa8bc4732a2d4cae1ee932aad23196c3328c528eb31d6c3ac968f8c2a1ad43b9568d8c7618cc5bf568b8cca07dc19d88610fc620cc19196898d6213eab43c02303fe5362b42c73d0abe) (ReplayFast.packedGroup 6 0xccc65d51e984ee47a2abfd57f02bd21e61a188788f1f1bfc3c75739993258f4649546d867619940fb946c9977003cbee86db2e725f7c65d92010de62cfc0808289064e0cf418e87e10fca1f343d082ab02be066c04a8866afbf1bec00787410ae21bc432392012ce62d0c08083270512372c38c84730da60a5c08491291dfe194c91fc08f028d44a619e91290ec5372e38d8c690972130c6e5878f8db611ac261878f247d5f768ad8cc12c7a32ea14dc5cb0c661bec36d88a511465f54426884b0b020a6c39157dba816118c27b57399926323c378920099733194b9c8cb8afb321dc41884f4afaf121c96584f4afab172c2b686fb0db62294451884d10965d0c43b57d38c764f6492a819b0b7a596c34a57d18c821d6abe7c28f06020baabe6c1b3038e5cd466450a98bae1a52760c66707b6217243cc71b0e264fe4bc1927f228621e425c8c6917de330c19c84c3073202a485495bf1d814f8618f87e523de20d444d93e0ae8b0f84ba257cb8e265f0e2998774a7c31d2c301910c90f32b7c93f8ad88c1b11b408086db05120c9c5f684fb0c2218348a98320834f09dc12b400f90f2003c0d3833d19a921e60078879168e069c66a86fb2f96325e893962898db192c1644879834e003c66a86fb0db60a64147830110f20cdc1a08add0cca07dc3b188a31142229c410884b224a1ea419186b12ce632fcadd8ccd192e31b426191ab092a16f42e08395198e1c5cb104c9795ba335438c93e090f3003c0d38cd5067a003c1808299034e335437d86db10f22b7433281f70ec62284892831f064a59cc65f95bb199a09fc1ae81752c662fca43cc00f034e335464b8301051e1bec36d97cb114a228c90f884b2d72331c43c967318da32fc2e091aa992f5e3464b53e1af862fca43cc745051e11cc38c93e105d621e465f57cb8eca33523eac6250451003e36d81a7001e5f2c37d83370faa223c36d97c8af8702a4be147d5a212451c3b1860b0fa95f2e19b834106565f2456f888f03ee451c18f57c390fa48d40b956c582025b12be0c645044d591619796448383070417557b78da251e41f68514ad8b225440b8486870f0e1c1ba56af8ca24b5e13782269bab5aacb57850c90f306cc04b400f801e1bec36d833d27a61d9430288a1224a1f56195831e85170704b6240fb8cc61d8204bc5c110f1003e0d386db0e364b5c25c8c6f06561d3444a88990f421b6c23584c3102e121c07f8a11141a212cb6a91ab03be120c1dd810105f21f648fb87d5169203ec6ea81790516057404b800f2ce60dec66052d78db6069c195874d11321e844479147112a1f3496b8b49051258a4080833902b60a9c56f817505ea5d061378364a5af069c36d8bdf06561d3444b8801109a1c64239874506020cbc9f0918b21423304abc81150a5218e496b82bf0ca2066cb5885870b960ddc667827f06ba4e5c0c4571d8c8a08a29f1c26f045251dc9f150a584fe191491981fd21494ebe2b7971ca5af186c1ec862d07d24b5c5d34dd58dfe130c23586db10964ebc43b91ab199237542de833929222b7a97bc65d0b512f7e2918b4182963fb2412c26f06b9069e1a181a68f734bdc3a641a78e261b6c38d87b9034e2fcc93f8ccd168212e463697b70986209456e833901523f3c9938ec096832fcc32c85312f522f7c9c48add168e331c0fb832705121bf42e183210fc61f8490f884b2e8216820d3c1a70e261b6cbe5927f06561d3444a8b410cde5f14634863527f25f0a5a0c713034e5f2c93f93f90db60cac3a688951042205c5a097c1020218d4b8197c2af975e0c3dc57bf85125ed60fb8320834f1ee45ef87130db658f4195874d231655e48a181a6af5f18d45e9c3392551069e147871306020bac0d988951096225c90f93f9034e2f4caba91aaac6b172c65c41a78dea069c162549983b62362a29c8532f7d2f7e14787130e8611cc29897a90eee4f849c4927f0602462c30a862305d6045cb1a97a30a525bcc0a380230106072403e949928a51ee63dc8c9708da2f7c5a397ad864e04049ed8bed85121b6c4188837106a205c3e691ef090e0a9c190871d0c1e218a5efc7b90e2649fc666828f06020bac0d98c970a462fcc0a5929b1fa220cc19c921f15ba5cd40e38cc68f73148c389927f0f721b6cbe4888f228e477c44b885b17da4f6c6498bdf166a0cac31a865905120c84bda81f524192fb636d97c9111e477c44b921f27b6052c64997ad166a2fb40d9810105ea0ba48a88f068f730a3c389830105d606cc93f86db0f7206cc36d81c72f5e5f26195874caf8f0fa4b1a57c58dfe130c2358821109612549b291aaaef3088c32581b0904b1bfc261846b29225de42de882509295f0e59697b315755f065a18ad906725a02bdfc33901523b02b40c3292d015ef60fe826f29695eee8b097aa904b20948d557b9912a4dda3dcc7132f7218d43dc8749111e477c9ed47b997be2b1c0fb83390cce02a412293790f715ee66498bef15b248bc8c5833901521e9c8ff57b7999a2fcc6369343198d32468a3832097db18d436d8749112a223c42591df2e52324494d8becaf6b2b1c59a97b38672483ab50c56f2d415ec6bd58ad8a35346a494d57af912e223c90f91df27b65eb66499735192158f6389963caf570ce4a0b4b1196222c12bd4c531261551e614a9478af4f193c3a281fd0cda)) (q (ReplayFast.packedGroup 6 0x605e2de84352cc160563229276b027195c34058118e8a15cc3389174aec719a4bb157478c7a5d1ac07c56d0c76603633281f710c1548e36c9522b01705eca194afd888a2bf2a87d50f300152be0f994aeb0131b6431d8580b00f1914a35c27f0446596c112946b2d7d5a5e8e991272d2d60161978b3ab00707f4336827104b15fde22997f6b003198c3b157ffad7e1a542ef9252afeb1994bfa57fd8c36188c34a57fb864e2a02bfcd5f304b55fde32191e8afeb198c55257f383fa5bdc322866d23d249dc11292bf2fe1585634186812c2a1c82bf8c1ed24a55fbe229869aafdb0e5421547b986561ee2bf5c0a90f015fa6326851b0eb55f9e0a99702afcb14a428657e3acea5a0abf0c5ab09755f7e07b82bea79315cc9e457dd835e464420b8222afb7451c890545da8ba1d52bead3271dca140c77357cda3624dda153c101064e0a9aba1c01b2e855ec63228694997319a465c5793af261d22bd6c6db07022cb259fc6350db61d249d28897112a21344258b3eaf4f07fc2c75797ada616eabc0d78b0ec15c0e36d9702aedf1854bb752218ce64882bb7d49f08460f2c232574380ca041a9d2c56d274a4ddab99c13f031150dea1b889497db09bc5f653c988e64f22aaac3e90a361d74a2ec6bb0a19503621a8402a78f5f5447f537983d6596caaa532591461d8a8e0c3272f3d0e6e3f8839aa31f190437887ac9e7711cc28a8f3b231d070e10181c2a2a757cc11350fd8fce0c8a854d1250efa4fa418d4f3b87d214a2760c5312711372e9bc8880997751dcb318420997318fc8544c9387a6117a633c1f71d812fb60fe94d2968714c4b994b3f8db6172cba14b2d8b96533ca6848798db64c92231c5c30b410a6e94984632381003e14d84f30e36324c00784b910f20d0c596487985361c6c00784b9192613cc43c8b2d967e1bec3068b2d0986052c29a8fe6967f31bc5a48ac78dfe183243cc29b001e13ccbe5400f99260a6c236800f06820d0c43c86fb0c1a5f6c53d400f99260a6c007978d10f1003e14d8719192611b4279871b2c7a457c00791430af2052c2f984f7106e47bc56385cb1fe12b1e5a183272f6121e623697ad1691003e14d8719192611b4007915f09ee20dc8f7887922b60c9456397ab14f52b1e236810117d921e656a8b3f067258a2412c76111464f1c45046b38272062214dcc6710f232e432b88250d662b1c0078dcb165a32ec14d833711fd372e2e586330ada46aca0688870512213442d971729a21a045828377086a19341f48f3a99771acc43c85cb104a32e463386fb0af219dc007871b165a0a24080832728da2aec32783331b95319e43c8cb90df6209435985cb0c66003c36d828f0de60c0419882c305824ce4abc819b11fe160419b8847109a5694174881d110e1c5c0d991ab2392319a65cc8250d6615b436d8cb919760cdc1a18c6f169258a423586ff0512454a65dccb9104a21e435985cb0af215b433b800f0e3643f408083270512503463783331975503636d940ca1fb1c6c25c8b2d1692130c87e91430be55036235945c9973209443c86b30b9618cc00786db051e1bcc180833105860b04abc819b0b02211c426881d110e32e41a191ab18dd32e6180918b05d21c4c38b819103c25f340e44825801e2b1c3598cb910f21b6c32b86fb2e722094199864f067a195ca0681f503fa56ec53d54cd867a23fa97fc5730be6382279dc51b083532e60078ac7104a47345a48101064e0ccc5b44c65894a0bb25b4cf3d2af63f2a412d3f12e011ace5638879001e1b6c38d864f06663cec5b484b918ca11ac26186ff25fe330465c8b3f02020c9c14486b31e6a51b419b95532b0a209456a4cb998ca1bfc261846b001e0ccc33b86db0e360a3c3798301058603dc24388131036442444488ff19721c8419b833b0e2e5dbcbcb52ff86861c4c3ac93f30eea2cfc28183271f892da679d800f27e22b1c43c9701167e0c9c1448b69239b1c641a197809e7746bc0074f01810657f2647c28905552da666086fb0cae44a259ac33122b52b1e43c8b69191e172c33b800f0e36193c1998c93166a040419382891976326437d829b28da23fc56383371b975ef413781fd0be6089479d82c92aa645441744cbb8686450c2f98f3b2aa656141b04c93ad86003a5b4c87916d2326432b86fb2ce65ce459a4b69801e191c37885710e820d0c389915f27e62b1c59a810102960ce40748f0090f332ec43c8b6919252e861ed91cc96d31bec00786db0c9e0ccc5b48ba11686040419382891b961c643ab86bd25fe51b456c52ff8af21c6c1a0976f04de0d8c66185f32b0a170479d4ba186664fc414786f306020cd4b2997010586146c0cd8c6901ee2e84a15846b07024bfa5b4c00f0666193c37d86db04fe4804be893f30d6a1aec28d97a716d20c9ca664b698db61bec007864f066609fc9f997d10a36480435a86bb2f4e53340808b69051209fc37d86db2fa621443f787d1054e0bd41af833728dd2da6144979f16d153365828a7b2fa60cec33294cd108d1d76326875caf3f198c8945739867a1f9cb144c93801e0ccc649800f0c824fcc59a832710f21d7c0a596658a6e3f2243cccbb2e72003c36d966510f2333ab32d63d066619049f98b4905120c9c08097d10a362e9c13f979f2fa62b7c423885103ee451c3e8831b054e0cdcb324cbb801e) (q (ReplayFast.packedGroup 6 0xcac2da86d50e99585644a884b112e487c37e86d50d7a1ad42d197050e4530f62e486f5187a3114852c6b522bd30f637a85b50b921b545708341187a585431a8c3f065e4292b0ac6fb067a1974bc95531868a49fa2e4d2f7111e44242e486fb0eca0cf42e452f7b08616d2570c301068246722e4cae10b924bdc9b85415912a1d2297bd2f7001e2b84296852f0b9219bc2da86f5282a54a69ed88351132610aa0ac6b518b65f1444a9842a68718d4a6252f78b6a132c8878a351079372e1f4851495c3372c19b85b50dea1b541a08ae115d1467635e86b52e29372e37a85c90b6a1b5435a8dcb2f9e1ee40e381f715d11e0641988090f01372e19c97cf038e2ba266dc0a9036621f21f2c66503ee0cec195919d30850e6e023804525ed08c633086fd0ade11b431a85c319b644443a494671b9601140da84cf112e2254118921f10b65d1443088171096168434083e52e560e6cb0a4bff806600dc24645c98b6a1b542e48ae383ee0ce43dc4ae183ee1ee255ec0a91dd12a7633594ec8b931bd42e4800f17fe50545708ae90d6a1bd454e83432c7a1dd4571852f26862af2a0ad3f906822ffc2da86f50dde1b5435a8cdd2f9e06cc9798cdb19c54bce33698030c8a09c40de86950d320f4c2fc511d8a2e44da5ffc33d0b6a2ffc37d86d50ec6182c3dc4bf783665f3a2e4c6f517ee17245708ae90b6a481c5ffc8a1146b1df4c2145c997ee132c2da86f505321b545ff86fd19ca28d45189843112a226442584eb0b9144562a2818382560be43ec818323ed339689685b497ff16d437a8cdd222a05d437d86d506820c046728bff04ee0d74a0a86fb2239339636a8cd78c6a1d24447910923d52fde26585b50dea1b54672963d19ae18d43a4889909d615042208bf6a45f129425c51118dfa18d42e1953099cb16d437a86d50d7a1ad418083432c7a0bac0d98cdb15c61bd4b1e86d50b6a1af41a186b506020bac0d98cdb1436287c37e84cb0532339441e88810b9315142a092c50e4a04ac06385c70b92571a672c6b90efa48bc9a68c9d2efe2ea266dc6352e6a54a43a44ca1a5e64e6a2dac6f50dde1bcc67285b519d21ad41a1927f19c2457c8a18ae719b617cc2e1867d867242fa2dac6f50dde1bcc6728c430cfa003c2da8ae70cca2fee0bd91108b6b1bd437786f319ca1bec621867d001e132c35a833d0eca228c453884b09d61ea496285bd2922336c2e18ce10cda09dc1a0918b021a05ec2a48171086a02942da86968cfb1bcc37a8bfb0cfa2b9c516c3410602591233ec6f50dde1bcc672867d19d21bec19e86630ec6229c3d486bd0d6a1eae054887d02e606cc086830105dd19f637986f518861bbc67293f915ce1ad45fd86d52c7e07dc19c8667015228a4516852f0a5a31dc650846b0dfe0f8494d96eb106620c441b96ff0f7a202441087ab0d5e09149cd8433276e4574ba281cf0762043c33e9572954f196432d8aa6a9330324a4c55a1987e313c2e08c46aafb5684abe587b98a231542e58c42b0f3170c2df8ce4b0ef01ec03c85f70e7961d6383830906861ce42a693c48b271bb42c958738bca1a6a9adc43907b64d6a2c9c66b0e0e164a8a2d4cd088a4512c38c6eb281d61be8cd94f9285561b60a58feea22b1b8426586fb222961ae28b90feb0d30f1c1d358678a5a6182c32c089028d57e613f971ca3fb0d0cbe545938c7e1794afc92bd0b261a4c8fe8736b0c713cc5a058618686524aafdc3d32bf5617e38191eab0bb1bb4c2dc3090e1a1ce2c2cc77d26ed615e37d8760b0ab0e047a65565a53604042369564b0a70ccc900585187d25e8a6e5c6db0c6a372c8d5559f839a567a3aac6eb0ea940ce810903309023c72c27c139020561362de8596b09700840398106b0935ac4c23d26126ed47e6262854123f21c828a9c66d03fa09c48a957f98cda07f413897f90451454e8a9825a90ef190c43b584587ba2182b4bc33d2d2d4de613d9378a5ff15c497f58438dc25f229ecc6e527b145d63a29174add30544b7451738e8a45ca089c06502255d8e31f976297db0cbc5f658018e0660029e4c74527915ef61a097bca8571b94a1552f78e024bda9efc74127bd49563729254ad471b94b5156ad852a5ab2a4bc3d5292d4fce32093f2aa831b7caa053398db24ce2ae4c0352b9161062de85c10b6e33d2c1fcac315da0e64552583d8c7660a2a2ec52d0a3260ec3aa945d0d6a188ca76583b8a5a185430d94ed0d861432c1cc70f22bd60deb618b02b06b0d1413b835e8baf188c28642858c7e175c14251e78d6a479a142c7150cd21a5434985b7050a0e7c22f583387a2117ac18c7750bea1ad430a8756aedb1c3cbb6549f88a6108420e949f07ce5814a9c582f87d2193428d945c90ef114c34c460f906220dc43b91ef0c1e0c82c16c52d25c9608603d9820b05719aca9c42f18c9a0bc224cc04700861262bf8d7f126ed5f1e0548e94a9a7191cbb4440f8a365f1a0d7c27f065e46440d794d32cb6219c100840f2d7d60a61c09822b04f175c2cb582580e6117abf8c5c12fe10bc619882f0a29b0f6c8a6582388725952a86c6330b96548ca86981eb04301cc230581f8cb21104340485f87b6217ac0ec66f0b725db40d98395048a10c4c0dc80b0f7d5fc699a92c4a57f1914b4d81fd251609c495f86950d325fc4a4755038a5e540ac0cd6c3166d) (ReplayFast.packedGroup 6 0x2294a0050d988da0e0424550b78c8a596c34c4fd58dde1bcc60682331faa315435c97892f2232ca7eac6ef0de616d462a840717760cf4606863b0ada198c1ed885d10c2211c45292550ec616f4380949119e113d633183db28e110be21c914c880f0cbc11986f30dde07dc57b82710d6e1ae4b4d866d0c8a31542178cb308da184430281f50b6a1b5411282290336025466f8bbb080e59842de84f529f2160266fc38129e250aa217c6b70d7208cc37986ef03ee2bdcb4d83ef04e25e44322866d03ea1bd421782bb22a6089c05181bd038e01dc06b85f92cc110be37986ef046607d40fb8af70d72191435b969b18aa16d4bc88bbb070209c43088605291e08a40cd809529e64f62119ccdf085e1bbc1198c4f0cae16d43798c550c721b54760c32b2d061aac9084ce5865e523a575c5f3220508ce37782330de63394668842f15d60cf432b86ef0de61d9c45384eb02f6151c2208c0c96df0c041af47ff8cae2dba119c7ff0dde08cc3798cb319cb10bc57586570b6a337cbe6876699bf0cf42174233885e2bac32b85b504660cac9508b6f911e442419e876689370e0486c4233885e2bac5b785b50dde1bcc1198bbb2a2e322496a88a5243e126c63e8cf0893710bc5758b6f0dde1bcc2da82331776545c644846b0d76145c89b849b072a441466f449b885e4b5445188210e061bbc37a86bd0936043467296c12e25339637786f319bf2bdc05497d48467195c319856d070210ec1ed9727229a1fec4019109100a21cc903842b046633c41ca910515ed2dbe32b8b6f11421df42da86ef0de64ddc6064b6f8b6a1bbc37992070ec21c0c6068c0117b2545c5b7934d112e213492a85bd292250045514aeb99be223c8848aea99bf1bbc3798bf919ed2bae21786ef240e50045754bcb8e064da2575cceb15c22bc23ffc42f0b6a1bbc37987ff08da5e7421747ff98aa44d45e545a58cae1d9a217c6ef085e1ffc2d285b50c721b5435a915f15462bac620c33725512bae377842f0d6a16948af8aa3180e16d437a8775228617cc60085bf067242dc83f8fd495cb214c763442f8b6a1ffc6508aeb0b6a1ffc31c842f0b4a1bbc36a86bb15ca4be48528c4098fb16fca9b4c4195b660b45674ae58dde1ad45724aeb8b6a1ffc31c85a50dea1bbc36a86bd0d6a2bac627952f1856310455983472f525aec60e8c492afa54dcb66981e9883110432c85b50dea1bbc35a80a9067207dc62085bd303a55f2620c639303e21ac5a1c77d29952bae2da87ff0c72169437786d50d6a310466f86592a5e1104a6288971132202442d84eb303e15042de85bf097a2bac054833903ee10c4c0e8395194e2d0c63e4aeb99ca444c5758ac106863b02889c6bd0d6a0d1cbd496bb18f933965679491194d337e62087ff0b6a18e42d286ef0daa320c66f8af12f524be46564cdf8b6a1ffc650c6390daa2f4a620c7ff0b6a18e4a62889909d6201e0bd942c8fff10bc2d285b50dde1bcc35d8c5519ee1ffc659982d19a20d0c6068659100e59e4644846b097e2b84b0f8cf0900f1bbc3798af70dde1bcc35a8c0d01520ce40fb918b2f9e04340d982450f7e1ea40b947ff8b6a18cc37786f318aa15b435a8c0d0cb20f848af8af703ee46a2217c5a50dde1bcc35a87ff085e457c57b442f8de61bbc3ff842f19ed1ff62df90d0885f196c37986ef18aa16d45dd83810c66303421d842f100e1ff4b93442f81520f6c2174baf9942466a3ffc5a50ffe1bbc5c08bcb07b61bbc627843b0cb216d48528ab3015210bcc2c880695cb457c5594abd865e088a3ffcc4115ca16942da86f50dde1bcc3ff853d157a2e6c28f8381088a436cbbb90f0957b4ddc44c84eb112e2004426853d0c72117455e8b6f088243cc89e853117212af61c0844524aa60a486985bd0b7e0f0cbb68c008fff31042da86390b4a1bbc55e8ba307022fc4b93865908760f6c3ff87fb0fde201492a85bd0b7e2ebc6624abd8b4a310457285b50c721bbc55e8be51736196421d83db070259543ff87fb0fde201492a85bd0b7e329c5d7d7ed2ed92af62d286b5188216d437a86ef0daa1aec29694ed26e2185431286230ce617cc28a932719be33945d78a910b7e2af2672c63907025c9c3ff88010fde225ca15874b03360c94a6c4cdf8d6a1dd419b85b50c721bbc36a92a91545310657285b50c72169437786d50d6a2ed46568bf9112e20046039829199614b4a7687750ce60cdc9548af097f34ddc2da4ae58b6a29b6bab93da8b4b1bbc3798cfd06561bbc2da8cf90c661bcc67e86d50b4a2f4c57c45a58dde1b542da8c570de633f43198ae119e616fc3e08bbd0caa29b453486bb0d6a1d2c44b884d243e15fcb58837703360d048c597cf2d6a06cc8e485a50e0a0e546458117239e0dd40168205065e027caa747c1a4c649523a4c89726ed1726892877d27d20c7a2dac6bd0b921bbc37a8ce519ce0d0c35a830105d606ccb1e8cdf188216d464f9113112e22645fc87bd09d619643a4938b15ca0ce40fb87c08e9314b42988cbd18ea110489e45b58b6a172437a86ef19ca339cb1e8cdf0c6a310436a8749111e477c94d8bf8a2271bbc2e486f525ee310261ed1df228e444a2e4c5c90dea30f455781f72c7e16d436a832b0e96223c8a38339063d58fe2e486f5187a2abc2da85ff0c6a30fcb1e8c450df60cec3b188a10efa))))) (q (q (q (ReplayFast.packedGroup 6 0x1ad446c8bb706320c0455988a31042303c57088df15e632149db810d05de06cc43e80a91811303e55988a31096058437d86f50de61b54b718720976f1bcc2da81610b720cf435a94c9156622943de921f176e33b404b81b32f9e0d0457981f7275230225dbc5b90de616d40b081b5014e003c19e94c91566228c41083010df61af435a8ae111be2bcc64281f7233248d49db48d98de616d40b081b5014e003c2dc833d0dea130c46c94c9190a2acc45288df109a5b8c92a8bb72a2e3006657978918112ace0b086fb0de61d8ca05865d15e62b8467648d98b7205840da84c30de61b5414c85b5014e003c19e8319190a1bec3b288a51146487c42588df19da4cbc98e88d891bf22848e888a50b6a1bcc5708af318124a6c6579517176e0f6cc0748d9914e1ea452b8a53099a45ec3ec91f7018a02ec0b743198df6195c9e396a523720c640ed917b019256ec3ec87c504d11c9637a86ef15c20d0497945b9867a058437d85b50c721b549e941b58daa16d40b081b5067a1bec31c93d2836b1bcc19e8161134e26ac37d85b505321b540da8c5102fe5324b5291b9025e0ef4a4c41b58de6058419e86fb036a2ad413f8301065e0d9c5e681752c6506d63798161067a1bec2da85b9038e06d462588570cba4c922dcc1fd02c209c435b86b92d3619b4322833d0df61b5435e86b504b602949618697284a16f445188a710961ea439182f523fe0bba0dac1b3038e025c625417f8df65334a289522814f16d455988a10efa4ddc3928ab3114e1ea4451884b114a216c40485b50dea1bbc37988df02fe312c053866918a261ec5e68633303d029e0b086fb0de61ad405385bd0b7216dc0d983952cd62f32053c1f70cca0cf437989a71356058437d82990daa1c8c39082f5025e13440da81b3233221f40ed80a711b106d637986bd0d6a16ec1778395021a2f3405484310a7e05c20bfcab3114a228c42588a70f521c9437988df067a269c4d5921f02c21bec2da82990daa1af435a85c1012e4cbc4378721036606d417a812f07660bbc08682f90fb247dc0bf80a702e1237e379921f02c216d435e86b5156a237c6258097265e06cc17a834105d5237e3798ae115691c9655988a709d622843be88a30b6a1d2460081610b6a212c37d92c50ba217042e786d509961c9440b86f30532303c5ff911515c2237a607c16109961bcc14c8c4098031ad437981611566228c2da88a10efa1d2437d884b0996548c96285bd0b820cf436a87250ba2173c45384eb114a1ef414c866503ee30040548245008a06cc62485b9181d31263798299181e1bcc14c866914a64452600c5b502c22acc451884b0df64b142e084cb2a4622843be87490de630046018669181130060b085b51566228c42586fb258a17442e085cf0daa132c39288a10efa1d2445384eb0de60a646008c41948e303e521911498031ad437981611566228c2da88a10efa1d2437d884b09964b142de85d10b9e1b5439288a709d60a642dc81b310fa01044b89114956705843d5c6fb2235101e2e8911482c3101c89681608ed3223c15ed14722120ade19e911e846746c43b341618b6a101c31c82bd0ed2225c11988990f42213436a82b715660ddc195858703360c040b042b78f561bbc2da84070c720af462b8769112e20046079829177a223c8ef929b196a0cbc119864504fe4dcc35c979115f219a4b2d82b70352072436a86bd0d6a31041754ab38f561bbc2da84070c720af462b8769112e20046079829177a223c8ef929b196a08cc35c83e911321e84275864522e60cac1808161041a107c21a854702f60af20b0c32f10ce0afc04a80f702f605823b4c7ab0dde101c62b85b50e9318e4a6244b1897e510215ec6ef0f560af462b85b509622ef420382330c721b5497b87ef282912c637782bd0f56334c11997f715f216d46508406857b1d2489e8ab30466114c2da84070c721bbc36a86bd0d761ad4bfb827f065e5afc156869b235242dcb7b86230cd2061c0c28847056e0af40d4960b230645c48ef835f2c820f5419b85170aa212c46248aa30ed23002624d801183a4a6c6304ab3880e0cac3778233080e16d431c8749186e1b5435c8bf10e96223c8ef929b192a5e444d2c3e515b51d262da84070c7208cc37786d50e9230dc5d18381065e09fc4d287c10e9616f444b884d100250ac0cd88672cb60254a069660934b0cac2034749a27a1d2419782330dde26844d2864504fe0ab40c3818528d65fcc19e81a915661da4929807f1892177434d47498b6a101c9318748a7b314542a88512855b1bd437786bb0d721adc35a864504fe5bdc1b382ad061e0c4485b965b24a6116434a973f0bf14e2e2938560a4c7498c36a85b50466213497bc64504fe0cbcbe952a981aa51ea931c84d0b6a101c11986ef0daa18e419e92a9065e5adc54851cf867a0c7a8d4c32f22a709fc9fd90b6a27b22843be8bf9080d3f560fb974498ab4c7c94d442f870218ec2174bbb90124e6a203c6ef0de6101c67e87abac7a08ca203c6ef0de63f5457b833b0de61bbc7ea8af70d7a1ad42038c890e06502c45387a90f563032203c6f30dde101c7ea8bbb15ee31548898cb32a2e3344606817b2c66457435596a70f4d444e9ed8837106a47bc45383230d56502a5ddc6ef0de63f5457b85b51776444c60651358bf21a6a889c3db301e) (ReplayFast.packedGroup 6 0x3c0da9306949f4a6c65b4797980a4a6c655442d87d2145c20d42b98c4a190c10a966c848f1e5c92a424182c216d42e58097085a09041238bb918a64e0c6588639269a225c4008c0b30520ae4007442d812e16d40b08241085a091c527938f223d293e2e08bb327063132216c2470b6a090431c81610b82025c2168bb3189a293c66494c5112e2004c148c04949f16d40b085c1012e10b460282410b6a05842e08097048e10b45d98c4d057232aa216c6690b7a0dbe322926e848f0dbc2da824102c2172c04b824718a632c43a4888f23be2062123c36f0b6a090431c81610b82025c1238cab189a531444791df0859206694d8c0a8ba341dc2be90468b6f1ae435b862f0412107a216d29b18090dbe0b085b50ba217042e585cf012e1aec1f4836f19de3134321842d0b6e4b94a8b911d0a2e32ec6408c050986292c5278cef07e6435c05497f715dd16de21685b502c2170404b836f02f63322216c1610b6a025c2e0836f189a090431c842d10323322216c1610b6a172c04b85c106de33bc3218c4d07d2090436a951708a6145c640841b098611ac1bb8483102e5ee21b7c5b5048218e40b085cb0b7a025c35d86b506de16dc338866918162bd4629842d2236310497295170a2e4c9c64380a909863a4c2aa8edca2374474620442d8d6a16f41b785b70cd21aec88d911d0859446e35a85bd06de16dc334842d012e05842da85cb0d6a16f41b785b70cd2297452c8c530ce22bd4605861507d20fcc2e885cf0d764b94a8b85171976321c05484c321af14f40bb81791dba1e242a9880d089a3b5a620cccf103306d49be94c486df05842da85cb012e091c6298241072a18e436a832b0e96225444c882109d60dbc66781b50a8a10b60b080970b6a172c0bd8cce86df545c64386ff2691091e2de86432a0e090404b85b5086a114c1238c3b2236489a123c5b50c72058400781b52a8509060b080970de6316421681b5001e16d42e58cfb0b8233d433485bd048232dc608929b25b2477c88f883b0c861a4c21a92ec8483025c3798c1102c2025c3798c59085a06d400786f50d6a16d41b783c3072a172c67d85bd0b8233d493d866910320e7c12086930c864d145df4241812e1bcc35c97b1086a06cc13180dd08be45cc0fa824715f6199c05484313036090240cc3950d6a19a404b86f318b205842da86d5191a1bfc235849510322084407911f107e21fc32191f89033130c37f8818885b1bcc0b085b50b96025c67d85c119ea10b4402c6692d7d10b604b86f302c216d42e58cfb08a62efc6088c590c7610d42de98152ea21bcc04b8afb0cce0f6c35a81610b6a0dbc1ca87fb100a02a4216436f8b82172c67d8cf50cd2610215cc3db0b6a0e041f9863902c24ddc4228c41112e22544268801102e495443c84012ea216f41b785b502c249541c083f30dea1b5435d917b2306435c38f908705660ae484d81571e99460e25e855b091a0544810436f812e1bd435d83c306de0e441c992b10d6a029c6439621190145ee86d83c306de0e4c873851300ee10a498a8ee4a2a76164440513da66a523288fc0972a421bcc5df86d515c22b8c54a511b91224dda889c17b26d902660bc809902b9312619292a09883130c607c381269a4d749bf48df8b82544a46cc5b905f11e5e930934c8e7f172cb8545b98ba20e6e0eb96b086f757143cb4319a3be4daa15dd39f16c906d6265800e821f213492a40ff898611acb0e40a78d761ad4a6b4097821e058437d85b5067a025c9e892a0812f0cf404b942502c1025e0b08319067a043c05381b5001e16d414c86d5114a228c45088a7109a200490f8817224a1ea418f91d3063a07d4302861103f607e435880970b9e174415d83812856122cb95840107f6067c07f80c302a21ebc3c2804102dd0aee2da81610b82172c37986d50b720aec1bd8a9315e6114c8a9437b82c216d42e586f50de62b8439296e2812f05842da82990daa49542bf8581006e0dec0cd85b90736025c0e6828c8b731bcc35d83010b722b445498651065e08ac88e809f057e03940a345b98de62b845d8826f0ca20cbc1124319821e058437d816d8cca07dc19d87631142449418f410f91b2303c0ba8161014e06d4007810f0daa16d437d873f2816229442692f7114e1ea40fb822f02da130c37985b9067a444cb19816f16e20c645ed473f91b205840da816d098612f408786f30b6a029c00785b9067a0c9437d86bb0d6a303c0ba81850e4a23845618ab311be1cfc2e08763249e229c08694d4981f0c945dbc30106cd05b60b688d984fe043a0b6c161014e06d4007810f0de616d42dc833d064a1bec36a86bd0d6a2edcbfb88772fea19a43b188df114a229c46c921f0f520bd404b8367036605d4177810d02d92ede0b081b5021e1bcc2da85b9067a0c9437d86d5176e0bd41b381750e4a5fd43b188a5114e21343d492f702de2a4c0548b70976f058405381b5001e043c2da85b9067a0c9436a86b511b2237c334973f06020d9c0c28ab38cd21914b7b97fe91bf0c940b086fb0de60c04392836715da05d4b198c0291b31bec2e0865d29fe1c9a18cc6f32a2e2f9c0548ad0821f16d40b081b50632133c0bf8161036a0c6426786f3014e003c2dc833d1566303c45188df1042321408793b686331bcc2da8161036a029c00785b9067a1bec14c86d50d7a)) (q (ReplayFast.packedGroup 6 0xf8494d81bb106620c4394884d10b6218440b857f0b021a0c340880d0f3a0dfc0eb824788864d820ddc88123a2293a0c1c633303e110443688730fde212c275857f0b021ca42a4837f03ae060a0b8c16102e206d400780ff0de616d404b815d19f618cc120817b1822607c2209772831f05ec8d5938d285905c60b885b50de603fc04b815d19f618cc12081610daa545c6468c1109861bfc8d58659165a221c1bb885b0f2d05c62da86f301fe025c0ae8cfb02c22efc4228c1082bb16d49bb85b50c7203fc120809702c20a6436a8897112a223c44c884d1096477c27596b10afe46ac01a837f02ba05c452e82b9199e06d439485b9222905c60b0818f0d561aa40b8815d0b6a090436a8895109646ac44791df0376120c82383250566196430585b50c72025c36a8aa7180a467419b91628377058444b885b048216d431c8247303e003c341868101922134b5881d5031e1aa40b8815d0daa15fc1bf8377006a225442591ab111e477c40b87bd012e15b414c879d0b6e584c3bd87870fb21ed43d9880d10ba0f8440a88d902c2090407f80970dea1bbc36a86bd0e5212040dd48158b6a18e412087978d0210d4328842c837706ec3cb480d83aa06360c6819e83771a0c0ea829903762b4c054819f289e063419c8244837708bcb609713038e06ecabc8f248b6f2774a8b8aee848f05840c786a9048222544258817112e216c42680970b6a0a6436a879d12f618e4341868101925ac40ea857f06fe00d41238789101a112426585b70e511e7626797490e5116de31c86830d020324b5881d5197615fa0c7c15d0b6a18e412086d5112e21342bf837f2d6200d40b088951096216c4478247012e0a643908723258a133c23f85b9274a063c3ce85b728ce1a0406488150e42133c0da91ab19022064a8b89dc9977584c3ec88d899031c8426791df10322bbe94d89fe90331a04064803524792056224897b24751e760b0889510961b541208721036a05748d5888f23be03fc15c45b781fe225c42685b50c72090436a857f02e2058444a884b0e4211fc0da815d2356223c8ef82b90907196c04b848319022b845624483aa2e1964304809709f62fa215cc097057105c60ae85b50c72090436a8897109a15fc0b08895109646ac44791df01fe025c37e83230e42003c23f81710c121954643951709f632c20b8c6d50b6a058444a884b0482225c42686390dfa15fc39084cf0646003c0ae837f2356223c8ef885b01fe025c0b886810573321ca8b8819196105c60b086fd0482225c90f85a1072a168c44a884b0daa1c8425e85b5109a4cbc2dc96b1111e1e9404b82990d761ad4ae480bd0192031ca338c87096e5854086833702e105762da863904821b5444b884d0afe0dfcb5888951096216c90f824701fe025c0b082991772447c5d986fd0caa472499787210d061a040e684cf0192572207fc2410b6a057412385b502ba03fc04b8161223e2ecc191800f0572223c9bb43238dfa5fc215cc81d02c2025c07f911f17661bf415c85b502ba090436a8323172a4ddc44a884b0e4212f405383950b42197c5b94323a2a646aa15cc15d01fe090404b85b526ee225c447884d23be49545ce929b16e5057607f8241012e16d43798bbf24aa211c8ef815d233632da0aec0ff0de6025c0b082410b6a2efc92a884d110e46ac64686d502ba003c24188470c760c8c15c44838dea0f0cbb580a6864719a43368c1119ea2bec1ed81f7275d0ae615c86b90d6e5a642da80970de603fc5df838121b6141c7ed42b98de6025c0b086d50b6a090407f8bbf02ba003c92a884d110e46ac64683810dea1874312979b057232dc29590dc857303fc37980970b6a09045df820da9f649520aed255109a221c26592c50d524c0a07fc0970de603fc2db832306ee310415c815d182205840078435036a150441d87a502f6025c37981fd22ba2bea0aec1610b6e0c8c1bb8c41036a003c07f862d0c86090436a841f02f60574390943311110576007817b036a1aa42a2883f107a205c425879d090e1ca407b82f502ba083415f415d812a0c940ae42b982c216dc1918377188206d400785b501fe18b432182410daa18e482394c5113213ac15c84350a810c8e12085b50daa0c8c31c945b29890c8e0b08aef036a003c07f80970de61b540fa81fd15f60ce40bd9215224a205419186b109052bbe2db80ff0c5a189432184530a2e108410488768b6f090404b85b50de61b545778cb70c723b7404b86f315de32dc07f862d0c4a190c12081610b6a1b541bb8cbb208e114c2db869899770dfc1bb8cb705320c949508897112a2264426884b09d632ec00781b50e5216e44ff89fb222932ee316864308a60ae620d82b9083d2bbe23680ff02c22bbc31284532d7d0ab631c92f881ff0ab407f814a855b1bcc04b80ff0daa16d40b08241065e32ec7f78fed0aa20ab265dc00f036a411c65b846d260d03fe19786b90482025c0b085b50de61b548b986530cd219b407f800f208e304467a8afb060232ea823c1b5001e18e4a628897112a213440b884b2d624b14394819b0d520bd4bef848681ff090404b81610b6a1bcc36a951718820ddc07f86391dbb611c2bf40ff982233d407f8c8c997702a40b086fd04821af435a92c5110e21fc90f87a50b4606cc17782eb021a0cdc0bd81709883190c229842c95df) (q (ReplayFast.packedGroup 6 0x1bd437786f305321b5435a81710be60f8c29897cf036613246018c090dfa5cd49a095228993132c2648a471486060c67644c98dfa1704a8690bb06722bca1f1cbe719520f8c65744c7887a025c0b080ff0b6a1bcc14c86d50cde1ddc4fc89f517ce060cb1e8cae887b058407f84cb0b6a10de3a4980b11310f8e37e950c85670dfc2e7857e8307132c2e58182848f03fc236816109964c1a07fc2b301fe091c2da817126ee223c8ef84f907c22f22159c0ff012e0acc1efd63d18510ace04b963d01fe025c0b085b50dea1bbc1a182b318361ddc29897a90cde2ac42f98c4706724c42159c6b5012e03fc1a186bd06020bb45e48161056610dc2da86ef0daa123c26284b90482311c570945315610aee2e095368567025c21b80ff2c7a30d20b8d63d012d03fe123816102e216d42e5863905664ddc44b885b303e223c8ef809701fe19cc35c86b709f24e3c1ec949d16c90ace15d8171012e03fc12381610b6a172c31c9377112e216cc0f82b2857705c407f824702c216d42e580970daa1ae437f84c5099a54344408bc30efa5dfc15d42b397865ea45e0428d86421ac427b41718b6a05842e5824726ee225c42696b1033605c421b809701fe19cc36a86b90d6e52745e2865928ce098c6724171886e2de412381610b6a18e49bb889710b60acc5e240ff848e058421b85b50daa0a3407f8bc50daa16d40b08247086e0a3407f85cb0c72025c1f19377112e2254447884d243e216c42591df29a213341ef8681088a2a1ca908b7d070605c21f1c6d50de616d40b08247086e0a3407f85cb0c7215b4328852326ee225c447884d10b6477ca68837707be1a0421a841b07b221840fb8a9687bf182432d84f9155503fe2e58639087a18e42b68c2301fe2ab2146c24702c216d42e584370c7215b414c84c70cb2132444b888f109a216c8a394d12d62607c341803713162ab413281f710c20f7c1f1832b051a0c82264cbf9048d10f621e981e898f091c0b085b50b9610dc31c84c707e62f1454b82bb088a196ca9344c7886e2f140b085b50b96091c31c80970daa131c2988bc1099a2d0c44044c7848e05842da85cb012e1b549bb8897112a213490f884b29a213341c1843f27122a5c0b88bc6887f0d0c04b443db0b221aa21bc0972c7a1ad404b915f0b6a091c31c81610dea1bbc36a843d15622a5c2e5843f155610dc2979533155110fe12381610d6a025c8af843d15622a5c2da86390daa1aecc16852d150e1dd4159833706561724435443d8b6a32841234437a6e22baa15fc3e11faa1f8c419968927d9091e04b86f50dde1bcc35a8247057e2ad419c9521068658f48c585f329262f34c3d852f01522b92123c6f3179a091c379809702c216d4377843726162ad221bcc39134e26ac11781f7067202a43338437170610f460f817d185a614499383431d8910f624784c509723b7c9938fe6848f1bcc61c809702c216d41238c2d0a622f3460f86ff098a5434b1e8c50886f15b431d885f2569091e3798c39134e26ac2da82bf156a2f340bec33907c20ae40be87e31066091a0bec17d0152199c19c81f70ada1ef44048fd5275209149cd8633039e10fcab942bfa14a025a15cc3e122ba1e9c8e89125048f13ec358922884831bfc1cc865f11bd03fe33383e10ea1025e07f809704822adc2da86f319423162120c0ff012e16d43798c590c72090436a8161048e2e1415c832b2542225c426857f112a212c90f86b52fee0d045708c3b2f9e313426681b30dfa58542d3865f07050ae607f80970de63164195809701fe16d43798c590c7209049508897109a5ac40cd88990f42216c90f8c5306020ae455b96910d060cbc13182bf044603dc04a815e857303fc04b81610d6a0d0457097cf2eea3132123c0970de603fc62c86d50572091c44042b9899e225c07f8097086e30840b086d504821bfc39084c70e460ae43798c590b6a21349bb88990f42025c37980ff18b216d40b085b9136626bc14c88d90fb247dc1958098886f132429e85b5012e1bcc07f8c590c7209040b082990daa123c21b8c4d0dfa4cbc390812f26ee225c426857f06fa134c41587db11b110de07f8097086e10f45e744838656484221ec3db090619a42da80970de603fc62c86390ada1ad45708ab701520ce433381f70c261e340d9880b2e1216ea21bc0ff012e2f3c07f8097091e132429e84830b6a1bcc62c8639136626bc12081610ada1b5421b843d0a861c84391812f0f1616e44238c670e4a2ada2a1c435090603fc04b81610dfa201462644cf812e1bcc07f8c590daa4bf2264c09701fe30ec2648439179d133637f922a899316d436a80970de603fc62c8c3b25fa225c4008639099245045e744c98de6090424183f3099214a483d91010d2243c2264c09502c209042da86d5012e1bcc07f8c5925fa225c42698090336098c55e44838b6a025c37980ff18b218e40b08c5326ee225c42d82b3179d0ae637f84c90e410ace32c873e848f1df497e41bb81521e0494d41718dfa19842d0415d82f6150a07fc241012e05842da856d0de60a6436a80ff02ba33ec5398a6f0c6605c465b81bb099a133c159865907c2293c419884d10b621842c086830d0220340ea824685671bcc0ae8097182106ee04b815d0de605c407f8cfb048205842da86d5182232dc236863314de29cc2b682990cb2) (ReplayFast.packedGroup 6 0x58466893f107fe150c1938b450b4e229442684ce8b4f05c4669816119a21bd464a91b70e065c0463543ff82c23344199864f186e07d40fb8adb04de08a45f8843b07fd150e0b88cd328e62fc2267cc37012e594cb39819b285632f20b8c16119a205c466584cf27f22b6c32d86f5192a193cb61940f06662d1437897e9186e448465e8ba30fc62e845f844cf82c2334419385ce874f0f141d3417182e2150c0b08cd10c82133ca0b45438fc64fe456d81f70a85133e0b08cd1064a0c9c26787568a871ef437a8c9502c2334433591e518d6190425c85a710161ea4117854304c61a6421a8bf125ea199c0548ee102e6124c2184543a7522fc2264c2890dc6458a1f1c32f16dd0d1e382849882c3132419586f5192a169c405875107c62e8c3a78897111e487c8a385b715b6058418f831d2f520d1c30586ab0a8631ac0d981c717e246b466243e389920f8c33985b715b50f8e32884c90dea32542db8adb2efe07f41a2826f0ae248841f1947727c6089c19782c88b6f0cacbd591ef113616da3a8c4c90c6a58f46654749812e1d1431383ef29b91cfe3a297550a29063e19e818f19a50bc61788b448e530c9c9c0472583ee4ea4943831e8deb169c41a93db186d1ab62b6863923aa4a82323c6ad0d421a9c357915487ff169c401809507e60ff41bb8381197a0ffc29486f10c8e100c8ad43ff8b4e200c04a83fd070232f437a890919a218f41ff83db17e11bd62d38803012a0ff41c08cbd06ee1e841929191168a04040af44038436166a1fec4030c060ff2379c5730ae217e2309c33d098d132666984c90c7a2e8c31c8cbd0de62d1419485710c26332c37a8adb2f225a5c64a46f599a60f9461b46f397da269461b44c98656334c19e8cd30de61974662866515b6184c665975b197a1b7c26446f399a61bbc0fb8adb0b6e223c88491db2f7a3312377d2190dde1a9493846ef8ec61a7c90c461399a618d43098b452c460ca4371888f2412442456d97bd240e3312309d6730c6a334c65e86df065648245168ada8b4f184c668832b0b4d19f68a181c88b4f184c66885a7199622649509623197a59cc5a246138c26334c19e861319a6229c26346138b9e1f940c796288b9f5b0c5a245b98c6a1d2a2dbd843186d169e44c85a70b6e32f48d78cd117da2d1414483290dc64fa43f283208b6f169c13b85b70c3618b48f4927707a616e46689511227e10146fa45b98b4e226442786392d6e1b7c99d45b78b4e19b444c93df26ee33422d3c5a715b516d6332833b280e48a22d3c84f04fe169c352828705122d1404b93f3060259cc1978cd105860d9c65e863902724bac8d445a7ac7a334c19d87e52451152638187628a8707f41f144cf812e2d12264d363098f1dfc5f844998cbe46b224ac701236910fe0f382e8886f1ba408082aa885f1be4380918f19890f8e339922486471d14b9042b38d621aa419d87e7245109a619e8762848359d4bf1967b0e95063e19c8171a7f22b6a0b0c3372cf231acb1e8ccb17e20f6c32c843b08560e541cc9105198903fe04b803d00760b1204bc5b501fe063c536818f02c203fc0b884c30dfe1b5404b872110fe203c24a91f0812f16d40b085c10b7a063c27980ff02e2123c04b86b526ae10bc120866b2a7214cc3b8424182c216d42e580970dea1bcca9096e2831f090413486b5012e063c337816101fe1aec191982d001e10dc0b8418f82e2025c35d8323305a058407f800f0b6a1bcc36a82990566063a191c16101fe05c426185b5087e0f8c607832287c710fc0b080ff02e2130c37f85b50de61b5424c432396d60c8c1f1800e8933300c5b885c1299e21e20c7cc030b82063a1f1c16101fe05c426186ff012e16d437986d50d6a2a7424c97ad181e0f8a24cc0970d6a2a740b080ff02e2130c37986d516d62dc48888b6c84d309a40b080ff02e2025c33786b509325f1444a449997f21bcc1208be6892b043404b86b5087b0d0c8c5426984821bcc5f08be702c205c437f86d501fe130c2da85c10e4222043be94048483058407f8171098611ac37f80970b6a1b5435d86b5053210f4159800f0482303c24c8821109612543909523072a16f4bb684c704d260ac65244c7953a60b45d644998b6a10f436a8639282910fea908096887b025cb1e86d50b6a058407f81710986090404b86f30d761ad421e800f087e2114217982d2a4232a221fc4c3195e0f8c296936e887b1b542da816101fe05c426186ff012e1bcc35a950d07c619bc21bd7c5107e201a217c6f3223e2ec2203cc092e6a300a159c46b0dfe130c31c8749112e225444c884d102e208442584eb05662ffc24c91ab080e5b521f1cced04823022134c0972a422e5a123c56d085d067e0ea82690f861ec43c48007033d08c6022959e82e3025c1a186b5012e058407f8171001e49fc2da86f50dde4fe43ba91430a5e14b42f98231157231742e0867c846316d4123809702c203fc0b8800f0d6a1dd4297914327f249fc36a82ad15322f5c1188bd4848f025c0b080ff02e2003c35a87750a5a14bc9fc927f0b6a15b43798ac318c632145ed81838c660afa0b8c0972c7a091c21f817102c203fc26585b5086e03fc0b085b50de60a6436a89d713a632140c18bda82e3058407f84cb012e16d4379843d098e05c4bd4963d07c505c6263843d012e058407f84cb0b6a)))) (q (q (ReplayFast.packedGroup 6 0xcbc1b34aef83b603141364aeb9b3215f46d74ae58c3e185c34a4a7385920baa536ca6d0b7a185c085861f0d2929b613f810a84931b0436785730aee0bb4124947484f709c413d91d682171ae40858a6d0b7a49d45394a6d9c122bbc14c8aeb15ca1b043678ae12ad629b41758b4522a234f25a2c5730ae217cc1a686c10d721ce414c956b22a236045a284db2ba24fc446f8d32968b4fc4578c17b19a929b65758a6c95df2bbc5788aeb16871b3c57086b9065e55e41614af195ca4fc45b14aef8d7249d497f442583da1e741ea842495cb2bc45758aef15c216f4572810b0c6a1b0436785710ae61ae439c8a6d07aa0bac2fb834103da1b7c36786b91b9236a4abc92651aa20a84596cbd315052bc62b88aef15d6042c31a86c10d9e29b462282eb0dc20d045e98ae895df2b9435c927495cb2b940854aeb82160c24572ca7325fd2b8636086cf05da51d41a08abc95b736a46e482a11aa12af60f391d6955315c42b9807700ea17da539c57314e6172c2df8cf294e715c42b996c919cd291e33f8dbe8e4f1b04367824f04960baa085c5710c52185c2bb810b0e4e291c1b38305060206c41124a47948e15c4671857319de1b0435c826f15520d3c5394aa9948e1c9c2b88ce30ae633bc36086cf27e209e467d91d705d65f3c1848b5d04d20ca42e08dce948f15cc2b885f302161c9c18485730ae217cc36086b906ce277639c83d525bd1c9e2b98cef0d821b3c2b886b90e4e17cc1848a4706822bd4536873905de0f542fb807501622aa408b8c8713ba302a554d5cb181602a46954a478ae615c439385f306121b043678a6d05d51c9e192857119c6296452e857319de2aa417a83090602291c1aa82692aee2d7437e86d90b82369c0ce8dbd018a4fc467d82890c721d2c42f8897112a03f4426884b257215fc1dc8726955315c4671857319de1b0435c8a738e6e09a42e08e0884d7078c1b2410b8ae2338c52f8a5b0ae633bc36086cf0d7205d4523810b069a0d6417682eb026629b439b82690b8255b46e38dd704d629cc0de8aa786722bd2539c61f0c524ab48eb426b86b215cc677857119c617046de81db14b2297403e83ad07a2475c6f7822f019209ac0938d4f026213644214a6d8d8215c42b986b90be6079c39c8a4f87aa17da085c175148e15c467186cf0d72293c2de93f119f618e436f810b0582066cc238580821755ac5ae8dc1021634f2527c175148e293c13486c10d721cda527c57119c615cc67786170d721c6c2e085f31b9e1d5c1958cfa948f15c4671857319de18a430b8309060217cc13495770b8236541ab835b044927762b9857501520e641d58d2493af0d041b249ababc226961e8846490ff21fc0b0497bad8e314a4b6c3d30de5242626d941e91bf2d8c0808c5891b318743128694910314bc3ba487f801e30ea43cc3d124a613c2439c3d1246d05c6007817090db40dc87c853f21e1071601581c5074921ae37d86db036a0c64a9f485fa86e1d2a42ed479227121162f785f100fd20fe02588239dca3e440b1903690431b5c8884819a1e643a42148ee6902b11ccaa3480d8e1613c2405c06900ca13a2403c66330ad2016032806909d91f9e0b19023085240a23dfc5db2e951eee19693ab2eb20aaa3cec03d2bdd1e5e025804f09751e364b6896b00591e06934873c8eef18e43768ce28ea30e048e345438702150a37ac719052a1b4a355c33d2816449c91445cf867e58ca2dbc4931f2516760518645010d10be19f90bc87ff12a4289426984d233e419e826919f210bc45091250b6e09a467c912d19ed0bc61a185f484d30bc4134952119d509a619c81f7045e09a429e859d180e02a435581b307fe320c37a8823243e54dc25c94211dc256fc83343ff84d20ffc6568c070a7a14c48f285cf0c462ed422e97a308724c9c76c46f5980e320c382839904d2313ca1091a68b9f0ffc2e78cac8d570ffc6568c07015209a4330822f048a1eec3df885710160d1c9d08c83176a173ebea985087ff173c35583ff106e47bc2db833905e11aae67b83ff106a2264309c32b27fd173e1ff8cf9106a229c903842f19d60cecbde8af08b6f5b0cb148b588b4f03aca1d42f1a7f22bc2134c2f102c209a4656978d189d0bc60b08cf906860bc2288c6650ddd133e19991be856f4fac9a7426984d2146467b8517176a18f49d3832b17a61d2c578888f2212451c15b96f919f10ade19582b684d3133c67c833d21fe09a467b84cf19f214ac6418c073002228489296290a2109a62678cf921fe301c2958c830cc61c0c13488a106560cf49d385c88a8704047a34511866a2d62267c4cf0c461c4ca7644cf8a5a5aac28692a50a221b0c64194ed26e2301c3398ceb07560e645788c07264e4cca178c75f0e260bc44198809098e320c60393f90eea1dcc8a18af10a5a194c6758cad073202a41f08432898f14bca49442f8efe301a178ccf905e21dd21ffc4f907c2301a178c52f0a5a320c6568c07031f11bc96e4161831e05820b8c33d02c31bd464a816119a20ffc28d82f102e2334cb1491270c250ffe2678b4505120c9c1ff831b23de22a40b884c719a50ffe0b08cd103ee2b6c19983ff199609c4336816119a24f7c2678b45064e0a24320817119a65fe4a478c3703360b243748101085e0aac3e6946e899f058466883ff27e6332a1ffcba30c6e) (ReplayFast.packedGroup 6 0x37fa601cd1b018602e46c68deb0aa237b25acc5730aea0eaa55ec3c52add20e61ad8248817302fc05c88392b3633fcb318d04907302e46968081240a20e212fc5730aea097a348c3d30d2120e60628dbe8cf715c42bb81cb03aa06c46d244d7876247da224c3b523ed04ee6ee94a91bba15c42ba96051bba37fc2b885752b3204ea16dcdab04264a1209dccd10276112416d81d909ae077433d8d0d0422303c69b467b8c52185c6cd8b592aed0b6e09d844909ae33446a782db2aee0abc0a98dce8bab033c57242db99a24a1416882d71bae05946af413b8892135c09d82db1af2564c0ec8d648893135c22485d5027619ea2eac4491bba37fc2b885751a8e0e4420b8d9f1a2511262248ddd0ae215d42ea83911bba37fc6018cd10a7e105c0a88d108bab3344224853f09ae37746ff8c032b1604ec6d044499bba15c42ba8d3f1bba37fc6018cd1107237fc6ee8c03180a135c2ea8ceb08922af4668812d05ea33146798c9f00be20446808d432dce35b2680cc031a0204ec16d8d7c9a033514699844d085219fc68e93171a7133ce6798ddc998b37fc6ee85710aea367cacc8d1a88932af4668812d05ea377460185710aea55841c8807b082e566c64f805f1022112468881511b41327e0198035006234246804abd9aaa0b5c6ac4839816a349cacd80812c0117562ea88391a3117566ee8cf31bfd135e6ee8dff0ae215d455e85d509ae566468c44d79bba37fc55e85d50d821ae439d8cd11aa2300c60285710aea0e441e183f3082e343c6898d111a16011c38f853f018e058428e8517193e55e468080332b1a135a64fcd0f008e344c36086cd096e340c24989cf2c352af636086290d9e185c2b98577193e07740ef81d903a636dc6ce8dad04222af4abc917e993f371c0ed81d71b7a369c55e9579049117562ea883999a237740a88d4f198a35e22eaccd11bba17540a88d3b198a35a22eacd9519a21b0435c873b1aa237746ff8c03180a367c2ea8d472ac201ec33dc2db1ae5175666880bf006237742b8871f02aa0f0c0b08c030ae215d4ab0839100f60fcc28e85171b42135c0238d592af2350a26bc5710ae6017c26b881110721134224867b193e17546538cf12d464be264fd8790b7e1b8462a8c9e9b43351416d8d709b3f05446684d9599a237746ff8c031b2a0544ac54ceb99d637726caccd11bba37fc601956100f60b6cada4d8188ae2aa20f9c1f323f5342668495931a15038e02580e29aab011c0228db09aa304b40958dc49a4f031c69342538d821b3c2b985770392094c1764d259bee56dc6f24b538ae215dc9c981b0969715cc5a58d2518d6172c5a94d3f87e60e4269ec1e30d821b3c1794d258ae6367c5a54ca5994a058267ccbdb138d1a462b885730d224b7a67bcdf30926356a67ac46b091533ce2b885752b3133beab68269148f38245238df099d715c41e146858c3e15c430b85730be61a1434c4cd199a23812673cded0852378a672c1332831334e0a0818899a337746cb956100ee01ecae68dfe9997034c0c44cc581ca558403d8104997b1b043668cbb8096013c25b4cad80924f0a17dc1d105f532a62098528994b15c42b9957481c7038c8e143a78ae615d41d34ca1819a06220f1c1e30496475a64ac1272b81323615082f899070cbcab54ae5849e4cda55ec6cf0d720844161946884f7187c30b827b15ca2af434a4ae595ca185c93b91e91903079c4b64ae584ee1b0430f86290d9e185c35c830923d20d04176825d06ca4a8c0688ae52b0e0622635c5c10b7e09a2627c683237616e24eec6c10ae215cc35c89dd0e6d312607f8914986f18d431c8ce2981f05446844c07864e0cac5b14bf997f2362a602cc0507820efc6f44c05a8aa37da601c5710aea555a5fccd830b3e36525edcbdb1c112fc631c86df2c764dda5f0cda3090234da5edcdb50b3e379a5ebc2b12aa52f567048ddd0afa36a25d0c6e51741042e9f8810a975b358c536c1511a651a160f886f2821729b45d681f302160c24180896d2aee1a145e4c61f0c2e0d5434c4bad94da042c5d68bc78c3e185c1aa8694975b29b40858bad2aee1a1631486170d092ed6314861704552eb61808a6c97470cdc9284ba18c721f025bcd5631aa12dbe2bb857500d65d925acc2af04512d0e89e8722965b355468f81631ac52bc60f381c895cb491c5784a6da48e042c36086cf14da2cb45a1834d15c92d0e0858a6d16b22cb636086cf04f60d4c1754af18d821b3c572c2ed05d604cc30f85710c2e15cc34c869507a6036c0f394bf0bf12b860eb81db1b3529b65a186b914da2b8408586b92ca609fc1b2857116a21b7c31c834116592b86b298b6294db2d0c085861f0c52185c14c8a6d04fe089c5bc8ae515c245446c08b6f06825afc57d8af12abe114cac78c1128f602a468f4a6d94da2de619b810b16d709fc1b24a6d9686042c30f827f15ca5afc5368b6a96df36846e182a11a7d2dae0858b6d0532042c57091511b0205ecb148adf23de114c44d93d5152929b631486171686042c13f82270072491c53685710ae615dc2ba94030fc647bc90f889b16d633749ea8bab0826027c6fe802d17fa2b8408b953718f12dae6248b6a96db0d0413b836496d7042c13f8b598c522d0c30b82249687042c30f8617168651a4ab586949687042c13f810b0c3e185c5a18694968b)) (q (ReplayFast.packedGroup 6 0x21ec07f817f11720e9c474487b91421df432192af27f91e66a05817f11ae201c45e476782fe50e43b1866311790e9e19d9402855b05fc1f288d4835b00f401f982682ff05fc01c803d10f505fe15681ad074e1d9c0bf8abd26d22f2c37c8701270624cc494893b06820c2462442ad8f3224bc3cc888102fe0c241a0870d035a27841d38767157a4d344479109240e1d844f58703233a53f44dc41ad874e14f43cc874700d601c44e2851f055a117c0d690f0855b27141d387990ece25649c1891c835b06b41d387990ece1b8421c892f055a2d4a4e2c1ad074e1e643b386e107e62d4c31c89c513e24be44b549c5874e1d1c4e2817e835b0e9c29e87990e8e01ac01c803f00e219dc2328c9f00d601c433b853d08ca1e641d387672686226427586350e8e00fc28f8cad035a111486684810a8132b63cc8767074e1b8449792f91239327e291841c9893136c8ce8738980b0c2439e49738202240a3e0c10111d11e661d38767007200f40fe928b0f320cbc96b86310ca230144b989cb0f8224fc482875188d61d424b9c3a70f320c943b386e112e616e2602c03d007207f496b861b002600442398c05028e1452602c03d074e1d1c01c81fd25ae194430d8abd0ebe004c008852b0a52051cb2347c182fe1f043768c0496a705fc6248a1d127e1bb45a94c49874e1d1c0bf803f24da01843218936938b190c03043a78ece05fc01d8039007a00fc0378071074e49ac487810103fa4a2c4ea97bd25ae295451585f70ca227144a383811e952f8604b83130e6d2d4e01e803f0c92166a522c101120927de32b868293ab00f401f8be0938b16f42df8a4492e72af44479109240e5ef455e89c52516617c51d4767874e26a44ea817f24d623bc3718abd03fa4a2c4cd86570c6a1d2c8da8897111e1c0442d9109132e25cc3b349d582fe49ac19488ee910305fc55e86570cba27c494c89ea8f8300f401f9387180905fe4408abd02fe1f0436b86fb13aa27dc32b8635236927de01c803d03fa4a2c1378b53127d275655e817f0f821b5c37d863d18924f4a3e0c17f007200f44d086e103fa4a2c3cc826f04d20c9411386350ca2192c4a18a250f8216fcbde8a4092e70cdc906417f874e05fc01c803d128e21ee0fe96ae82ff0e9c0bf41ad807600e401f8e172e1e3d1a0bfcc9f14c626a40bf84c313aa06b438c84bd12e627dca92807100260044bde814710f525ce53189a9157a466c41a88a7299a25ca0bfc9a914c61b6c55e86fb007a00fc9458a55299a05fc4518a2b1096192cc268720993f2af453189a902e206d48a28973a51629520d6cabd14c61bec4d4852b12e627dc33181ac98eb23f42e589048f27010c3c94c71807200fc72b90df07f243d2624c33d15792916a488a44981f170c50b4b438dae0a8c1508b42980b4a2c50e4c038c6a1d3a146c4f90c220a32572c63d26552af655e916915c929ae53584f697f340748178f16829f00ec009801109e6053c7854be18dda4e1a5a9c651044d2b965a989b103fa2454080803b007200f401f826f1e9a089c325865115ca28ca5a9d26b15792b961c08948957b4fe4572829906022af2572d3f9122a0a245a98a6913620ccc538928b04de2b9452d4b53a7f2134c44089b100765d3c79e4b3f82563cba572c039007a07f4bde8227149a192c37e8b3f14652af648a828f189122061928798904f00f401f86492ed2165c37685fa8ffb10ec3fe47f78e32025c14783228f3309bcb7b473b8de2534a07fc28f060203fa1d3c333074d1a4619e828906525f8a269c097051e5e821d3c1fd0c9e56ba130c04d009218b4311826084a7079c1e485b10bed078ea2280972bc506a61a1888080bb14a46e5852280b7433c21490c68017016c02e8c0500b6002c05a8cd28017078c0d4805d00b6002c36086cf0d722af41d382531be6378467b84d304261a44160873b1bfa56145f0957089a7016c12981a9016a185c31482250d9e1ae435982c316a5094e0f1800b042a36ec05d94771a51078e9f8800b195201720d4c05b00ba301405a973280bb016c00580b500ba06a40f1813b06ee1b34367861700b257cc07a9733037310b40a541a98492002ca3b81b880bb016c36786b900ba5614a8d800b00b60174ac286c10d9e084c0d481b904a60bba02ec05b0016017402c81e386b606e6ad58d23017a36e202ed59300b6002c05a862900420d5c1ad888480b702e405a805b00ba363405e80c91a4236145728d3c80bb002c02d80b92cba364202dc0b91ac5016601c85770aea32b2005cd1b0016030405b8d23016a4c546b3400b8492346c05b80b90016078c1ad8d2080170924413869109a62af41d380b900b2017402d813b18060d6c6c78d8317f2362c1b58493073a1e643fb800b0371300e12480b906b6355a55ec6c10d9a2af425b4be1827615c45f08481036a353c698857d18e9209e68d80c1018602e46c688391b71134e26980b519a6209a5acc61f0c2e211434a48278172365a269cd1b0172134c413855f0ab23642413c0c31be1134e68d80c30d821b3426984b704be37c2269cd1b01722d646018827181e134c6ab855d1ab5303e6c7855d1be5209e09d83770c4e185c211855d1b2d134e29e80c1016e02e402c805d027615c42b98c051a4236146c5869103c60dac2498bf9073a2e3463887f10702209c2694c058aba) (q (ReplayFast.packedGroup 6 0x13c4265974f1ead043e017987114d2018439d8a3300d601bc03893f329be17f42338a5b1292172c63840618e8200bc0bf8011002e01843759651037615b40a786410eaa146411d83f70216238c4a4826713fa18ec23e897907e2199c0878435229a07d4345927c821f5514087447d83760184b28802f07ee25240a786410eaa14644fe823b0dca16f492a884f10365b0cba790d8821f00bc0bf806b0022005c01f8071015a25e41d2805b0e1a043a02dc05b1d99043e2a6919b0e6a20cc2de810e87ef01840a786410eaa1bac383929f2cfa19ac2a7854d0d320d3c39c423b80c2053c32087550a321bac01789b109a61c1cb3e866b2a060fdc2a786931302253c4cb85bd2df9053e0dd80612ca21bac39d802f00d6005c0378071029e26c4491899b28ba1c1c1fb894f08c2265c1d285f7087616fc48490e1073226020a7c02f047611f428c89fd2d865d3c0a7447d80c21baca77423b83760184b2886eb0e7605fc037807128ba1c1c1fb85f70e6a12f423e823b11724b64464447d923a4b644ac423b80de1cec03880610dd6517438383f70bee01acb288461037600fc333823b125e27c44f583810ff90fde009801700e219bc9b891430a5e11f41d1823fa2da0b742dd423b88da018438381bb2ca21bac39d806f00e217dc39a8909097a4b6449f89292c3e24ea0ddc0612ca21cec017817f00da01ac0378071247223344c8893728ba27944af81bb143a10ec5d741bb8e7600bc037806d00d601c491c806112be2644a2e89e502fe2334375967d0c82540cbc7854f137e55140dd8399142d06b604b94e080c30184017806f00da01ac038873b2472193ca0783330d6a56bc1a1942e80c305fc03088d7035a133c45c41ad82fe06b446a802f11c6517446494f7118106b60bf802f11c6517446486d9047e22e4a8588c080c3018401d803f13425b0c4838101099e61544a14061899e06b4030856d0c9e5b0c19988ef2b5e266c49184d32d1a0a2419381f50cb60f74ac441ad80c200bcb1e89b080c301840d6802f0e7600ec01c803f00de01c42fe8a5b0b9608ec1338f4b1c9a5d3c0ab8331213108ee017803b29be1474ba78f5880c35b0c36c873b00c20e0411d950b0ecd08ee1c0863b07e605fc035803b0072004400a803f00de01c42fe86870a5e02b4230937103921dc492a8f4b1c9a3b3c8689065108e29144b983f70476592a3b8c5cb0b8228ea343c06f00e217f41c0806d007600fc27687710b96291434389ca8ee30e0494140618e7601b403780710f8217f403084ed10d231d447488f50a3a43da030c06f00e21cec2fe817f00d600ec00887110a5e02b43b888b3127e018448e85cb01523992459c6230c2a00e401f851d084521a603780710e761f042fe803b10d2272c49485cb020214747ac486980e201b4276806f0e761f042fe84c310d2193401f80390a3a108c31193190d6a5392434c03b127e01842e58f548f83517411f950311d224bc56389288ecf134c036803b007e01c4a2e950311ee13b44dc81010d0f130c7a244d3805e26c4a2e898484cf00bc4a48381136108fe28e929c835b09fc3b340618f82248a017c02f30e206b407f8907064e134c0179871035a0ccc32795af06761cec512806104d218cc31281f52dee098c07f89070cca271489086f90e021f8c11f8a40835b00bc07f8267035a098c3b342678df601842698265120906b6017873b0df603fc26981ad11fa099619389c4835b2f2c269402f81fe06b448781ad005e298c132806114aa134c3328039007a00fc19d8bcb11fe28ac452864b10b6165c2de86830d0e18dc21a8947083e22f4b7d402f805e00ec01e886904ce3c82434c4d300c20cec0d68a55224217468f788a90b49099e14f830913c1099601781ad09a6199413196f7064a0cec0fb8289138a485c34f87c9157a0aaa017c1ad00c2295445984d30cca00ec017803f0ba2098c13282672dee0c94197890f067607dc45e8289138a485c531869f0f92275451589a902020a9c7a68f4306fe0d3492d8f1c8ba306b45a984d303ee06b40308a55189227545158633007600fc2e88c5510d227dc2be8f4d05460a8484d8355210d3156269866506120cec90b829d13c117460d6806114aa31244ea8a2b0c66134c332803b007a00fc79685d105461a0c434833b242d31260d68a63035a018452a84d318922f2c5154c4980c21bec0d68a5509a600f401f864b2322166c2cb890f0daa16f419d89c5053a51825e5c33b29912d4e07f890e957b04044d449e1807600f482582a31e652716144946c80c300e401e806110cd24ce375875680c306b41998645117a018453148bd8df60c9426981ad28da0a24197890e89a722f40bf81ad11ba0cc426988bd82fe22dc193817f116e00ec45e88c102023cf245ec17f035a0ccc46e476786665bda0d6c76703591ffe19482ac835b05fc0d680ff116d06b60d687ff2c451d9e0d685118c6a0cac15643e582025c0a156c33b07c906b615680ff117a06b40bf833b118106b6322817f0a2218e447788c1132206b44cb91db114244941d3451191de1b8c28891a30ecd14463a386fb0a211efe33487be917b0ab44cd45118c8a01844d043e583ee1442156c747055a0f9443dc64500c11e663708c5487cb21ec3cc86fb07c9220631f81ac87cb05fc1f288d690f72284892877d269a) (ReplayFast.packedGroup 6 0xce439242b986720ae2118c0350461230632297f8917b1b845e948b98266062245bc1332b991bd62bb86f48567199415948b38db64ed2440c6e521b121ee31d8cde854f1ba4153459781a202ba21ec713087911de1a28596852f0a5c23b4869812e594a160c09705810b1e04b82c68587025c16146f7812e1bda413c097290906f61a08273037a095a3fec0972a811f9e04b93388f83008cbb047ad851e56923c6c643293d1dc6311976e8ecf09c4bf9473b8dc24f82153c289054d1cd637494348d5b1b8cb40463f8c7e1eb2000c1230001177e01b95d68b3318dcb93459783fa488226bc0c709ad12a681c90bd02ce3b9a18dc77d224a0a249a7860506350cd619a897d071b01242cc8ee4866b165c19a806500c601240c4817b0b323a4a19ac3350b2e007c03489610bbe25d4254838d123e019403181892b2e05ec71b902907f24072254c4a9003e01a41f4864d2899177ebe6804f2802481c4b39105117d0cd689683348b33013c878842921cd0cd62cb85df066a15c42548975009a012c3fb828f06021664177870d14c9167e027804b0b3d177e2ef934712220cf464b877e8d0f4494b14459f88e6167a2efd34712e9166638d8065009e0124034853913b213bc26290e28b2f12a44ad85970a7216644c6459f8e1612da2ccc47302e2167c2cc9137003600640a34599803e01240258069126a0e2c2cc8381140649b4505843b1dae058c7c6459f80ca018c02780490096062474987e71ef516660278049219a3b2c21490c48b2f013c024881889f7013c025847322ad134e7c584291f1d1326027804920563a5421490248953019403181890a6e1236024804b090b3b9c90d8f9288fb4b941f4922d0ca245f216fc2df0da50b1604b82c4826b04d425482ce88cf00448c991e088bf177c94a41a1a58602c4057846508be022c336965681370044afd4009813600240d0442b908613ba1fbd7cb0a690f660758848854701dc03a85fa84770ba49f782ec83c7511c2d241bb8dae1b84615417fa1563b0c21490ae829b04f40f140ff847208dc83040719d563a8c11a8ec280df3cf40a88e4480db1944100809f044d01ae04196db28f5018624686a30909016e3f291ef106a226c8f184fa807f193c1118229007b064c0d8403b802201fc0a681f10e6d00e631f85e52ccd00be008804b2495005e370931f2219004607f8010802b1854312822a80273974791823d1e51004602d802f047601840bf803b007a004c01c914300e20054035801111ba22e44688635002e235c37e8f5f1686414a00ac03d007e1664b478596802301c400a806f02fe00bc01c9143039201b40084071805e00e48a181bb00de01c41fb85f680db42fc11e906a80d700bc01c91430026016c0dd806d00d6005c52085bf1449005e01c802f0376005a035c93b0b7e24da008c039002201ac0bf80ad1d8e0054037817f005e00e48a181c9002201ac056823b007600f47528e9d1cca08d415182a11d5a3aec1aa8eb480730d0c0174013805e0d0c0dd80130856287401795210ee209a402d893f002f01ac01c803f00e24f14b4e86150c464f04211854f08c9004e0dd806114aa10ac50e8639002a004400980170f1a00bc037807107b254841d285f71476119c4e581a98e2206a2233c23b0dc600ec01e9537073221547a7904d0efa0a8c3a543d9837610ac50e80150022004c00b878d02fe2354333806b00e211941ec442b80b606ec49f802f00de01c4a90882687b300fc01c805b037624fc0308a5502fe235411d8651083e0ca40fb83d90d59016e017952100b606ec017952107ef00f401f806f00e2275432585fb0b2d016e02d8965037625ac035807107e6118403785f712be16fc638405b82fe06ec02d88d50876196403088dd0c7a0f6c035807107e61184017823b002a00f4037846727aa225c404885b08561a041ca85bd07ee5db40e488d10b3e40f2233c03f21a50fde0bf803d007e16f42be973a80b700bc11d81bb00c20fdc52a86e308ce10e4504847d066e02a402d852f0a5a272c97389f080b701ac03881bb07e61184017801102fe02b401c8017007e4e241d2805b07f2383223ec3f70376018452a863d241e08ea233c1bb00d601c41f98461002205fc056962687ef01ac03881bb07e61184008817f015a00f421d83f701523a6a1fbc03b1ea608ec150908904760a8c84e803906ae39440a8902c87e318b420f402f87e208ec447914700c200bc538817f11c60a2419497b487e300bc0dd8a5b00c229c4b11823a84cf18d4bd9423b847600440bf806b015a23e40dd8905116e01c4232962d11d508ee133802f122a06a411d4267805e1c4c48a423b91ea05fc45b802f122a01ac008801700e202b4475952107464b3448141bb80c221ec0dd823b005e00f401f83f12c7a29a4519863f1102165cbb489b1149a16f437e82670c1a27f2133c02f2c7a29a437e82670cc215bc0308a710dc60c941fb96150e990fde0fb8061005e29c401f833728061f8c3f0884b07ee31044bc974712910fde0178a69258a283a1f8d63d04ce06ec11d81f700c200bc5388639064a0ce42644267805e05fcb1e88e2847700e401e8866837700bcb1e891480c30ccc030871306861dcc30a86252b5d053e38994e4821f0544712406d8ee2303a030c10f005e61c45348061141e01b401d80711362)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14b472794771da50aa64ae8a1b2a062a744de96fd13c5014eb37963d143500e651888b500722962002c1590306000c002895d0e0222b4029891b055225a48f588a10efa4d0c4a642a98dda1794bf7933d050613944a4405380a659c44b44053a3d622843be934d12990016001818302b2014c4c786e105520e541cc89bd09b6122c00289e285530c244c786e10cba1c040d5873d283a16f447d85a110aa1f2c3ab41ab806e00cc25e84db137a11ac8d3881f0911014e0ac865d0e02000c376805307324b54452921f00aa1682029c05100a659c44e4405380a21c04029897f0dc222bc376865d061249d42de85ed11fa061c07d8635114a228442d877d0d0616e402bc26325a1014ea0e80512ce2014c4e440558b7a49d2029c05111e61b8c99f920680a3136c38586ed2499000e0ac82a9139e06a40018a66800b233c965929a8007267c38089cf0c9a29840018817112a4d344a0951726d227ca001c6e10cba1c044e7853d00060144029805700aa233c4f99517128218f497e8bff112e223c26a8801243e4424415882903561edc00285a9281606da154c1590c9a298401b8033133e1b844b783990552299c96a88a3102e33d2154c96f0552204c40b91df112a4a6c9a689f3128214b428b847d21d10aa637084988307056432681830c760aa453086df128e213c40d83fd0932267a1fec63b0c9a29844a3884f1036200c423881d0dbe14f40188037133e10041fe81ab0c12112a154c18305520562245c70b2e3d112e028805300ae015401b803317fe122c26a86a910521fd4002844b0b7e168224cc037006633d2154c2a90dbe18ec4a3884f1006206c2c188510fa2211c40e83f3006e00cc2c28cf5091e1b7c2bc85a32ed61b940d9849912991b963868309006e04ec3ab88ed012e0a3ca4a927505de53040988d408b4750742d145858b060c2429e858512fe4efc2d1c75711d91616028805300ae01540188037080206ac5ff8609097a135439e88290b7a00142d045838d521c0438285832e5626ba2c1c0372c7a06a44a9859913910aa632682a90e021c1453781a913a50aa63268031006a269c43d942b13ea211c4289109103a1f44154890114dd0aa6326865d05524b3c46d42a9861219341178341055247242d18a530b7a09dcb42928e8307056432687550eba25140c1822f22d25fdc5378a530e0218cc2c1884710a220743e891c906820aa60d9800300a6015401a8033061252540db9465121a1ed414386e70fa60bf4154418391b61b944fa8183116229bc2c28a530c66160c4239109259d161622988db0dca27d40c188b114de1c04a0588a5109a00d401b853b277e243413f86e70d3616f42c248b18a5e25c44e996fd0b7e58f4529418391b61b944fa856f116229bcb3e89710306294a458c5791162274c26d93bf006e00cc18492b32c9a45441e18f489163236c37289f508de4b3c184930d073225c2372c90114de545c4e988b1259e229490f86e512e231f4a9b8a530b7a0c2448746e59146205c452884d006a00dc01992e5134e1aec23486c30dca12249b38584920314b4443c34327891eee19597aa8ebb00d401b8bf08eaf00d40198329191d1d563268a610c72251c3f78895254219341958a608c9b61c432684cf12811936c38864d081e27ca326d1af144600c401a887b133d160e01a80370b7e160a0acc90113d21eec5218159140a103e28c951082b3103c525890113d21eec52187571272193428d896302b21e6c88488070eaa28fa0acc031006605623abc40f14961d5c51f875d12c505660bd81588ebb00c401b8439100e46841fe47578f7661c4521440f8f76290c199890113d21eec521945d140a1d5c51f840f147219ac8ad97e923ca28544ca893913864d6c4b14757920227a43dd8a4328ba2814375952b0eae456c49c8615142a258c8f2899526b6270a207c90113d21eec521945d140a00dc019840f142a1bc43ae8939132a18dc22281b52e5e4d64030440f920227a43dd8a4328ba281401880370db253442e5884f109a200c44384cd1386103c49c844507f9253e01a80370dce161a480c94f0f76290c19396c31201253e4a786a50d4600c4019815f27221e6a4a7c0310066057c3cf8817132a233e236972a8f77233c01a803700662fc450a8bed12021b8c14487ba919f233c1958031006655fcbd541ab806200dcb77403984fe00e42f281ab0d3622344918949862e1cf24a3c035006e1b7c2c349438a365f42008c01116b1038e00880e290e700444394879802221e2422c01110891d26008874890bb004442e45938022164a34ec0110d3924fe008979692770044a3c49378022375249ac0112f6d068e00881a2925f0044b6949298022459a491c01124a5247600892448523004414840918022024248ac0112a91243e008953a88eb004423a490980224c3a483c0111c51241600892da9207004479f48fd8022497a47cc01124912236008888c8617004418548f7802245aa141c011050523d600891c29117004444548ef802245c2016c011005901fe008807e91d700448ac48e98e8a052a471c2290402051a46ec7432f4908ce11985b891af19cc33781c88cfb4fe433e48d5ab721d5a468d2e302d2059c7bf486b8a7a21aa466c27f1565232637087b88f5b025c3d644d7808e135a004c1d5001110ae0a0842a8e4b) (ReplayFast.packedGroup 6 0x19fc8804a0b80962412502ca051f4d2826c38852887ff1dcc0638623026e0ffa456c9b128ee22b2502ce8d02c63dca4f0d143132d26c64d890368bc70ce47eb40ff8bc601fa038c0ff00e2278483849fda2de40124e4ce47139227c24fbc5b105dd27ce36882ee9393391c0b289c893e33dec0b48e9287e318741f84415a95210524f7d4a913c90fae20e802507d64e124f5c3eb0125272e4e58fc693d3052c43849e58c2e189c20d49e38c2e189c21149e1847a415a4edc28f058527661e681b88223010c08848d780fa235a4eac04700863dda4e9c07700e613b246bc07909d922b64568f6e842f064446b4207842e081a4d8d2ab1e0d24e609b89b090e321c449c8e211ded043e0878efa8bbf076c2ef49cf975a341c5368d049397055471649c99c3a054477949c39ad6364207fc0ff00e126fe01181b0937b4c6c0ca9266937307a40ca82c928c926de30b8629045126c63a181190e2652da4d7d641014525de30d939c8fab18543ea491b92ee246c78b49779c8205540a98e1692375ba471b43c792ee246a10ec3c70751082e105821c84630a8411849a98ca210824d3c0df2bc9023604680b293430a3c162499f8ada15bc66e421f843e585a4cdc61b2e79174e373857f2fb6211a2bbc047008a01047504373806600dc0188e14859b0dcc0ca857684bb0b34369862904b902fe05f85d28223011c088491b92363bb40908f0e932b19dc588844115f902fe06280be8ba702fc06480c11c69173601980350062384a12ec25d23ad17162e685d30b8a3362063c0c71329265e389823a931b010c4c64973818a25ca4cacf9d1cee05a47b0496392c625ca4bbc12512ed26460ea81db1fe9258e06489628aef15dc369498f83ae077c822498d808a0104736498580862612468c8d11d92406c0b18f88930b010473540b7818602dc76d498391a62cfa4c0cf6d02ca3f3a4b8c97102c125fe8af90e49237049c092811d1ee9224e0248892818f246c0b381651cd102fe4bf80bf018e38f24bfce3301863ffa4bcc70d17c125de095811f1ddd032e02480cb00fd25cea2c8e8f1d5125c62e1963492df0f54277496b8c6a1b5c627496982423bd24b3d32701bd257e092895e92cb396477b81631dd5258e05d8e9092c3058c7b54111808239ba070c0e10221257e094811d1ef104b608f812d1de11126023844892bb08d411c8e5a92b3192c376913a92af04dc27749538926271a4a6c35b04260b024a4c6170c4e107a4a3c1d703b6410a0e9c94703a607740e7905c83a7251c82a81d320d9251e0e881df03b641624a2d05f039e41ba17fc1d705fd21ae236886a90e324e40aa887092831c5425b4939a5023bfa48dcf691f3a058c73f42df893e0b7a128c25126e920968788e5307f2436a26ac4d51049243637494269203025c2b98717291123ee1cc9537302e10c2479c1fd11d912462e1849091db15c4325862e91b761c40b04873809221ca469c129025a04bc78748cf882e51ea463d4b72a69230e73c8f9702c63d8a45dc34306c922d6c2f93cd096122c6b1491270a9103a6a2280e8915f476c63d48ad9f46058c743489d85125a82449c0cf00fd22468ed8c32910f0334067836490f7012c02682e890af01340f3807e90ab05ec9ed9711106d21460bd95810641213e0bd944a88030c9cb3b840081d303a4aa992d30e1261da420d2f10a4120ae0ab81551e3120a6a5390f2903f390c79c8151202520761c088331062200440b942902ae2202401cfb71fca19fc7f847f58e0e4a7c1a487388fdf0ebc95c47d39f4a3dc40b18e888fa301f403c84e88f970e04427881b00c11ed692a889d108d1d7619c8a828eaf1ba4ab2475582021d267ad944521f11b960c381850dca2114271855f0d391b960c38185122a211422c954a863f07dc19d831e8d070fb43a445478a8e22443a7464d8aea0eac6e94607851e0c0c16244918dfe215c42593f70b42124439045eb8db21fbc42585810e46066c17a82c08b5306d498245a3a67e617a2c2c1ef03d6088a2c1c031018247da2a0c56f0732452218dc3290635060e32c84410305135630486072fb1126630d86230816021cafe448b8ae21bb4369439b83be0e6a244c28f058111f645387e52811112e38194388803229c3f2831d0d625acc53543fd81ee0bd416142a98c821a4a0d5c1e12e6d060e2a088410d01056641a93da80ab00c401b8e452142105c84d40518e16136c95e40398e0e1ce2002c7071539000e0ac864d0306000c0028a290dda00e4537870712e2493432f84bd09b6269c4e9846b073201544494039800605643268183000a28a402889d3007259bc2de84bd134e11ac4b8865d29c500e632680050006060cc2e8a28800b000c0c18005007206acb378a3083570564b3781a912ba263c4de86e10e0a0e640d58c04807300e40ac85bd055228c40d489bd131e1b844ae8705073254dc0d5885527721f2c3ab88fa855316f40ac86550dda0aa44bb89af06121c3439c84bd09b6276c1cc846b11250aa631a81590caa45a40d488870a5a0aa445d8957129a1b844678c3d10250aa638386ed249a14b48b485bd097a15bc15483fd07325bf4449846b13050ff615f89b68553230cb7e88c680a70e64769403982b200e48b4870700a616f415485eb0bca25a446980a9035225a40ac8031075227241cc96fd13de)) (q (ReplayFast.packedGroup 6 0x21cc50242dd85be0d9211fc70b13e612ea065c39d0e5a138438583d501be0e1c11687f101160e7433b83d501be17dc116870b0e5a100c39984e10e363fbc7db8a05093a128406589d505ba14dc337823e85bb4f2416e85bb278219c4b0280250165037e385839d0e5a07b406f806d08cd037e25384a5093e037c11644a7873a1c2c39684a71272020c23344a7845a1fb4116870b073a1cb420189730112119a201cbad168649021c3c46701061bd2045c39d0e5a022c324822d082e100a055cf3b0a45022e324839d0bb217b4396873309c21c2c1ea822d0cee02ac24f84a7081a0e1c04588730fe223a4233948b05be023c8c682570ce91fc6252849f01bf61c402e408b89c2012c03f84a5093e1c2c37a80df00ba1d0404540ab873a17b4270822d015621cc3f6c48520fe2812055c22d073a0f542ec86490bda1cb4270870b0cee1bd47d38a29140a0944055874507d2614431782550ce91bd62338089134d119e4749724815761c4291408b893e1c2c16f885d0dea02ac045867508cd10362528bf10ee90e762068677073a26aa206c7f114e10e76270839d25d6303c1ce840d0fda1fc6116907f10051fb638584bb0d760d5c39b440d894229c21dac4e119410e7650a84a5073a40e21c2c0470f0a017c3f687f90709074e0ec81df03a60b24820439d8cee2d4c22e867709be08b45a99481142a129c252870b13c6123c1f9840d21d2282c881907d076a0774062804706e61dec3c287f10fda43741c2c36b070a0e72505c49f024a282c6a98731059d2d4e6078a15942a08b433b8b5320fe26942424b53942a08b483f8a70942b3e9c33b88031ee6058c4d28e8c93c72854a2248cb99aa2d1c4658cc6845b37fc116481582760ddca5189e308b9108e2508de6845b108c627881507aa08b240ac42318ea2d4c63d95e128f620540a54c7b9fde2d4e2518c75189e0f54211867729463fb44748b532bc25c34a3d858b2c82142c0a54c75989e108cb34813d2ef931c60698cd298ab41441508f5c989f283c2118c498cee26aa456c473226d108e45684a5093e012c211872d1c0252f437a8937168122b645684230e660d942708189019a30f685c8f9102d23b92607c4a514e122b61a6870b16821d140a684230e5a53044568b532ef9108e2118a0e93d72694a5189eb08b92ffe49d82ec97e31c443a182de8467195c119480b8d82202a4c1c12513050bfe09382fe8c9b15cc3264be18c6a607a4c7c0f11091038608e80e08933076c4c743e78272332a096c125025907363158498831707340c5438787ce0e1a10bc1e1042d119e43d846697a707f496b419f806a067a5e5c33d1d812ebe33692be8ffb1bf43fe4bad827a4622348c6e30d21217e371885e8347025c0d1493f8e2a24fa211cdff09be19dc22e94a316820fa4b178bad061211cc89b87450e16522c0a3962f07d21cdc328806d28fe108a5d6c6ed2b525aa218ec33d063919fe33f90b096b314dc87f49d5945227525a9d48b10912176025849f10b9174636882ec863b174418e4383a04e0e0c8104b438e82053259fc6ed0bda1cda57ec3d1158f036c2324ab39eba2acc84649a581a226924eac3c71e3a403c81689d5204e00cc0ed80c90762465255ec3d50e5613b2559c2a120a129c6879949b20f926464c88ff303ae3ff212cc6150c3a09621ffc0df07fd29be7838fc702a63e8a536c033254d22160118197110929ae74582371f5d29a61ea95510be5299e189836694c71af41774a61a01a0a8478d4a5b864e2d1a526c0bd01923aba1f5c3eb30c101be037901491af235c4fe4231a116413c7ad9069024e08c2520c15502a6386a1dac3bb076a4322505c12502563cca1ffd56700fd0fae1f592c907fd235e515815114450ffe25c83ff25920faa405c6b922161cda2e9c3810ba510fe8a1843f132d0ffe3e8952107d6574c52043eb94160ffc40585550aa615341f589d311ae51dc1a180c72b9604dcaf38713079a2932505c80b07d6155449c84e509c61554184834314160d9249cd47714090fae1ff880b0aa6153420e83cd12720fac4e980af09da04dc4058555140924e61ff880b0aa6153420e837702760f3452d95cb127200a4376838e94b7202c1ff85530a9a10741e6855507d645a40598a049017202c33b87eb13492936b6c8772901712e4184880a9487054c7e5480ba8860ffc52d880b09721d0c33b8a4d13ba194410a820914860d8252dc3e90a652956328820f0c5d289608e81271f05202e25c87070fd6202c1ff8a252bfe23ac1e693c10ee60d3c4014a25a88612e43e88a2522d21c1c3a18677149a27740a690e5018e0d2c4384a4da88622ea087c10f1f2d25ce4b98fa69497450c4cb4a458ca208a24b9cf0b02a238c233fc67f217d258e4b9896292c33e7c4b08e8294830c241a18996944b1c1cae5802701da0c241a18a2487ff0ffc2a68fec87ff12e450487eb09721c1c52091fd06860ffc3b986730161290e3b7862e94831554a214a3f86860d8a51dc30906cd28e612790e49397272c7d1403b81aa00ea519ca291f4d28c65028021015d28ae71f8e570cfe39424cbd3f9132d28a67eb81651ee5289633e82ea89df01a403284ee847f450c387823e94473cb47af867f1ea528760518221010d286e1aa89dc942f2ddc5b28b752dfa2df250ac09705621cda507d0f120f6) (q (ReplayFast.packedGroup 6 0x18f457f4495854261221e6d6710c8a4a5cc3884e11706310c95b863b08ce2ad45e6833b03ee13d2092c38709be1c2c03096712ed661c432292970a52381c0a6808b079a1a6c46c98331bea577403a80b501a2089c16481b106e600ac1d285770249109627084df0849049683d90db1eb64404772903720d207741dd81252ab50f360309871070e14a40ae870b1c0e0534270808b064a16f42f28467079a12542538a8d17422b52253c6e10676191c2538b9f26622faa253c6391742483c58244958e661c6c19284bd27fa41ec7ad908b1132049c0ed84eb05fa1f643e2826d15de03242a543cd8bca5dacc3885290e16381c0a683cd174a2d1c2a18cbe879b61c429485e52ed61c2c703814d079a2a4c540854315cd0e1e030815d070e0cbc2708325097a129c24a869b302a10d42e292750daa16ea2e2cb1f155a220c3ff45bba5d21d3224ec6390ffd125632192970bca12744a889931332198c31c86df0929129e321929730e22c9c4d68c4b05121274380981528da2ad2211c63911790e1e1c3912d02b90e1e0308643252e0574c3884e1064a0cbc211849d302a61c4192832f094e0f345a38cc7070e2fca253ca81154a0e1c57643cd879a213c58b44a391962b72211c975122229241c3c2890e025e7a0aec32f084661c438580611c0e053427084df064a191494b815d0a5210942f2899f070e2ca45c2863d27aa119c4478bcf18ce2ada212c6450d36236497598331bea01d44d882272de60e2c93694b103610e1e2de85e5070e119c21283cd161e2e845a843cd82020f32233c64523d24bac9474425952a2e845744387974e2e84660415d864a018432284e102ba26d461d8bcf093a05ec93b944b156d057625e832509be1384030870b08461914212869b24ee10d422b92eb070e05745a48b19109e2a0a0aec15d14262b7c475807f241e2cfc31c8cc082bb1b8414490a9107a05721e6c2890799109638580611c0e0534270872d093a00640318a131232119c66981010849127632285e5108a115c05096bf2782189421cd5c3044d108e197987119aa018419284bd16c6237c14487490a4614a4bc88afb079b07dc42840618846018489683cc884701841978411811661c46288529097a1d545ad43cdb0e214a4045832519f6314c5dc86e10c7a1d2c44b888f1002477c1e6919b19610f365dc8c53199e1c2c3a2814d08ba302cc11983d08720ddc6718f51232225ea030c411225a01821bfc76927f90186030841130e2022c628978d0fee32ba030c411225a01820cec3cd25410186c38808b064a33345ad8c5100c205d40809581067a58a2030d87118a22d6ca22870b097a127494681010dd20a24c388a5314ae0c941a484230e6e1f8437688170f9a338403082ab06fe06742be8a6103023caa24ed87118a2040437482890e160c94396873306ca108c3f087cd0556066c0368467084b05ec77b4423866e58a2208c08b0e160cbc629987119f60c944bd8b5d082205d420ac28902b61e6c3d1914711360ada208c28930e233ec19284bd082210541b282f50e621cd442f87cf0c72206c671806106ee5cb220ad87119f60d2420487770e6d1046144987119f6333c3998365081218144284409866e4d3c1e6c88f228e58a21c3c33725190e165ed8a188117022c1c382110ae215cc33b835506b2277497f85c5079a04ec01b85710ae619dc2478da91b92365c97f8df103b204ac05c8971088a0e142118e04879b19dc4ee83d109e204dc124438786660e1a1cec63505590e1e045834b06aa0e1c1ce888708124c5c96085292c8e2d621cec08b070e08541a583590952128c2528529073a14dc3a2814d2ef90e762948743029a27221c3c08b06960d641aa8387073a221c20883cd082a129498a8a32882b022c98b947701561072208c08b06b20d2c1ce8049262e4394484813714651026388897e873b0e74252808b06960d6446844038c6a46f460143b58c6a1e0a1cec08b06960d6425443878cee022c1e889a285bb1af4175422d87a218a423289eb16dd022e04593f1045a022c16e96071c090b761c3867701160b7452389a515fa2cb21c3c08b045a1b0436686cf0d72129439f852285bb19dc116808b29521ae430b857314d2442c1ea8aa910ae15c430f8425294a525cc38852900da4b1c47a423f80b22cb211ad063046a08e4753408b845a022c1ce81412cd208fc385872d30e214a429183e919a6119cb79865100da51fc9cb423f873a022c0a0966930e208b41ce808b028259a405583b5094a0d3406fcfd71d1a05a47b9408b81be022c1ce822d0cee08fc1ea95e12cd25c34a3d88cf043601e409b86490b36083c2fd86b50d6e1aec3a984192c0e5f8211fc22d05ba037c1ce808b2cd219dc1ea80790bf61c5409b970d045a1924474814b20fe11cc1f484bb135616ac20f858b2f09037e1ce80df011659a409b893881bf0e7404583d52cd204dcaf080df047e0e2c01282df815e281211fc39d045a022c06f966902860d9409b95e1140a10246bf82510162095420a40df81be0e7404596690cee04dcb8695e1045a08fc16ec3330a5108fe324841f2582281206fc08b1891032e28a83ef1269022e0458a090459022e1ce872d0e661c2c1ea822d0cee022c065841101be17dc16f907f11d2119c04785ad0b560b7411f42df845a1fc406584e101be) (ReplayFast.packedGroup 6 0x21dc22980618cd2018430ec61d2511296e2a18c932ff9018634d864500c2582c11343b387660ee48644a578e824fc420cc0d50831236671381571df9106620c96dc832f065cbaf42258c8a23641124a5392ee107a1f8c8672bf2582c1f8423b8e3208ea50ec12f024e3cd24c1c1db130527c625984b50e2a0e92096c3b70762430a091c12d0245257e313895092930c9c4f8439f873e19d23c9ca1d1f29178610782210c5d11d6259804f08e90efe0078c34823f047c3c94035806600d4786412392be25240918eec87770efc2f090ed0776432a0eec1dd0b620a8a514cf0502a238aa50ecef902a2388a4c1c1cf1f590efe1de83be91a7260c469900b024e04ac78a43bf876e0efc86a4a1b87660ee48604a15a9723a622f0c3b90782434207fc5e101fd22161de83b7212906460c88884942716ac33a4a0b9f3e054c7814a09808e010475849f3877a1e2a089d2d3021251140894995932a2c424f8c32b162d265629e899527ad1066104841893d704e4aec49e3828613a24eec0770145275687c90fb0a063fa24e4d57b021211ec89b49ad86565fea4d5d491184d13b62768568934f1b5c3718b308d431a84b67486391321b8c9a7860110c5264e8bb87688c1f0c9c14486e90c1d26062b78442831f0c9c0c7496bad862c720c7c6ff031d218672990a102ae3d6a3dbc32f120a299a3c7d53717611a0614486e928bd11be23788068b731beca1c45a186762602221c2890f1d109e2618820836f15bc31a86d70b861bf42dc896b112e225490f885b10965cd42d086812e521c840e783970886109c097878710c21edc0fb81f9036d11be450877d2861063e2378993031d1e3e080878e934b2c4c1328aa0934724141b2499f82c2003c556499d842e0b12362c6c50e7109861f783ed04c200b24c9c2890dba183a14dc65d05350f8e13f83e2868f09dc1a39537036616f412c92768bbb19a438b85dd2cc20f14b1043878dc20e1a287c05d0a1d1c2638486ed29d1119e233869884e319b413896bc93032604c00482b9b2635340a88d16903f20ac40f4981a24e0c7a3b4c769214120ae4158e3902a638624bac52314dd25c635d86c30e6d12664a8851283a712640e9904903aa41b233fc67f20e9257652a8a1c92a31d1430d862307d25b724a4c12d12be3c5249cc1d103b6416a0eec3c92b9e215a0e9c1dd03a5246609d83771291205640a8918926b01ec039846492332dd42658b9088233f442088e86897f246426584bf1661246658d84c5164923d64c08fa091e723cc0fe93b0905320a481c45e983b64ae22f3c5e90bce01fa3fcc7f91f4123668ec82c8919f186c311869691971f54b5f48938e1a1c8a439c70d14c61ce242fc3cf10ad21767e981671d11214613b965e909f1f54b304815898a12fc5c0468b8d1611723fccfcf02ce3a123f8d0bd02ca3e4a3f7cec51f0e058c80c47ed84fe28ea17fc2ff13e2405a3edc32b14b51f3e1a083628f8b1cf439c86ed29d50e76194839c8b0b43e47c8849321cd00f613f864510ce08a42c2803c8f0742843bbd03702aa394a3b4d03702a63d6a3aac6b52c551d4e1f4845c8e93035ca3d473f8e1a08ea39ac1c705d11cc619e8aa68e47025ca4447118d860bba37ac6e10dbe1b8c59046ad86021eb21aec30106b91a4e29c90fe8cf70ca44e246498dae504a2f6c61d04b5171637d91b30e4516ee32b829a88af18f4875445188ae114403f454b80f660920ffc1ff005906860b0800f10fe220c0d08c388a87186c311869889c33d7472a81512071137e51c92f50d311356050845700c109ae1a19143132e09ac1744495892a3e92253c1dd03aa073c81f44a192ba3c9c11b8e5e892b3c240a88e2e88cf19a41169134884b187c30b86850d250ab623684d483430ab455640d181a2068220dc66b2d7910460b48f6e879b3d9473d81631f310c561ea83d10d2d0bfe17f816502c63b0a17fcf8502ce39c2116c3d507a21a6a08ec3390d59018632182fe802361c408e870b00c21ae4116873704f6187c31386cf0c2e138426f8315084a1a6492382ef002212946c083cc862b01842918dfe845b1ccc5e3411d823a018430f91e500c2137cab086270c2e042c116881508360cbc8968410845b047426f80612ac21b343678529065e511418a84a50a0603d4116894918e251dc596431589be018450d8529065e047427d83151e7615cc04594c302161ae4385873708ce2aa46694315862a23ac050890688cf286c36686290c2e1ae4385873706ca16f46418337044e0f6425d839510dd0476030808b065e286c29194451b76352c33d8dfb027600dc25284a10016356c6ac8de1023a1fba21fc5312cf90dfe025804924e6031a092c46d2fad0186092837f00c2138426f842586aa0d2c43d828286ff61c403084e109be022c1ac834b087e0dfc212443f84e62424449804b11a10dfe030835906960dfc25290e511a10dfe192808b09be1384030837f09f624121bfc43f06fe297c482443f980233ea212c99d1209103631c8798879b11ccbf243878dc62c7a17fd3c10d3105763ed82fe80c30184092c70b024a0c241a192752a5a1af463241258e161cb4399840d068610fa030c32f070e057438580611c0e05341928125079a59c4c38852909c21094c3885290b7a1ccc2338f5b2116129c53b8495155d129e19d82ad0d5a)))) (q (q (ReplayFast.packedGroup 6 0x6940f180d31172334c11886850bf6023c2d781dd0b5617f4112864b043e0214b0182ef0d7a166a118c803066908962fd85fd011e16ac47641e39fda210c9c98fcb04464e5440185fd0b12520c5298528834b10d47e58c070fb6078c9ca400986660022047c9410a71002604f80d5069a002406988b928ee037a004c02f04aa027c02a80d5069a023c589884327261d147f28fbd1f6e3f5c48380c903b606941f983e90ca2107c4ea83bd025e067c2fd85fd290660442bc85cd044e1894bb382e10f8e1e243c382390f221ecc70780091d3d069606a8a3e833f200c134871f1fe1035602a809f04aa00bc28585030a12089406980831172334c0cf947701aa26bca888843272642848788f5b21f2422c11d87db077a293414f85fb290608c40d284be866b09a49ca909e847742845079394833f027c1128ccb0236034c669802f0a0601544218255069a086ca3b8ac721e242e47ad8ee521f241ec827908b077a293411c82a1033d089604f802f04aa035428188610a16140c4d496f3108658e41128ce52ba612b41c5882521e25e6477290e708522d92112c34d0a0630f206ac055013e023e4218ac680ab027c017808f01aa0cd411d80552266456c5334055805e023c06a809f01a606241f884ff04aa08ec19a811b117251dc66988432726015429c41a58b62250202ac64506be187434d96bd216e47a419b85bd0cd2582c2fc87190b1a069425b8225072a0f24294898d06d20fcc5828fe521020154442909b2f0e293449c87e887e3480c4a8964684770cd40698745117251dc4219393069a150c212923312ba19a411d8538866b210caed96470327104c6fa40d596960354047809f272600bc4bb86450faa088cafc819303620fdc427976307e214a419a88f687ef027c9c980d50faa19144bb808f10860954017891d25d6019447b84ff06be4e4c11195f9032606c410087d50c8a25dc19b836f197258642de8b57005a0dd41ca8b051f950356047809f272600bc3a2834d120e0354280849907ee082c334853916a6210c9c9891d04750fde3a2850109324e4c48386451086089c312861d123a036c88380de81ab14e4b2388ad0a86152c975408f811e2124078801b013e034c66988b91e0252c401785090a165bcc42193930e8a0fdcad38823043e19a406a4823805e027c047884927260fdc07880d319a622e478094b10a125bcc421965b06de14e406a871913ee25021fbc8490036034c45c80832de60d341fb43838c865d7214bc6990d3619a42fc408f805e142cb79809f27261d14483969b011e232c28186450a161084347884327260d34b5e861d0d3619a4113960b079217e40d2960d00e2209487890e72faa10a4542408f805e140c12a8861013e210c9c9891d005e142c3a289072d360d3429c8a77069a4bac0328843272624743a289070c8a5bcc0478a92813f0954017809f0a065df4017809f0a060f64a3b8822813f09544b98a15005e14e4239809f0ea611742098512813f0d9c199825506ce0d9450a9477064a14e401787450436083c7f68a430a0214a42f08417013e2c847f6852907e63f942478341052e068433a853f2d5a24bc81993550705285612a8a1512e52d4e294806180c25afa50ac367005e14e42398a150666011a50ac02f0a7211cc2a185130d3651dc1b283670e8a0cccb5f85290c3e02845028a0980960b9408a8a688f63150c06b895087673f941d9812c8933191433688f317a5011e06b8ca924061262003c26d25721f0c3d880470082001c5048a151cc127860ed81d51f510956abd89e11696095451fc5291fd90956abd802f13c24544ac2810925a60d94010807900e6241c51f917504aa281251fc0ad140927861a783e722a20d944bac3410cfb563c50243f7952614e21a7c0e5109103561d28539096e2e943609790805f052c33e89e106b60d54553814b0cfa27841aa835b069e07bc29b83f714de450c06a826f043209fcac7897522b62dbc2f98417082614cc063802f245e28fa4bac14b12e928fe25683d687ef4544996802701ce0fda4f0c67d147e27849c980d91172292c29b4ae781160faa4f0c9e1029625cc51f8361042a19f24f0c67d147e4544137827913c214da51fc67d06960d4c0a58a3f154d295e3278b6e947f19f41a585370ede2f7c10c8a570eb519f60a58a3f16a619f4573867d147e2ec25e3c7d50ee52ec60a58871272628945ef467daaa62d4a1fbc30507ee1c64179c67d05e52a9e5538fca974b07245cfc71905dd2dbe290875a96af088cbd3822896a728fc5ef8b4b866628949c98366967f04d40634a3f8a6e2f7c19995110a42028459f9733147d2cfe29b8bdf06662cfa5a1c0d32e652cfe1a1835e964f45445024b21894a281258bc021021103b608c802701da5462589d5e119a5236646c8fb896231b44b184b05980e21bc195832716ad2bf6afe80852395021e9f8864f2cb6021a577c34912352b9e1ab8972944b456c01f4191832207224b4ca2512d12b6e01980371e992abe38586eb1266004439c4aa79f4e055471843c98d361a641e4866907492a4e38c8bfe94ef19a411d4a698bce1bda533c69b2bfa008cab490b694874bfc56d8b4a9483290c7d3406f80de290471d81571e39298e2208948945328a47d0453f8a7e3fa211ec23520ea416c11e8eae94c31c2cb2784b694bf) (ReplayFast.packedGroup 6 0x287c5758db280bf002c2b985710c3e185c34c85f3148e02b409d803700be20442268df0847f1b3436780f5047d042e01d85690a7a002c09d80370c3e15c430b8573042a57cc29386990a5a140c29585f30216291c134956d1a3e35c46b38b2d05ae0b4c16d833d232e193212ec13b06ee15c42b98bd50709004626d801083d7153470241d58c52185c113413d82760ddc36086cd0d8e15c435c81eb055e0b3205cc0b91b0a030468340ad817236340648d84811f023c09d408385a2097203bc13b076e0ee46f4403bab6256ca005c35d0826002c0a092eb0826002c0a0835d27ea187c30b86990016104c1ae85710ae61ae49c98a4f24e9002e209800b010601dc005803b08260d7425f914f1ae9020e209800b027a00ec1e8835d002213a2005c03b0016039c1f8965d1b9a36440a98d4a8017104c1ae803b07a2004404189e3015a086c22b8dbb027615cc2ba98691bc20ebc27481371ab2002c08d813b006e202c33b827b03aa4ae2041c083105614fc041c35d097e00ea03bd14f047500ee03b803b12f215da03bce0508260d7430b807700220fc449996070ed101de2a586c10d7200ec39b841306ba04ec1bb862700ee020c20f87eb135d107e1ae85030a6501de1f886c10c3e14e41a487728077381425384130e660d7409d83770c4e185c01d841f0b122abc008852900ee270a2c4c413094e04f41ea835d09d100ee209813d07aa1ccc1ae86c10c3e1b3c2b886170ae61ae42bb804709d200ec0088699058207b45274577a88a104a253c4a70a9702b429fd07f139d129e20987330d9e14fc209955d0e660d743668617094e1294557801110ca0fc42a5960713dd152e20983d50d82187c30b86b92b2e57cc01d8699155251ec05180212b962cb2253d56b08260d7409d83770c3e18a42b886170ae61f445278699094e27946ba845729b1129e360861f0a6614e4281877306960fc20eac1d5094d14fe162821b058512fe9f88ca8894f2b846db4499abe61f4a23bcce71a550d761ae8e0488271b0435c924c87e356746b141d583aa073c6cc435d8d821ae46ff854d249908ee6b58d6280ef1b0435c914f2dce1ce2006d63d0019011e00d80650209003612a8009012e4804006823b0a45003613f800d0a7209541ae8009012e480429b88ad2c5e11ccacb96f10a26011c1f88683119e01dc03a87150bf10efe06b84130b390d76004907f02961fdc349400d84fe0954004835d04aa126423b89cb0012025c90085230e8a0efc3b6800d06cd122618084888947058450185c1140d126683f82550f0511de12a88711236002404b92012c0d060630f86170301115e10a80ac88a301a403386f287ef365c97f817b1949035633580d487970fa452d43bf847614da19acb3f06c90c561de8a1a85e7114430e42cfaaf210f20c0c4a503010956197800884771fdc29c41e38e8a45e20eec939128906967d381671d190236046862e83030c544ab40e79a1a341c6c481571a6902b668a8d908103247461e402f9f7e039c7cd4009805e4544004826f04fa1acc040867d005e02b4004827d0d66020455340ad801200bc1a58359010209bc13e91510212008405680c6810355ec017c009030200bc06c88b9010251dc1a980de83030024017835b01b222e41a993931496002401780d911720d6c1a981810eaa503a0c0c009005e0d64137808106a643941df4081805e002406c88b906b60d4c9c98a4b001209bc017835920fe54441a990b9072a4282017c081005e027e5208f0a805f00bc04085030ed1026e438850312350206004802f042a01544b940098012027c5a1955301010216b5f869b0cd25752040c081013e00bca3b84772c7a14c412a8009060e08ec1b183331fda02140c088030972026a0c0c96f1fca3f5c7d3853f03c5026e0d28fe88103020412a8009060e08ec04f802f06c60c941998fed010a3f5c04d88030e62060416b9477018d0606a3b825681373fb427f9669013651dc12b853905ae0b640ee84b681373fb40428fe5034214fc7d3408589fe011a040c02f0e8a002404f823b04aa0bcc04084ff060e0c141b1869b06662f2429c9669010a028429440858e321a6c47784b7009629a41674081860e0c1406b95a30826008c00c80850102579404d9231075a0f141e585dd2da215dc33b836306de0c9410d83330ca63c7c7db8235094e0cd40c08fa6866b058454684a308ae2b7a179d2030f62591a12ac23b00120b4c4ba809e847700bc28187690012027c1a48165909203aca3b88d081cf05947b3409f8012095404f9151265a009c073833506a20c1438982f2813f0954004809f12e60d441fb409f805e09540048503013e08ec1fbc3570e262f1a12ac00904aa0cd49c9973306a20d5c0668a25077f3f2c7eb9649072b301c1b4c33b13590cd6004955312e60956004802f22ee140c12a835710c10956004917704770154017409f86a22bba004c02f0012027c29893930686450cb3f86730ed6265c118c13301d90896209845c83c70ce44cf41a584d2508c1df419f8166612c05840d58d3652b434c409f91760022047c3af0772377a02ac5032ef9002604f802f04aa015406a8009011e210c899965916264e4c8ad85fd033e57f457e864f004623520cfc8d9033e2752047c00901aa015404f8843272605d4017874506be3fb419b850109fe)) (q (ReplayFast.packedGroup 6 0x316457d863b0ba50b36005810b0ad2381c93685270a025074322969b2a8a0b44166827f2d7e194c16d830906ca0cdc17292a1111e44248ed854917190b965c5803b160d0b6e5d58b8508462a52168c3250fd90b3631e926d0dea1d2c44b888f1012487c88491470c8a551413f96bf0ca60b341848365066e476c2a49629165d0b3616683db04fe5afc34d86530b7a0b445d08c792a6e3372168cc21189a4f7455b42cd8c7a2f3c5ee8bfd0ea22c6213dc6fd058d09769498a2709f20f745b34251944e13e41ee8b72847f2e7421d8be883a755e40cfc19f1409042e0e9827b021608fc13495790a4e15a4281852d0a56314c67d8bb9190e18f426188f5068222f457a423f8ad20236abc85270a0613fc295823f011a314412e8fe8811b002c3af82690e8a28cc502834112020cdc12886750c9218c4046410b83a6042c0f28568858f195423142af8656300a0f2d5790a4e140c0f2425faaf2079612f880283a7074c29385690a0613fc00589732be6025c2938745046e0c0410a81e506c9074e13d82af0216149c2b4850312e6060413483bb2be6027c1a482150436234c81d90791e3e5cc40e982e12ae5065e0cb81c885830ce457c42af8a4e042c140c5690a06092213dc10b1809097e5028a391465092640181d5813e08544b9410b82160924293856909fe140c3a281d484bb5c1c13441d5847e55e45198a050682075405842498216149c2b48503283a08feabc92d3021201cc518423b8a5a15a209ec85d1f49042e08585270ad214b409e42378602276a0f5c00b12e60604af981e585ca28120eac901054504f62938503013e149c281813d0682060209ec5270a0604f40c0418b99fa5bb462c418192e63f5caf981a4827b149c281850109fe1d141a4834b0016234c56d89731fca3ef47db95f30bc2086c0ed80c905c2281450982e505c60ecc37b8fb10f0e1f1c2bc82370f66062c74f410b821615a4293850312e504d635e86c48217042c2b495f30432149c3a28503026a0d9c0738a04826b002c29386150c361d142f0410b8a4e15a4281852d013e149c3a285010216140c10a8309026904ee09d813d2f561f8c8f7884d115249542a48c76827b2a0401d8ac282772f3460f85a1156904d638d95f305c2234c1b289631f6e3ef456d834125c2284c1d9410b801610642f08a3a81cf002c397813481c7002c2f040cf8996451205cc2f512d102b614084d48127048417d408f8cbe23ea041c1e5010501de38689bc80bf14f42d440598c76207201dc33d1161002e6ff803b00ca0164031800b0ab6062202cc03b00b2017c03b400b807632f40058451009e013402585731bf235845ed89531bcd01de0058451009e012c36086cd0ae215cc3cb84ef1aba27444e089c70b82380a02fc03b0032017cad180590076002c12a823b0a0649ca02fc059001600ec228806904aa01dcad6805f011d01de0058451009e012c2b88573197a55644dd84a31a490166005803b08a2013c026804b0d821b342b980590f2e01dc2ac8d5d19f101de01d80590d9a1b043cb806500d2002c2764059801600ec228804f009a01a42a6854f084a0164523807704ba3744109823e80ef153c005803b08a21534034842500b2291c027804d0422097202cccbd00161144027804b0ae215cc4e68a21147a31ac692403b9c0a00ec02c80d9116e20e202cc03b0016016403b86cf0012024c160821320fe08ea049c0932b2601dc09e8bb48127016401d807700bf002c367800901ce084c163403b8076017c09c805925d6024c01d805f00b2002c05688432b5902b630b861f0d2a002c52382692ada564c1f381d4812700ec02f8059001615cc2b885f30272187c30b92eb0d31017e03b803b0c52185caca8366807701dc01d805f028226dc06995cc80bf017c02c808f8016187c30b869507ed01de02c800b04a9017e005803b07aa1bcc0f380590ae615c42f981812baa51d201dc6170c3e017c02c86170016187c2b885730be61a644b6825f097e4e4c01d405f8d2a017a01dc0b9001615cc2b885f30076187c30b869912da072c6408677027600dc0478d55257236fa02cc0590a9e381202cc1eb00b1017e005813b06ee2de497f800b0ae215ccabe80ce80b34fc402c957900ed016602f805900ee1b0436780ad021501de02c805f012601da056c35306b60bb203bc6cf136e37041ad82c280b3017c36780ad00b201dc8a8894d01c501de056805f0c3e002c36780772d7e25341ad8213148501de31486172b2201da02cc05f00b23c0407ac5170295016602f85510d9a1b0425a80ad00b204e4005813b06ee187c2b885730aea5afc2f980e3120a0eac1eb40ad80be024e1ab835900ed016636686c1096a1b3c2b9857501ea01641d58d5d08ee04ec1bb8b791781017e04989190ad202b402f423f9b2e055468d405f80be08ec049c093027b47b46be40e38c52185caca80768127024c83f8568819f002c2b885732b41024e1f8805f8ad2017c48c8093015b140c293409380be02b408583550492189c31480e30126033c39380b0821718a430b80772b26089a056c9190ad2149c28189ce80bf017c5eb9579049201de005861f0ae2185c2b986990be633ba02fc569021641fc10a83f3007601dc29e800b02760ddc30f85710c2e15cc34c85f3148e09a4ab6813d047e0b5c16d805f008a) (q (ReplayFast.packedGroup 6 0x2372126c00b2e49090e00587f6829b002c0a6423b80161672119c00b064507ae0058bae83cb002cbc841d380165a6a0d7c00b049906b600595d8833f002caef419d8016522a0c5c00b2bc5060600594b28277002c0d6412580165302084c00b297503ee0059106817f002c8c9408d801648fa02bc00b0c5d00be00586d2800f00bc02b80070ad241fc2978517011a30b463180bf1966130c9fc8343024502362b4907f0a5e145c046812527f258f41a180fb0246130c08441238ff2214c47a40fb959e03ec134410998be03ec55c408d8ad2145c05f81bb27f258f455597af185100be02b85690a5e02340848833106220dc404921f102e47bc092871327f258f4a908343024604ecbf5802f0302321460f8c7f2e6a11b437e860f03665f3c59941818732312cbd597e7057104ee57b8af315da60fc13d4123981a048c5fb8406824b15a405fc52f0e0e45a4b1e80be82472a944a497aa811b015c2b4808d2c7a14bc38993f906861dcc0928a27106a22640918612824b0494550812b86565eea092c32b22c21eec54f8aa31532109c54b4123944e20d444c82ae81f718d445e408d80ae001c2b493b922d2145c0a5808c817f61d4a90834306121bb439e826b06ca34bc13c80ec811b002c3a181d312e6027c205958f14aa06943b78fd680af015c09280070a2e02fc0918cb30df602345f380fb1142449419e96290e322cecc028301051e08dc3d6957906822e7c66d8ad0824b023438d80bf00ae123c00385170a7a4efc0918c2d13ea27e459d8be702021ba419e8327051258a4ac1979f0fc205dc0bc86a9102e1f344868487054e10dc0eb974c824702fc02b94110213289c9ed8bcc820b045c23a40bf817e015c0038517277a06ec08297f72f92223c8849401159e201c54d41058376041431a8657179504161348be3065611ba05fc057011a02fc00340c791921b84302860b179502fe3858517277e0c2439e87390b7a1b5437680bf0c865fdcaa293bd0656031c19e85c91142476c56584231935031e58e8c25093a2aaa05fc0c7065602fc59b8c9d067a067205fc23304c602fa063c3b5272a4eea05fc6570805018683f8fa680af001c0308c59017e33f436d8517196e30441f0929b106620dc3de91ef020a0c040638cfb2fee2bec05486672f560ce40fb80570485031e42680c6820b20c43e68c590db611b45b188df0c1e0a9c38e8124818f59cc4348ce903365b7a05fc061000e145c65b808d18b24efc5b18c11253620dc8f78309180e5efcb148afb066e5d02030c007018e02fc0468517020a30bc0308cb1234a223c8a38109167a0cb4080814b2c522da4785833705b504265f48659196a27fc4fd832b0f7606dc38c8ad32ea60d04be74061800e145c08280c72fee2b4c08480610217223c8a387ba80c3145c6178b3d065a2fa4bfb8ad3015232d49a792a10c02328c13f950900c232ac20b94770dfa052c19c86811d0a11fc740410984fe0cbc5db4105800e031ca9480bf179e289c41b883523de226408291a518a50416bfb87bb156d031e04680070a2e4efc08480c700a204149ed883511324ddc9d58b50818f031c37093db106a22648d293ab16b9031e6298635018d04269df870b021218d431c8cb100a2328a084cc2f167a040419686e113fe27ec38d934f112e225442687cd06121cf439c85bd0dda328c15384150afe04ac1cd817924b1041606386391889031e5e78b29144e467c9a740bf8dae1b8462b408d800e145c29d8568800f001c11d8526805f33c41cc8c88800f001c2b44029804a00ac1f6888a800f0234017907f0a4e14ac3a2836d0cee1914b5f827f0c4a1a6c1e794eb28c6162c1c581af300e089c0128029017e57cc0518963018e01cc08c8349024625944b088c30066278400383bd07623f72063c00b066902fe08492d30052042a046c569005e0234293852b20fe0ddc082813b017e09a46288c8518121bec19e88b30cc64f343b140bf8a4e41fc3a280bf2af2031c12f413b99f62efc0c58c1108763f8205fc5270a0613fc05f408d811a15a2096c0eb26a2549408c410f86562f2c34f86a52251042e03d838a811b00bc1bb907f0a4e1d1429584ff020a02340858269274e04b437d8181013e07ac1928097068211bc4d2408d8a4e14ac1bb810f04d24e9c046812d98a62ee4643863d06564d7c459410faaf241fc06381e482171d1405fc0bf0501041601783090e1a1f12063c3cf07160094014810500e60b7a05fd4eb0b1607aa017c02f2c7a042a022c6fb0dae445c273402f805e0b342b4402f8a4e04ec08585690a0613fc280800b0e8a09fcb4d869b005e0c94063402f84fe1a6cb5f8669294218943228677005e031c0c0834911a60114af9821b12c63c7c0878315140a0b8c05f8fb6821f3c7c4b183491fc22814171812d11a63ecc05fc983000d01164698a2906e6089c05f810f062a06ac4c18793008a4ae2063c00b04fe601c1b383630596163437b402f801609fcabc802f05aa0d9c197819e805f55e401780c717ae221c1b2827701610b6eabc8bd70212031c1b280212409098e131924285a30a3c177413b8ad204ec166c52b0a4d04ee005810b0ad2381c93682cd0a4e1404b4d86452a8a09fcb5f87ed0d36194c19785bd064a0c241b2833705a244c43b188a5243e04ec5c9878f16e10b465df8ce916c6) (ReplayFast.packedGroup 6 0x158a1dbc3b707722e54580831b17260474544916900124c2a1ddc4eb244d0ee618d912d17250ede18d8b93076644b45ca43b3865e0b3e167823686370af45ca987117222e2418d8b8f0cae2fec5ba431bb0e22e249f9800902f640e4215881521f50af6c3896c3048b0024c304173867a047e19482bd0636223c450912a818b0f8433380a92f5607dc19c872505721f8c3f284fd018a1ef440487a908e20914bf5939b02e6073c1d8811e8737481ca61438584ee47a41a094b5038e08142cb825685db19a4199915b05d90c7e2a89860810b15342a8808485db4fcc32087410666544413f96bd08be0bb401f43158666295a183c4c522890b961a18fd6859b09fc433965b047508d611a907485670cac7e341ff840207fa113c16d044e00f4141c4d909ba0a0a113c03d025605b4113855909ba13642a682b30a2e1a6c3a3814b10ee188452f958f014204f43e9849f05c90ace2a187470a4e11cc28a93270e8e149c2a184730a2a187434d8719066a19141ff83c907b212ea113cb6d04ee0c14183892323d2089c34d94af007909662a6803c844f09dc8f48341038e09620b6c12b007a15340b695d1090a274c98a416d807a15347f7412b844e00f427184e506120e6c2a6986109b605b416682b3062a30bc0958ab6862b18d4184839b2686223c8ef88bd158a22f49498ad28567089c01e854d30c2138c27283090736136c0b682cd0c6a12f428b82b3066e0c5455b920f0f6e2ca218ac63506120e6cc30831508d622f4562431586120e6cc308635117a1edc1c242cd8e62314c57a832b117a07dc31e873b1772145c658416d82da195c31a803d09c6139418482b3066e0b3444791090ec61a7c5e542cd8c6a1d3c192890506cd0ace18489a282db4ef4113803d09c61394184839b09b60b341598c1b02da2ac2166cc5f159a05b6195870302d90ace113803d09c61394184839b0e1a136c2a684bd0e8e1d1428b814d062a1c0c23582cd021a0abc04b86ed272a125c1594315971e2afc31e88bc859b1c0c184839b059a2a3c19589c506290b36235874506120e6c31e831f0766141416688bd14f90ece3e995f309290e6e48489d6870b2a54541831f8dc25b149ea43158f6e2c22159c6f50e9618f431c8ba8844f00f427282270bb60acc271869c8567156422d84590629098ea4a81ab27cd089e01e855909c61394141869d0e661cac1b28e0704c64a3c0928227051e181c153c1ab05dd089e27288450be21564c39861d0a9a381c3228227014210e405642278e561ccc3a38527066a097408482ef0a0a0b2424c822684bb24ec0ca809d044d092685990a709023d0211fc271031f074c961923282472aacbd98b1c802f1b8414483290e96005c4478611192100f617d803d2c7a021604285190a3a048c5bb987117365b0ca9081a916062e5c4c08b868247021428c814b031e4fe4c3896c32a420d0c0d481230492130c5958ab918be2f4462e8327047d092613482b317ca2b3c59c8ca7047f18dc1ed889c831f4fe428c8c2917862aacc30834308760ce42a78fcc810b5b0c04298710a32052c28e98612a420d0c0d4854f04ba20c43e6818f281e0ccc37883610be60bd470882a704922c220c7caff17022d940c78b74810b5b0c9fc87130a32052c28e98612a420d0c0d4854f0ee61854312865330e20f7412e8833106220dc3e691ef010a503c19996e10de20d842f982f51c220a9c1248b4c810b61c4a0783330de20d8404285f31c220edc1248ab0810b18dc31d8c3e807b0bec11f851d2d861904c38940f04fe0ccc3788367300e00f49bc88d50046568c4ee808484a30a240809582847f0bec28c823f02960942159c327077509461998aa7013e568cb618b16847f15a428e851920fe08fc13783330f9d08fe1c2823f0df609441598665063e0cf45bf8b992f161d8a18fc6650df6533445091d107360994c1b42b3950e5e3454542518df6094433282b3067a1d8c45091d1243a0994c0c42b3a99a22848e8921d299a228489288a3102e229431b86fb07661b6c159831f1af63f941928a4107ea60321d9c26512d5094637d8251067a2ac49908acc84a3533445288a1109a4744892921d15565c5c19e962915922cd453c423f847e2e7454a8b8506724f6c41b91ef2c525b0c587423f870a08fc57a8c5319621cc4128846d03ee5bd4192805922b6338a11fc6370766196c1dc81f7047e0efc5f443b987ba13e4419883723de196c31b83b783ee4fb4357984487672b4c55b94f7235e2ba21c2d87104d20ecc1db8a91070a20dc41a91ef114e16d21dbd871076e18dc32b9871077207dc5f2843b077f02a41ed8d6f23e50eeeb618b38877318dc1ee84f9106a229ca0586a72d150ede567833d07ba1004b618a7e876732d45de8c5715f20f74160863708da196c0fb86a120210e6ebc08a2716c90e165c093db17350d760a58494866b5bcc014432384fe2d1217dc0070a9e3fbc003854f2cba598c17d848485fb076c92b82fc862b23ac39e42fbaaf213820f1c2ef028a215a005c00b03c50bb600583be85cb002c504400d8016003216fc00b08310b6e00589ea85ab002c34542cd8016224a165c00b0e450abe00595f68503002cb6e42078016081a10fc00b043d082e005820a84f7002c46340e9801603a20e6c00b0399098e0058bac81a3002c068425f8016))))) (q (q (q (ReplayFast.packedGroup 6 0x399a01bc03706023ada023ce0f006e3adc00d80471cce4cb415a82b106b6088a023c0371d6e0d5c0ab8ebc806f0134753804b1cea04840e880370126011c733837b01c1024e032801b053202dc74f809304363af414f84aa81270a6400e80b71d3e00dc026804b1d4e074473a8121009e3b541708e0f0062024c73380e1053e1e5475e821107ee03042c18449075e3ba42c78ed0816f0a64203409385325d0a01bc04b1cea013c76a84931dc2123c402840301260a6402582f5009a007c38d870d05de5d0c35e8e670e6e0a8401b8e9f28fe3b42049c403009639d40278ed509263b842478edb100a013c76a83b10096013417a82e91cea3a9c0e8812105c21c6c386809305de1f6414788ab053a47da01bcedb0096013417a82e91cea013c76a8ea703a204841708037016e024c3ec9613053b135c52683531d2d02de01b804f1daa3b6c1d8804b1cea0bd402682ef051e3a9c0e8812105c20dac14e8e9f232a02dc52682131c1d0dae0278ed506d600dc1d8804d1d4e07440258e750242019c1708ebd080e3a7c0ca8211043615e45268e0f0f0a0fe49a9440780ca006c2c84403809e3b540258e7509263b840348065091e3b9c2a984e88803578400887ea87ff088c3ea897711e50fde7db907d20fe41ea057c073015d03d607a818887c3134c73941efa3ce48020d0d79d08fa1aa4358883509f2184430490fc80ff061c0c2807e80a3136c385805124f21aec65d873d07ee068426d80510e7a07bc38592790d7632ec18b803d12460f820d0c4db00a21cf41ad84db00a21cf434d845908b6155c0d088ea87ef1a6c22c845b11d50e96475811514c10146c38805086ff18f437a874a80a3136c02885ef0be2176c37293bf000e116c49188eb022a29840a296d7074901461ae80510b7a136c2cf950307fe012c385804f096e1b4423485db06fe247c49e89310e022e8ca87437f89b60d74a8180510b7a167c1ff804b0e16013c25b84690bb60dfc19b83f7244620cc41a884d114e476c4cc925514310fde4f389ed0f6a261a1bfc4db07ee167c1bf43f789b6167c0d0804b009e29842a883f687ff252c4da8a01041a28da1fbc04900960d44939841087e3012c502435d87fe1c341f885e508a6594470383f7000e05343c685170a9a0d721ffc3ff07ea0ffc00d801f0092012c1fb870d07e21794703814d2b523104a1e84010a9a1f4a200c4532db229bc10a887687ff0fc422983f70be202841ff4007800e15aa1ffd651120623f400343f78dca0fdc43b83f10bca114c00f83f50ab65814b6c43f586120fd21fbc70d07e217bc2f883f711f20ffc26d95ff06a621ea1ffc70d29ea0fde1f8872d0e5e1b941fac04b009a21ca1f8c27f2fdd0f8639e835b0ad50f6e3398772872f50846664387807a1592007c00f02c10b7e10c82de801f003c08642afa5460aba120c3970b8e21ba0e7c5510a9a0bea0d0c04b257504360d08c35039e2c7c0868c3b067a16944509125048216f4b398c310b9616fc0b08c3330e252441f08c388483043461d833d039e2c7c0d08c350b4a229442688832ce621a4618819b2d62160461c86d911b506860d0963d187506863af82410e8e220c195838702c2068436b874b112a223c4259109039e2c7c14781610df60d04b5c833d11210e1e0e78b1f070e30cc2ed8978870f0904195865d0e020e1c60a833d2652152461188a107b644941f0c7bb15590e1e120832b070e1c0470381cf163e025c38587390022053416182872f3e2f121c3c1cf06062c7a17bc0112839090661c81cf27e62c7a0e7c10d18760a2419e81cf182a1c0c1208c350cae0bdc8db86911866228c61c987102c21b742484241821a30ec0e78c150e060cf41448299070e090461c4387870e0bb46194387839e30540868c3b0077197401d41cf839e30cc17b8c35070e0bb461c438787c2043461d833d05120a64120c387065209021f0c1cf18660bdc61a8669021a30ec37d816107ab176c1b742f7821a30ec44182f70df60584c388c390ffe5ef455642f7821a30ec19e8c97236d073e247810d18760cf444189891316197438083d5186a46dc34888a5114630e490f885b109661c40b086dd0b865cd4b72972930261c840e780c905ee27ca1eac10d18761c041ea826515590f561ea8c2307b71d1416343d5821a30ec380865d05124ca419486ab18722ab43a082c7868208fa086c88327f22ab40a783430cde2f14619810d0ade5e0c15f8c22821b0d0c60a83bf228630cc5e2870507322f149fc8aad01520d0c8a18c33163e58f461a83d503ee0ce41449165261204343f1826b243e0c24163816087ab2f149fc8aad02ea07dc19c915d0fbe4c221e4c6372e35099e1338b9307b60f241ea8b9087930f841e48a8887c303145ca826717260f845ba915b17160a243a08341067a4f1c11f8b8e87c303145ca86fb16ce0c9414480c52f3e2e521edd6c316010f56133987117250f260628b95076f1bec13240c584ce2e4c1db945d170e249cb6193f916022a245b383270189099e8968b9504ce0efe21e87130686053cbe7828f060204c44ce4267a25a2e5458083bf171e0f245c8916904ce2a221e4c3bf171e2d9c32c863516020ca48968b951256249c0db97b3171a60e454443bf877e44b43898b94877f2c048968b95076e0a2493f8a9d066e4f2c5c343b9807a) (ReplayFast.packedGroup 6 0x58f4a9081a9029e2aac6148bc3184e304c1df861503ee0ce42a08399163a2ddc1948371211d0e96179812baa220216095987118560214617833d284a0214617833d02560e9461493f3192e2c721d2c085185e0e9458e833d192e16921d2c12b30e202146178c2b2ce6309418fc6330b961bec14787e7299902160958085057904ae2918085810a04ac1878c2e825730b41d28c2b063e04aa1d2c3df0dae46944479147074a00f42a8930b0f762aaa1d2c4bd07d62084a808c26810b0e9461783a7010a61821d3c3432d3d0e96c388153074a4fcc58e832702963f221d2cc2b0df630a432b973912d50e862669451240d0e6e38997ce871b1d1c1c682f3185d0e3631a916902450dee5f08bc286d714f4086817b021a30a431a854708822f0a19ac5bd0b8626aa187c30f06470d0419e814b1fad0c3e6168aab067619941878323163a0e9c8f788a90b721524615805118250c8e616830115560c3c33283232ce607cc61281bb0c722f2a187c1f70cca0cec61483038c6a0cac37742f3a25a30b2158c84912cd0a862568538814f04cc38688b919ca012443a873d0e72122c12980ff014e227a0e1c2912765000600081c2808f0004023429f80020e9203fc00100fd089e000822683ff00040ff425d80020972141c00105050a76000833482570004095416d800205b2065c001019500a60008028848f000417940ff800203fa108c0010bcd07ce00086e483bb00040f941b78002583a0d3c00110f1068e00088448293000446641478002164a048c001127501c6000893680d300040d14067800224a2032c0010fe5018e000809080a7000448a404f8002243a026c00123f5012e00089028093000447e403780022232016c0011115007e000802c803711042a340198cb206da000c06500c60a7c00080490096281403380018002006c00c8551003e05247f6401f8002155c2a885550a560c0c1c689548003018c0348001006e11940328189009e012c00f84b3048e05ec4dd805312b500de01b804c80a7007c027801b0032012402590e307c2124c0a38fde809b01a40008063009a1184027804b003e12cc00d8019125a25544e6843b028e3f8a026c019003661ac0a48fee806f0c3c00fc037003e019403484f109f613a200fc01f006e006c00c81472a9900de00c806300ca012c024801b02921f4c0c4855b0032006c0a48fea803f123403280630312157c2ad80370032028c00f80690716209201bc04b009212140328063009e01240c4855f1032247a000c2a1053a000400ec5550ab643fa000c3f505420a74027804d0092012c029835106a600742aa85510aae00dc1fb81dd017643c487c90e71f2210a4000401d80a60a741a6801d0656428a029c2a1053a014c2a88049009630f2029c05305620a740d3804f009210bc45f88c5061e57ac40c40538562069cb1e88e713be01c44be80a900a608445284071ac7a0a740d388e705420134024855104fe01c2158c2a100360064024804b056214ac0a480de85630a740278049009601a4259961118790a460a682c280cf019c9394247809e012c8128f7d2062132492e417182e20432033c48d0522091a00ec36b003a61c402787bf149258f453a870114ea23841588265122100761b5804d00360064024806700d2007453288e104fe051cb1e821114920dec4889673145e17e42e08a6b1f690dee53283b714e900769f98019003a019ca079511066609fcadc90b72b4628921b5c341034d0c463af985f07350c3e027804b21f616dc8744303809e012c2c24053809e012402942d18c720afa0d3c04d0092069a15ac33d0efd0ac6026804b0e1a0c0c16842a180ca018c14fc189053b006c00c80490096051c50242918a06012441f424780920fc2108c04f009a19a4a2b41ef8da21b24180814d0589070e04b8291005d055619788f123224c8c187911880b32c940f78b392ef607bc59c885903862d7c02c875b064a05520f7c85903862d7c02c875b064a08445a7962f048e0584a2e8b61162a0cf433181ef0a562cc42a485a1114a29fc90f969516aa54dc2de981518d507be02c81c316be58bc592821103de2d3a123c0592c5e070c5af8b2504222d3c29e800903df60bc5858391093501661088b4f03862d7c48580590a32146c592816100122c2c0bd833507020e441238325053a2d849b881ef16aa117463585f3132a434214ec33d1fb2407c85393931e020d4c51242478422070c5af80590a36242c28c8009066a0e445a78b2516160e040b0817b048e2d8419e901f212e0d34853424784222d3c9b88b5527f229fc0fb8661048e2c5202cc211169e070c5af8b39053a058428e8b251616466c02c883723de05568e997ab02aa2d8214ec14b0a7a09660048fee8423070c8d78b5e838709640e18b3930ce084212cc25914fe0024985821084b3096413486350216532a12cd63d042344b45b041c3a77a2d840aa93bd16c20ce41a1963d162a37641348635057d05569fc8a7e82a7154412c4151878a528a083c33d06722a52070cfa51f92054c0aa8f091c5e55e4a3b87d281ab45a4a988277306a4c2c004800d0e1e0c3c188884325d6035205bc6072766381c0a64093b0e2003a023c719241a071c8828671038608141d0893f1276045ca0d4037806e006c4248e8c806f011c74b8e0f00ca006c01b810702a2)) (q (ReplayFast.packedGroup 6 0x3164a148095031a193c39481f5066608aa07cc0f9018603f48ef919a81fb451c8ef8b850e52184488640998246184404c91df01fa44345c240fd813261bc07cd1df144e2f3a04cc12303f207ec30280c3051203a437388470f361f240948587129e50ac1be837913660c9c15582a501fa03e40ef877901321dea091c0c3024611b40028729031b1f9441a921c8247048c061818d02510766194837e831b488c905872882531f241448b85064e10da091c0c3228e1ca2074c18d025218cc06185790ada07641178b85020213cc0a58017177e03a45de860d0dfa048a074c7410cee1bac0748f0a83b32a5415f8b72831b083406184f303b231640a5832706663f1c29081531f9104a60618129000a063462c81d98dce0cb4572418d8252001431d83dd18a6030c2bc8289064e0ccc1769807189a0b24b5088c1156d04a6061820d177204a45df9871177a183437e82ed176504a631c832d0f322dca061cb0f0c762ca41c083dd1226245c2b6919b041a4b64c378833106220d42de81d90782200440b889907f650a44408435018604a43c287af031a611433c865316ba0aa49bb8b62850b20cc45291c509ed0a0ea2295850079097e144831c8467133c119424182963faa119d4df30e208cc0be4227b0e2133c43f94df0466089c1938b1916c22ca44168b3c84670024c174227801260bc0a583331f91087e004986c82fb052cc388258828f2d449808b0e82472a54bde8bb2818b46040d5822a80d30dbc1e996be808f1c641654005800a19dc0918a8716ca02a40a38b83008e043422e84411db6563c8729375227d011e0238b8500d206a40624147808e2e1403480c516ca00141a187470cee131cbc1810d08ba147c22090f080d30014034810d02462a1c5b286770152110422e814680d3011c5c280691706001424783eb02462a1c5b280a902fa06eca1f8ee7039e3b920ddc16d0ad505f65b28123150e02a497a8ee70a9e3b920a3cedb264e3f92034c047091e2e141a1804730e22e148a18b81000a2df42e183eb0cee2d9450b945d00d20432091c04727f22e12034c45d08822054877404782462a1c0238b8100d20d04002833d11fe229490f912d17060cc411b812f0366071cb9a8b7c825f0c04be782e90e3204c2034c04700d22e02023c00530e22e0c31a8123150e195c0978aff2c46225c447885b2212617c1338341008e2df43808690825f04bcc388b83000a4efc5ba85a302462a1cc388b830dbe2fb45bd412fb0e22e0c0978b7d0e0205f437186df15fe051c5bd417d9706335c002414782462fb4543412f821a61c45c18005025e16f42ec8b7b26ee225c42d8be116c904be0dd8123800a048c2888b828247001432b987117021bec091812f000a61c45c085cb166a2dea097c12f065e04bc14781f70676001433b8147170661c45c086fb11fe228cb398b7b2d1a17aa0a3c0050cae0c0a097caff000a01a45c09871073a2e0a034c0050cae1bec091400596fe08cc5bf800527e62bfc144806916fa61c45c086fd23822d92002c147150e00145c08b83043e2e140348b7d0dfa04bc3308b7f0d220f8c57f412f800a2e045c1821f170a0cdc0348b7d16ca09040a38a870b72228c42588a5243e20243de866116fe05f449089250152097c133812f086a4bd49cd8ee70a560212097c6d70dfa14f411383f70d3616f42e28721263a04bc3c580b5019202c476d422786a60a0c113856a84bf02a433083992a6e10c421985bd086a18449d6869a828f01a45be8b7f02fa051c5c283452a064c2c5ba8b650a5a0d1c4178084828f2dfc1a0833d1bb608fa002c17d170601a45be856f16fe097c5c2814722d200145bd8a87010a0b445b2425f82fa2dfc0f98b8300d22df419e91db1142449494787bb150d05f65c1817d010a2dfc9de823282fb2e0c5bf817d15fe05cc119417d84be025c5bf817d021a2e0c294832b02f644b481b90a1170a510c3fa425f96fe05f45c1843f225a2e120becb8302fa087c5c28173277a0c8a10fd63d16fd05f60868b8116fe2dd411986d700d22df41d085c116f605ccb398afe80d32dfc034817d170a2bfc12f821f150d097e1c2864102e62e0a10fc17d170a2bfc176940111421df49d58b8282fb087c38a866912422494a81810d2a620a148f28a8716ca2dec0be8084843f087c119d63d1709087e1798b8105da2e0c5ba86ff15fe5ef433d8a8680d32dfc03493f3170501a6034821f170a090c9de8084843f025c03487150c7e2dec147825f046611a404294e726ed01a638b8b752c7a2e141798b81066a1d1437f86d7012e19a431f8b7b0c722404180847b08f20cf43b288a10efa1d2c192886904fe07fcb8e8069043d0cd60428b7505e62e0436b963d24262e12191caff04860212187c0370acd0bce33483d4837752445434123ae722bfa042c1bb02460bcc617810d185a0214192963d06d5098e0d483be8247098c61781bb185a0c3c6148635010a0cbc9fc8122861f098cb1e8c2e84c70c3c0ddc12b30e230aa095c12b02964fe41a185e3155504ae61786fb010a0c940958b1d138a0c8c555412b866202160958c2d074a30bc1a1963d185202148b4838d2286098a042c12b185a0e94617963d1852021431a81bb0766048a0ddc10d2c7a30a40dd91a5112e216c615833506f502161d28c2f025630b404293f90686) (q (ReplayFast.packedGroup 6 0x2ada056ce0706121c34a0e828f05220bdc05b40779c0e0c24386987100ee2a04050d41d051e0cbc1484077b0e258f457d8aed192e476a028c64504fe0c240d7804f00a101d670382c6803f01dc184827f045e191494b804f003e07cc1a680518e7e04cc38680ed031207e406981970455007e0e18077009e09fc3229297061259c43868e070cee1c6c117836500a6007c028835d00ea053401b80492ed6087430e85430d3602d404ec24d04ba049408483c705de11ec0e482b1004602cc1e682fd118501d6322827f003e0d740e18077009e014c18492972ce21c3470398710e7a593c00382fb0aca00ae344845b2c5e08ec015800b2f820b244399151136100ae316809d00e9007e0e18077009e09fc11780530612191494b967130e202c4b27801f053a143ca5881b1039221cc1ec80eb03fe5f0200fc309016201dc027827f045e58f4062801f054200ac29c409d8a2603ac0ff402b8c5a593c3868115022e091c0ff87c506e9007e18480b100ee070c117963d04fe013c062915106ca0b8c39e85ef2c9e04d4b38870d30e214e408a84ad022e068c01581b12f82035c050809d0a861f141ba801e805700ac0cc94b1071e086c05685291361031639e85ef0c8a4a5c43981c9018a14e2058c0772c7a004429c8309038601dc027827f045e014c3229297002208b427481370e1a59c414e807502fe0bbc0e494b1080202c43e9417f832a032c4c797c080eb4604100809105dd014e027963d30e2014c028835d0a4e14ec187856480a7148c5ac404f861209fc03e807500f217c4029869b2ffa25c400884e902fe013c286824080ef050403b40c5838a298203bc1c3045e0c2439e964304fe0d9c0f99393108601dc34680db123a21cc0c880c480ef0c2413f836703e61c3470382db272659c430e81b7026601dc85b41b7a726210c03295f882830c2413f836703e64e4c4218141036e4bac46541c39c0e0c4c13c870d038509e604b927505ee08bc2ed80b78626025c703870d051e02dc15782a683870a3c0e140b78e1a02da126c47906e9092e3e5942a84335b0c512420d91d202320f1c6bb03c508261a1839a81971b4406541cd8ab203a20d7c35f00060d820a3c0c10bd1020e16c8082825f0c9c20a412391d2093206cc17110fd009665782b91811000e1a98025000603641ad8189272604cc5254025804a0d641ad83530eaa44bc00180d919a60d6c01283530eaa616c1ac86b313b600240eb826f072a42f205fc33d0eb90096099800327e900560a38b5c800709fc1a9835b06b20614137812f0006048c00a827900fe083412580d9043208240eb80bf0d6e1d541ec8fed1fae15742ad81cd072a456c8df80a32d0e00940d781c9072216cc1eb40bfa25e301c13e83691bb63f5c05f884884fb563c35f86c305ce536c42480de841b092c10c92d305d20f641158fed02a609f42ad87170b2a17cc106427d82a608ac17482eb0d9609ec26c82df073e461a125c713049508ae35a82dc802b048c097826f06b20d4c00a951106a60d64137812f024600540a9851930d9084e19e82c083d360c40a98758802b06149698253002a053a091c185025e4b4c137835906b60d4c0f48123042608ac125825383ae0e5472581571e85092e263914301da292a115d40f22b61af45394123825e09bc0c2835906b60d4c35a87170e2606ac1749351225e084c1158153024508ae7eb83951f9104be137835906b60d4c24487ad046e04bc38b81aa841b42348ee8c5500b107ee12590e483f31c2c008873883c71b0c0c540d18aae210c06841d983b2581c04b86eb0011077e2ae92ea831b04e42ad818c83b3581c2818840831b06340a641d7a1463f2c83f90a080d7034c0358cca831b2034274417f87a2521a094c7ef28ee3922091cfc71c5a055c78340ff801e4734c388bde809b0954167800880070c2413e8279009204d43868c0504fe000c02583d3007a1ce4376964f27660134b17846107d219444e480a7a26e113c1ec81e2809b09fc184870d04fa09e402487390dda3014001804b00c634bca908135007a1594026830d0a750136184827d04f201243868c0504fe000c0258063007a159439c86ed1a5e54841e98253053e14ea001c27d04f2012460283090e1a1ce437686b7026a4ecc13f826f0a7a61c438d81852b0a0d641a980ff009a23bc03187551372519400182312b7a029c24781a92c9a054c7dd812302520cf48484129935a252419d817e8247301c7e28fab1cfa3f047e18a1d03ae010405e974c8097012401e804a81fb11ec00f40e98aba00f202fc4f30132017c091821f0132133c04c805f08a603f460384f3029603a478381531e11048e0a5835d30e2148c29b8fea81d303a408088df081a2c6207ed4452b0a001a07cc51d1fd9017e279814b01d2017c07c8b5d19f618e400b40f981d213cc0a5805f180e0264328856d0c6603e45b188df051203f43cd87c902be10dc04a819b17a62bec15f8c1081fb477c8a39719221903e631980170f322c6202fc0e90132133c199987110fe00240bd8fc9064e017c5b040e9813213cc59480e918b2052c19384f3099e0cccb3240e996520ca431c934f0187223c8ef91470519026607480c3013215f407c881301fa048c5c240fd81f2223c40987fb01d202642be80c30af6066c2bc81d901fa048e236890c81fb) (ReplayFast.packedGroup 6 0x75a013c699295603a2011c02309e6052c0588fee804761c4267840f004e46bca8881072d860a0c0a9814b0666008c4f48003007e088c0f6812b03ad008e0a5802300060752011d4770666503c0a0814b0c9e5b0c3a0811701460a04011965b104e23546c3807d06ce584484f812b90060c9c59b411781a60d9c1b182d30fa5041e3278027235e503cb5f833304fe601c3ea869b104e07b401189dd052d009e0e695108043009c010819d005903e6a5083a908b21a6a06cd3271fd9017e180805e81af0c04147871706825c52067c7f12071016e3a6874f0d461a94302805b064102660988236812707341124077800a148a00ac065035d0016199800509e602640be4005813200540499871019e001432081d722b60e944a1800904fe0a74083814125de0c9c58d934b00ee07fc89f8f011fdd001606780990282005404986fb30e2002406b9555000a03645918265064e0cf455883412125036622286fb23d60eec45340d7810a033e0a08015012606d40bd8545107644243d54099a7e60cc400a814130e205c42448237033603dc04c92fb0486035c0da80d90636092c067967318e5036637d97031026206c884880f11121d84188914b258a194c38b936481af090c97d833102820054c38817127e61d7c3a0800501ae306c06c8311114e13ac88940d98486508c25c8237012e1c5c48081810d2605ec27f903081af0c7c1839673182d026619882372af20c040a0801527e6026409581a1066e1ab417495150e2e06cc06b86570b760a14bb88c1881af1d7c60d829b2985026619882372af203dc180828f002a61c40b893f3012e05043a081b50132035c06c8719052206040a5817b1f41036637d8c5f2e06204c884940b284a0c4456683370e69035e0a08015066261c40b881b501321b6c11b80f706021d0418f88b501ae59cc62d40d78db65454023833708d24f3c47f40998db61bec156846d10d60a1c18c82f50586204cb91405f868206ba00ac05f2a221464c368015013261c405880d880bf024c00ac05f07e661c429e801527e609fc0049511027e03e406b8543022e20a478085150d76614a08bd5e1097251ec239811681af1d04ad1819301ae0ccc1669853004601f4adc413f866604fa06dc0db192504fe00a93f304fe14f48ad803f27260c141b34107a746119c58981a702860d9a00ac05f01320504b61833322b6075c00a8327165100561f98327002903e61f9831480bf017c07c81072d860ccc8ad8b07064e075a07cc0f900be46bc5d540f980be04fc279814d029603e20a6c05f027e05048d78c45036a089c67193f316a21d5c5fe413fa81e1bc409f8ca2820f133c15e405f80be026615e8333068607a202fc14130e21d0404c93f3020e017c26780d904fe0024c17814b010a2cf47f581b5020205ec7f38f091f4a08b40c6410781324fcc083805f081e2e72083c09927e62c3c1938741174e05ec0028251066e08fc08340998af205041198bb90b9618ccb61814d01322e720a6c64f066605045b9814d0a321d6a0a6c005174e06d40c14141b0e20cccb6181d7064e016209fc3332fd1049618481ae822f0f2c28a411580060fda084c1a51fad03d6bcc841d015901ae0758ce5026601aa032c13f00c9031605d81db0189037e14a81c0818b08e43e340c1877a27cc08095c6810f0cb40ad40838c2a17b2032c30900060d5c04380c11e020c1403283511996034c07a8109024a0e24a5881b12cb6045c0a58509237e037c47486f70106045406241258ca206e208bc65113b21582084c0870182332c780830500cd030618480c0820b288c515815703ad0306043984f06ae0304004815310c103061829861010e613c1ab83510006030410c825281bf021c1ab8351000651dc060868e810f0414a3b8351010e0b5c06f4087810e0d5c1a880030212075c12b8395046a26b2084c00306a2095c0438109020a2d0c043835730c2073c7e34087860a0d5c8ad81051686034c1ab91bf010e26fc051408786ae000c3a08105237e021c051411580063c04af49477237e07f4084c23d135904161ab81d706a20d5c082830500061f5410c814f072a3f5a082c003018103161ab81d6818307f4114861907fd02de8ee8a7104d102d6abc8a04801b054c00640b381ca0d3c47140b182a6544204cc099175502b64128004813b00f42b540778042009c38c810480eb03240608e5080a750c4028d161111e477c146404f90be07741774037830a061c00182110d3500ae20d853a803f53acbbb869a800f09fc184801f03e6001c1b3401f80ea007c05680772ce261c456a805115ba29ec31c8408800f191418480370e7a17c4b279643015a381cb38827f0e1a61c40f9835d000e0bec2b2802b00a500de056807500ee09fcb1e83090e1a191400f92970282013c00880b109ca00dc076873e806f02b40a0804f2c7a01d403b801f04fe191494b80110162012405a80370d36150c30e821d06ba381c386814d045a59c433b83090e360d340298393013902c656f8a7b15ae00ec55d40ad80ea025ca8f80ac80ef007c29e827f30e2191494b80ad00a20cdc0598077064a02c455a817b04a102c613f8645252e02b4059912d016102ceb1e9871150244b454140778a7a014419b827f0c8a4a5c03b832903ad014613f8645252e0c240288364816358f40bd812f0202)))) (q (q (ReplayFast.packedGroup 6 0x13410b80970d5a03f40f7813a812f0d0c0ea809680d301a40b8834303aa082404bc011048901a60c88703007605fc0658069007605fc0c887032816229490f832f2ce6025c0c682690576060a034c14d0e2e033414783012f9e0cbc03440cd807605fc0c88703019709940ce403b832228b49fc817100765ef40a6403b8076067205ad0131d72059c84940a7805a06ba04fceb31f02058c804405d839a608432889c9014d00b61a5800300ba027c553802d0169017602e834b0006032c0a98783069e1da2065c003069601741c3814b229e01bc3b48517255101762ea834b00060174037876903b20f64001848480bb55e407285d50696075c001884902961ddc2818484805b093cac7402987861c241494011805200440ea8107061206bc01c8364805300a4008870707b6450c06a402983aa00e4092402199ca30f2008c0112c4a049418486bd03f100469e2978303aa01dc252812503aa03fc383929f22860044436830903d90046008835710864e4c3c081f8800b032c4218003004243fc02e8077000a050435d86c90da21b0c014847b030200b4066819301b903361a882c3020e00a400180b72d2603640eb402da1fe017403b814107d2008400180cd0ca2033c0164021819600847f540cb869a0d5c0658189026643fc588805c819703b403980d301de1b0c06540ef86ae0d347f685d100b903b600290fe81a7046407780cb80ba43fa010c07700ba1aec36486c302820fa401080290006032c06980dc8197001403b805d0d761b24361827b02820fa4b9980ca81bb07fc52240cf8c4a51dc1a68a44805b1b0c36486bb005a03ea05bc69b0e7a02da03dc70d04560ba40fc82ae8073000c1a5807b0072033c1aa8b6b064a01840bd8197199e18d43a7888f228e5eac1378ade80c3018481b40cf867a0d2c001901b02f6000c1a5835516d6033c19e819f0b4a0cbc45086870331033e192833d224500e603d80390e36095201cc34b03e658f41a58039019e09a4573967f00f61d0c1a580030c4a188c3b590e511a2042410a80ed2f0601dc43680dd0ee20b52076c0eb2f860464281893510d9033e1a5914306aa000cb4e80cf002209ac3839143026e1f4407640398696450c1aa800302c25a74383897f00720044573821d18d22b646618bef073202a419c8ebe80731c1c8a1803903d21cf437681f10bee34bc1e7821501fe4f04076814105fd033e383803903d21cf443686ed03e217dc1e782152782050203dc34b00f6000c7f78851095101ee090812300f6000c7f795d1283224d441440cb8a2a032cb18407b80f604841a58003019e50647f7407b8696000c03d8137019d01ee0078355026a04f41aa81350e7a000c1a58b6b00e601ec185985b2a7a1adc37680eb1a5e16b4af68206827b000c1a58355027a1c340fd82ea82433fbc090834b0006048c2d384a882470d2c00180ce82430d541a581210e32000c254808903f608ac091412188e60d2c001851507de481409e410f820e00740088b12821707440ed9056820f0074a2140d9903206e2018c043006204840a340d58e0e0d0c18481dd06c902ae3399169009b013417840a18e1a0c2405040a787d258bc386830930b6301404e964f026a1bb41e98455014d025e147870d06125254034c10705dd00f638b80970e8a062a013d70307fa5b5200dc1a3004e09a431a8bd90cb2006c0878c8a8037009c1348069003605840eb83eb03aa0d34c33803d30c63182034c01b02c201a40d14027803605840d1802700d30cb41088058804f068c10681a3004e05d400d816102da01a463081d50cd64fe4296983b09be02ac771406983464584bdd91d315824fe4645402780360584013815301aa322c06c8bd92fee099c0858c61034618f413b866d067a191c27a81f50c8a002c8c28fa2804f035464580d917b2006c0b097f704ce068c31e82770cda0cf4323816f09ea02940fa864500d2605412d802703ce01fc81a416f8346006c0b0833d02de1e9c10889a70b91042e9dd81a281b32b04a258bd881ab006c0b093f92a0a054c29680ab01b1006e0d1853d02f6042c5608bd9065644b4645801b2616095406a401b84d218d400d410b8346042c10042118346098c106d12d191508160a582b284070d0c0ea42018346610c60e41f38e260f6a0f6c36503d31cf439c83d3252107761848c0530b604d4a9e822b03ce08c20eac1d5168214b43ba85f50d86175a0eac1532925073e8428eb702d23e0a07ec25521f502ae56080a917b100063a280fd0001001600280aa839300141ca4025800a00920e2c005072d070e00289ac8383001465441b9800a25220dbc005180d06c60029394834f00143ed405d800a01720d2c0052715068e0028c88833f0014666419d800a2d6a0ccc005168d065e0028cd4832b001457d4191800a32120c6c00519c1060e0028c0882ff0014579417d800a30420b8c00519f5053e0028cae829b00146764143800a2cea0a0c0050a5104fe0028b0c825700142924117800a298c9ca40bd9d9202f4858410785a604c44ed40adaf3202b2074c13d1092207a06cc0d902963a1a058c30930b60d043aa40a38a5602460a5802280af00cc0188e1a804700140e78fec800b008c002402d8042015c1068205040600b2017c62d0c460fbc1f6828b0122098423d802e80fb1cb40cf403f869a) (ReplayFast.packedGroup 6 0x6e4070805900a6069c00480f9144e45a44198bbb0385016629b80a30a75014e021832501c2054c028c9cb007229ba021c043034e210c0028051036e195c0328175064a06bc19b80f9289101460049169009706e406e943f2c5a070a022c3270656050a021c0231fdd01064af93d880670c943a28fef0066619c0dc8009034e110438380a7062e06b404d8a6f0126282a019c325154e3fbc19294770066054c5938a6e806700cc0d3403b86560c9c09f4039a8ee2c9a019cfef02f614f429c80f908e63e7c04980d90a2500be017832500860452017c00f064a00e40bd80431f2d0066007805103ae003c00c8065309e0104087834d007244b40bd80451eba42f484690fb0066049c19c81db009618d4601803b0a8e223c26880c90f4a00bc3e3404b80b6239434780071dce012c109404183ae019401c800f003205ec00485030e360114020908a80a305ec81c800f02f60182022c1152002140c8014043801e05ec7f780090e3601840328fbd0083001c01dc1db02f618d46018547111e226406484470f4a1e840ad8a6d005f010c020816a803301140a58019225a0b9459e80d72c51006619b800f225a052c0bd804500a2087c00386350a8e11045f4400f801e00ec0228053003205cc64c4019834e014c371828902e6016419b833915be5ef466480c30e96225c44a88991012487c3e687a1005e0064328810d0202034c0af819b012a2f4a00ccba701861d2c44b885b10022fd45068a1100320f242cc81610b7a16fc1bb8959198100bebde8cc904de025c03e802f014a1c645fa808f18dd030e31a863d018a2e9a02cc4830c0a1ee2029d12d169101460088258808b01141958051018d01160298045076a139c41a889927560162029c1b700a601460288c0280a706dc061805300b3001c02c40c3800e06dc00480530185035e8f7889b2755030e371828909e6052c9cc8ae51aee3fac1098bbd01861014076402f81ee0d0401740d3865a10da02dc0ed018a036c069402f83fa1d14061807d01ae01a4077805b28ee1f04017882701f903e633b8116802f03e400b400d801a005a00fc01f002d001e0038016805700ac00b4037806e005a07ed7c1002d03ee33b815081ef09fc00b40ef831e005a076c271002d037e1c18016812719dc04940dd8cee2b1a06cc6770ea5035e9188016811f023c00b40d58cee0a8a069d815002d033e0a48016819b07ac00b40cb8ece005a063d63d002d03160f280168187074c00b40abad7e005a050c6772905025e9198016810f461400b40858cee17ea03ec66d002d01ee334801680d3191400b40638cee19d202ec453002d016e34b8016809b1a6c00b40498e5601f2009c4a10025009e36481e2804b07340e04017802e009c01280c300b5009e1958024802f009c00b8048809713440624017802e090c5918025009605cc629930b023a2ac2025c017004a14c40264049802e0212013c017010a005c0128027009209a4c33804b18a62ac419e9425023e2c8c14780d7188e055419787fd187d012ec33804904d2005c60d8c53067e1bfca1c88a1224a1eec0124049802e009460d803b18a60cf40248ab10896228489287ba80930c24386874500920d0406f801d030e000c60287390162593c4138ce527b2257c4cd4027802e00940138b23009601360b98c528097009c01d8244804f0a3c180804b0076082421e8131004e0b12025c017004a44b46294017802e05ec02580f700ba0c0419789da80970094195805d009a012c00b86e110aa056c658879f102e12c41218c8680bb01340258025002e2d744bd817b025d013689680248097012c01d82688097005c29e81b5009620f4887404b946a0092013c2170099005e0138017004a1b8419e805d0656172445085490c1617fc3ee91ce80930c24053870d06820d9403d827304ea071c025804903d9017604b805d157e009c00b833d004a1b8419585c92f7a2284457405d83ee009c00b833f11920092013c20300d1005e013805d002e0cbc1028024802f009c00b8cb080bb00940138cb1012e321c0348153039a05b42ad81a502ea4a4c41b88350f46226402e8b5d12f6021a02ec003004a0cbcbee937719c5009e04b8c8714b229740138b5d12f611ac01286e10196121c26084bd0512031c134870d012e01a4097817502da05e40bb832b0e8a02840558f312c9e06ec6028135232a122c02e806302160b244a340cb85120cac4098817228e225415b40c788d61bfc1f2881b10c502ae1848bd704d2352422140a19e6e029a013c745004e02841344027812e321c012828f3086225440b884b065e009a04bc0ab08da13dc41b91ef004a02ac04b846d26f609a403493bf0362474a04bc0250156025c3708017051e0c040ac8025065622643a5951d186d005e012801716b902ae38c809700d202ac65880a30486044c4bd8f5c8157009419e80c6802f005c19482890c0a180c190920b2219029e0538366812f06a4034c025001e1b840348ae315b101a6012832b22d25ef46678cc3067a1c0432e85c92f2900ee1a18010804b00ec0cf8069012e05c40bd8025015605fa04bc069029e0cf40d0403b807601a4051986c80d300ec121819d00d205c419e8183192e0ad40b84069a39a00ee01d817f012e05c40c8870300d206cc43e80a90305025e1a181d503221c4c00881c500d2)) (q (ReplayFast.packedGroup 6 0x2c11b9579027200f497586b307ce000c1808007016e0fdc06a8012800f0004002800b059e0052000c005002e002c11b813909120c04147801d030e00040a985570146026402f800d003200f40d582ef0d86006c00880df000d006e1a780408033024400040118aae000c008401780160c040534001800261b200ac005048614e2009d08d1caa3e4c87990fb077a00c2008c01d030e054c0518a0f0f3a028420e88250b0a099a003c007000215447f64007800215542ab8551095e3c0407b8037003e02b2000c007000a3fbc0008301069a12bc4ed4007800a0a6400080071fde5bcc672963900223c048c583010e2e0ba41d58111095e268408a81e1039e01fc0ed80b9075a0be43ec85831c96383c0b48e1e8023001497286c323150006000800784860012000c00100223fbc98a96630772001c4e9400180223fbcb3183b9262a01cc044931728ee52c4b799865000a00040728abd11ad00462428fef2ba20e1a007c12b1c010036a0e800480170cbc0024009a98e0d0414782a709110016009800d0386003c0058011000e0024002868f23ea06e2006c00b007e0032009c0110016003c002805b029500460068341001e002c006834d03ae069c421804a801f002c006834d03ae0034005834d00060014007868f309e052c0e180110a2e0734780803b0faa02ac0dc80a90876398c0ab8e0a80230034005834d000a613c430800f0386002c0c38185003a01940ba800502963c04035884912be1944a8b80f101e606e4286982d0aae06dc21685cf0df21bec381804f0e7a006a007c00b001a0014a58814b11d2003cb1c8003069a06140c381fd019a0044780884912be57a432880f30a1a155c216858f141d00469f2822318da020a007c00b00060014005814b0a2e3c040e6800d0a0e613ca5888e9069a06140fe80cd001e0412006c0050016613c03296f32962052c47480030022043c00a85030a0e00340c38517039a3c0400996cb002e57c405b4017845e0614001812d2c7204440de807f075a0fdc0e7807503b602e402b87c680270754001984f00ca004c85e833d017e0064080801715e216b41058ab2802f288c02640138d1e3c040ea8187030a14f40878003309e01940ba82e919ca04b4247836d06e6005c19e80bf00320404009812f0329006619c8ab6802f005c47781cb05c2421485a90b1017a3d0c09380c0801b00140a580150a066184002800b2c7200540a083f310864e4c0a585050a06004408783250006613c03281752de600840ef891d28fa037408d89f100b60e8c00c800d1d8a420c85690730492429c05d85de804300140058011002a0504328814b0a06043c0018065296223a401080eb26260f64046806d2782163c05b4021800a002c00a814110864e4c0a585030022043c192800300ca05d400c80b70042016c00690bc804342f4006981101620212006c33d001a065200bc67f0099005600580052962052c00a9639002e028c01040158016004400294b10296005412a9639002f30f467280eb08e601c200ac00b0022043c03280052962052cb278135002a01c40759624802b002c4219393000a23a400a80d101010056002800b002a01aca3b8c3c802b0044002814b0a16002c0878843309e5bcc4d4838b01e9004600a800a801b512c0be400b801a002c00280170022008c0ea81a702f60094137965f03865f1c0dc4025801600341b14023801600341b180050016003400b801104de597c0e4957b01d2207c07580950251005e00580050296140c4c980a6802302d4c32947701ca207a006c00b000a052c00680112af6026a008c005069e052c006850300161da2006c005001a0f64a3b8484801b00b4005800d00dd003e3ea822311da55a2006c00b000a52c408180792ef202ca005c00f001a002c270400f801a002c002805502950036abd8004801708541fb8011000a052cb7983d928ee083c110834f001a0d24007848500161dbc28180170046028cb0495f50139008e12a853901f6022c436810d00522fe200bc011000a052c1ec9477041e08840068349090a002c3b7801704aa14e40458a60802f0044002814b07b251dc107821504420d3c0068349001e1214005898f0ede0d04031871705de16b40df89fd0e92154c0a28066802300140a583d928ee083c10a8221069e00341a4800f04361214005807b000e00240518017002201743a44011806a26444c283c712c609b495c87c30fae00441d88f13013e32547fc4011a00e3fdc6468f10801f0014a3b83d9090a003c0b1800507b2052c2818f90801f0014a3b83d9029612142818ee4801b0594002cfef004600ac0088039000a00ac0128fec800b003412a8007001a095438d802b042a086c008800510063fb403b87450a0251dc0718963140a039c024836511a61dbc1fb8fbd05c23f9400781db088e05ec78e80351ff605743c3400f801e066412f8196805700444b99151002228140088973162e02bc96940119fde008c0068009000e00241a6884301ba3f5c008833d005e065c0be84411fc900360eb8005864a00cc0068065000a010c03480f7030a021c2ab81530146032c06786232cb600acb1b851303561b443884005801a00cc19281b9000a061406581c3287e02a47444005800a0032021c007001100367f783250066001c006805080670c940218033008a) (q (ReplayFast.packedGroup 1 0x41f392eb0006052c7f78535004e011c30c862b001e01dc2104003800a005c005823702720c0401e957900061c3400440038002001400b8243020e) (ReplayFast.packedGroup 0 0x5002e002c11b8139059e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35251 : (runProg 6 (evenMask 217) (s35251,get4 s35251 0) p35251).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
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
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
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
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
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
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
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
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 39] [48] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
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
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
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
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h29 h46 h47 h64 h78 h79 h86 h91 h96 h103 h106 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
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
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u29 (R u15 (R u14 Z602 14) 15) 29)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u93 := (R u29 Z1447 29)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u29 Z3123 29) 53) 57)
  have good : Claims4 f s35251 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3675,(R Z7430 u46 46),(R u1 Z5 1)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z4648,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R Z1949 u46 46),(R Z5744 u103 103),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2722 53),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3859,(R (R Z7696 u64 64) u128 128),(R u65 Z202 65)⟩,⟨(R u86 Z1224 86),Z5206,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2151,Z5810,Z2151,Z2151⟩,⟨(R Z2880 u64 64),(R Z6924 u13 13),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u14 Z459 14),Z4293,(R (R (R Z7851 u46 46) u64 64) u128 128),(R u14 Z459 14)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5354,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2323,Z5958,Z2323,Z2323⟩,⟨(R u57 Z3010 57),(R Z7059 u13 13),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u14 Z771 14),(R Z4554 u106 106),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1729,(R Z5669 u106 106),Z1729,Z1729⟩,⟨Z2582,Z6294,Z2582,Z2582⟩,⟨Z3339,Z7242,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3719,(R (R Z7467 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u86 Z1122 86),Z4680,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1974,(R Z5760 u106 106),Z1974,Z1974⟩,⟨(R u117 Z2743 117),(R Z6764 u13 13),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u86 Z270 86),Z3882,(R (R (R Z7765 u46 46) u64 64) u128 128),(R u86 Z270 86)⟩,⟨Z1302,(R Z5264 u103 103),Z1302,Z1302⟩,⟨Z2220,Z5826,Z2220,Z2220⟩,⟨(R u57 Z2916 57),Z6964,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4473 u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R u29 (R Z1472 u13 13) 29) u61 61),(R Z5376 u106 106),(R (R u29 (R Z1472 u13 13) 29) u61 61),(R (R u29 (R Z1472 u13 13) 29) u61 61)⟩,⟨(R (R Z2396 u78 78) u106 106),Z6042,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R Z3073 u64 64),(R (R Z7094 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z887 u22 22),(R Z4578 u106 106),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1805,Z5689,Z1805,Z1805⟩,⟨Z2634,Z6366,Z2634,Z2634⟩,⟨Z3456,(R Z7302 u13 13),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3761,Z7501,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1152,Z4698,Z1152,Z1152⟩,⟨Z2038,(R Z5776 u106 106),Z2038,Z2038⟩,⟨(R u117 Z2781 117),(R Z6844 u46 46),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4214 u106 106),Z7797,(R u4 Z346 4)⟩,⟨Z1336,Z5282,Z1336,Z1336⟩,⟨Z2244,Z5842,Z2244,Z2244⟩,⟨(R u121 Z2936 121),Z7004,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4501,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 (R u91 Z1584 91) 96),Z5398,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6140,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7142 u47 47),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u91 Z954 91),Z4600,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1838 4),(R (R Z5708 u103 103) u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2668,Z6494,Z2668,Z2668⟩,⟨Z3543,(R Z7354 u13 13),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3806,(R Z7601 u46 46),(R u68 Z159 68)⟩,⟨Z1181,Z4721,Z1181,Z1181⟩,⟨(R Z2079 u103 103),Z5793,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u53 Z2819 53),Z6894,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z389 1),Z4248,Z7821,(R u1 Z389 1)⟩,⟨(R u91 Z1381 91),Z5298,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2278,Z5858,Z2278,Z2278⟩,⟨(R u57 Z2952 57),(R (R Z7030 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R u14 Z678 14) u46 46),(R Z4532 u103 103),(R (R u14 Z678 14) u46 46),(R (R u14 Z678 14) u46 46)⟩,⟨(R (R u96 Z1655 96) u128 128),Z5416,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R Z2501 u128 128),(R (R Z6230 u64 64) u128 128),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z7173 u13 13),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z999 68),Z4622,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1885 53),(R Z5727 u103 103),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2700,(R Z6638 u46 46),Z2700,Z2700⟩,⟨Z3593,(R Z7383 u13 13),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3684,Z7438,(R u1 Z13 1)⟩,⟨(R u86 Z1105 86),Z4658,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1955,(R Z5748 u103 103),Z1955,Z1955⟩,⟨(R u53 Z2728 53),(R (R Z6710 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3863,(R (R Z7722 u64 64) u128 128),(R u65 Z212 65)⟩,⟨(R u57 (R u29 Z1242 29) 57),Z5249,(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨Z2160,Z5814,Z2160,Z2160⟩,⟨Z2891,(R (R Z6929 u13 13) u47 47),Z2891,Z2891⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4303,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u96 (R u91 Z1427 91) 96),Z5359,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2334,Z5974,Z2334,Z2334⟩,⟨(R u121 Z3027 121),(R (R Z7065 u13 13) u47 47),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4561 u106 106),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1750,Z5673,Z1750,Z1750⟩,⟨Z2599,Z6310,Z2599,Z2599⟩,⟨Z3353,(R (R Z7264 u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3729,(R Z7475 u46 46),(R u65 Z32 65)⟩,⟨(R u86 Z1126 86),Z4685,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1984,(R Z5764 u106 106),Z1984,Z1984⟩,⟨(R u117 Z2748 117),(R Z6769 u13 13),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u15 Z301 15),Z3886,Z7777,(R u15 Z301 15)⟩,⟨Z1312,(R Z5268 u106 106),Z1312,Z1312⟩,⟨Z2228,Z5830,Z2228,Z2228⟩,⟨(R u57 Z2921 57),Z6976,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4478,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u29 Z1507 29),(R Z5381 u106 106),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z6086 u46 46),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R Z3078 u64 64),Z7109,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u86 Z901 86),(R Z4582 u106 106),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R Z1816 u103 103),Z5694,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2639,(R (R Z6398 u64 64) u128 128),Z2639,Z2639⟩,⟨Z3465,(R Z7309 u13 13),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3776,Z7520,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1160,Z4704,Z1160,Z1160⟩,⟨Z2052,(R Z5780 u106 106),Z2052,Z2052⟩,⟨(R u117 Z2785 117),(R Z6853 u47 47),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4222,(R (R Z7802 u64 64) u128 128),(R u4 Z353 4)⟩,⟨Z1340,Z5286,Z1340,Z1340⟩,⟨Z2252,Z5846,Z2252,Z2252⟩,⟨(R u121 Z2940 121),(R (R Z7008 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4510,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u96 Z1633 96),Z5402,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z6153 u46 46),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),(R Z7149 u47 47),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z966,Z4605,Z966,Z966⟩,⟨(R u68 Z1854 68),(R (R Z5713 u103 103) u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2675,(R (R Z6530 u64 64) u128 128),Z2675,Z2675⟩,⟨Z3563,(R (R Z7359 u13 13) u47 47),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3826,(R (R (R Z7629 u46 46) u64 64) u128 128),(R u68 Z163 68)⟩,⟨(R (R Z1203 u22 22) u32 32),Z4726,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2083,Z5798,Z2083,Z2083⟩,⟨(R u117 Z2833 117),(R Z6901 u13 13),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4266,(R (R (R Z7831 u47 47) u64 64) u128 128),(R u65 Z422 65)⟩,⟨(R u91 Z1388 91),Z5302,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2290 u106 106),Z5862,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z2956 57),(R (R Z7036 u64 64) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u15 Z722 15),(R Z4537 u103 103),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1659,(R Z5656 u103 103),Z1659,Z1659⟩,⟨(R Z2505 u128 128),(R Z6250 u13 13),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨(R (R Z3237 u47 47) u61 61),(R Z7179 u13 13),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨(R u68 Z1008 68),Z4629,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1905 117),(R Z5731 u103 103),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2705,Z6654,Z2705,Z2705⟩,⟨Z3613,(R (R (R Z7391 u13 13) u64 64) u128 128),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3696,(R Z7449 u46 46),(R u65 Z20 65)⟩,⟨(R u86 Z1113 86),Z4671,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z1964,(R Z5752 u103 103),Z1964,Z1964⟩,⟨(R u53 Z2735 53),(R Z6732 u13 13),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3874,(R Z7737 u46 46),(R u65 Z219 65)⟩,⟨(R u121 Z1270 121),Z5255,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2191,Z5818,Z2191,Z2191⟩,⟨Z2904,Z6940,Z2904,Z2904⟩⟩,⟨⟨(R Z517 u27 27),Z4308,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u96 Z1432 96),(R Z5366 u103 103),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2345,Z6006,Z2345,Z2345⟩,⟨(R u121 Z3037 121),Z7075,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4566 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1763 u106 106),Z5677,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2606,(R Z6334 u46 46),Z2606,Z2606⟩,⟨Z3375,(R (R (R Z7289 u46 46) u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3737,(R Z7480 u47 47),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1130,Z4689,Z1130,Z1130⟩,⟨(R Z2002 u47 47),(R Z5768 u106 106),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2753,(R (R (R Z6778 u13 13) u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z3966,(R (R Z7786 u64 64) u128 128),(R (R Z332 u79 79) u103 103)⟩,⟨Z1326,(R Z5273 u106 106),Z1326,Z1326⟩,⟨Z2236,Z5834,Z2236,Z2236⟩,⟨(R u57 Z2928 57),Z6985,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4484,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1539 96),Z5387,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2439,Z6102,Z2439,Z2439⟩,⟨Z3094,(R Z7124 u46 46),Z3094,Z3094⟩⟩,⟨⟨Z914,(R Z4586 u106 106),Z914,Z914⟩,⟨(R u4 Z1825 4),Z5700,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2649,Z6422,Z2649,Z2649⟩,⟨Z3491,(R (R (R Z7331 u13 13) u64 64) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3783,(R (R (R Z7565 u47 47) u64 64) u128 128),(R u4 Z148 4)⟩,⟨Z1169,Z4708,Z1169,Z1169⟩,⟨Z2068,(R Z5784 u106 106),Z2068,Z2068⟩,⟨(R u117 (R u86 Z2789 86) 117),(R (R Z6873 u64 64) u128 128),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4234,Z7806,(R u68 Z367 68)⟩,⟨(R u91 Z1372 91),Z5290,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2259,Z5850,Z2259,Z2259⟩,⟨(R u121 Z2944 121),(R (R Z7015 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u14 Z663 14),(R (R Z4516 u103 103) u106 106),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u96 Z1638 96),Z5407,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2484,(R (R Z6166 u64 64) u128 128),Z2484,Z2484⟩,⟨(R (R Z3183 u46 46) u61 61),(R Z7159 u46 46),(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨(R u4 Z978 4),Z4612,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1862 68),(R Z5717 u103 103),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2681,(R (R Z6566 u64 64) u128 128),Z2681,Z2681⟩,⟨Z3570,(R (R Z7366 u13 13) u46 46),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3830,(R Z7656 u46 46),(R u68 Z167 68)⟩,⟨(R u86 Z1212 86),Z4730,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u57 Z2102 57),Z5802,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2845 117),(R Z6913 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4275 u106 106),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u65 Z430 65)⟩,⟨(R u91 Z1392 91),Z5307,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2294 u106 106),Z5866,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 Z2977 121),Z7048,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),(R Z4545 u103 103),(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨(R u65 Z1698 65),(R Z5661 u103 103),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6270 u13 13),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R Z3258 u128 128),(R (R Z7185 u13 13) u47 47),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u68 Z1015 68),Z4634,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1919 u103 103),(R Z5735 u103 103),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2710,(R (R Z6670 u64 64) u128 128),Z2710,Z2710⟩,⟨Z3642,(R (R (R Z7397 u13 13) u64 64) u128 128),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3712,(R Z7458 u47 47),(R u65 Z24 65)⟩,⟨(R u86 Z1118 86),Z4676,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z1970,(R Z5756 u106 106),Z1970,Z1970⟩,⟨(R u117 Z2739 117),(R Z6745 u47 47),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u14 Z243 14),Z3878,Z7746,(R u14 Z243 14)⟩,⟨Z1288,(R Z5259 u103 103),Z1288,Z1288⟩,⟨Z2213,Z5822,Z2213,Z2213⟩,⟨(R Z2909 u128 128),Z6952,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R Z541 u79 79),Z4312,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u29 Z1452 29),(R Z5372 u103 103),(R u29 Z1452 29),(R u29 Z1452 29)⟩,⟨Z2377,Z6022,Z2377,Z2377⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7079 u47 47),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z859,(R Z4572 u106 106),Z859,Z859⟩,⟨Z1782,Z5683,Z1782,Z1782⟩,⟨Z2610,Z6350,Z2610,Z2610⟩,⟨Z3430,(R Z7296 u13 13),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3756,(R (R (R Z7487 u47 47) u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1137,Z4693,Z1137,Z1137⟩,⟨Z2032,(R Z5772 u106 106),Z2032,Z2032⟩,⟨(R u53 Z2758 53),(R Z6790 u47 47),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4206,(R (R (R Z7793 u46 46) u64 64) u128 128),(R u4 Z339 4)⟩,⟨Z1330,Z5277,Z1330,Z1330⟩,⟨Z2240,Z5838,Z2240,Z2240⟩,⟨(R u121 Z2932 121),(R Z6998 u47 47),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4493,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5394,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R (R Z2452 u79 79) u103 103),Z6122,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨(R Z3101 u128 128),(R Z7134 u47 47),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R Z941 u27 27),Z4590,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1833 4),Z5704,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2661,Z6470,Z2661,Z2661⟩,⟨Z3538,(R Z7343 u13 13),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3789,Z7576,(R u4 Z152 4)⟩,⟨Z1177,Z4717,Z1177,Z1177⟩,⟨Z2073,(R Z5788 u106 106),Z2073,Z2073⟩,⟨(R u53 Z2809 53),(R Z6885 u13 13),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4243,(R (R Z7812 u46 46) u47 47),(R u68 Z377 68)⟩,⟨(R u91 Z1376 91),Z5294,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2273,Z5854,Z2273,Z2273⟩,⟨(R u57 Z2948 57),(R Z7024 u47 47),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R u14 (R Z674 u13 13) 14) u46 46),(R Z4522 u103 103),(R (R u14 (R Z674 u13 13) 14) u46 46),(R (R u14 (R Z674 u13 13) 14) u46 46)⟩,⟨(R u96 Z1646 96),Z5412,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2491,Z6206,Z2491,Z2491⟩,⟨(R Z3207 u128 128),(R Z7168 u46 46),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u4 Z986 4),Z4616,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1871,(R Z5722 u103 103),Z1871,Z1871⟩,⟨Z2694,(R (R Z6597 u64 64) u128 128),Z2694,Z2694⟩,⟨Z3585,(R (R Z7374 u13 13) u47 47),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3840,(R (R Z7681 u64 64) u128 128),(R u68 Z171 68)⟩,⟨(R u96 (R u86 Z1219 86) 96),Z5200,(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨(R u121 Z2126 121),Z5806,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2865,(R Z6920 u13 13),Z2865,Z2865⟩⟩,⟨⟨(R u14 Z446 14),Z4286,(R (R (R Z7845 u46 46) u64 64) u128 128),(R u14 Z446 14)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5311,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R (R (R (R Z2319 u13 13) u46 46) u47 47) u61 61),Z5870,(R (R (R (R Z2319 u13 13) u46 46) u47 47) u61 61),(R (R (R (R Z2319 u13 13) u46 46) u47 47) u61 61)⟩,⟨Z2999,(R Z7055 u13 13),Z2999,Z2999⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),(R Z4550 u103 103),(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,⟨Z1718,(R Z5665 u106 106),Z1718,Z1718⟩,⟨Z2560,(R Z6286 u13 13),Z2560,Z2560⟩,⟨Z3317,Z7197,Z3317,Z3317⟩⟩,⟨⟨(R u53 (R u29 Z1041 29) 53),Z4643,(R u53 (R u29 Z1041 29) 53),(R u53 (R u29 Z1041 29) 53)⟩,⟨Z1937,(R Z5740 u103 103),Z1937,Z1937⟩,⟨Z2716,(R (R Z6686 u64 64) u128 128),Z2716,Z2716⟩,⟨Z3651,Z7405,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3677,(R Z7431 u47 47),(R u1 Z6 1)⟩,⟨(R u117 Z1062 117),Z4652,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1950 u46 46),(R Z5745 u103 103),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2724 53),(R Z6702 u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3860,(R Z7702 u47 47),(R u65 Z206 65)⟩,⟨(R u96 Z1226 96),Z5207,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2157 u46 46),Z5811,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z2881 u64 64),(R Z6926 u13 13),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z487 u78 78),Z4294,(R (R (R Z7852 u47 47) u64 64) u128 128),(R Z487 u78 78)⟩,⟨(R u91 Z1424 91),Z5355,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2325,Z5962,Z2325,Z2325⟩,⟨(R u57 Z3011 57),(R Z7062 u13 13),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u14 Z773 14),(R Z4557 u106 106),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1734,(R Z5670 u106 106),Z1734,Z1734⟩,⟨Z2583,Z6298,Z2583,Z2583⟩,⟨Z3341,(R (R Z7247 u64 64) u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3721,(R Z7470 u46 46),(R u65 Z29 65)⟩,⟨(R u86 Z1123 86),Z4681,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1975,(R Z5761 u106 106),Z1975,Z1975⟩,⟨(R u117 Z2744 117),(R Z6766 u13 13),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z276 u78 78),Z3883,(R (R (R Z7767 u47 47) u64 64) u128 128),(R Z276 u78 78)⟩,⟨Z1305,(R Z5265 u103 103),Z1305,Z1305⟩,⟨Z2221,Z5827,Z2221,Z2221⟩,⟨(R u57 Z2917 57),(R Z6967 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4474 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R u29 (R Z1473 u13 13) 29) u61 61),(R Z5378 u106 106),(R (R u29 (R Z1473 u13 13) 29) u61 61),(R (R u29 (R Z1473 u13 13) 29) u61 61)⟩,⟨(R (R Z2397 u78 78) u106 106),Z6054,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R Z3074 u64 64),Z7095,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u86 Z895 86),(R Z4579 u106 106),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R Z1813 u103 103),Z5690,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2635,Z6382,Z2635,Z2635⟩,⟨Z3458,(R (R Z7303 u13 13) u46 46),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3762,(R Z7508 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1153,Z4701,Z1153,Z1153⟩,⟨Z2040,(R Z5777 u106 106),Z2040,Z2040⟩,⟨(R u117 Z2782 117),(R Z6845 u47 47),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4217,Z7798,(R u4 Z347 4)⟩,⟨Z1337,Z5283,Z1337,Z1337⟩,⟨Z2245,Z5843,Z2245,Z2245⟩,⟨(R u121 Z2937 121),(R Z7005 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4502,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 (R u91 Z1586 91) 96),Z5399,(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨(R (R Z2476 u46 46) u47 47),Z6142,(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7144 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z956,Z4601,Z956,Z956⟩,⟨(R u68 Z1848 68),(R (R Z5709 u103 103) u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2671,Z6498,Z2671,Z2671⟩,⟨Z3547,(R Z7356 u13 13),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3808,(R (R Z7604 u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z1182,Z4722,Z1182,Z1182⟩,⟨(R Z2080 u103 103),Z5794,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u53 Z2820 53),Z6895,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z415 65),Z4250,(R Z7824 u47 47),(R u65 Z415 65)⟩,⟨(R u91 Z1384 91),Z5299,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2285,Z5859,Z2285,Z2285⟩,⟨(R u57 Z2953 57),(R (R Z7031 u46 46) u47 47),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4533 u103 103),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R (R u96 Z1656 96) u128 128),Z5417,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2502,(R Z6234 u13 13),Z2502,Z2502⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7176 u13 13),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z1002 68),Z4625,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1887 53),(R Z5728 u103 103),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2701,(R Z6642 u47 47),Z2701,Z2701⟩,⟨Z3594,(R (R Z7385 u13 13) u47 47),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3686,Z7439,(R u1 Z15 1)⟩,⟨(R u86 Z1107 86),Z4660,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z1959,(R Z5749 u103 103),Z1959,Z1959⟩,⟨(R u53 Z2729 53),Z6725,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3866,(R (R (R Z7729 u46 46) u64 64) u128 128),(R u65 Z213 65)⟩,⟨(R u57 (R u29 Z1253 29) 57),Z5250,(R u57 (R u29 Z1253 29) 57),(R u57 (R u29 Z1253 29) 57)⟩,⟨(R Z2161 u46 46),Z5815,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z2895,(R Z6930 u13 13),Z2895,Z2895⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4304,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u91 Z1429 91),Z5360,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2336,Z5986,Z2336,Z2336⟩,⟨(R u121 Z3028 121),(R (R (R Z7067 u13 13) u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4563 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1760 u106 106),Z5674,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2600,Z6322,Z2600,Z2600⟩,⟨Z3355,(R Z7275 u47 47),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3730,(R Z7476 u47 47),(R u65 Z33 65)⟩,⟨(R u86 Z1127 86),Z4686,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R Z1998 u47 47),(R Z5765 u106 106),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2749 117),(R Z6774 u13 13),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z310,Z3910,(R Z7778 u46 46),Z310⟩,⟨Z1313,(R Z5269 u106 106),Z1313,Z1313⟩,⟨Z2230,Z5831,Z2230,Z2230⟩,⟨(R u57 Z2922 57),(R Z6978 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4479,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5382,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨Z2428,(R Z6090 u47 47),Z2428,Z2428⟩,⟨Z3086,Z7116,Z3086,Z3086⟩⟩,⟨⟨(R u86 Z903 86),(R Z4583 u106 106),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R Z1817 u103 103),Z5697,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2645,Z6402,Z2645,Z2645⟩,⟨Z3467,(R Z7310 u13 13),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3778,(R (R Z7521 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1161,Z4705,Z1161,Z1161⟩,⟨Z2055,(R Z5781 u106 106),Z2055,Z2055⟩,⟨(R u117 (R u86 Z2786 86) 117),(R (R Z6855 u64 64) u128 128),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4226,Z7803,(R u68 Z361 68)⟩,⟨(R u91 Z1368 91),Z5287,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2254,Z5847,Z2254,Z2254⟩,⟨(R u121 Z2941 121),(R Z7012 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u93 93),Z4512,(R (R (R Z648 u78 78) u79 79) u93 93),(R (R (R Z648 u78 78) u79 79) u93 93)⟩,⟨(R u96 Z1634 96),Z5403,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6154 u46 46),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨(R (R Z3180 u61 61) u64 64),Z7150,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z970,Z4606,Z970,Z970⟩,⟨(R u68 Z1857 68),(R (R Z5714 u103 103) u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2677,Z6549,Z2677,Z2677⟩,⟨Z3564,(R (R (R Z7361 u13 13) u64 64) u128 128),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3827,(R (R Z7632 u64 64) u128 128),(R u68 Z164 68)⟩,⟨(R Z1207 u32 32),Z4727,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u57 Z2086 57),Z5799,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2834 117),Z6902,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4270 u103 103),(R Z7834 u47 47),(R u65 Z424 65)⟩,⟨(R u91 Z1389 91),Z5304,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2291 u106 106),Z5863,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z2973 121),(R Z7037 u13 13),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R u15 (R Z727 u13 13) 15) u47 47),(R Z4538 u103 103),(R (R u15 (R Z727 u13 13) 15) u47 47),(R (R u15 (R Z727 u13 13) 15) u47 47)⟩,⟨(R u1 Z1663 1),(R Z5658 u103 103),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2506 u128 128),(R Z6254 u13 13),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3254,(R Z7182 u13 13),Z3254,Z3254⟩⟩,⟨⟨(R u68 Z1010 68),Z4630,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1907 117),(R Z5732 u103 103),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2706,(R Z6658 u46 46),Z2706,Z2706⟩,⟨Z3620,(R (R (R Z7392 u13 13) u46 46) u47 47),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,(R Z7450 u47 47),(R u65 Z21 65)⟩,⟨(R u86 Z1114 86),Z4672,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1965,(R Z5753 u106 106),Z1965,Z1965⟩,⟨(R (R u53 Z2736 53) u61 61),Z6734,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨Z225,Z3875,(R Z7738 u47 47),Z225⟩,⟨(R u121 Z1271 121),Z5256,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2198,Z5819,Z2198,Z2198⟩,⟨(R Z2906 u128 128),(R Z6942 u46 46),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z523,Z4309,Z523,Z523⟩,⟨(R u96 Z1433 96),(R Z5369 u103 103),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2346,Z6010,Z2346,Z2346⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7076,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4568 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1764 u106 106),Z5678,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2607,(R Z6338 u47 47),Z2607,Z2607⟩,⟨Z3422,(R (R (R Z7291 u47 47) u64 64) u128 128),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3738,(R (R Z7482 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1132,Z4690,Z1132,Z1132⟩,⟨(R Z2003 u47 47),(R Z5769 u106 106),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2754 53),Z6781,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z3967,(R Z7788 u47 47),(R (R Z333 u79 79) u103 103)⟩,⟨Z1327,(R Z5274 u106 106),Z1327,Z1327⟩,⟨Z2237,Z5835,Z2237,Z2237⟩,⟨(R (R u57 Z2929 57) u61 61),Z6986,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u68 Z577 68),Z4486,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 (R u86 Z1541 86) 96),Z5388,(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z6106 u13 13),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3098,(R (R Z7127 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨Z917,(R Z4587 u106 106),Z917,Z917⟩,⟨(R u4 Z1827 4),Z5701,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2658,Z6442,Z2658,Z2658⟩,⟨Z3495,(R Z7338 u13 13),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3784,(R (R Z7566 u64 64) u128 128),(R u4 Z149 4)⟩,⟨Z1172,Z4713,Z1172,Z1172⟩,⟨Z2070,(R Z5785 u106 106),Z2070,Z2070⟩,⟨Z2806,(R (R (R Z6880 u46 46) u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z371 68),Z4237,(R (R Z7807 u64 64) u128 128),(R u68 Z371 68)⟩,⟨(R u91 Z1373 91),Z5291,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2264,Z5851,Z2264,Z2264⟩,⟨(R u121 Z2945 121),(R Z7019 u47 47),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u14 Z664 14),(R Z4517 u103 103),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u96 Z1640 96),Z5408,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2485,(R (R Z6168 u64 64) u128 128),Z2485,Z2485⟩,⟨Z3203,(R (R Z7162 u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨(R u4 Z980 4),Z4613,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1863 68),(R Z5718 u103 103),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2683,Z6574,Z2683,Z2683⟩,⟨Z3581,(R (R Z7367 u13 13) u47 47),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3831,(R Z7657 u47 47),(R u68 Z168 68)⟩,⟨(R u96 Z1213 96),Z4731,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u121 Z2121 121),Z5803,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2847 117),(R Z6914 u47 47),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4277,(R (R (R Z7841 u47 47) u64 64) u128 128),(R u65 Z431 65)⟩,⟨(R u91 Z1393 91),Z5308,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2295,Z5867,Z2295,Z2295⟩,⟨(R u121 Z2979 121),(R Z7049 u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R u15 (R Z731 u13 13) 15) u47 47),(R Z4546 u103 103),(R (R u15 (R Z731 u13 13) 15) u47 47),(R (R u15 (R Z731 u13 13) 15) u47 47)⟩,⟨(R u65 Z1700 65),(R Z5662 u103 103),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6274 u13 13),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R Z3259 u128 128),(R (R (R Z7187 u13 13) u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u68 Z1016 68),Z4637,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1924,(R Z5736 u103 103),Z1924,Z1924⟩,⟨Z2713,(R Z6674 u46 46),Z2713,Z2713⟩,⟨Z3644,Z7399,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3713,(R (R Z7460 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u86 Z1119 86),Z4677,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z1971,(R Z5757 u106 106),Z1971,Z1971⟩,⟨(R u117 Z2740 117),(R (R Z6747 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z251 u22 22),Z3879,(R (R Z7747 u64 64) u128 128),(R Z251 u22 22)⟩,⟨Z1290,(R Z5260 u103 103),Z1290,Z1290⟩,⟨(R Z2215 u47 47),Z5823,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R Z2910 u128 128),Z6953,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z546,(R Z4469 u103 103),Z546,Z546⟩,⟨(R (R u29 Z1469 29) u61 61),(R Z5373 u106 106),(R (R u29 Z1469 29) u61 61),(R (R u29 Z1469 29) u61 61)⟩,⟨Z2382,(R (R Z6026 u64 64) u128 128),Z2382,Z2382⟩,⟨Z3052,Z7080,Z3052,Z3052⟩⟩,⟨⟨Z864,(R Z4574 u106 106),Z864,Z864⟩,⟨Z1787,Z5684,Z1787,Z1787⟩,⟨Z2611,Z6354,Z2611,Z2611⟩,⟨Z3451,(R Z7297 u13 13),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3758,(R (R Z7488 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1141,Z4694,Z1141,Z1141⟩,⟨Z2033,(R Z5773 u106 106),Z2033,Z2033⟩,⟨(R u53 Z2759 53),(R (R Z6792 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4209 u103 103),(R Z7794 u47 47),(R u4 Z340 4)⟩,⟨Z1332,Z5278,Z1332,Z1332⟩,⟨Z2241,Z5839,Z2241,Z2241⟩,⟨(R u121 Z2933 121),Z6999,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4494,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u29 Z1568 29),Z5395,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2453 u79 79) u103 103),Z6126,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3102,Z7135,Z3102,Z3102⟩⟩,⟨⟨(R Z942 u27 27),Z4596,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u4 Z1834 4),Z5705,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2665,(R Z6478 u46 46),Z2665,Z2665⟩,⟨Z3539,(R (R Z7349 u13 13) u46 46),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3800,(R (R Z7577 u64 64) u128 128),(R u4 Z153 4)⟩,⟨Z1178,Z4718,Z1178,Z1178⟩,⟨Z2076,Z5790,Z2076,Z2076⟩,⟨(R u53 Z2810 53),Z6888,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z378 68),Z4245,(R (R (R Z7814 u46 46) u64 64) u128 128),(R u68 Z378 68)⟩,⟨(R u91 Z1377 91),Z5295,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2274,Z5855,Z2274,Z2274⟩,⟨(R u57 Z2949 57),(R (R Z7026 u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R u14 (R Z675 u13 13) 14) u46 46),(R Z4528 u103 103),(R (R u14 (R Z675 u13 13) 14) u46 46),(R (R u14 (R Z675 u13 13) 14) u46 46)⟩,⟨(R u96 Z1649 96),Z5413,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2493,(R Z6218 u46 46),Z2493,Z2493⟩,⟨(R Z3208 u128 128),(R (R (R Z7169 u46 46) u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u4 Z987 4),Z4617,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1874 53),(R Z5723 u103 103),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2697,(R (R Z6600 u64 64) u128 128),Z2697,Z2697⟩,⟨Z3586,(R (R (R Z7376 u13 13) u64 64) u128 128),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3841,(R (R (R Z7684 u46 46) u64 64) u128 128),(R u68 Z172 68)⟩,⟨(R u86 Z1221 86),Z5201,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R u121 Z2128 121),Z5807,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2871,(R Z6921 u13 13),Z2871,Z2871⟩⟩,⟨⟨(R u14 Z447 14),Z4289,(R (R (R Z7847 u47 47) u64 64) u128 128),(R u14 Z447 14)⟩,⟨(R Z1418 u27 27),Z5312,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R (R (R Z2320 u13 13) u46 46) u61 61),Z5871,(R (R (R Z2320 u13 13) u46 46) u61 61),(R (R (R Z2320 u13 13) u46 46) u61 61)⟩,⟨(R u57 Z3000 57),(R Z7056 u13 13),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),(R Z4551 u103 103),(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨Z1720,(R Z5666 u106 106),Z1720,Z1720⟩,⟨Z2573,(R (R (R Z6289 u13 13) u64 64) u128 128),Z2573,Z2573⟩,⟨Z3319,(R Z7198 u46 46),Z3319,Z3319⟩⟩,⟨⟨(R u53 (R u29 Z1043 29) 53),Z4645,(R u53 (R u29 Z1043 29) 53),(R u53 (R u29 Z1043 29) 53)⟩,⟨(R Z1945 u46 46),(R Z5741 u103 103),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2717,(R (R Z6690 u46 46) u47 47),Z2717,Z2717⟩,⟨Z3671,(R (R Z7410 u64 64) u128 128),Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3680,(R (R Z7433 u64 64) u128 128),(R u1 Z7 1)⟩,⟨(R u117 Z1065 117),Z4653,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1952,(R Z5746 u103 103),Z1952,Z1952⟩,⟨(R u53 Z2725 53),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3861,(R (R Z7704 u64 64) u128 128),(R u65 Z207 65)⟩,⟨(R u96 Z1228 96),(R Z5247 u103 103),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2158 u46 46),Z5812,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R Z2883 u64 64),(R Z6927 u13 13),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4298,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5356,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2328,(R Z5966 u13 13),Z2328,Z2328⟩,⟨(R u57 Z3013 57),(R Z7063 u13 13),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u96 Z803 96),(R Z4558 u106 106),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1735,(R Z5671 u106 106),Z1735,Z1735⟩,⟨Z2584,Z6302,Z2584,Z2584⟩,⟨Z3351,(R Z7261 u46 46),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3722,(R Z7471 u47 47),(R u65 Z30 65)⟩,⟨(R u86 Z1124 86),Z4682,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1976,(R Z5762 u106 106),Z1976,Z1976⟩,⟨(R u117 Z2745 117),(R Z6767 u13 13),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z281,Z3884,(R (R Z7768 u64 64) u128 128),Z281⟩,⟨Z1310,(R Z5266 u103 103),Z1310,Z1310⟩,⟨Z2222,Z5828,Z2222,Z2222⟩,⟨(R u57 Z2918 57),Z6969,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4475 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1500,(R Z5379 u106 106),Z1500,Z1500⟩,⟨(R Z2398 u78 78),Z6074,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R Z3075 u64 64),Z7096,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u86 Z897 86),(R Z4580 u106 106),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R Z1814 u103 103),Z5691,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2636,(R Z6386 u46 46),Z2636,Z2636⟩,⟨Z3460,(R (R Z7304 u13 13) u47 47),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3763,Z7510,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1155,Z4702,Z1155,Z1155⟩,⟨Z2044,(R Z5778 u106 106),Z2044,Z2044⟩,⟨(R u117 (R u86 Z2783 86) 117),(R (R Z6847 u64 64) u128 128),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4220,(R Z7799 u46 46),(R u4 Z351 4)⟩,⟨Z1338,Z5284,Z1338,Z1338⟩,⟨Z2248,Z5844,Z2248,Z2248⟩,⟨(R u121 Z2938 121),(R Z7006 u47 47),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z595,Z4505,Z595,Z595⟩,⟨(R u96 Z1588 96),Z5400,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6146,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7147,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u91 Z958 91),Z4602,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1851 68),(R (R Z5710 u103 103) u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2672,Z6514,Z2672,Z2672⟩,⟨Z3548,(R Z7357 u13 13),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3809,Z7610,(R u68 Z161 68)⟩,⟨Z1189,Z4724,Z1189,Z1189⟩,⟨(R Z2081 u103 103),Z5796,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u53 Z2821 53),Z6899,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z418 65),Z4251,(R (R Z7826 u64 64) u128 128),(R u65 Z418 65)⟩,⟨(R u91 Z1386 91),Z5300,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2287,Z5860,Z2287,Z2287⟩,⟨(R u57 Z2954 57),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4534 u103 103),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z5653 u103 103) u106 106),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R Z2503 u128 128),(R Z6238 u13 13),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z7177 u13 13),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z1004 68),Z4626,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1888 53),(R Z5729 u103 103),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2703,Z6646,Z2703,Z2703⟩,⟨Z3595,(R (R (R Z7387 u13 13) u64 64) u128 128),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3691,Z7442,(R u1 Z16 1)⟩,⟨(R u86 Z1108 86),Z4669,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1961,(R Z5750 u103 103),Z1961,Z1961⟩,⟨(R u53 Z2731 53),(R Z6728 u47 47),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3868,(R (R (R Z7731 u47 47) u64 64) u128 128),(R u65 Z214 65)⟩,⟨(R u57 (R u29 Z1254 29) 57),Z5251,(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨(R Z2162 u46 46),Z5816,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z2897,(R (R (R Z6931 u13 13) u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨Z493,Z4305,Z493,Z493⟩,⟨(R u91 Z1430 91),Z5361,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2342,Z5990,Z2342,Z2342⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7068,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4564 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1761,Z5675,Z1761,Z1761⟩,⟨Z2601,Z6326,Z2601,Z2601⟩,⟨Z3357,(R Z7279 u46 46),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,(R (R Z7478 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u86 Z1128 86),Z4687,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2000,(R Z5766 u106 106),Z2000,Z2000⟩,⟨(R u117 Z2751 117),(R (R Z6775 u13 13) u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z328 u79 79),(R Z3930 u103 103),(R Z7779 u47 47),(R Z328 u79 79)⟩,⟨Z1316,(R Z5270 u106 106),Z1316,Z1316⟩,⟨Z2233,Z5832,Z2233,Z2233⟩,⟨(R u57 Z2926 57),Z6980,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4480,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u14 Z1519 14),Z5383,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2430,(R (R Z6098 u64 64) u128 128),Z2430,Z2430⟩,⟨Z3092,(R (R Z7117 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨Z905,(R Z4584 u106 106),Z905,Z905⟩,⟨Z1818,Z5698,Z1818,Z1818⟩,⟨Z2646,Z6406,Z2646,Z2646⟩,⟨Z3488,(R Z7321 u13 13),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3780,Z7550,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1162,Z4706,Z1162,Z1162⟩,⟨Z2056,(R Z5782 u106 106),Z2056,Z2056⟩,⟨(R u117 Z2787 117),Z6861,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4230,(R Z7804 u46 46),(R u68 Z365 68)⟩,⟨(R u91 Z1369 91),Z5288,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2256,Z5848,Z2256,Z2256⟩,⟨(R u121 Z2942 121),(R Z7013 u47 47),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u93 93),(R (R Z4513 u103 103) u106 106),(R (R (R Z649 u78 78) u79 79) u93 93),(R (R (R Z649 u78 78) u79 79) u93 93)⟩,⟨(R u96 Z1635 96),Z5404,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2481,(R Z6158 u47 47),Z2481,Z2481⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R Z7151 u64 64) u128 128),(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z973 4),Z4608,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1859 68),(R (R Z5715 u103 103) u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2678,(R Z6554 u46 46),Z2678,Z2678⟩,⟨Z3566,(R Z7364 u13 13),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3828,Z7641,(R u68 Z165 68)⟩,⟨(R (R Z1208 u22 22) u32 32),Z4728,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R u57 Z2089 57),Z5800,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2836 117),Z6904,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4273 u106 106),Z7835,(R u65 Z427 65)⟩,⟨(R u91 Z1390 91),Z5305,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2292 u106 106),Z5864,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z2974 121),Z7038,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R u15 (R Z728 u13 13) 15) u47 47),(R Z4540 u103 103),(R (R u15 (R Z728 u13 13) 15) u47 47),(R (R u15 (R Z728 u13 13) 15) u47 47)⟩,⟨(R u65 Z1689 65),(R Z5659 u103 103),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6266 u13 13),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3256,(R Z7183 u13 13),Z3256,Z3256⟩⟩,⟨⟨(R u68 Z1012 68),Z4632,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1914 117),(R Z5733 u103 103),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2707,(R Z6662 u47 47),Z2707,Z2707⟩,⟨Z3633,(R (R (R (R Z7394 u13 13) u46 46) u64 64) u128 128),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,(R (R Z7452 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u86 Z1116 86),Z4673,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z1967,(R Z5754 u106 106),Z1967,Z1967⟩,⟨(R u117 Z2737 117),Z6740,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z228,Z3876,Z7743,Z228⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5257,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2210 u47 47),Z5820,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R Z2907 u128 128),(R Z6943 u47 47),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u91 Z529 91),Z4310,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u96 Z1438 96),(R Z5370 u103 103),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2347,(R Z6014 u46 46),Z2347,Z2347⟩,⟨(R u121 Z3039 121),Z7077,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4569 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,Z5679,Z1765,Z1765⟩,⟨Z2608,Z6342,Z2608,Z2608⟩,⟨Z3427,(R Z7294 u13 13),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3739,(R (R Z7483 u46 46) u47 47),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1134,Z4691,Z1134,Z1134⟩,⟨Z2030,(R Z5770 u106 106),Z2030,Z2030⟩,⟨(R u53 Z2755 53),Z6787,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z334,Z3970,(R (R Z7790 u64 64) u128 128),Z334⟩,⟨Z1328,(R Z5275 u106 106),Z1328,Z1328⟩,⟨Z2238,Z5836,Z2238,Z2238⟩,⟨(R u121 Z2930 121),Z6990,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4488,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u86 Z1544 86),Z5390,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R Z2450 u79 79),Z6110,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R Z3099 u128 128),Z7132,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z924,(R Z4588 u106 106),Z924,Z924⟩,⟨(R u4 Z1828 4),Z5702,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2659,(R (R Z6446 u64 64) u128 128),Z2659,Z2659⟩,⟨Z3498,(R Z7341 u13 13),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3786,Z7567,(R u4 Z150 4)⟩,⟨Z1175,Z4714,Z1175,Z1175⟩,⟨Z2071,(R Z5786 u106 106),Z2071,Z2071⟩,⟨(R u53 Z2807 53),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4238,Z7810,(R u68 Z372 68)⟩,⟨(R u91 Z1374 91),Z5292,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2267,Z5852,Z2267,Z2267⟩,⟨Z2946,(R (R Z7021 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u14 Z666 14),(R Z4520 u103 103),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u96 Z1643 96),Z5409,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2487,(R Z6170 u13 13),Z2487,Z2487⟩,⟨(R Z3205 u128 128),Z7165,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u4 Z982 4),Z4614,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1864 68),(R Z5720 u103 103),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2690,Z6581,Z2690,Z2690⟩,⟨Z3582,(R Z7368 u13 13),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3833,(R (R Z7659 u64 64) u128 128),(R u68 Z169 68)⟩,⟨(R u96 Z1216 96),Z4732,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u121 Z2123 121),Z5804,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2857 u103 103),(R (R Z6916 u64 64) u128 128),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z436,Z4278,(R (R Z7842 u64 64) u128 128),Z436⟩,⟨Z1394,Z5309,Z1394,Z1394⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z5868,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨(R u121 Z2981 121),(R (R Z7052 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z758,(R Z4548 u103 103),Z758,Z758⟩,⟨Z1706,(R Z5663 u106 106),Z1706,Z1706⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6278 u13 13) u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R Z3260 u128 128),Z7191,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z1023,Z4641,Z1023,Z1023⟩,⟨Z1925,(R Z5737 u103 103),Z1925,Z1925⟩,⟨Z2714,(R Z6678 u47 47),Z2714,Z2714⟩,⟨Z3647,Z7400,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3716,(R Z7464 u46 46),(R u65 Z26 65)⟩,⟨(R u86 Z1120 86),Z4678,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z1972,(R Z5758 u106 106),Z1972,Z1972⟩,⟨(R u117 Z2741 117),(R Z6760 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u86 Z257 86),Z3880,(R (R Z7758 u64 64) u128 128),(R u86 Z257 86)⟩,⟨Z1299,(R Z5262 u103 103),Z1299,Z1299⟩,⟨Z2216,Z5824,Z2216,Z2216⟩,⟨(R Z2911 u128 128),Z6957,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4470 u103 103),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R u29 (R Z1470 u13 13) 29) u61 61),(R Z5374 u106 106),(R (R u29 (R Z1470 u13 13) 29) u61 61),(R (R u29 (R Z1470 u13 13) 29) u61 61)⟩,⟨Z2388,Z6030,Z2388,Z2388⟩,⟨Z3062,(R (R Z7081 u64 64) u128 128),Z3062,Z3062⟩⟩,⟨⟨Z879,(R Z4576 u106 106),Z879,Z879⟩,⟨Z1789,Z5686,Z1789,Z1789⟩,⟨Z2613,Z6358,Z2613,Z2613⟩,⟨Z3452,(R Z7298 u13 13),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3759,Z7495,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1146,Z4696,Z1146,Z1146⟩,⟨Z2034,(R Z5774 u106 106),Z2034,Z2034⟩,⟨(R u53 Z2761 53),Z6823,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4210 u103 103),(R (R (R Z7795 u47 47) u64 64) u128 128),(R u4 Z341 4)⟩,⟨Z1334,Z5279,Z1334,Z1334⟩,⟨Z2242,Z5840,Z2242,Z2242⟩,⟨(R u121 Z2934 121),(R (R Z7000 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4496,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5396,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨Z2454,Z6130,Z2454,Z2454⟩,⟨(R Z3103 u128 128),(R (R Z7136 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u91 Z948 91),Z4597,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1836 4),Z5706,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2666,Z6486,Z2666,Z2666⟩,⟨Z3540,(R (R (R Z7352 u13 13) u64 64) u128 128),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3801,Z7586,(R u4 Z154 4)⟩,⟨Z1179,Z4719,Z1179,Z1179⟩,⟨(R Z2077 u103 103),Z5791,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u53 Z2817 53),Z6889,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z379 68),Z4246,(R (R (R Z7816 u47 47) u64 64) u128 128),(R u68 Z379 68)⟩,⟨(R u91 Z1378 91),Z5296,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2275,Z5856,Z2275,Z2275⟩,⟨(R u57 Z2950 57),(R Z7027 u46 46),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R u14 (R Z676 u13 13) 14) u46 46),(R Z4529 u103 103),(R (R u14 (R Z676 u13 13) 14) u46 46),(R (R u14 (R Z676 u13 13) 14) u46 46)⟩,⟨(R u96 Z1653 96),Z5414,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2495,(R Z6222 u47 47),Z2495,Z2495⟩,⟨Z3209,(R (R (R Z7171 u47 47) u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R u4 Z989 4),Z4619,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1879 53),(R Z5724 u103 103),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2698,(R (R Z6626 u64 64) u128 128),Z2698,Z2698⟩,⟨Z3589,(R Z7378 u13 13),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3854,(R (R (R Z7686 u47 47) u64 64) u128 128),(R u68 Z173 68)⟩,⟨(R u96 (R u86 Z1222 86) 96),Z5204,(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨(R Z2131 u106 106),Z5808,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2875,(R Z6922 u13 13),Z2875,Z2875⟩⟩,⟨⟨(R u14 Z452 14),Z4290,(R (R Z7848 u64 64) u128 128),(R u14 Z452 14)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5352 u103 103),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R (R (R Z2321 u13 13) u47 47) u61 61),Z5872,(R (R (R Z2321 u13 13) u47 47) u61 61),(R (R (R Z2321 u13 13) u47 47) u61 61)⟩,⟨(R u57 Z3001 57),(R Z7057 u13 13),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4552 u103 103),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1724,(R Z5667 u106 106),Z1724,Z1724⟩,⟨Z2576,(R (R (R Z6290 u13 13) u64 64) u128 128),Z2576,Z2576⟩,⟨Z3331,(R Z7199 u47 47),Z3331,Z3331⟩⟩,⟨⟨(R u117 (R u86 Z1053 86) 117),Z4646,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R Z1946 u46 46),(R Z5742 u103 103),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2718,(R Z6694 u46 46),Z2718,Z2718⟩,⟨Z3672,Z7423,Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3682,Z7437,(R u1 Z10 1)⟩,⟨(R u86 Z1104 86),Z4656,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z1954,(R Z5747 u103 103),Z1954,Z1954⟩,⟨(R u53 Z2726 53),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3862,(R (R Z7711 u64 64) u128 128),(R u65 Z208 65)⟩,⟨Z1235,(R Z5248 u106 106),Z1235,Z1235⟩,⟨(R Z2159 u46 46),Z5813,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z2884 u64 64),(R (R Z6928 u13 13) u46 46),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R Z490 u106 106),Z4302,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5357,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2330,Z5970,Z2330,Z2330⟩,⟨(R u121 Z3026 121),(R (R Z7064 u13 13) u46 46),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u96 Z804 96),(R Z4560 u106 106),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1744,Z5672,Z1744,Z1744⟩,⟨Z2585,Z6306,Z2585,Z2585⟩,⟨Z3352,(R Z7262 u47 47),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3725,(R (R Z7473 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u86 Z1125 86),Z4683,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1978,(R Z5763 u106 106),Z1978,Z1978⟩,⟨(R u117 Z2747 117),(R Z6768 u13 13),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u15 Z289 15),Z3885,(R Z7773 u47 47),(R u15 Z289 15)⟩,⟨Z1311,(R Z5267 u103 103),Z1311,Z1311⟩,⟨Z2224,Z5829,Z2224,Z2224⟩,⟨(R u57 Z2920 57),(R (R Z6970 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4477,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5380 u106 106),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R (R Z2399 u78 78) u106 106),Z6078,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3076,Z7098,Z3076,Z3076⟩⟩,⟨⟨Z899,(R Z4581 u106 106),Z899,Z899⟩,⟨Z1815,Z5692,Z1815,Z1815⟩,⟨Z2637,Z6394,Z2637,Z2637⟩,⟨Z3462,(R (R (R Z7306 u13 13) u64 64) u128 128),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3775,(R (R Z7511 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1156,Z4703,Z1156,Z1156⟩,⟨Z2047,(R Z5779 u106 106),Z2047,Z2047⟩,⟨(R u117 Z2784 117),(R Z6852 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4221,(R Z7800 u47 47),(R u4 Z352 4)⟩,⟨Z1339,Z5285,Z1339,Z1339⟩,⟨Z2250,Z5845,Z2250,Z2250⟩,⟨(R u121 Z2939 121),Z7007,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R (R Z646 u78 78) u79 79) u93 93),Z4506,(R (R (R Z646 u78 78) u79 79) u93 93),(R (R (R Z646 u78 78) u79 79) u93 93)⟩,⟨(R u91 Z1597 91),Z5401,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6150,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3158,(R Z7148 u46 46),Z3158,Z3158⟩⟩,⟨⟨(R u91 Z961 91),Z4604,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u68 Z1853 68),(R (R Z5712 u103 103) u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2674,Z6526,Z2674,Z2674⟩,⟨Z3550,(R (R Z7358 u13 13) u46 46),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3823,(R (R Z7626 u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z1192,Z4725,Z1192,Z1192⟩,⟨Z2082,Z5797,Z2082,Z2082⟩,⟨(R u53 Z2822 53),(R (R Z6900 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z421 65),Z4252,(R (R (R Z7829 u46 46) u64 64) u128 128),(R u65 Z421 65)⟩,⟨(R u91 Z1387 91),Z5301,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2289 u106 106),Z5861,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z2955 57),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4536 u103 103),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5654 u103 103),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R Z2504 u128 128),(R Z6246 u13 13),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z7178 u13 13),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z1006 68),Z4628,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1903 117),(R Z5730 u103 103),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2704,(R (R Z6650 u64 64) u128 128),Z2704,Z2704⟩,⟨Z3596,(R (R Z7389 u13 13) u47 47),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3692,(R (R Z7443 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u86 Z1110 86),Z4670,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z1963,(R Z5751 u103 103),Z1963,Z1963⟩,⟨(R u53 Z2732 53),(R (R Z6730 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3873,Z7734,(R u65 Z218 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5254,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2189,Z5817,Z2189,Z2189⟩,⟨Z2901,Z6934,Z2901,Z2901⟩⟩,⟨⟨(R u15 Z500 15),Z4306,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u96 Z1431 96),Z5362,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2344,Z6002,Z2344,Z2344⟩,⟨(R u121 Z3036 121),Z7071,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u1 Z819 1),(R Z4565 u106 106),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1762 u106 106),Z5676,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2602,Z6330,Z2602,Z2602⟩,⟨Z3359,(R Z7280 u47 47),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z35,Z3735,(R Z7479 u46 46),Z35⟩,⟨Z1129,Z4688,Z1129,Z1129⟩,⟨(R Z2001 u47 47),(R Z5767 u106 106),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2752 117),(R (R Z6776 u13 13) u47 47),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3938,(R Z7783 u46 46),(R (R Z329 u79 79) u103 103)⟩,⟨Z1325,(R Z5271 u106 106),Z1325,Z1325⟩,⟨Z2235,Z5833,Z2235,Z2235⟩,⟨(R u57 Z2927 57),(R (R Z6981 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4482,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 (R u86 Z1537 86) 96),Z5385,(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨Z2433,(R (R Z6100 u64 64) u128 128),Z2433,Z2433⟩,⟨Z3093,Z7123,Z3093,Z3093⟩⟩,⟨⟨(R u86 Z908 86),(R Z4585 u106 106),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u4 Z1822 4),Z5699,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2647,Z6418,Z2647,Z2647⟩,⟨Z3489,(R Z7330 u13 13),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3782,(R (R (R Z7563 u46 46) u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1163,Z4707,Z1163,Z1163⟩,⟨Z2067,(R Z5783 u106 106),Z2067,Z2067⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z6866 u47 47),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4233,(R Z7805 u47 47),(R u68 Z366 68)⟩,⟨(R u91 Z1370 91),Z5289,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2258,Z5849,Z2258,Z2258⟩,⟨(R u121 Z2943 121),Z7014,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z4514 u103 103) u106 106),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R u96 Z1637 96),Z5405,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2482,Z6162,Z2482,Z2482⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),Z7156,(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z976 4),Z4609,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1860 68),(R (R Z5716 u103 103) u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2680,Z6562,Z2680,Z2680⟩,⟨Z3569,(R Z7365 u13 13),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3829,(R (R Z7642 u64 64) u128 128),(R u68 Z166 68)⟩,⟨(R u96 (R u86 Z1210 86) 96),Z4729,(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨(R u57 Z2095 57),Z5801,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2843 117),Z6910,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4274 u106 106),(R (R Z7836 u64 64) u128 128),(R u65 Z428 65)⟩,⟨(R u91 Z1391 91),Z5306,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2293,Z5865,Z2293,Z2293⟩,⟨(R u121 Z2976 121),Z7042,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R u15 (R Z729 u13 13) 15) u47 47),(R Z4541 u103 103),(R (R u15 (R Z729 u13 13) 15) u47 47),(R (R u15 (R Z729 u13 13) 15) u47 47)⟩,⟨(R u65 Z1692 65),(R Z5660 u103 103),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6269 u13 13),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3257,(R (R Z7184 u13 13) u46 46),Z3257,Z3257⟩⟩,⟨⟨(R u68 Z1013 68),Z4633,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1917 117),(R Z5734 u103 103),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2709,Z6666,Z2709,Z2709⟩,⟨Z3641,(R (R (R (R Z7396 u13 13) u47 47) u64 64) u128 128),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3710,(R Z7457 u46 46),(R u65 Z23 65)⟩,⟨(R u86 Z1117 86),Z4674,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z1968,(R Z5755 u106 106),Z1968,Z1968⟩,⟨(R u117 Z2738 117),(R Z6744 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u14 Z230 14),Z3877,(R Z7745 u47 47),(R u14 Z230 14)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5258 u103 103) u106 106),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2212 u47 47),Z5821,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z2908,(R (R Z6945 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u91 Z535 91),Z4311,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u96 Z1439 96),(R Z5371 u103 103),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2376,(R Z6018 u47 47),Z2376,Z2376⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7078 u46 46),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4570 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1771,Z5682,Z1771,Z1771⟩,⟨Z2609,(R (R Z6346 u64 64) u128 128),Z2609,Z2609⟩,⟨Z3428,(R Z7295 u13 13),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3741,(R (R (R Z7485 u46 46) u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1135,Z4692,Z1135,Z1135⟩,⟨Z2031,(R Z5771 u106 106),Z2031,Z2031⟩,⟨(R u53 Z2756 53),(R Z6789 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4190,(R Z7792 u46 46),(R u4 Z335 4)⟩,⟨Z1329,(R Z5276 u106 106),Z1329,Z1329⟩,⟨Z2239,Z5837,Z2239,Z2239⟩,⟨(R u121 Z2931 121),(R (R Z6991 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4490,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1553,Z5393,Z1553,Z1553⟩,⟨(R (R Z2451 u79 79) u103 103),Z6114,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨(R Z3100 u128 128),(R Z7133 u46 46),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R Z938 u27 27),Z4589,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1831 4),Z5703,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2660,Z6450,Z2660,Z2660⟩,⟨Z3505,(R (R (R Z7342 u13 13) u64 64) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3787,(R Z7574 u46 46),(R u4 Z151 4)⟩,⟨Z1176,Z4715,Z1176,Z1176⟩,⟨Z2072,(R Z5787 u106 106),Z2072,Z2072⟩,⟨(R u53 Z2808 53),(R (R Z6883 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4242,(R (R Z7811 u64 64) u128 128),(R u68 Z373 68)⟩,⟨(R u91 Z1375 91),Z5293,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2268,Z5853,Z2268,Z2268⟩,⟨(R u57 Z2947 57),(R Z7023 u46 46),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u14 Z669 14),(R Z4521 u103 103),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u96 Z1644 96),Z5410,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2489,Z6174,Z2489,Z2489⟩,⟨(R Z3206 u128 128),(R (R Z7166 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u4 Z984 4),Z4615,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1865,(R Z5721 u103 103),Z1865,Z1865⟩,⟨Z2693,Z6594,Z2693,Z2693⟩,⟨Z3583,(R (R (R Z7369 u13 13) u64 64) u128 128),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3837,(R (R Z7666 u64 64) u128 128),(R u68 Z170 68)⟩,⟨(R u96 Z1217 96),(R Z5198 u106 106),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u121 Z2125 121),Z5805,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2859,(R Z6917 u13 13),Z2859,Z2859⟩⟩,⟨⟨Z440,Z4282,(R Z7844 u46 46),Z440⟩,⟨Z1410,Z5310,Z1410,Z1410⟩,⟨(R (R (R (R Z2318 u13 13) u46 46) u47 47) u61 61),Z5869,(R (R (R (R Z2318 u13 13) u46 46) u47 47) u61 61),(R (R (R (R Z2318 u13 13) u46 46) u47 47) u61 61)⟩,⟨(R Z2998 u106 106),(R Z7053 u13 13),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),(R Z4549 u103 103),(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨Z1712,(R Z5664 u106 106),Z1712,Z1712⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6284 u13 13) u47 47),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3263,Z7195,Z3263,Z3263⟩⟩,⟨⟨(R u53 (R u29 Z1038 29) 53),Z4642,(R u53 (R u29 Z1038 29) 53),(R u53 (R u29 Z1038 29) 53)⟩,⟨Z1928,(R Z5738 u103 103),Z1928,Z1928⟩,⟨Z2715,Z6682,Z2715,Z2715⟩,⟨Z3649,Z7404,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3718,(R Z7465 u47 47),(R u65 Z27 65)⟩,⟨(R u86 Z1121 86),Z4679,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z1973,(R Z5759 u106 106),Z1973,Z1973⟩,⟨(R u117 Z2742 117),(R (R Z6763 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u86 Z264 86),Z3881,(R (R Z7762 u64 64) u128 128),(R u86 Z264 86)⟩,⟨Z1300,(R Z5263 u103 103),Z1300,Z1300⟩,⟨Z2219,Z5825,Z2219,Z2219⟩,⟨(R u57 Z2914 57),(R (R Z6958 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4472 u103 103),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R u29 (R Z1471 u13 13) 29) u61 61),(R Z5375 u106 106),(R (R u29 (R Z1471 u13 13) 29) u61 61),(R (R u29 (R Z1471 u13 13) 29) u61 61)⟩,⟨(R Z2395 u106 106),(R Z6038 u13 13),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3072,Z7087,Z3072,Z3072⟩⟩,⟨⟨(R Z885 u22 22),(R Z4577 u106 106),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1799,Z5687,Z1799,Z1799⟩,⟨Z2623,Z6362,Z2623,Z2623⟩,⟨Z3454,(R Z7301 u13 13),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3760,Z7499,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1151,Z4697,Z1151,Z1151⟩,⟨Z2035,(R Z5775 u106 106),Z2035,Z2035⟩,⟨(R u117 Z2780 117),(R (R Z6828 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4212 u103 103),(R (R Z7796 u64 64) u128 128),(R u4 Z345 4)⟩,⟨Z1335,Z5281,Z1335,Z1335⟩,⟨Z2243,Z5841,Z2243,Z2243⟩,⟨(R u121 Z2935 121),Z7002,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4498,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u15 Z1573 15),Z5397,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2472,Z6134,Z2472,Z2472⟩,⟨(R Z3104 u128 128),(R Z7141 u46 46),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u91 Z952 91),Z4598,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u4 Z1837 4),Z5707,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2667,(R (R Z6490 u64 64) u128 128),Z2667,Z2667⟩,⟨Z3542,(R Z7353 u13 13),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3803,(R (R Z7587 u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1180,Z4720,Z1180,Z1180⟩,⟨(R Z2078 u103 103),Z5792,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u53 Z2818 53),Z6892,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z384,Z4247,(R (R Z7817 u64 64) u128 128),Z384⟩,⟨(R u91 Z1379 91),Z5297,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2276,Z5857,Z2276,Z2276⟩,⟨(R u57 Z2951 57),(R Z7028 u47 47),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R u14 (R Z677 u13 13) 14) u46 46),(R Z4530 u103 103),(R (R u14 (R Z677 u13 13) 14) u46 46),(R (R u14 (R Z677 u13 13) 14) u46 46)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5415,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2498,Z6226,Z2498,Z2498⟩,⟨Z3211,(R (R Z7172 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u4 Z990 4),Z4620,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1883 53),(R Z5725 u103 103),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2699,Z6634,Z2699,Z2699⟩,⟨Z3591,(R (R Z7380 u13 13) u47 47),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3858,(R (R Z7687 u64 64) u128 128),(R u68 Z174 68)⟩,⟨(R u96 (R u86 Z1223 86) 96),Z5205,(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨Z2138,Z5809,Z2138,Z2138⟩,⟨Z2878,(R Z6923 u13 13),Z2878,Z2878⟩⟩,⟨⟨(R u14 Z453 14),Z4291,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u14 Z453 14)⟩,⟨(R Z1420 u32 32),(R Z5353 u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2322,Z5954,Z2322,Z2322⟩,⟨(R u57 Z3002 57),(R Z7058 u13 13),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4553 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1726,(R Z5668 u106 106),Z1726,Z1726⟩,⟨Z2581,(R (R (R Z6292 u13 13) u64 64) u128 128),Z2581,Z2581⟩,⟨Z3337,(R (R Z7201 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u117 (R u86 Z1056 86) 117),Z4647,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R Z1948 u46 46),(R Z5743 u103 103),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2721 53),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3674,Z7428,Z3674,Z3674⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35251 ok35251)
