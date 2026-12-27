import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s29089 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424633) (lf 90117) (lf 90117)) (node (lf 8412526040113556504708) (lf 123155906297886) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115691389105) (lf 7010528436916257636364) (lf 106115691389105) (lf 106115691389105)) (node (lf 15638257863) (lf 8707718984583891894322) (lf 15638257863) (lf 15638257863))) (node (node (lf 9597722763) (lf 12886237248) (lf 9597722763) (lf 9597722763)) (node (lf 1062944631225090188) (lf 113261912113206) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306960629901) (lf 801722101559345172) (lf 130306960629901) (lf 130306960629901)) (lf 1657385143260479568)) (node (node (lf 97316511015053) (lf 138548129792016) (lf 97316511015053) (lf 97316511015053)) (node (lf 8929043885775664726162) (lf 14966620196) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9003002018649834406036) (lf 13959299132) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2064576)) (node (node (lf 1261056275853262856) (lf 837768490630152220) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 34638710399019) (lf 76974940848136) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510321741) (lf 855785095410728998) (lf 6510321741) (lf 6510321741)) (lf 3440955))) (node (node (node (lf 7158066364012550996100) (lf 1135014318145765392) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112224777) (lf 105557948629032) (lf 57727112224777) (lf 57727112224777)) (node (lf 1026937276964839618) (lf 1044912086343712780) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1908966) (lf 1044939574134423612) (lf 1908966) (lf 1908966))) (node (node (lf 42334217805837) (lf 15033983072) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449436175) (lf 12885491776) (lf 7449436175) (lf 7449436175)) (node (lf 131405532717199) (lf 107763145932836) (lf 131405532717199) (lf 131405532717199)) (lf 68727329169461)) (node (node (lf 82814444134824463330082835) (lf 837753097467265048) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11363716799950764670996) (lf 1004393987374891044) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1728711) (lf 129757942218856) (lf 1728711) (lf 1728711)) (lf 3408145)) (node (node (lf 2080612379) (lf 12885426204) (lf 2080612379) (lf 2080612379)) (node (lf 1126002723126591642) (lf 6125057697579801018376) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 778319) (lf 9002803834970951778346) (lf 778319) (lf 778319)) (lf 3342663))) (node (node (node (lf 13221666949) (lf 1335324) (lf 13221666949) (lf 13221666949)) (node (lf 59926672416811) (lf 100067101294636) (lf 59926672416811) (lf 59926672416811)) (node (lf 99135754527527676485877828) (lf 104463134605326) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315497005) (lf 9003056047545201262654) (lf 7315497005) (lf 7315497005))) (node (node (lf 918828891648401540) (lf 86871082516496) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 401425) (lf 16912449608) (lf 401425) (lf 401425)) (node (lf 44535388905489) (lf 97867943788586) (lf 44535388905489) (lf 44535388905489)) (lf 16577880247)) (node (node (lf 99516071190675) (lf 9297996766251510611992) (lf 99516071190675) (lf 99516071190675)) (node (lf 1499191) (lf 1004407181917274154) (lf 1499191) (lf 1499191)) (node (lf 6510288921) (lf 8707628904894762926116) (lf 6510288921) (lf 6510288921)) (lf 3391773)) (node (node (lf 1302559) (lf 837756396002148382) (lf 1302559) (lf 1302559)) (node (lf 68723570810925) (lf 1044909887320457224) (lf 68723570810925) (lf 68723570810925)) (node (lf 1990885) (lf 9003074050948594499626) (lf 1990885) (lf 1990885)) (lf 3424597))) (node (node (node (lf 22541666230281) (lf 12080021539) (lf 22541666230281) (lf 22541666230281)) (node (lf 59927477723149) (lf 105565196386356) (lf 59927477723149) (lf 59927477723149)) (node (lf 100344827939109294114947140) (lf 9932603412) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 909391)) (node (node (lf 927820697673220230) (lf 100065222246416) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 32439284441139) (lf 14161117196) (lf 32439284441139) (lf 32439284441139)) (node (lf 123159329734800) (lf 12349489202) (lf 123159329734800) (lf 123159329734800)) (lf 68727329366077)) (node (node (lf 3691192343) (lf 86866250678300) (lf 3691192343) (lf 3691192343)) (node (lf 9076653869361651925158) (lf 127557510299752) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827037) (lf 1044925280483246116) (lf 1827037) (lf 1827037)) (lf 3391789)) (node (node (lf 1351843) (lf 9297978755151535980574) (lf 1351843) (lf 1351843)) (node (lf 4228309023) (lf 107761535320076) (lf 4228309023) (lf 4228309023)) (node (lf 7315693605) (lf 8707746005082144538672) (lf 7315693605) (lf 7315693605)) (lf 3539297)))) (node (node (node (node (lf 1204357) (lf 3539321) (lf 1204357) (lf 1204357)) (node (lf 126456052375714) (lf 954862082686615592) (lf 126456052375714) (lf 126456052375714)) (node (lf 106115624272048) (lf 792710504258076684) (lf 106115624272048) (lf 106115624272048)) (node (lf 16040911015) (lf 130854232637500) (lf 16040911015) (lf 16040911015))) (node (node (lf 10403045515) (lf 1335368) (lf 10403045515) (lf 10403045515)) (node (lf 3288686607) (lf 138550679928886) (lf 3288686607) (lf 3288686607)) (node (lf 8707854109071898132620) (lf 855765297222090772) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7852679219)) (node (node (lf 114910844559503) (lf 819738698689249304) (lf 114910844559503) (lf 114910844559503)) (node (lf 33538661834789) (lf 14161412144) (lf 33538661834789) (lf 33538661834789)) (node (lf 974937) (lf 16375513148) (lf 974937) (lf 974937)) (lf 3162371)) (node (node (lf 101715094462601) (lf 1008905279020367900) (lf 101715094462601) (lf 101715094462601)) (node (lf 94902964506261946789871642) (lf 78074452492296) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 8389369941) (lf 1044926379994873894) (lf 8389369941) (lf 8389369941)) (lf 3309885))) (node (node (node (lf 2483134469) (lf 878307490654584856) (lf 2483134469) (lf 2483134469)) (node (lf 3959791659) (lf 138546787188776) (lf 3959791659) (lf 3959791659)) (node (lf 8412670172895966150788) (lf 8707745985290935238668) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040960235) (lf 1062957271447273532) (lf 16040960235) (lf 16040960235))) (node (node (lf 95117487743115) (lf 7526956208386795044880) (lf 95117487743115) (lf 95117487743115)) (node (lf 7449600015) (lf 116561118134336) (lf 7449600015) (lf 7449600015)) (node (lf 8781650092566125265038) (lf 130852890460196) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 134706483601589)) (node (node (lf 12013723795) (lf 1134990677302902808) (lf 12013723795) (lf 12013723795)) (node (lf 99517816152213) (lf 1004407181514620964) (lf 99517816152213) (lf 99517816152213)) (node (lf 1826967) (lf 134156257230956) (lf 1826967) (lf 1826967)) (lf 3358995)) (node (node (lf 10671579275) (lf 589852) (lf 10671579275) (lf 10671579275)) (node (lf 35738222026781) (lf 6494001586253917896712) (lf 35738222026781) (lf 35738222026781)) (node (lf 1826975) (lf 1044936280029069354) (lf 1826975) (lf 1826975)) (lf 3457353))) (node (node (node (lf 2617368583) (lf 10940039198) (lf 2617368583) (lf 2617368583)) (node (lf 33538124898317) (lf 112161729380396) (lf 33538124898317) (lf 33538124898317)) (node (lf 99135754527527676485861384) (lf 8560027918612425900046) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 139104127639725) (lf 8781713142954398154832) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5301739535) (lf 79169669365776) (lf 5301739535) (lf 5301739535)) (node (lf 4362477613) (lf 123158993305676) (lf 4362477613) (lf 4362477613)) (node (lf 6510223433) (lf 107763548586026) (lf 6510223433) (lf 6510223433)) (lf 206716105818216)) (node (node (lf 117108257235077) (lf 1008889885857742872) (lf 117108257235077) (lf 117108257235077)) (node (lf 11437512784544503578646) (lf 116010288382000) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101272277) (lf 7231916400593078714404) (lf 15101272277) (lf 15101272277)) (lf 3522845)) (node (node (lf 10551960982613777367054) (lf 10603528222) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 95509714816837451367415836) (lf 78074720927756) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1990887) (lf 1062950678941237296) (lf 1990887) (lf 1990887)) (lf 3359063))) (node (node (node (lf 79791760605864921497911300) (lf 12214255651) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318390292621) (lf 116560312827956) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939109294114897932) (lf 6493992585651732906004) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16040935630)) (node (node (lf 1187857) (lf 105562780467216) (lf 1187857) (lf 1187857)) (node (lf 92487031319405306755432466) (lf 122607895674892) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1728707) (lf 129754318340146) (lf 1728707) (lf 1728707)) (lf 14020088513050138345532)) (node (node (lf 10268893319) (lf 98959536488476) (lf 10268893319) (lf 10268893319)) (node (lf 9076653868811560468630) (lf 122608297689148) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810587) (lf 8707908128071660404772) (lf 1810587) (lf 1810587)) (lf 3162419)) (node (node (lf 1351717) (lf 102265185058846) (lf 1351717) (lf 1351717)) (node (lf 105015911309471) (lf 130851279847436) (lf 105015911309471) (lf 105015911309471)) (node (lf 15906709733) (lf 8707908134668730171440) (lf 15906709733) (lf 15906709733)) (lf 3375473)))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (node (lf 26940786663461) (lf 100060390408232) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663171) (lf 8707655913298387664908) (lf 1663171) (lf 1663171)) (node (lf 7047274537) (lf 1044949475108126800) (lf 7047274537) (lf 7047274537))) (node (node (lf 13624500363) (lf 13690830883) (lf 13624500363) (lf 13624500363)) (node (lf 7449485351) (lf 9298077849736501100602) (lf 7449485351) (lf 7449485351)) (node (lf 43435743043599) (lf 8707800032884510294036) (lf 43435743043599) (lf 43435743043599)) (lf 16846315699)) (node (node (lf 114910844559497) (lf 10200776728) (lf 114910844559497) (lf 114910844559497)) (node (lf 64324987412517) (lf 1728572) (lf 64324987412517) (lf 64324987412517)) (node (lf 581655) (lf 130854635290686) (lf 581655) (lf 581655)) (lf 3350935)) (node (node (lf 119309428007049) (lf 1008906378532012060) (lf 119309428007049) (lf 119309428007049)) (node (lf 94905178115550791936065562) (lf 93467615510536) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8389369885) (lf 8781695105466144456742) (lf 8389369885) (lf 8389369885)) (lf 3440961))) (node (node (node (lf 9463472261) (lf 13087473688) (lf 9463472261) (lf 9463472261)) (node (lf 1053944578930204834) (lf 1135020364117164072) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 15503843527) (lf 8781713105571002810380) (lf 15503843527) (lf 15503843527)) (node (lf 16846282987) (lf 1062977062656868412) (lf 16846282987) (lf 16846282987))) (node (node (lf 112709673787525) (lf 79167521783824) (lf 112709673787525) (lf 112709673787525)) (node (lf 4362477613) (lf 1008918473160097864) (lf 4362477613) (lf 4362477613)) (node (lf 5436465229) (lf 97867675353126) (lf 5436465229) (lf 5436465229)) (lf 134705544077493)) (node (node (lf 46731190509587) (lf 6862999526919656341528) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702591025317) (lf 1071979317867429924) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002143725928598) (lf 747687702123823140) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3293461)) (node (node (lf 837756402512576650) (lf 13690830876) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 68723570860085) (lf 9002758780282980319240) (lf 68723570860085) (lf 68723570860085)) (node (lf 1585320401457348696) (lf 1062942977796046890) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3457357))) (node (node (node (lf 13355786375) (lf 1335336) (lf 13355786375) (lf 13355786375)) (node (lf 26941055082509) (lf 123156845821996) (lf 26941055082509) (lf 26941055082509)) (node (lf 15772262603) (lf 8560081961807954444302) (lf 15772262603) (lf 15772262603)) (lf 139104127393965)) (node (node (lf 87420906365067) (lf 1008885487810969616) (lf 87420906365067) (lf 87420906365067)) (node (lf 4362477585) (lf 123159127523406) (lf 4362477585) (lf 4362477585)) (node (lf 123709085573325) (lf 134151828045866) (lf 123709085573325) (lf 123709085573325)) (lf 206715971502168)) (node (node (lf 954846693886673028) (lf 113259898847256) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 101717107957911) (lf 950373882396278832) (lf 101717107957911) (lf 101717107957911)) (node (lf 761931) (lf 9002803831672416895012) (lf 761931) (lf 761931)) (lf 3473695)) (node (node (lf 999903581552459926) (lf 94568603549726) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592315) (lf 666609714691473420) (lf 4362592315) (lf 4362592315)) (node (lf 1925315) (lf 882802288551755824) (lf 1925315) (lf 1925315)) (lf 3359067))) (node (node (node (lf 684626317392527492) (lf 1135009371618508858) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 130303739125901) (lf 8264979114614571089974) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886871749) (lf 8560027921910960783380) (lf 130305886871749) (lf 130305886871749)) (lf 7449976881)) (node (node (lf 26939175837705) (lf 9664266256) (lf 26939175837705) (lf 26939175837705)) (node (lf 102816485367955) (lf 14966439950) (lf 102816485367955) (lf 102816485367955)) (node (lf 64327135043605) (lf 13154844740) (lf 64327135043605) (lf 64327135043605)) (lf 16980599021)) (node (node (lf 10671546503) (lf 112155286634524) (lf 10671546503) (lf 10671546503)) (node (lf 106115288703129) (lf 134154579509308) (lf 106115288703129) (lf 106115288703129)) (node (lf 2056403) (lf 7010528451209908797478) (lf 2056403) (lf 2056403)) (lf 3506485)) (node (node (lf 88255274378863047984037892) (lf 10603790366) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 105015844192414) (lf 738667308729532428) (lf 105015844192414) (lf 105015844192414)) (node (lf 16443613413) (lf 9003074054247129382960) (lf 16443613413) (lf 16443613413)) (lf 3506545)))) (node (node (node (node (lf 1335435) (lf 3539325) (lf 1335435) (lf 1335435)) (node (lf 57727649128487) (lf 12214255656) (lf 57727649128487) (lf 57727649128487)) (node (lf 97926681115941660810297348) (lf 1062950676525318156) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047028777) (lf 1099005864776204392) (lf 7047028777) (lf 7047028777))) (node (node (lf 15944059559941) (lf 1135023667417153620) (lf 15944059559941) (lf 15944059559941)) (node (lf 4228210727) (lf 9298167921729048674362) (lf 4228210727) (lf 4228210727)) (node (lf 100949364644900102929432590) (lf 97867541135396) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 8389566549)) (node (node (lf 936845489248256136) (lf 711652308840333336) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 64325524299797) (lf 15570108499) (lf 64325524299797) (lf 64325524299797)) (node (lf 1827033) (lf 134153572876356) (lf 1827033) (lf 1827033)) (lf 3326217)) (node (node (lf 7969822186296669536392) (lf 12482723868) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 855786745484361882) (lf 104462731952136) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14832804045) (lf 7010555475006696325162) (lf 14832804045) (lf 14832804045)) (lf 3547567))) (node (node (node (lf 10000375941) (lf 116559171977244) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 15033172008) (lf 1417261) (lf 1417261)) (node (lf 57729259987013) (lf 91268994875406) (lf 57729259987013) (lf 57729259987013)) (node (lf 15772246187) (lf 1099008059235991612) (lf 15772246187) (lf 15772246187))) (node (node (lf 918813498284261508) (lf 711647908646338576) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3288670225) (lf 13825065032) (lf 3288670225) (lf 3288670225)) (node (lf 6510223439) (lf 127554489745446) (lf 6510223439) (lf 6510223439)) (lf 1103514964915290292)) (node (node (lf 46731190509573) (lf 6863008534118911098904) (lf 46731190509573) (lf 46731190509573)) (node (lf 1098979476296319140) (lf 122607895887910) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 729173) (lf 6494019616045590200356) (lf 729173) (lf 729173)) (lf 3473689)) (node (node (lf 10478164998020038606868) (lf 14227767324) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 35738221977629) (lf 8560090965708674318344) (lf 35738221977629) (lf 35738221977629)) (node (lf 1013431976714764496) (lf 8707718980185845383210) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3457359))) (node (node (node (lf 11208417415) (lf 11543085091) (lf 11208417415) (lf 11208417415)) (node (lf 59926672416781) (lf 100067638165556) (lf 59926672416781) (lf 59926672416781)) (node (lf 1679437) (lf 93468420816916) (lf 1679437) (lf 1679437)) (lf 1135037413930401964)) (node (node (lf 113810124972175) (lf 6715425569931664982032) (lf 113810124972175) (lf 113810124972175)) (node (lf 11879678096) (lf 138553498501216) (lf 11879678096) (lf 11879678096)) (node (lf 123159329751244) (lf 114361021104176) (lf 123159329751244) (lf 123159329751244)) (lf 16980598971)) (node (node (lf 1237015) (lf 138548666662936) (lf 1237015) (lf 1237015)) (node (lf 105015642841255) (lf 14966784060) (lf 105015642841255) (lf 105015642841255)) (node (lf 1007691) (lf 101166076100644) (lf 1007691) (lf 1007691)) (lf 3260709)) (node (node (lf 303139) (lf 9297969747952281223198) (lf 303139) (lf 303139)) (node (lf 4362592287) (lf 96766418878476) (lf 4362592287) (lf 4362592287)) (node (lf 8929278100447367282850) (lf 1071953475719888944) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440993))) (node (node (node (lf 83572548509830) (lf 918841539252813888) (lf 83572548509830) (lf 83572548509830)) (node (lf 130303739076749) (lf 12214403126) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724033677) (lf 792714902304587796) (lf 114912724033677) (lf 114912724033677)) (lf 7315726417)) (node (node (lf 10035389090457605750796) (lf 113259361976336) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 133603213631667) (lf 1071979316391034894) (lf 133603213631667) (lf 133603213631667)) (node (lf 134705007206549) (lf 15973417070) (lf 134705007206549) (lf 134705007206549)) (lf 16980484317)) (node (node (lf 1261021641035644936) (lf 327708) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 105565532897432) (lf 1071972722542493758) (lf 105565532897432) (lf 105565532897432)) (node (lf 2056347) (lf 7674638259462424887334) (lf 2056347) (lf 2056347)) (lf 3424567)) (node (node (lf 810742502000967812) (lf 113260301500446) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 175926223028284) (lf 7674593209172499939340) (lf 175926223028284) (lf 175926223028284)) (node (lf 16443547813) (lf 1098979476094484530) (lf 16443547813) (lf 16443547813)) (lf 3342709))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3691323431) (lf 138549069316126) (lf 3691323431) (lf 3691323431)) (node (lf 12953575609) (lf 7231889365801174908940) (lf 12953575609) (lf 12953575609)) (node (lf 15638257831) (lf 104465953177660) (lf 15638257831) (lf 15638257831))) (node (node (lf 10403029131) (lf 13087801408) (lf 10403029131) (lf 10403029131)) (node (lf 1062946280693858444) (lf 116560447045686) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8707854109071898132676) (lf 9002812830075578630164) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1657385143260282928)) (node (node (lf 114908697059469) (lf 711652306021744664) (lf 114908697059469) (lf 114908697059469)) (node (lf 8929061900174174208146) (lf 14966636582) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9002984002601856041108) (lf 15570108476) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16913268928)) (node (node (lf 1261056275853246472) (lf 864790088797028380) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 67624193466427) (lf 6124949611188743929864) (lf 67624193466427) (lf 67624193466427)) (node (lf 8389402717) (lf 1044936279760633894) (lf 8389402717) (lf 8389402717)) (lf 3522875))) (node (node (node (lf 1089541) (lf 10939924496) (lf 1089541) (lf 1089541)) (node (lf 57727649128457) (lf 12885426216) (lf 57727649128457) (lf 57727649128457)) (node (lf 954875284410613892) (lf 1062926485121630220) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1908964) (lf 1062953972912341052) (lf 1908964) (lf 1908964))) (node (node (lf 81000834017446539126980612) (lf 5829855753602429288464) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228177935) (lf 8265060184905422045248) (lf 4228177935) (lf 4228177935)) (node (lf 8781650092566125297862) (lf 114360215797796) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 112434676543674628493180980)) (node (node (lf 10134659219) (lf 83567715876888) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740197) (lf 1004399484933111844) (lf 101716973740197) (lf 101716973740197)) (node (lf 2023635) (lf 130857453863016) (lf 2023635) (lf 2023635)) (lf 3440913)) (node (node (lf 3959660571) (lf 112155286896668) (lf 3959660571) (lf 3959660571)) (node (lf 9224227823600260169882) (lf 6493992579054663139336) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778271) (lf 7010564482205951082538) (lf 778271) (lf 778271)) (lf 3375433))) (node (node (node (lf 13221798021) (lf 1597468) (lf 13221798021) (lf 13221798021)) (node (lf 33538124898341) (lf 102266124582956) (lf 33538124898341) (lf 33538124898341)) (node (lf 99135164195684672269221896) (lf 127552879132686) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 68726792233005) (lf 8707800059272789360708) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1171471) (lf 810727101253877776) (lf 1171471) (lf 1171471)) (node (lf 26941055115281) (lf 8265069198701746569292) (lf 26941055115281) (lf 26941055115281)) (node (lf 6510223437) (lf 12349423658) (lf 6510223437) (lf 6510223437)) (lf 16577781943)) (node (node (lf 117108257235091) (lf 102264782405656) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638307680295) (lf 1071979318270083114) (lf 34638307680295) (lf 34638307680295)) (node (lf 729161) (lf 6567833613938326896676) (lf 729161) (lf 729161)) (lf 3440925)) (node (node (lf 10551960965571011592206) (lf 86866250760222) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 68723570810909) (lf 8560226073697495678984) (lf 68723570810909) (lf 68723570810909)) (node (lf 1876163) (lf 101166881407024) (lf 1876163) (lf 1876163)) (lf 3473749))) (node (node (node (lf 40133852274697) (lf 12080930868) (lf 40133852274697) (lf 40133852274697)) (node (lf 90673421238059478307651596) (lf 12080185396) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344237589254090412032012) (lf 127553281785876) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 131407344877774)) (node (node (lf 927828394321764490) (lf 8264979093723850162192) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 92484965266054652776169490) (lf 14966423564) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 696403) (lf 11945869362) (lf 696403) (lf 696403)) (lf 14020088513050675347548)) (node (node (lf 3691241495) (lf 918821190502694940) (lf 3691241495) (lf 3691241495)) (node (lf 9076653869361651925142) (lf 127558315606120) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810643) (lf 1062939679261163556) (lf 1810643) (lf 1810643)) (lf 3457325)) (node (node (lf 1368227) (lf 100066161770526) (lf 1368227) (lf 1368227)) (node (lf 106115691405495) (lf 114358605185036) (lf 106115691405495) (lf 106115691405495)) (node (lf 7852564549) (lf 8560226095687728234544) (lf 7852564549) (lf 7852564549)) (lf 3162467)))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (node (lf 126455045701766) (lf 1008905279020367912) (lf 126455045701766) (lf 126455045701766)) (node (lf 565315) (lf 7231916387398939181068) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 134152767569980) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476787339) (lf 1597512) (lf 11476787339) (lf 11476787339)) (node (lf 7449485355) (lf 105565599039546) (lf 7449485355) (lf 7449485355)) (node (lf 8707854107422429315212) (lf 1044916484390223892) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16577896691)) (node (node (lf 97316510998665) (lf 83567715778584) (lf 97316510998665) (lf 97316510998665)) (node (lf 33538661834773) (lf 14966718512) (lf 33538661834773) (lf 33538661834773)) (node (lf 729111) (lf 114361960628286) (lf 729111) (lf 729111)) (lf 3227907)) (node (node (lf 101715094446217) (lf 1135006070465789980) (lf 101715094446217) (lf 101715094446217)) (node (lf 94905178124558541550665770) (lf 81372987424776) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6241820701) (lf 8560226090190170095654) (lf 6241820701) (lf 6241820701)) (lf 3350935))) (node (node (node (lf 4630618117) (lf 10200834072) (lf 4630618117) (lf 4630618117)) (node (lf 102815948431499) (lf 589864) (lf 102815948431499) (lf 102815948431499)) (node (lf 1630279) (lf 8560226075896518934540) (lf 1630279) (lf 1630279)) (node (lf 16846266603) (lf 1044949469739221052) (lf 16846266603) (lf 16846266603))) (node (node (lf 112709673787531) (lf 7822104113566684741648) (lf 112709673787531) (lf 112709673787531)) (node (lf 11142328850567661961230) (lf 123158187999296) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 8781650092016033906830) (lf 134151425392676) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 139104664461525)) (node (node (lf 12013756563) (lf 10200875032) (lf 12013756563) (lf 12013756563)) (node (lf 134702322573477) (lf 1044951123033391140) (lf 134702322573477) (lf 134702322573477)) (node (lf 2023623) (lf 6272640672762163413028) (lf 2023623) (lf 2023623)) (lf 3391763)) (node (node (lf 12550660251) (lf 954875276826345500) (lf 12550660251) (lf 12550660251)) (node (lf 68723839311931) (lf 828753600028393480) (lf 68723839311931) (lf 68723839311931)) (node (lf 1843297) (lf 1071957877793341482) (lf 1843297) (lf 1843297)) (lf 3490121))) (node (node (node (lf 9597689991) (lf 13087522846) (lf 9597689991) (lf 9597689991)) (node (lf 59927477723179) (lf 8265069181109560524844) (lf 59927477723179) (lf 59927477723179)) (node (lf 1663051) (lf 765690006005432334) (lf 1663051) (lf 1663051)) (node (lf 130307900154029) (lf 9003074071839315427408) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 2080497675) (lf 918813493921382416) (lf 2080497675) (lf 2080497675)) (node (lf 3288702993) (lf 138552156323916) (lf 3288702993) (lf 3288702993)) (node (lf 53331750363153) (lf 127554758180906) (lf 53331750363153) (lf 53331750363153)) (lf 206716105818200)) (node (node (lf 117110136316053) (lf 10201137176) (lf 117110136316053) (lf 117110136316053)) (node (lf 11437512780695877238806) (lf 122607358148656) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14564368537) (lf 7674638258362913259556) (lf 14564368537) (lf 14564368537)) (lf 3359007)) (node (node (lf 86441664369572064459407374) (lf 6862963501421172195358) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 95509714830349899516968988) (lf 81373255860236) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1892547) (lf 1071957878195994672) (lf 1892547) (lf 1892547)) (lf 3424599))) (node (node (node (lf 79791760605869319544422404) (lf 12214362166) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 130304007577771) (lf 9298167918430513791028) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912724082885) (lf 6567779561946705330196) (lf 114912724082885) (lf 114912724082885)) (lf 16040902862)) (node (node (lf 9346855575561) (lf 918813493921644560) (lf 9346855575561) (lf 9346855575561)) (node (lf 102816619602099) (lf 122604942229516) (lf 102816619602099) (lf 102816619602099)) (node (lf 1990867) (lf 134152364916786) (lf 1990867) (lf 1990867)) (lf 114852565098911132447113276)) (node (node (lf 12282175639) (lf 100059182333980) (lf 12282175639) (lf 12282175639)) (node (lf 106115288719541) (lf 122608700391484) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827019) (lf 8781695104366632828964) (lf 1827019) (lf 1827019)) (lf 3227955)) (node (node (lf 29140078370853) (lf 7527136360068471586846) (lf 29140078370853) (lf 29140078370853)) (node (lf 105565935583414) (lf 134149814779916) (lf 105565935583414) (lf 105565935583414)) (node (lf 16443580645) (lf 8781695110963702595632) (lf 16443580645) (lf 16443580645)) (lf 3441009)))) (node (node (node (node (lf 1335431) (lf 3441021) (lf 1335431) (lf 1335431)) (node (lf 22542605918217) (lf 918834384642424872) (lf 22542605918217) (lf 22542605918217)) (node (lf 1613893) (lf 9002803818478277361676) (lf 1613893) (lf 1613893)) (node (lf 860261) (lf 1062963873617641552) (lf 860261) (lf 860261))) (node (node (lf 7453250302387237781643) (lf 13691543628) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4228259855) (lf 112162668904506) (lf 4228259855) (lf 4228259855)) (node (lf 100949364644900102929465414) (lf 91270471270436) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 9224480056519836713138)) (node (node (lf 792713258540826760) (lf 711652306692849688) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 64324987412501) (lf 1826876) (lf 64324987412501) (lf 64324987412501)) (node (lf 974871) (lf 134153170223166) (lf 974871) (lf 974871)) (lf 3514795)) (node (node (lf 828746454143238280) (lf 1135007169977434140) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105015911276715) (lf 96766150443016) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101305045) (lf 9003056034351061729318) (lf 15101305045) (lf 15101305045)) (lf 3473729))) (node (node (node (lf 10000343173) (lf 107215269134364) (lf 10000343173) (lf 10000343173)) (node (lf 1053936882281627786) (lf 13825065000) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13893165191) (lf 9003074034455920082956) (lf 13893165191) (lf 13893165191)) (node (lf 16040943819) (lf 1071984262045827132) (lf 16040943819) (lf 16040943819))) (node (node (lf 112711552868493) (lf 810727101253779472) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288702993) (lf 1135019264605519944) (lf 3288702993) (lf 3288702993)) (node (lf 53331750412361) (lf 12349390886) (lf 53331750412361) (lf 53331750412361)) (lf 1135041812513980628)) (node (node (lf 29139004497941) (lf 8264952076524132401176) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702591025301) (lf 1099000915631702052) (lf 134702591025301) (lf 134702591025301)) (node (lf 1777753) (lf 7674593222366639472676) (lf 1777753) (lf 1777753)) (lf 3375385)) (node (node (lf 33537050976269) (lf 13825064988) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064438813) (lf 8560054936911655288840) (lf 33539064438813) (lf 33539064438813)) (node (lf 1585320401457348688) (lf 1071950177185005610) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3490125))) (node (node (node (lf 10134610055) (lf 1597480) (lf 10134610055) (lf 10134610055)) (node (lf 59926672416805) (lf 138550008840236) (lf 59926672416805) (lf 59926672416805)) (node (lf 13758980235) (lf 1071934784022216718) (lf 13758980235) (lf 13758980235)) (lf 1135037413930598604)) (node (node (lf 113809185431691) (lf 1134986279256391696) (lf 113809185431691) (lf 113809185431691)) (node (lf 106114751766673) (lf 138552290541646) (lf 106114751766673) (lf 106114751766673)) (node (lf 114912858316945) (lf 12349472816) (lf 114912858316945) (lf 114912858316945)) (lf 8389615675)) (node (node (lf 954862087250813074) (lf 8265096191712208519192) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 105015777091751) (lf 1044957720908464176) (lf 105015777091751) (lf 105015777091751)) (node (lf 1007709) (lf 828760198977306660) (lf 1007709) (lf 1007709)) (lf 3490079)) (node (node (lf 999903581552459918) (lf 6715425577628246376478) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 35738356244511) (lf 90169349013516) (lf 35738356244511) (lf 35738356244511)) (node (lf 1925283) (lf 936845484885508144) (lf 1925283) (lf 1925283)) (lf 3318163))) (node (node (node (lf 684626317392527492) (lf 12482723875) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 97318390243469) (lf 102266795671606) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713566560397) (lf 9002749779680795328532) (lf 112713566560397) (lf 112713566560397)) (lf 7449944145)) (node (node (lf 44531361882121) (lf 7600977371862391160848) (lf 44531361882121) (lf 44531361882121)) (node (lf 133603213615283) (lf 1004396184921784334) (lf 133603213615283) (lf 133603213615283)) (node (lf 102762974726248130400632900) (lf 13960151120) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 139105067245805)) (node (node (lf 12282224791) (lf 113254932480028) (lf 12282224791) (lf 12282224791)) (node (lf 105565532897460) (lf 134155384815676) (lf 105565532897460) (lf 105565532897460)) (node (lf 1728667) (lf 828759099599880230) (lf 1728667) (lf 1728667)) (lf 3522869)) (node (node (lf 88255274414894044026257412) (lf 9298077834343338311710) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1581121) (lf 8560027917512914272268) (lf 1581121) (lf 1581121)) (node (lf 15906676933) (lf 101167015624754) (lf 15906676933) (lf 15906676933)) (lf 3228021)))) (node (node (node (node (lf 1597579) (lf 3383707) (lf 1597579) (lf 1597579)) (node (lf 57727112241161) (lf 102259413696552) (lf 57727112241161) (lf 57727112241161)) (node (lf 125908377247941) (lf 855760899175579660) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047028777) (lf 1071986466035187820) (lf 7047028777) (lf 7047028777))) (node (node (lf 24740957921293) (lf 14228676692) (lf 24740957921293) (lf 24740957921293)) (node (lf 2886000655) (lf 123157785346106) (lf 2886000655) (lf 2886000655)) (node (lf 114912858300559) (lf 12349374500) (lf 114912858300559) (lf 114912858300559)) (lf 8389566517)) (node (node (lf 936845489248239752) (lf 8264852997332330070040) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 64324987297813) (lf 15571083368) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777863) (lf 127557308317776) (lf 1777863) (lf 1777863)) (lf 3244301)) (node (node (lf 972878684850667656) (lf 918839882200645660) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1126004372998078634) (lf 114358336749576) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16980353237) (lf 7231916403891613597738) (lf 16980353237) (lf 16980353237)) (lf 3178821))) (node (node (node (lf 11074117765) (lf 116561319460892) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131685) (lf 16912449576) (lf 26941055131685) (lf 26941055131685)) (node (lf 40136939708425) (lf 96766553096206) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941613) (lf 8560226103384309628990) (lf 1941613) (lf 1941613))) (node (node (lf 7527046280383705464964) (lf 6715326490739862650896) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 401449) (lf 1135023662652096584) (lf 401449) (lf 401449)) (node (lf 5436465169) (lf 129753513033766) (lf 5436465169) (lf 5436465169)) (lf 1135041811574325428)) (node (node (lf 46732801187861) (lf 8264961083723387158552) (lf 46732801187861) (lf 46732801187861)) (node (lf 1098979476296319124) (lf 122606687060006) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 5973385241) (lf 828755800930730020) (lf 5973385241) (lf 5973385241)) (lf 3490073)) (node (node (lf 10478164998020038606860) (lf 15033171996) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 35738221912093) (lf 101164197052424) (lf 35738221912093) (lf 35738221912093)) (node (lf 106994141370981130044981282) (lf 8560226092389193351210) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490127))) (node (node (node (lf 13356032135) (lf 13087637548) (lf 13356032135) (lf 13356032135)) (node (lf 33538124849165) (lf 7084387492795500675124) (lf 33538124849165) (lf 33538124849165)) (node (lf 42336231399437) (lf 96766955749396) (lf 42336231399437) (lf 42336231399437)) (lf 9298226494919463764140)) (node (node (lf 113810124955787) (lf 98965710602256) (lf 113810124955787) (lf 113810124955787)) (node (lf 105564995944592) (lf 122607895642120) (lf 105564995944592) (lf 105564995944592)) (node (lf 114912791199888) (lf 127555160834096) (lf 114912791199888) (lf 114912791199888)) (lf 16846315707)) (node (node (lf 1677910035) (lf 86864103194652) (lf 1677910035) (lf 1677910035)) (node (lf 105015642742935) (lf 116011228921918) (lf 105015642742935) (lf 105015642742935)) (node (lf 614427) (lf 1044936279626416164) (lf 614427) (lf 614427)) (lf 3326245)) (node (node (lf 319523) (lf 98966650126366) (lf 319523) (lf 319523)) (node (lf 4228341815) (lf 12349177868) (lf 4228341815) (lf 4228341815)) (node (lf 7852597349) (lf 1098975073886765104) (lf 7852597349) (lf 7852597349)) (lf 3473761))) (node (node (node (lf 83572548509828) (lf 954870336271843392) (lf 83572548509828) (lf 83572548509828)) (node (lf 792728653582860428) (lf 9298077847537477845046) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 130306155323533) (lf 8560081965106489327636) (lf 130306155323533) (lf 130306155323533)) (lf 7315726385)) (node (node (lf 10035389090457605750792) (lf 116557896908816) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 133603213598867) (lf 1004392886789505044) (lf 133603213598867) (lf 133603213598867)) (node (lf 134704470204565) (lf 16376070260) (lf 134704470204565) (lf 134704470204565)) (lf 1139548161054703836)) (node (node (lf 10330573011789929414664) (lf 954857684640038940) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105565532881048) (lf 1071979319612260414) (lf 105565532881048) (lf 105565532881048)) (node (lf 9224371956932425629850) (lf 8560081975002093977638) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3506487)) (node (node (lf 1026919682631049378) (lf 9298113863140357341214) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1441187619047702576) (lf 8560036924712169029644) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15369543845) (lf 1062947375842558002) (lf 15369543845) (lf 15369543845)) (lf 3252619))))) (node (node (node (node (node (lf 1106053) (lf 3473785) (lf 1106053) (lf 1106053)) (node (lf 127005875298439) (lf 11543085096) (lf 127005875298439) (lf 127005875298439)) (node (lf 12953575601) (lf 8707628891700623392780) (lf 12953575601) (lf 12953575601)) (node (lf 16577847527) (lf 127555697705020) (lf 16577847527) (lf 16577847527))) (node (node (lf 11476770955) (lf 123158389325896) (lf 11476770955) (lf 11476770955)) (node (lf 3288686631) (lf 9298167919530025418806) (lf 3288686631) (lf 3288686631)) (node (lf 8117504253868195217548) (lf 101165002358804) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1657385142991847472)) (node (node (lf 97316511015049) (lf 83565568294936) (lf 97316511015049) (lf 97316511015049)) (node (lf 8929061901273685835922) (lf 14161362986) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9003002017000365523092) (lf 15838576700) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1835200)) (node (node (lf 84122774184073) (lf 98960878764060) (lf 84122774184073) (lf 84122774184073)) (node (lf 33539064487979) (lf 6493884492663606050824) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510321693) (lf 1062950678270148646) (lf 6510321693) (lf 6510321693)) (lf 3244349))) (node (node (node (lf 872488965) (lf 13087408144) (lf 872488965) (lf 872488965)) (node (lf 10920940892388331929608) (lf 116553870278696) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1026932878448541828) (lf 1098955282677465100) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449976939) (lf 1098982770468175932) (lf 7449976939) (lf 7449976939))) (node (node (lf 81000834017453136398098442) (lf 684626310882066448) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 7449600039) (lf 112163071557696) (lf 7449600039) (lf 7449600039)) (node (lf 8191291231262545068174) (lf 127554355527716) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 139104664576213)) (node (node (lf 10403094675) (lf 954846689523728408) (lf 10403094675) (lf 10403094675)) (node (lf 101716973740181) (lf 122607895871524) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728663) (lf 134155988795496) (lf 1728663) (lf 1728663)) (lf 3457297)) (node (node (lf 3959676955) (lf 123151745351708) (lf 3959676955) (lf 3959676955)) (node (lf 35738222026805) (lf 8560027915313891016712) (lf 35738222026805) (lf 35738222026805)) (node (lf 1843423) (lf 8707664936990316838954) (lf 1843423) (lf 1843423)) (lf 3408201))) (node (node (node (lf 1006706695) (lf 878307491057238046) (lf 1006706695) (lf 1006706695)) (node (lf 24741897609229) (lf 105564659515436) (lf 24741897609229) (lf 24741897609229)) (node (lf 99135754527523827993837576) (lf 130851414065166) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 110016824868412175078228012) (lf 8707908152260916215888) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 2080514063) (lf 819734300642836496) (lf 2080514063) (lf 2080514063)) (node (lf 3288703017) (lf 113263388508236) (lf 3288703017) (lf 3288703017)) (node (lf 53331750395921) (lf 11408998442) (lf 53331750395921) (lf 53331750395921)) (lf 135805928259766)) (node (node (lf 117110136283283) (lf 105563317338136) (lf 117110136283283) (lf 117110136283283)) (node (lf 11437260579116744491030) (lf 116010826203184) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 5973286937) (lf 828759099465662500) (lf 5973286937) (lf 5973286937)) (lf 3473693)) (node (node (lf 10551960982613777399830) (lf 918821190502776862) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 68723570745373) (lf 8707908112678497615880) (lf 68723570745373) (lf 68723570745373)) (node (lf 1876131) (lf 936849889374634032) (lf 1876131) (lf 1876131)) (lf 3490133))) (node (node (node (lf 40134926016521) (lf 13087703092) (lf 40134926016521) (lf 40134926016521)) (node (lf 90673421238059478307602444) (lf 112162266251316) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344827885064449117683724) (lf 129752305074196) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 16040935654)) (node (node (lf 927828394321764486) (lf 102264245534736) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 92487031319406406334308386) (lf 1004392886252634124) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 679955) (lf 104465550524466) (lf 679955) (lf 679955)) (lf 14020088513050675347516)) (node (node (lf 10268893331) (lf 1008893184392282140) (lf 10268893331) (lf 10268893331)) (node (lf 9076626847213796245654) (lf 129757338861676) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810635) (lf 1098968476816998436) (lf 1810635) (lf 1810635)) (lf 3506477)) (node (node (lf 1400995) (lf 7822257243650597011486) (lf 1400995) (lf 1400995)) (node (lf 106115691405471) (lf 127552744914956) (lf 106115691405471) (lf 106115691405471)) (node (lf 7852564517) (lf 8707800048277673082928) (lf 7852564517) (lf 7852564517)) (lf 3342701)))) (node (node (node (node (lf 1597573) (lf 3375485) (lf 1597573) (lf 1597573)) (node (lf 1035927981061849222) (lf 1135006070465789992) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1614019) (lf 7674638245168773726220) (lf 1614019) (lf 1614019)) (node (lf 15503777959) (lf 1044939579503476798) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624270987) (lf 1008918479804039244) (lf 13624270987) (lf 13624270987)) (node (lf 4228259879) (lf 1008908577555415098) (lf 4228259879) (lf 4228259879)) (node (lf 8707854109071898083468) (lf 1062930883168141332) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16846332147)) (node (node (lf 114908697043081) (lf 1008889885857382424) (lf 114908697043081) (lf 114908697043081)) (node (lf 64325524299827) (lf 1728696) (lf 64325524299827) (lf 64325524299827)) (node (lf 680007) (lf 127556100358206) (lf 680007) (lf 680007)) (lf 3318163)) (node (node (lf 119307280490633) (lf 12080021532) (lf 119307280490633) (lf 119307280490633)) (node (lf 94905178124558541550665754) (lf 666607515668217864) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389369933) (lf 8707800042780114944038) (lf 8389369933) (lf 8389369933)) (lf 3375425))) (node (node (node (lf 4630683653) (lf 10939990040) (lf 4630683653) (lf 4630683653)) (node (lf 129205167038635) (lf 1008918473160097832) (lf 129205167038635) (lf 129205167038635)) (node (lf 5302198343) (lf 8707800028486463782924) (lf 5302198343) (lf 5302198343)) (node (lf 15906726091) (lf 1062963868517138492) (lf 15906726091) (lf 15906726091))) (node (node (lf 112711552835723) (lf 8264825971336519286800) (lf 112711552835723) (lf 112711552835723)) (node (lf 1450033) (lf 138551351017536) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 93469628776486) (lf 1712209) (lf 1712209)) (lf 139104664461493)) (node (node (lf 7748434236364146507923) (lf 6715389545532692463640) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322573461) (lf 1044957720103157796) (lf 134702322573461) (lf 134702322573461)) (node (lf 1630359) (lf 6494001601647080685604) (lf 1630359) (lf 1630359)) (lf 3178773)) (node (node (lf 12550627475) (lf 1008918473160097820) (lf 12550627475) (lf 12550627475)) (node (lf 33539064504365) (lf 8560036922513145774088) (lf 33539064504365) (lf 33539064504365)) (node (lf 12986944728738600517712) (lf 855777391849996330) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3539273))) (node (node (node (lf 10134560903) (lf 98966985670696) (lf 10134560903) (lf 10134560903)) (node (lf 59926403964941) (lf 113261241024556) (lf 59926403964941) (lf 59926403964941)) (node (lf 5302231115) (lf 792711603769704462) (lf 5302231115) (lf 5302231115)) (node (lf 139104127590605) (lf 8781713156148537688168) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 2080497671) (lf 927820693310341136) (lf 2080497671) (lf 2080497671)) (node (lf 4362477609) (lf 9298113889528636407886) (lf 4362477609) (lf 4362477609)) (node (lf 5436416017) (lf 129753781469226) (lf 5436416017) (lf 5436416017)) (lf 1693418338862825560)) (node (node (lf 117110136283269) (lf 8265060162915189489688) (lf 117110136283269) (lf 117110136283269)) (node (lf 11437512784544503480342) (lf 950363986791481392) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15101272217) (lf 8560081973902582349860) (lf 15101272217) (lf 15101272217)) (lf 3408159)) (node (node (lf 105014032031887) (lf 774706002158518302) (lf 105014032031887) (lf 105014032031887)) (node (lf 1564735) (lf 6272559594774731063308) (lf 1564735) (lf 1564735)) (node (lf 1892515) (lf 1098979475960266800) (lf 1892515) (lf 1892515)) (lf 3490135))) (node (node (node (lf 84122371432583) (lf 13087719478) (lf 84122371432583) (lf 84122371432583)) (node (lf 95119232770189) (lf 123157382692916) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323595) (lf 828752501322055700) (lf 130306155323595) (lf 130306155323595)) (lf 7449976937)) (node (node (lf 26939175854093) (lf 927820693310603280) (lf 26939175854093) (lf 26939175854093)) (node (lf 100617462112403) (lf 1062972117002059788) (lf 100617462112403) (lf 100617462112403)) (node (lf 1728659) (lf 1507388) (lf 1728659) (lf 1728659)) (lf 14020088509751603462204)) (node (node (lf 10671546515) (lf 102258474024988) (lf 10671546515) (lf 10671546515)) (node (lf 101717107974297) (lf 129757338239036) (lf 101717107974297) (lf 101717107974297)) (node (lf 2056415) (lf 6494019617145101828134) (lf 2056415) (lf 2056415)) (lf 3326259)) (node (node (lf 88253503491431971867082756) (lf 7822284265248361283614) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 105565935583390) (lf 6272631652368769122316) (lf 105565935583390) (lf 105565935583390)) (node (lf 15638241477) (lf 9003056039848619868208) (lf 15638241477) (lf 15638241477)) (lf 3457393)))) (node (node (node (node (lf 1597575) (lf 3473789) (lf 1597575) (lf 1597575)) (node (lf 57727112241189) (lf 1008906378532012072) (lf 57727112241189) (lf 57727112241189)) (node (lf 46734412161093) (lf 101164465487884) (lf 46734412161093) (lf 46734412161093)) (node (lf 860233) (lf 1062977067757174888) (lf 860233) (lf 860233))) (node (node (lf 1155085) (lf 13691805772) (lf 1155085) (lf 1155085)) (node (lf 7449600049) (lf 113262180548666) (lf 7449600049) (lf 7449600049)) (node (lf 100948774286038799349235726) (lf 93469494558756) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 2007157)) (node (node (lf 936828446616682632) (lf 6346391613663047041048) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 33538661720085) (lf 14966833214) (lf 33538661720085) (lf 33538661720085)) (node (lf 103367511432038938879508502) (lf 114362363281476) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3547567)) (node (node (lf 972861642219094152) (lf 12214255644) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 102816351084699) (lf 12349145096) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101305037) (lf 828759099868315690) (lf 15101305037) (lf 15101305037)) (lf 3506497))) (node (node (node (lf 11074084997) (lf 13086818332) (lf 11074084997) (lf 11074084997)) (node (lf 8633913990596238000266) (lf 14227767336) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15503777927) (lf 81373390077966) (lf 15503777927) (lf 15503777927)) (node (lf 16040943787) (lf 1099005860212703292) (lf 16040943787) (lf 16040943787))) (node (node (lf 112711552835717) (lf 1008885487810871312) (lf 112711552835717) (lf 112711552835717)) (node (lf 401453) (lf 13690830920) (lf 401453) (lf 401453)) (node (lf 5436465225) (lf 11140562982) (lf 5436465225) (lf 5436465225)) (lf 1135041812513980596)) (node (node (lf 46731190542357) (lf 9297969744653746339864) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702322458773) (lf 1004399485067329574) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288981) (lf 8560036937906308562980) (lf 6510288981) (lf 6510288981)) (lf 3408153)) (node (node (lf 10478020865789331144716) (lf 1008922871206674460) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 68723570860061) (lf 828759097586614280) (lf 68723570860061) (lf 68723570860061)) (node (lf 1585320401457315920) (lf 1098971775351881770) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3359055))) (node (node (node (lf 11208351879) (lf 918841537910636588) (lf 11208351879) (lf 11208351879)) (node (lf 33538393350157) (lf 6863008549512073887796) (lf 33538393350157) (lf 33538393350157)) (node (lf 13893197963) (lf 90169885884436) (lf 13893197963) (lf 13893197963)) (lf 1135037413930598572)) (node (node (lf 87420906365063) (lf 9664004112) (lf 87420906365063) (lf 87420906365063)) (node (lf 105564995944592) (lf 123159530176596) (lf 105564995944592) (lf 105564995944592)) (node (lf 123709085573265) (lf 11811651632) (lf 123709085573265) (lf 123709085573265)) (lf 16980599027)) (node (node (lf 954862087049461892) (lf 116558433779736) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101717107859607) (lf 1062972119417978928) (lf 101717107859607) (lf 101717107859607)) (node (lf 761883) (lf 801730897652367396) (lf 761883) (lf 761883)) (lf 3522847)) (node (node (lf 999903581552427150) (lf 7822230222052832739358) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4362592311) (lf 91268860657676) (lf 4362592311) (lf 4362592311)) (node (lf 1990851) (lf 1044931877553012784) (lf 1990851) (lf 1990851)) (lf 3375457))) (node (node (node (lf 79174032212100) (lf 12483584058) (lf 79174032212100) (lf 79174032212100)) (node (lf 130304007577765) (lf 105565330604086) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886871693) (lf 6494019607249497178132) (lf 130305886871693) (lf 130305886871693)) (lf 7449944113)) (node (node (lf 44533509398541) (lf 112159850332176) (lf 44533509398541) (lf 44533509398541)) (node (lf 133602810945683) (lf 122607895691278) (lf 133602810945683) (lf 133602810945683)) (node (lf 102762089264516544363790356) (lf 15570763880) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16980549869)) (node (node (lf 12282159239) (lf 123151745089564) (lf 12282159239) (lf 12282159239)) (node (lf 864792845495992472) (lf 1044951124778221630) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 2056395) (lf 792724797909237798) (lf 2056395) (lf 2056395)) (lf 3359031)) (node (node (lf 99517413499013) (lf 112160789856286) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441187619047702576) (lf 8707601870102859120652) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906676901) (lf 855785096216035378) (lf 15906676901) (lf 15906676901)) (lf 3277173)))) (node (node (node (node (lf 1335443) (lf 107212047613968) (lf 1335443) (lf 1335443)) (node (lf 26940786647049) (lf 1008908577555300392) (lf 26940786647049) (lf 26940786647049)) (node (lf 117111747289221) (lf 882782497342455820) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638249700) (lf 1099008063799459948) (lf 15638249700) (lf 15638249700))) (node (node (lf 42333143965709) (lf 1135030264486920288) (lf 42333143965709) (lf 42333143965709)) (node (lf 4228210703) (lf 138550948364346) (lf 4228210703) (lf 4228210703)) (node (lf 131405666967695) (lf 11006345252) (lf 131405666967695) (lf 131405666967695)) (lf 7852564565)) (node (node (lf 1204243) (lf 86871619387416) (lf 1204243) (lf 1204243)) (node (lf 11363716799950764785684) (lf 15839518828) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 2023641) (lf 129756331606096) (lf 2023641) (lf 2023641)) (lf 3293453)) (node (node (lf 972878684850651272) (lf 954868679756480540) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1126004372998078618) (lf 127552476479496) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16980353229) (lf 8560081977201117233194) (lf 16980353229) (lf 16980353229)) (lf 3260741))) (node (node (node (lf 13221601413) (lf 123158389325852) (lf 13221601413) (lf 13221601413)) (node (lf 33538393350187) (lf 98967589650476) (lf 33538393350187) (lf 33538393350187)) (node (lf 57729796874309) (lf 12349194254) (lf 57729796874309) (lf 57729796874309)) (node (lf 8389501005) (lf 8707800055974254477374) (lf 8389501005) (lf 8389501005))) (node (node (lf 918828891648401546) (lf 6862900443329807499280) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 4362477585) (lf 14227767368) (lf 4362477585) (lf 4362477585)) (node (lf 53331750395977) (lf 130853024677926) (lf 53331750395977) (lf 53331750395977)) (lf 2023543)) (node (node (lf 83418980732527781374738436) (lf 9297978751853001097240) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1098977826827436180) (lf 1004407181648838694) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510288969) (lf 765702100633337892) (lf 6510288969) (lf 6510288969)) (lf 3522841)) (node (node (lf 85837127663780156267462668) (lf 16912449564) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723839311901) (lf 1044936277747367944) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892581) (lf 8781695107665167712298) (lf 1892581) (lf 1892581)) (lf 3375445))) (node (node (node (lf 7305658333200028598407) (lf 878307492533633076) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59927477723173) (lf 8264979113515059462196) (lf 59927477723173) (lf 59927477723173)) (node (lf 59928820162573) (lf 97866467393556) (lf 59928820162573) (lf 59928820162573)) (lf 1135037413527748780)) (node (node (lf 113810124955783) (lf 6863008529720864587792) (lf 113810124955783) (lf 113810124955783)) (node (lf 12886352016) (lf 1004407179635572744) (lf 12886352016) (lf 12886352016)) (node (lf 1008921229322190992) (lf 129754184122416) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 16846250171)) (node (node (lf 2080579607) (lf 810734797835190300) (lf 2080579607) (lf 2080579607)) (node (lf 135802505322663) (lf 122608298688574) (lf 135802505322663) (lf 135802505322663)) (node (lf 1007643) (lf 1062950678135930916) (lf 1007643) (lf 1007643)) (lf 3457321)) (node (node (lf 352291) (lf 6863008537417445982238) (lf 352291) (lf 352291)) (node (lf 34638576148511) (lf 9395732492) (lf 34638576148511) (lf 34638576148511)) (node (lf 7047258181) (lf 8560145030894435418160) (lf 7047258181) (lf 7047258181)) (lf 3490145))) (node (node (node (lf 1006739467) (lf 1008913531800387648) (lf 1006739467) (lf 1006739467)) (node (lf 1062946280693907620) (lf 112162400469046) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130306960629957) (lf 8707655917696434176020) (lf 130306960629957) (lf 130306960629957)) (lf 7315529777)) (node (node (lf 10035389090457605734408) (lf 9298167898639304491024) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 6863008549520194945170) (lf 122605479100436) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9003002018649834406084) (lf 12751192124) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16980385985)) (node (node (lf 1261056275853262868) (lf 11543085084) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1531963) (lf 1062977062656868435) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 828760199111524390) (lf 1810525) (lf 1810525)) (lf 3522871)) (node (node (lf 1026915284114751620) (lf 116558836432926) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 175926223028272) (lf 6494019602851450667020) (lf 175926223028272) (lf 175926223028272)) (node (lf 16040927463) (lf 1098976173398392882) (lf 16040927463) (lf 16040927463)) (lf 3375481))))) (node (node (node (node (node (lf 1138821) (lf 3506553) (lf 1138821) (lf 1138821)) (node (lf 100066766635142) (lf 837768490630152232) (lf 100066766635142) (lf 100066766635142)) (node (lf 12953526449) (lf 9002776796880513089548) (lf 12953526449) (lf 12953526449)) (node (lf 16040911047) (lf 129754720993340) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624254603) (lf 138551552344136) (lf 13624254603) (lf 13624254603)) (node (lf 4228259883) (lf 123157516910646) (lf 4228259883) (lf 4228259883)) (node (lf 8707800064226900869260) (lf 1098979474081218580) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1657384043480219696)) (node (node (lf 114908697059465) (lf 810731499300290584) (lf 114908697059465) (lf 114908697059465)) (node (lf 1482805) (lf 14966669354) (lf 1482805) (lf 1482805)) (node (lf 729159) (lf 15972810812) (lf 729159) (lf 729159)) (lf 16913268928)) (node (node (lf 101715094462613) (lf 918833285130780700) (lf 101715094462613) (lf 101715094462613)) (node (lf 34638576115755) (lf 8559919828922833928200) (lf 34638576115755) (lf 34638576115755)) (node (lf 6241820749) (lf 855775192826740774) (lf 6241820749) (lf 6241820749)) (lf 3277117))) (node (node (node (lf 4630585349) (lf 107212584484888) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 123151745351720) (lf 1400875) (lf 1400875)) (node (lf 1026937276495052932) (lf 8707718963693170966540) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315742763) (lf 1044942872669356092) (lf 7315742763) (lf 7315742763))) (node (node (lf 81000834017453136398098436) (lf 6715299469142098378768) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 7449403407) (lf 113262583201856) (lf 7449403407) (lf 7449403407)) (node (lf 8781650092566125297806) (lf 129753378816036) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 139104664576181)) (node (node (lf 12013707411) (lf 1008889885857480728) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025331) (lf 122606552842276) (lf 134702591025331) (lf 134702591025331)) (node (lf 2023647) (lf 130857722298476) (lf 2023647) (lf 2023647)) (lf 3522833)) (node (node (lf 10671579283) (lf 138546787188764) (lf 10671579283) (lf 10671579283)) (node (lf 35738222026797) (lf 8781388844198808289288) (lf 35738222026797) (lf 35738222026797)) (node (lf 1827023) (lf 101166478753834) (lf 1827023) (lf 1827023)) (lf 3424585))) (node (node (node (lf 2617319431) (lf 10603487262) (lf 2617319431) (lf 2617319431)) (node (lf 59926403964965) (lf 11543314476) (lf 59926403964965) (lf 59926403964965)) (node (lf 99135754527527676485877768) (lf 6493992582353198022670) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 139104127639757) (lf 8781695128555888640080) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 43432789811215) (lf 837748699420753936) (lf 43432789811215) (lf 43432789811215)) (node (lf 35737416605713) (lf 116561923440716) (lf 35737416605713) (lf 35737416605713)) (node (lf 5436448785) (lf 104465013653546) (lf 5436448785) (lf 5436448785)) (lf 1693418338862825560)) (node (node (lf 99516071190661) (lf 954846689523990552) (lf 99516071190661) (lf 99516071190661)) (node (lf 11437512784544503578662) (lf 122607895969840) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 729113) (lf 792723698397610020) (lf 729113) (lf 729113)) (lf 3490077)) (node (node (lf 10551960982613777399822) (lf 1008893184392364062) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 95509714830349899919687724) (lf 8781695088973470040072) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1925351) (lf 1044936280431722544) (lf 1925351) (lf 1925351)) (lf 3539285))) (node (node (node (lf 40134926082057) (lf 837769597188259894) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318390292645) (lf 113261777895476) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939109294114947084) (lf 134150351650836) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 131407344877774)) (node (node (lf 927828394254614662) (lf 8265006115321614434320) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 92487031301390908245950482) (lf 1004399483322499084) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1745107) (lf 127555295051826) (lf 1745107) (lf 1745107)) (lf 14020088513050675216444)) (node (node (lf 10671562903) (lf 10603446300) (lf 10671562903) (lf 10671562903)) (node (lf 9076653869361651826838) (lf 130856850489454) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056413) (lf 8560226089090658467876) (lf 2056413) (lf 2056413)) (lf 3359023)) (node (node (lf 1466531) (lf 8264979101420431556638) (lf 1466531) (lf 1466531)) (node (lf 106115691372703) (lf 129751768203276) (lf 106115691372703) (lf 106115691372703)) (node (lf 6778560549) (lf 8781587024572645507120) (lf 6778560549) (lf 6778560549)) (lf 3285391)))) (node (node (node (node (lf 1138823) (lf 3391869) (lf 1138823) (lf 1138823)) (node (lf 1035927981061849222) (lf 12080021544) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1630403) (lf 8560081960708442816524) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266164902) (lf 1062953978012991550) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476885643) (lf 1135019269370642508) (lf 11476885643) (lf 11476885643)) (node (lf 3288653839) (lf 12482838586) (lf 3288653839) (lf 3288653839)) (node (lf 1695823) (lf 1098959680723976212) (lf 1695823) (lf 1695823)) (lf 16443662515)) (node (node (lf 114910844559501) (lf 1134990677302804504) (lf 114910844559501) (lf 114910844559501)) (node (lf 29140480991253) (lf 1827000) (lf 29140480991253) (lf 29140480991253)) (node (lf 974919) (lf 129755123646526) (lf 974919) (lf 974919)) (lf 3326211)) (node (node (lf 119309428007061) (lf 837769590141796380) (lf 119309428007061) (lf 119309428007061)) (node (lf 94905178124558541550600218) (lf 90169080578056) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6241755165) (lf 8707908129171172032550) (lf 6241755165) (lf 6241755165)) (lf 3408193))) (node (node (node (lf 4630814725) (lf 10201096216) (lf 4630814725) (lf 4630814725)) (node (lf 837764100167843978) (lf 13690830888) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 98531217785703672605851654) (lf 8707908114877520871436) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726059) (lf 1071971067906097212) (lf 15906726059) (lf 15906726059))) (node (node (lf 95117487743109) (lf 83572547584016) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288703017) (lf 927853678659469384) (lf 3288703017) (lf 3288703017)) (node (lf 44535523156041) (lf 96768163708966) (lf 44535523156041) (lf 44535523156041)) (lf 139104664330421)) (node (node (lf 1220629) (lf 94568200896536) (lf 1220629) (lf 1220629)) (node (lf 101716973625493) (lf 1062972118612672548) (lf 101716973625493) (lf 101716973625493)) (node (lf 2023575) (lf 828753601907441700) (lf 2023575) (lf 2023575)) (lf 3277077)) (node (node (lf 12550627467) (lf 1135019264605519900) (lf 12550627467) (lf 12550627467)) (node (lf 33539064504349) (lf 8781397851398063046664) (lf 33539064504349) (lf 33539064504349)) (node (lf 12986944728738600517712) (lf 1044928579018129450) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3391821))) (node (node (node (lf 11208302727) (lf 13086818344) (lf 11208302727) (lf 11208302727)) (node (lf 33538393350181) (lf 116559775957036) (lf 33538393350181) (lf 33538393350181)) (node (lf 13893214411) (lf 7010555459613533536270) (lf 13893214411) (lf 13893214411)) (lf 139104127590573)) (node (node (lf 5301854223) (lf 954842291477217296) (lf 5301854223) (lf 5301854223)) (node (lf 3288670225) (lf 116562057658446) (lf 3288670225) (lf 3288670225)) (node (lf 6510223377) (lf 130853293113386) (lf 6510223377) (lf 6510223377)) (lf 206716105719896)) (node (node (lf 810731505810817156) (lf 112160387203096) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101717107957927) (lf 1004407182319927344) (lf 101717107957927) (lf 101717107957927)) (node (lf 123159866671256) (lf 8707655926492527198244) (lf 123159866671256) (lf 123159866671256)) (lf 3440927)) (node (node (lf 999886538786652302) (lf 8264916051025648255006) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 35738356244535) (lf 6493920523659648335884) (lf 35738356244535) (lf 35738356244535)) (node (lf 1990891) (lf 855780690384879664) (lf 1990891) (lf 1990891)) (lf 3539287))) (node (node (node (lf 84122371432581) (lf 878307492936286266) (lf 84122371432581) (lf 84122371432581)) (node (lf 130303739125925) (lf 138550545711156) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724082829) (lf 738671706776043540) (lf 114912724082829) (lf 114912724082829)) (lf 7449976913)) (node (node (lf 26939175854089) (lf 954842291477479440) (lf 26939175854089) (lf 26939175854089)) (node (lf 133602945179827) (lf 1071979316256817164) (lf 133602945179827) (lf 133602945179827)) (node (lf 1744981) (lf 12752191550) (lf 1744981) (lf 1744981)) (lf 16980599029)) (node (node (lf 12282159251) (lf 4832165916) (lf 12282159251) (lf 12282159251)) (node (lf 106115288719513) (lf 130856849883196) (lf 106115288719513) (lf 106115288719513)) (node (lf 1826971) (lf 765703200144965670) (lf 1826971) (lf 1826971)) (lf 3391797)) (node (node (lf 88255274414894044227608610) (lf 105563719991326) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 105565935550622) (lf 6493992581253686394892) (lf 105565935550622) (lf 105565935550622)) (node (lf 15638241445) (lf 8781713125362212110384) (lf 15638241445) (lf 15638241445)) (lf 3482023)))) (node (node (node (node (lf 1204363) (lf 3506557) (lf 1204363) (lf 1204363)) (node (lf 26940786663433) (lf 1135007169977434152) (lf 26940786663433) (lf 26940786663433)) (node (lf 97926681079912863791333380) (lf 1044936278015803404) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 860201) (lf 1071984267011932264) (lf 860201) (lf 860201))) (node (node (lf 15944059559947) (lf 13826023502) (lf 15944059559947) (lf 15944059559947)) (node (lf 7449485327) (lf 116560715481146) (lf 7449485327) (lf 7449485327)) (node (lf 100949364644900102929465358) (lf 96768029491236) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 7852679253)) (node (node (lf 936845489248256140) (lf 6862900447727854010392) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 64325524299813) (lf 13959323728) (lf 64325524299813) (lf 64325524299813)) (node (lf 1777875) (lf 129755526299716) (lf 1777875) (lf 1777875)) (lf 3178761)) (node (node (lf 972878684850667668) (lf 864793387331960860) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 138001260109995) (lf 9127297032) (lf 138001260109995) (lf 138001260109995)) (node (lf 16980386013) (lf 792726996932493354) (lf 16980386013) (lf 16980386013)) (lf 3522881))) (node (node (node (lf 13221568645) (lf 112163272884252) (lf 13221568645) (lf 13221568645)) (node (lf 1053944578863022218) (lf 1135030259721961512) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1035941177349128326) (lf 90169483231246) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16846250155) (lf 1071986461069115452) (lf 16846250155) (lf 16846250155))) (node (node (lf 774698310208405636) (lf 9663905808) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4362477609) (lf 1008919572671742024) (lf 4362477609) (lf 4362477609)) (node (lf 44535523123217) (lf 104464745218086) (lf 44535523123217) (lf 44535523123217)) (lf 1135041812513849524)) (node (node (lf 46732801155093) (lf 98966247473176) (lf 46732801155093) (lf 46732801155093)) (node (lf 828761849185206420) (lf 1004400584578973734) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 5973385289) (lf 8781397866791225835556) (lf 5973385289) (lf 5973385289)) (lf 3424537)) (node (node (lf 10478164980977407000588) (lf 1135023662652096540) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 35738221977645) (lf 8560081958509419560968) (lf 35738221977645) (lf 35738221977645)) (node (lf 15101272273) (lf 8560145027595900534826) (lf 15101272273) (lf 15101272273)) (lf 3440975))) (node (node (node (lf 13355835527) (lf 1135014320024813612) (lf 13355835527) (lf 13355835527)) (node (lf 59927477755949) (lf 9297978767246163886132) (lf 59927477755949) (lf 59927477755949)) (node (lf 8634004080183119200394) (lf 91269397528596) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1067481769849749676)) (node (node (lf 113809185431687) (lf 94567664025616) (lf 113809185431687) (lf 113809185431687)) (node (lf 12886352044) (lf 138552693194836) (lf 12886352044) (lf 12886352044)) (node (lf 123709085556881) (lf 104465416306736) (lf 123709085556881) (lf 123709085556881)) (lf 16980599019)) (node (node (lf 954862087250813060) (lf 123155503644696) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 135802102669479) (lf 122607895986226) (lf 135802102669479) (lf 135802102669479)) (node (lf 680011) (lf 9002812838871671652388) (lf 680011) (lf 680011)) (lf 3227941)) (node (node (lf 8191210140077751713934) (lf 8264952079822667284510) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738356211743) (lf 93467883945996) (lf 35738356211743) (lf 35738356211743)) (node (lf 1990819) (lf 1062946276330930224) (lf 1990819) (lf 1990819)) (lf 3408225))) (node (node (node (lf 83572078723204) (lf 107215269199936) (lf 83572078723204) (lf 83572078723204)) (node (lf 130304007577741) (lf 1135007169977581622) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323589) (lf 765693304540315668) (lf 130306155323589) (lf 130306155323589)) (lf 7449747505)) (node (node (lf 44533509398537) (lf 9298086833846011674640) (lf 44533509398537) (lf 44533509398537)) (node (lf 102816619585683) (lf 1004407180038225934) (lf 102816619585683) (lf 102816619585683)) (node (lf 102762974726248130400632852) (lf 15839199340) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16980549853)) (node (node (lf 1253401) (lf 138546786926620) (lf 1253401) (lf 1253401)) (node (lf 101717040857240) (lf 1044957721847988286) (lf 101717040857240) (lf 101717040857240)) (node (lf 1663131) (lf 7010555472807673069606) (lf 1663131) (lf 1663131)) (lf 3408183)) (node (node (lf 125906229502117) (lf 9298086841542593069086) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441187619047702576) (lf 6494001588452941152268) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16443547845) (lf 1062950679075455026) (lf 16443547845) (lf 16443547845)) (lf 3309941)))) (node (node (node (node (lf 1597587) (lf 878307490117713936) (lf 1597587) (lf 1597587)) (node (lf 57727649128485) (lf 12482723880) (lf 57727649128485) (lf 57727649128485)) (node (lf 125908377182341) (lf 936825693676208140) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638249700) (lf 882809985133166652) (lf 15638249700) (lf 15638249700))) (node (node (lf 42334217707533) (lf 15033720928) (lf 42334217707533) (lf 42334217707533)) (node (lf 7449600043) (lf 918839882200711232) (lf 7449600043) (lf 7449600043)) (node (lf 113813078204559) (lf 104464611000356) (lf 113813078204559) (lf 113813078204559)) (lf 7852433461)) (node (node (lf 3422724115) (lf 819738698689347608) (lf 3422724115) (lf 3422724115)) (node (lf 93091568025196665124454420) (lf 15973736558) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1777815) (lf 130855843250256) (lf 1777815) (lf 1777815)) (lf 3375377)) (node (node (lf 1269787) (lf 1008911876090232860) (lf 1269787) (lf 1269787)) (node (lf 1126004372998013082) (lf 129751499767816) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 794719) (lf 8707655929791062081578) (lf 794719) (lf 794719)) (lf 3342661))) (node (node (node (lf 11074183301) (lf 138551552344092) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131661) (lf 7822239236948668891180) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729259970569) (lf 9529950222) (lf 57729259970569) (lf 57729259970569)) (node (lf 8389500973) (lf 8781587032269226901566) (lf 8389500973) (lf 8389500973))) (node (node (lf 918828891447050372) (lf 8264852992934283558928) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 532529) (lf 15033172040) (lf 532529) (lf 532529)) (node (lf 5436448841) (lf 96768432144426) (lf 5436448841) (lf 5436448841)) (lf 974903)) (node (node (lf 83418980840616371454885892) (lf 100065759117336) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1098979476296204436) (lf 1044957720237375526) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 794713) (lf 8560054952304818077732) (lf 794713) (lf 794713)) (lf 3375389)) (node (node (lf 10478164998020038557708) (lf 810734797835272222) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 33538661785629) (lf 1062950676256882696) (lf 33538661785629) (lf 33538661785629)) (node (lf 1925349) (lf 9003056036550084984874) (lf 1925349) (lf 1925349)) (lf 3391829))) (node (node (node (lf 1122313) (lf 1008905283517022260) (lf 1122313) (lf 1122313)) (node (lf 59926403915789) (lf 102266661453876) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 12349243412) (lf 59928551661581) (lf 59928551661581)) (lf 1957999)) (node (node (lf 711647915559436422) (lf 8264961079325340647440) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1466419) (lf 1044957718224109576) (lf 1466419) (lf 1466419)) (node (lf 123159329751184) (lf 130853695766576) (lf 123159329751184) (lf 123159329751184)) (lf 2072701)) (node (node (lf 1677910023) (lf 819741997224149020) (lf 1677910023) (lf 1677910023)) (node (lf 7010591510958326464662) (lf 122609506648144) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608356753915930) (lf 1098979475154960420) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3375405)) (node (node (lf 417827) (lf 8264961087021922041886) (lf 417827) (lf 417827)) (node (lf 4228341791) (lf 104463000387596) (lf 4228341791) (lf 4228341791)) (node (lf 7315693637) (lf 8781505959779352690736) (lf 7315693637) (lf 7315693637)) (lf 3514795))) (node (node (node (lf 2885804043) (lf 1135014321366990912) (lf 2885804043) (lf 2885804043)) (node (lf 1062946280693907596) (lf 9298086854736732602422) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 130305886822541) (lf 9002803822876323872788) (lf 130305886822541) (lf 130305886822541)) (lf 7047094321)) (node (node (lf 79724190736521) (lf 123154966773776) (lf 79724190736521) (lf 79724190736521)) (node (lf 8929061901273753084066) (lf 14161313828) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8117540287063797563540) (lf 13153894460) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 2064608)) (node (node (lf 10330573011789929414664) (lf 819754091852234780) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 34638710399027) (lf 1062977069569114216) (lf 34638710399027) (lf 34638710399027)) (node (lf 6510321749) (lf 101166210318374) (lf 6510321749) (lf 6510321749)) (lf 3359035)) (node (node (lf 1026919682161262724) (lf 9298167906335885885470) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 175926223011888) (lf 765688906493804556) (lf 175926223011888) (lf 175926223011888)) (node (lf 16577798375) (lf 8560145031993947045938) (lf 16577798375) (lf 16577798375)) (lf 3408249))))))
set_option maxRecDepth 524288 in
private def p29089 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3efe0d183af026606e27dec52d0a560d8a7ddc59b0df53ee604e81b69f6f113c2bd4fb5828600827d9c63b0df53ec61dc8f3c9f5f05f47d6cee50d953eae40788111f0d3ea609d858b0d3e3bfa1b0c8110ffd0d7e1af852f06c13e9e3a387df102d3e962c5813502ba3c0a7d1c6d30d363e861d886e69ecf3d9c3634f9f82d63e762a581969f37159c2b4839c9f33138c7cbc69909ed3c662d48f1887570eac1fc4f958b22151c34c8f2a9f27071477983fc9f2312740714f8f87520f441fc4f218ad215847904f8d9cf61ffa7c5c06f00da00827c4c36f0336065c0198f609dfb167c29f85831df91dd640d87749f0f1ffc3654df585c237d275ecebd0ee91f26216881b0f921452280c54b0a013e161848c9a8f2f1e643cb47b98fde1ee27c1c1350d323c0a7c0c06303013dfe3c88f7d85a20ffa7bdc13502f93de60d085a30a7e16142d887d510361d2c72cc3e11cb13dde04e8be69cc71afc7314f758a7e16142d84f7387520f3c1fc4f71829614027b7c5431edb185436745ad8a7a13242d64f6b810e00827b4c669163d3d9e28784469ecb04cc1e181b89ec717bc0fd4f5b8b523d6a7b0c5a907ce3d8402581d49ec316a41f38f231dda069c0104f5f8a7a132c2d74f5d8a4e14bc7adc3e51cc93d662c28f169eaf05040104ed389ce3b4a7aacf1702ba1f840e287558f321d527a9c59509ae16e27a8c8030ef13d3e2c285411e2e05f47a6c7d91e97200c39b4ef59dea07123f9c7fb0fe53c96792874a9e9300e40a78017017d3d1e1508dd89e8b139c2cc85009e87139c2804f418f2a1d4c0e34f3f8896122a79ec2bf07fd3cee27384fc9e731f7c3ee4f37824e0bf279ac1a3075206e2799c1b91e631d0439a4ef18342057477881c480f739ac0be407980f2001403d4f2f8b4603140e44f2d857e0ff2795c1351dff138c77f4f2985d60e62793c2eb07393c9640d87d49e4716a41f38f2182e6074278fc1a901a2073a781c53b09c63c0a3bec7990ef93c760b2816900413c6e17583629e330fa40b98e649e2f15042d84f15857e0fea789c811101d3c462d183d3034a0712787c8130f8213da786c7d71cb53c2e04e863d17cd3c2622487bf8f7e20443d247c190061f02783c4e30a6a13dc782ce7d1cb53c0e27b817d1e031efc40887349dff13dc3e088030e8606e277ec6e70b621eee3dd880e9df705ac0cb47538fbe1d4a3a0c8110e813be63ee87df100d3bde1eb8e5f1deb0fe4779c74b10361e32778c1b90e96206c39f4eef82ce399232ec5a50cb93bb60d481d083e300bc0f84eeb8c1a182c2984ee98c6a1992106c1e30c1a0832773c039017d3b964038ee38fbe1cea770c085016d3b7e2f4861e9dbb040405b47f78c5e021413882348183023c2bd40bd817a001c06047578fee1d5a76dc62f04613b560f38ed49db317dc35a46298c520a0276bc6031d651e1e06f80530a611d663ac83c70fce1e1a76ac127065a3a82769c5930a013b4604582329d9f18943224ecd8af6021c23980be9d97079c193868f06013b262f48eac9d8f17042e786569d8b02fc23a84810af53b0e2e485c10c3d106620584f1083107be0ec85e5062e07ba3fcc04109f60552106c05b041918ce02086328e231c443fc4ec18c52195275fc1af035a008275ec81b0ff93aee2e786648e131c240014eb9835a0e7275bc5f50ca91fde3fd878488fb18dc2bd447188fa11c42bd476990161da239ec1810e2b1c5439e470d8d4604fc38687f6885310342144eb580b614c23fac7e70fe93ace02a820a9d63081c104800f0b8e08da3f2c7110fc93abe0f080430bf607fa756c5fd0c3d3aae329862b8c5618b42bd4ea98bb2008410285d900421b0c0ba83669d4f1a3c35a448d83c23a940fe85bd0b7e1232752c005000e082c2e382329d4718bc11947d3881a010c2fd84248e63103402185fb084d1c363868730891b082c0078232890f12342b284868e3b1f4c38e4ea18d1e0c0a74fc1e1008617ec0fe4e9d8ff61d5a74dc639012208d274cc635046519762c985490b71196632c85bf0cb93a5e38f80e590361d2a071c0e3001e0392479c68f06561ae2476c8ed099a12fc47948ed9d2e23cc25888ec9d2f131c25d8aae991712fc30a8e4491e723cc25a88ea98e3322c63883191ac1322e18b831b19153a5634785eb0d653a4e045862f046d3a461fe8e8f9002200c3c84e8d8c2a185c4e14e8b900a188e3f787a88c43188c2de86209d13169427385490a612e9610c821117493a1e2d284d1089e12920edc1db03b207746954e858c6e08ca741ce830cfe19f470a4e839b8e19e46e44e8187421b7636e86db0bb139fe0d480208c67103427d85f7085118c631986310af539f63eb8e7b90221efa73cc58b09ea39de0db8e758f82200c3a14e738b0a06dc2d78e718e821eee40887d68e271c4c3dd4e6f8db21bea335c635046d19a633585c70cd139b60c08e6b8e96206c399439b8a621b0c2ec419d8c7215ea0c9c19d0a3e064a1ccc39b0af20e62734c16d034e075a326c5eb0c390e961d283f88c8f191c32685d89cbf168c0d08e5e9ccf192432785d89ccb06ac0e84e6385c20d22730c5470d95397e1eb8e589cbb19cc3378e309cb7167c29a857f0b6139660b181c49caf167c26785410b6939562a085ac810f020c043857a9ca7049c1804e5183b207c2727c0390171) (ReplayFast.packedGroup 6 0x3c7a405c1731ec1200e2cf8f4e9003168c77847fb8b163caa3f7c4e31cf11f9e2cf8e728fc715fc78347df8b223d923e8c3191eb11f3e2cf8f5e83e3179c0f847cd8b3e3dd23e5c1e51d611ec60f28eda8f33085c5d245b583ca3a920e3c5a3038d0b9e2cf85b483bf077c17342e583be0b92174c1df05d10b8e0ef82e2882f102c20b41f383b207ca24ac5a1092913de27184f689e7138c27945b38b3e16ca0e5c5a30395070e2d181c28393168c0e444998b421262249c5a10925125e2d0849683db07640f647838f321e0a3b9c7990ee51ca63ef87288e8f1f7c3a347ab8fbe1eaa385c7fb0e151ebe3f787b08ec71fbc3b147258fde1c923aec7ef0eb91cae401872a8f43200c400470f90221c3a3c5c8110f5d1dbe408876e8ec320443b0455f9036157a090c81b02411dfe40d877e8ecf206c3b3442f8f1610ba3cfc78b0f3d1cbe3f3872e8b77202c2dd470990161c222ddc7e30b75157e3e8855e8a2b1f3c28a472b8f961452394c7cd0a2910be3d0842e82431ca4090470f8e560482001c70f00051c2e38580028b5b167c2d6507782c607162d181c48b5f167c2d75075872608c42e7822f20e7005c1814129864e1a3c0948351060141c60b381d0a0df1afc7304f538b4a3d4a776c5a91dd93cde0f38f369da307947684eb383c63aca749c1e51d2523ce2fc88f29d43079c7504e8583ca3a12335c1e50cd508060f0820083ff07840ff4421881a1082213c40d084d1a4e2758692825b13b409641fb83c207ea0fec1e103f907e60f081f8841f078c107422f83ca08ba2dcc5a50b71082e0f1820a8413078c104420783c6081a282c4e70a0913fe27384fe8a07139c28144578822115a211c40d084510962068424894b169c2524437881e10da11bc1e5046d08c60f28230846b079411a423383ca08ca253c5a7094d128e2d384a28953169c25444ab8b4e12aa181c1e706050c160f383048603079c18042fd83ce0bf217fc1e705fd394e0f38e5283ab16a40ea41cf8b52073a732c5a91cc907462d481d083a716a40e94fc187d23f023fbc1e50fed3b5e0f18ed69d37079474d448d84ce1232734c5a91cd141b60b28194a0730aec81c41d78b52075a835c1c30ab61252834c1611cab15042cf81811e9a395239ec5410e7a396a833c44f09111cf639e87e0a0cb00c403850578bd61acc2e4861ea03305841a64ffd826e4062222c61b08893d6618d8d589e3f065c0cd81431f153c5e2d48f1e8f531a843d44f0f8b22068c1da81b88fd71a847fe47a78fd61e9a3eec8170f671f7c3d947a989c616441e187a88f7f1f1440b47a98dce04ec787473b8f7e110239bc59f1e2e1f743ec87df1006201c39b903089fb167c7ac444589ce019c2a390570a26143c0c087390e761fbc3ef87a9100e111436884130d2a13f2831c7ef0a1e1ea422350619f1a1b3282fc0d101aa00827cbc5470b223e5a818c54700ce186c818474b90361d2c72c4ffd8b220f0c7fe45b18b3e16c282ec1a11cb1416e35f86caa0b30ed43698efca0af139c2a3861b20ae1b3c2888805100e1fbc3ef87a90e7611140bc8413025e13fa82bc54700ce186c82ac18120a73b9436750518b2a13442414eef8b4a3bba827c7ff0d8d41361b6814b1f3d412e2d1815d038941262c581351e69411e26486849ec707847b150458c2e4052821c12f1e8541062859014a07f1b5c36a85d8a07b134c241503b8ad215e437d5039840635ca81bc8030f4d40d67a68178a06740341fa47498f321d22818d01303011dae3fd876aa05f3be4367502d8576371a79fc681092618ec79f502b8882143c36750298d7e1b3a813c2b9204b080c6574f718a963dc2811c0b1004113d627184f4a04302740dd501f859a0f6480a501d877204cc7f0cfe107fd406e099858b20331a7c78150178b1604d4781500ba01629127c9c5a31f2540562d183fd0f1a1e4440d88030e9620040e290138a261b3a808c62119b5402e5028617059a1884805500f87720ffc0dc900d8e821e3a805c2d719b51de63a788030ef23f2a804cc7b181e06cc6ea50078f4e200c3915005885a111a801c4ad0cb93ee62c78fb8a0031a1c40087eb90061faa7ffc7fd0d9d3bfe2c58efe9ffb04ec77f4ffb882a11027fcc03f02a13fb619c8fed06753d562c281a10b463d527b8c6af1ee13a660f28e989fef05740be450189ce166c2804ff5826605f27f9c06103013fc609781b89fdf138c09784f69fdb00fc0fe4feb832606540b583729cb3168c72c4fe98a5a06525d7c09d17b11f163ef87c48e4f1e643934ba7978e2e9c10a8bae8f6b206c3da4fe78bfa198a7f2c6d91e4d3a8e01880b68307079475141798306142c0bc4fe38aba154c0dc4fe182fa3f7e7a587909fbb142c284834c9fb7138c29c813b0d3e162c27b4fd987aa0fd27ebc59f1eea1f743ef87951f991fb63f787ec9fab167c29f8f750d7e1f743ef88071fa7185c3674f7b8a763dea7b8c4e70b363dc27e7c1670b52073c0cd819701a23f3a7e8c5a9039e32bc02a82069f9f05047c54fcd856e0ffa7e5c20306993f2615b83fc9deb04d40dc480f8b463bd21b0c361101d3c461e9815d07f23bcc7884f418b460af40628f4107f53f1e2c881331eca3cc40be4faf8a8e3eba7e2c5470b22138c09a869909ee3f0e7c686ca9f2f138c09a8f969f8316a40b981ab03ad)) (q (ReplayFast.packedGroup 6 0x1b2c1b086eca37b057404b407b87c201ea04cc6510915000e04c8002a37704cc1d78c60863b3f6c09d83af05c20c728dcc161012d46de01880b8892f113424b509f8a72427a8d1c13b191d398e73191a321b9467e09b919ea36b1b641ce51b3818a0b0407c51b1835a0c02844c16102ba274a348c691060141e60b8908888c312fc226907908c101ee09a853b034201ea4afc16102ba257a8d7c6bf132946b63308acea227444c36747c98b421f227e1c6991f8546ae30a8a62a0c314e483084f6a353068482551a78c7a1b4c3744fc39f8613ca731c1631cc5469622b857aa3471d4c3bd50bd819e42f40e551a198c20c2462a4efd8d361b4c1d88efc9cc70f747314fab8b063eaa8cfc5891e0501ee0b1807b20ed467631e844d0fe11dc607384d501bd0c763b8831c9b470b846d1519b84f63a4e74982829b470f6c1148da2a3331afc5444fab8d363eaa8cbd197233646646cb825b17f9466e11d8251049e2ffa8ccc243048a30228cbd1971a8e2fbc1248d38a32f465c5f682551a79465e11f823d17e136866ed8c13049236828cac03f232717e4100519187c20f6c4f451718a7e45c28b9c15d00f6412a72ac0631ca945c629c854712a5180630085ff0a611d5e25f8f0887971d5c1e54ceb99d645c41869172a31f16a41f8518d8d7e23828bac16102f933ae684917519d5462e2018cfca3131a7c2c390d2a30f105427a51858c2a40a28c1c6bf150546063658ef90b5d45fe35f893ea2fb1afc543517b8a8e1e847a586cf0a2605f28bcc39d1d0a0e628bbc007046545d61848caaa2e70c5c64c517199c60c4464e516f84e2060a8b6c22d0bb145ae0b08fae8ee31f143b84a578d32295a7d5cfab1f4545a635f8fc4a2cf2f245c480f11875459626785b2a2c7161429f910ca2c30f8c1758f9a9e5f058c797515f9cfa3f6a786c06102f1055e3a08f0c82a7055c0048152a2bb131404e87e6a2b704d440151598d321b2a04bc1331005000e04e8097082e1e7c0015157807602da8aac08b00413e1e09a8f868e971d2c3ea4eb78c5e3ada8a9ce7109f942f685e8498a2a31e84837514f810a08ca8a6c4110af5452e2fc86b2a293033c0e1514780ca03ea8a2c7e122871c9c07d51418afe16ba89fcf251cb544f616080c501f544ee03186151dc93cbe1f08f2ea2730f740d287d501ca41da89bc639012208ca78dc51f0a3a0f8c78d513587be071a7f2c1ab1fc93fe61758fe506760ce40928ff8a26700ec100442f885e000a7d0c6d31f4144c6030912fa206201c7718180a1b7031c86d8496a25b031c0e1512b834a0f7c825506980c241a2894c79f0eb5449e2f98424a24b1afc36651238352036c0e751218cb2341288fc1a10389447621b8530a23741842795119813a10545f051178d6e4456350813b0786323a889c729100d437e86f81c2a22303140e3510f8bd619343c1c5c90d690e361c6878310311d563aa8808a21b39c42d8510b8d1a1ad2884c16900e9441e67d8317193544160b5819aa207185c3684fe38e823c4c7f14f618b323d1427f869508263d82880c55908cd43fe0d081b8a1fb14bc0cb50fb8aee122287cc5f7084d43de2168f4ea1eb035c010508da11a13da879c4270be61222878c61b205143be86386faa1db3c942d750eb84060892874c2f90d25439e22784aa8d7710b435d50e58bf610a274ac3371d2a0cfa871c52f033543860b3819aa1bf144424a50dd87ba069483b50db8ab6070a86cc4130d2a3cea86bc1611ef543562ba86fa9e1310542c38f0909e9434e7e184f6a1a300f421250cf8d22394a865c7bf0dc5206e21680c72196206a866cf0109ed432e81b8446a193104c09784fea143151434a85050826110e8508442a18f15d424550c588ce1ebc3a250c3809601ca860c073217f00440a750bd8f721d4285dd03f0af53fbe34a8feea17305f485bc5130d9542d6241803d084d42ce2c787410f1606dc858c55b08c542be01c80b6a13f3f6c34f8fc285df1b0417786929dcb427c7729028a15b06ac0eb50ab806601ca854c017029d429e0188484a14b172435950a381163a6240dc74f0f6e206a850c5110301410e34a9042a13f05840c0509d885a125284dc03708453d9e30a8f66a1330b0407d50978be21952739c4510af505d60ba8e72a12b05740d081c2a12703943ea85b0a12339f4279508f8b0a16c40d087d501ca070a846ce7b0fae16c2230c41509ea11843d787c2a10315fc34f9080a11739ec3eb85ae8e77161c20a873b09e91fc624986810e271c4c3f8508982da00827f1cfe30dcd421e31e8682887739ec395843b09e942162fb84249f1b3e342795083889e128a35dc66109311ade35d85c10d6d3e1e29d86990b1213dc7818e7b0a263e1a840c5af1cfa13da83fc16d025941f628287d3067d41ee2f68424a0f319b424950139e961e842a390131ef541ae2c886d3076a1b9a780cf0102f540ae04280be9ec33d843634f5f8c2a11227acc7a11eb23d7c20986950a091cb6384872c9eeb010c2fd82009ecb3be41734f618a1e11027afc6150da13d6681b87a10c2a40aa7a7c44d09253cfe175835e9e573cec7a1814d08493c7e02084249e0f18ec24444218bda1082778c04b00a2129276dc033006e13fa758c1751d4b01442984e798c7a3472739c16f00412e962d08f3e9037168483548118a96) (ReplayFast.packedGroup 6 0xd40fe45278a4e097c12d8b6c8ed70bac1f7471d964a2b6c1108b628e07171c32b4527964e098459742f387e649d2171c6031dbd0a565a38b3904222c92143c04f041d00a658f85a900520b8c58782950412081c1438603009e0bcc56e42958f122c3c19182e300522c7c2d482f30ade15b41ce8295167a0864148828516ee2dec7f38b40852b16a4146919116762cdc1bf8a72850f0a54312828685e7100c1f742e3a50a00a458f82b70e06149c1a0878903ee07d40f0925f04720c1c2d48b590e3a0fb4932928306fa08ac11683c70f0a1dac171820525020bcc3538aac85c7082c2e58021023a0b8c5ab471d9e4e19145ae47038a4e1e242b7856d06460d4c1ce871c8a4f1c0c293852906ce0d9494192648e071e242b685270b4a14a42b0832306620da4381926495bf057482a4789963e00a41568b2d0f120dac93a478980522b7c58f4029805249d238ecb150c8b16a493b927d24e500a62d380291ed118963048208805300a458585a70b520b4c20080e315e20aa458a445d8e3a1e22014cb0b0b4e19a45b3928715e20c1c92f802905422c1a014c5a70cd20b4c11c826704d609a45b38b010b4e16945b28ae90c4a178401481f30eb61f94322845908ba13745af52878b4e16a407182d3161549b6293852924d91a4e02a820685e715b429385a905de1a4c17983f0a50b0dac5874add95ba088c5bb5273a4ee2a2a92fc6df24e53c9e2b7856d1e4d2d4e0198074967f180c9404b2da4be2c945a38211043a2ce45968ada9607013c1054adf9602084410f821d160608241038603009e2b7a59ac04f040d2cb6027860304152c8659a8b2d1642087c59f4b2d843208445964b3596462d4c10a8b34963f169c3348b1f0b4e19845194b4393920f8450c4af995f20f7c50f4af98b522722579caf915e60aa45a14af9853e0a7457c52838b520e4c1f6470384de1bec3815281841600542ec527f840a0d9293ec3df13dd49ee0278609041549e62d385a9020a038a93bc5a907b20f444f452758b4a1c12939c5a50dfd49962d4926507dd49c636f86fea4df0db40cd5265a4ca0fb27f3c5a70c6a3f9a936c36b06cd49ae045866aa4d306842c281b6a4cb15bc2b69264a4cf14fc17351418a6a4502932c2eb0741498e2d38668a4c3182475942878b4e16a4143829316862be4045805501cd497e5b18b47043e2c921a3c61720590d161a3851306894976317826b1da139460148e50a4b715347a95259885a12cc24a52578a9a065a92ac68f0601480601880ff24012abe2618aae956312c425a8ab0955f12e42648aae830b128c255810709c10136026818519cd42ee2ce90baa4a7197c25552518bda00dc213524f89ee39d47dc4089824a0224010524d8a0e14442d78f250389492e0b983e703a91b3635f861b0d9949262a5806f02920652923cc091a8e097c6eb4e13846208dc04282829b8b384c6e2867b1c21491631785f504de195a693cd2719be19ec691524384da00ec05f52418b0216144d8523f846e09ea91ecd5b24332ef41098d8297531fb43ed4ba38c2e25ba5d0cba3043e08641118ba097472e8c110821517512e8e90c8ba2a47736746d78d61047637526cecd9d047a093c69f4d9d9a9a090c6ce5239a472358461082511ba948e691c8c0f049e2fca91cc25b04aa353291bc6171409339e019807699633264658821519cd34f691b8d3d17fe091c5f84d3d849a34f291bcc231ac609146d85235a46a092412d8d40a46b30141218bf4a467001c00b8150a46300140088150a45f085410c8d46984f006c00680be9837080c5024c01983630046dc8249184d300612582611801306e7118dad049a306a442c615110948b62fa81fc9b6f36dc1c3837f1b5d36de71083851b6d48ae39387e0a453027407e52278b0a485a912c5f903f534f612f8d3ca44700ec0fc5221a1da070a90fc087215d48763a081b49ce339c40dd521b8c6a08c290cc21b1a59485e29f8617205e16c28a9d1531f7d48561018cb2a4270b140f58c96a423005c0aa520f810e474405b520d9e7605527d4c5391f51482e34f9060a41317d40fd5207807205520dfc58f014206f20dac1b50aaa06fa2ffc5ff0d8922a626784c3115148162c084c30b5d036e06e80db0041480e01e9201810202e28ffc40719a947f604280b8a3f700fc28251f9807e010c27f51f78b96174433351f5a05e16ba8f9c5bf0ccd47c61f08cd6a0871e847a590429ecb14fc2648f651ed947be1e281ba8aaf1d443dc874f0b46031c216872b0aae12528f6c54702f944ee2a3913aa087151c821906ea3d71e847b75043a08605f28f1c5490b2647843478e5323c547a62f886b4a3bf3cec8ef8f42a3cf3cc478751e59a0619d468351e38d6a17dc27f51e19e863cec09391df8082053a8eec5670ad20e7a8edceeb041d476622a8020a3af131c04e8c0ca3ab0a3c65e51d38b8e18728e8c039007a13fa8c2c5472309417e8e1905ea19f0e7c8678398a0bf417c73fd1c303aa074c0b88e7ea39f020407051cd8596337272ac4cb1ca9472e2a085b085ff170417f51c98aea120a8e3c1ab03a544fe89f9076a2b705748ad51c58866035c25251a18b9e1ae262ecc5d23420c3c1858c9c98bb317467183151931470e0d3816d03a142362bf908ca25344a420b507f834e41fa8e0c3e503a546fe0b68f5a86c3))) (q (q (ReplayFast.packedGroup 6 0xf74543507d8d5e41f2965c40519dd4b2630a8abca58f0184772c6171dc94b160938325060144c62a3815d22614b0e51a82cf11f54b06093839c9f3314e47cc52bf893615ea95ec5f503fd4aee31786528bd317a430e92b98b8e194a95bc51d0a3e0d8a95ac15d1f5d4ace26a8456a56316fc2e786b4a55f4a8c8f452ad8d7e2862955c5bf0b9e1aca954c5f904e62c7a5dfce151aba08845df4e1b9b92385433a8e1aa5334a8c94c52a78a3215ea952c5f10be61412951c5c10b9e194a950c2c119a50d861e0854306c13d360b192791e9a47b2100c5f5040143d60b18fae81a7034c87a529f84560e7a94ec5f903fd4a6e1ef8a9aa2a3454440952998be21aca94bc6bf0f423d4483783490d2a0b7c19d52959e963fca949c61b0b0e10547c6529187e2102225ec53f0b021a7c25e528f83ea0a0a946c0c5056603e2945c53f0b621f643d08f4b21710e463bf822907214a26018840906ce042c848c04f00e912f625e8415212216ba943c5f90d694a1627084a6a34316fc8d052838d3e13da940c229071d49e62c091caa4ef3b6c0ca4793857e0f4433083f70d0a1fb43c9526f8d32469a8c4c69f234d232630a8617119141068c4851324dd292e2638661092e1c4c52544978cc2125a800c005000e037a721c1a507a641047214e4ba0021b3a721c1a507a63e4a648ce4b192213c472152738dd244062a99100a4df161c7fe526d8d8610c474452658d3618f43724e238a8e1b3a56fc54715bd38066778ced0702330a6dcc6bf14e936966d28db91c020e147114da5a4ca36c41bf8da4a4cb0e1c1c08dfaa4bf08d42df8200a4b3103c2748530a48702a40578020a0db152c0a1906c9f1b14e47c6522d85e204b2609c5170a4a06525e7cc1309e22f3a096c165025943f628e90fc9c4b05a402e4e1f9ba2376c2788c789913322470f84f11c493fa628d8fe89077012c0188074907320e441d8020974718545d146c982d649ba284c6c90a121b428ecc4bf0c2a3c228d3c5870a72185420a8f8d9f1a1b42583c539160d467e19f83370d1e0c123f8c63d0c2a12fc226842d0fe146262a38137231146560ea81d30a3e15a42dc516f8a3616e2881cf430ff61a5420986d11d16110287fc4d50b72146c28f84a50aee073a865c587230d248e30b86151245421e0f19280967f078c59f4e838d7e485a6e2ce831b894206350919ea0ab16348d350218b1e40827fac1611fe93fce2a38ff28eaf14dc3ab50518a8e440a7b6c53d1ed93b962a38ee49fcf14fc8404f098a6e3c2239dc5370e753d061ec8f40956312e4558416d82da073a7f2c54720511c3e2c290fe89cb1394387412189ca04821c5c5f707153e0e04292429ed300d40fc4f1b811608ba76bc36b1e3507c61f48fe483b307640f84d9182ce3d6a3fdc5490ff535ee19a91949a6f16447c147eb86de05ac92b47a98a721ea2254c4a9094e10cc8ec44b38b5a13243ed87ed0d0d124e259842d09251ea63f5855d0f5134d60d585a90db216742bd4bc78356073a5d6c06321312e9e0b3819b1e2e3e2a5d0c44d24b12dee25584d896e708cc1cf4b6d9c3a381c18b8d5c90af215442b8641111d2dae2e585c30c3d215631e863f10a92da6206841120a12d9e2a485931e752d1e20885d1081e172c26a8b46963b2c745d3821b044234da5b2c40d0baa170c2a584ff1e76052c35a4b638f7e1b92583c699160d2d567228de30ce2391a5a3c665094514a6294819a966319942554b2f80be044a58ecbc71b22084c6b5479997422c743cc8d35043a2eb2593c1e91a7a097491a4b239c2609f258ecba1176e35341098d7a96270ebc0d181b8961740cc82447a78f4e1a1a22ac0d308aa1292230c42d0b1e151420a813509ea1cec3de87b508c12c1e2c490cb09ed292e26390868ff7164c27f438b89f6109a1c4c38b0aba0e22376c53b0ff51b9637285530dd9273e2d385a50b52273c0678a4a95fb0f747aa4af98b663c940e3434b8a8e1afc0b090290ffa1dd41a54af7867e17c419b868f0d652bce5938af3049e09745aa4af39646095c597471d96522da41278b4e85e700a41798a450e3a2c2c5898ae3047a095c5838b5916392bc657e8b7309e22daa571cb0b16260954571471d8052169c2b7856d15e22bdc1e6839f0c8a2cf41b5926d0e3a19a4579471da4f22be45988eb31dae16f40fe871c967b16a45b3919107be29ca598c5a70b522c3e002800701cd2bde5878b1515e210049324af180522d945a3925d0c5e498c11882331e4e003c5788af716f60a9c1038b3c95df2bbc12d8b3095e32d1c5b28b6d005218bc1198007245a02145784b4796ca00a45898b15163a2db45b1826115c6021401d8b4704652db601485a913a200a41ef83e114863c9c5204b678b5246444f14aed87be2742575c32907392b961178231000e2d1a293c52715d62b9412e8aec96cb101493a4b6396262c7412e8b0096bf08cc1d04b5d83ce07941d04b59810a45ba5a5cb0b1626093c58042d582160b5259cc5c704652c9e5b68b4b04a62c9a592cb3916c608545924b57807648b25a3c5bf03f92cee59d8b00968302141174b3b961608ec5834b378bde2c7e01d81fc95e32b8c580825b16252b9e301820885d31a241744add95ba2b9c575824f15c92b7656e8b2304aa2c9a574c00f04652b76128825b16952b6e0d2904a8f13) (ReplayFast.packedGroup 6 0x4d430a862118c648c46738b9d00ce288a27bc13509ed406e0ae901aa753002c00e814e88431b444a286d1154a4e5438293a90da22a845548415097e1854210846109aa2a9a829c5470c2e414c7bd53a9a74e1c1436887010a92165c2228a22a74f1b4455053a5810e02fa9d1c3b326ad4e863e98504a6db0ad49b6539f8afe04dc34f928aa73b13242618a9ea73717cc21453958da22682973c2c525cd4cbe1238cc4a02b150c1ec8615057e40521c5c04107153bfe26485430b363d6272fc4c905cd2c6628d84a492170a4468846d19216185458c86d1255a242c99785430d9e1ff40728e5f14311b464858615121618849978b19272a1c0467a836d0e0a165c92d854d0b7212b426a81a1141e28bc5198eff0772163c21686d114694e6635f8e5f0eaa3dba823c615208d421627f90851e854cbe58c8978a03f16ac3824b1996320684485861b0a86407a58cc90b0c42186c9ca870116321c142cb925b0a9a16e425684d52732150c2d18995265e26ca9ccc6210c3633d41b689b1131a46244dc900fa646403a9a7c59d016619449a75397807e07e2996c42d096a4cb29cad3951256242c2a1861b272e068480f539792224e560ae932b12f20574485854300ce06047a5900f8f224e127f5c6470df5242e382870112163fac4d48a2b201e298c77f8abca01f165c2a685b90a9a403c364836d02220adc669500f834229e416683d69fd7242c3808f710e0a496c4d481a11fd601bc80792d69fd7242c3808f710e0a496c2a689a903423fac807c12f14562ad4531858f059a403a916c14124594e4e72f939181ca1e349c2538f9e4a1f329c6cba90d09242e4a5890b271a1c042a3890b07b226a40d09173025e04d49c58abca71b151c53189a902663bfc1dc81a11fee2af439a865d0e82135c0dc858f15694e2e3578ed2a7131a547695387834204cc8b953518d4a43a29a2c98d026e26e283ec1e703ca0e627ddc3bb268926963578fba9293166c83e490b921625240ae89a526570684995490ba6a2242c3e687e10f2e4e161ec8f2ca6a34d444d4538387523c420e2c15d03894de635f937921e13a2e7458f6ea703044c097809524d14dfe02f812f03254df63d0905aa6f74a6469053798ffa1dd47e55377a6261ffc7899264a6eb41b40104fcb82c60f847e553738be617c479d53718d36416a3bcc16307c21de472c536f896a4db621680cf26914dae01c8150892f4c8c24b53699e623fda9b3c63f1a09444e2a386bf22254d9696d9214a6c73e9c37453618b8e19529afceaf091539b60ae8e6d03854d0e1e093428d531aa4177535d85a610228c3c4bf230d456629c9158a1e3150c878535b87f640340dd47ef813a10543f7522d835a48b2879d0f309093e4e0a3819287af0f5c0b18f928edb180432647118eda1c44351535989ae19729abc58f014206ea68acd15038d4d560369243022d4d4e2e18020a6a30f647aa534f889e134c244534d825e45ea9a5c63f17cd3bee1b68efaa69319849965347813606ea9a2c2c907fd4d0e31f86e4a6831e44796533f80aa037a99ed1d101714cee31e8591013a131c0dd92738e8a1d243d7881924e543de25790f69f3316247cc53398166121a8b7c59509a245bc841533789a216e299ac54d0b714cce75f857a8837106c5b34ef787723bda998c5550b61460629f9180a65f1afc98dc16326354cb6342871309314cae1ec82bf1f254ace30a8d02a207135c95950b78a1642da7f8d3231efd3b6627f8ed91e851b462a185930a921b447f846678f064ac43334fc7834205742a38fc69fe3440c3a18ff0a653163c04e82d103764c9e80683fea64b0fcc38053238c2a150c3d086d10a1e3dba990c1a11e814c7e18b8ca4838b06841ec81c49dff14e434f8efea18b027486290209dff068409d83b91dfd0e961e983a496fb2df48894587882a161a98ec7270f8d4c6e2169112a633185c50d45878a72161c27953179db6066298ac05f0325446e29c911a9ff712fc7fd53098fa64c2421253138c2e1422748ce910d954c4631c8456a61f0af407c530d8c2a3482985c51303853b4e2a48ed2a61317cc13e52f38d364bca8c3c5870c2a461c39d8e7b0a1e1ffc7b750d98a92474496b44978f6e125a368c7a1206e1b4486c8440a60f188468d53058f220ff2831c64108cd345674b80f8884334542108d1a95bf2b7c8318738a607135432e4e43859a185c72153018d321b9a3b5c3a10ed60e7a97fc6ab0c9e1bea0bec6bf0a8e1e343c887750f423d2c1a4906f062605f297ec615097e1a1224bc4b1019e125a286c44d0f6a157c2868f4ea5f717142eb86b4a5f300ec94e47838b7a1e0a97bce0b062a357a7d0c38d1f414ae62de92b8a4b3172c2ea86c524b14bd62e5820aa5e71a645344b318b96103c2e8841116614bc68d086faa1a714e486952ef87c22a1a976c04b01bd24961b3835f0d820c0a455c92500ca22aa872c04321c9474e2df91d2a5d70cbc974c03f03fd4b9e3208686a5cb185c7254201807e0802971c12706054b862e285d30cad4b463108cf49f5b151c7d692d0a5bf1f4c5b352dd8d161ad42de86c4a5b7081c10480591dd54b6686e8a18a5af152476990850ff54b56105805906c5387670e8dcd0cf63862969c1750a614b462a3815d02fd4b3e048823688d318bc11a446588ca154423452cd9536)) (q (ReplayFast.packedGroup 6 0xe4c3d847d198da1f4497b4317862e354aa20c30d1abd0c466ac83111be550fe0938e5307c60c0a94fc0211d7e4a7aa1ec06d03124472728c5e104be3942a1dc167178d50e60b58362a66f165499b53dd8b220f149ee543786c650d636193cca17b10b485e54338a3a0222a18c15503314a060d183b3250139ce73985d8a85f1b7c992542d8a9a50b49f6405b80b6082aa16c08903a13eae35f8faa871b1b4c1c686e69f431b4c17083b11f4150ae0429156a8533b6c84254278b263b6c96b52a5815a02d4010525d99da4974669823d04ae0954952525da4ba326c12e824304b64a9667b8cc316b22f6a92ed42717b609241308cc319ee497461e92a52595509e01d81fd0b7e17d467b824b04c2330c8a78bdaa75f0ea49d752a5853a0a8c661848d1965251e2de85bf0cc923be952850508fe4342467cced18be0c6467d48ab9156233c033806111dd22ae4558946a46b180c32651d59aca33f41bf8387198937f611c82d69acb0dfc1c28cc69aaf083410780590a6130ee0d08778987330e466f91d5188930e661c8297054e32ba61ccc3b052230e2641c00f000e01d2640cc8118b631541088c569903320464e81b317a5320663981b317b208445ea4c7399aa084465a4c6b98d637f464083170612320a635cc6b18e635941898d5498e70c2c18c8d5698d731ac637830d18e532066fe8c810622323a6fec31b062a0c3c6fe4071801e001c0384d3d9a7a48d4130824b17d9077e34481de9f0315147c05425808212125d3c16703362e9ca11c107034e073a87fc4d521fd50860b480d5039d44260cb91090325507e00d800d017517de2fb90d0a83b0cb4729541b8022005c0705413800e504aa0cc3b514e5505e09281b0a82b40a44f149ab8afe16042c289aaa3471a848d1541381162fc2a08c5ab0dfd503e35f8778a6ef0f0c34d9376a443068429f8585244147d629f91f495f3068457c540da7e2502e91580f8995732ac64d54098d7e296277cc2bb1aed1b1e29f86150b5a3be43635407a0d6204c3d091588113066c0cb804b006602229a9c1e126a607faa02c5ef03fd500e27684e702a950061da9054a7ff1754006830302aa4ff687e8362a4ef152c0a49276a7f702c408d4069866a4ba2012c045004a03ac03453f9a33600fc95e81ff04fe16fc04582369c1703c45cb4d63809601cc00380e096df358c5b74df98a16144422346378c6e08d26afcdf91c160c246af4d7d84060b846be53f78e7e2034787906b271304bc9c453f586624a72051c07d0145491e6a28d5b043234ba6b1cd63248e093c1288c22a48f358c608825b248d358e12e825f04a630225b7cd6316de2fbc130924696df095c5b74d639a9e2fd412a8d629957334c10f8cf4994332ac62a84f119414fce775911c8e5b18dc118413d8e5a04f286fc7b501ca437a9f8c581098a16ca9f7c125029d4e9e26593a69e5b0f5479650ff81b243fc2b28569094a14b40e753ed82ce075220bc43f082d31b66428c87062e31b29f5c13b077e2f421d5c3cf07553f3e7e781a7174d4fa63178ed09f5714fc7d553d3826a45ca82cc69920b1452e8a5833aa79b2c0c0cd52d58b0a16c27bbc0bd1eed4b3e1af85c90d824b52400c1351001493e2c185b28d9b150c366520f835a4f4a874c5352799433636090e8a19714dc865483b81fe20ea0b6c1a702d918e631c92ce9ec3150c7b04f598a863d6285cc58b249d38fe273920e8aaf151c85c44b7896e155a71ec53b2199118625884609c7738fc71e866d1c754f9e3048ee89e5f022c99f4bf184fe4af413d4b6f84b22fc2577cf2f1e4a16ca512caef16dd233e467806314494f966bd82010df54f8e36c839ea7c31044206848a89d713b42758300a7b3033c9ec53df8d2a1f8a834c4cf20d14f7631f86e8a1ab14fc86a46058c0a1b12987c0c5261d3d7e20a8f5ea7b714fc7fb53d987b20722849d09322694f5e15c80faa29b114c04944e989d245328a5d14b066d0b9e26782e68d03185434053d58916121c22784dea7a70bdc09653d1889e129a9e7c6510df54a0e34f905aa1ab15fc94144fb890e122427d90d4a79b15fc2794fb78b4e3eda20ec41d09fd439e7978a7291ef033c47b442b8186197c21590e6a79701e49e4c6210f314f1e89a8a5ea69b14fc30a8e5f09921f649a68f58a78b11441194f6780c63d9a86dc0c50cc2436c9e1c51109313c1e04a8f06975b03145d653c18c7e0b2c3434c51859e185c62853bd8d321b1a89ac1a522694e9e03180faa1bf031c86f5135818a44d2973c61725cd4db634f8fdb1cf61ffc284474b8e9616ba5e1cbc31ace084c6c5531b896a4db2886c6150965125e2c2910d24d1108621084970da3496c38244978da22a9421087050a9a4e9c38085970b72135436893bd092e18546dc85430b462aa453a8aa709c64c6a9ded3a7092e108436887010e0a165c2a685b9095a13549de918915514efe3648efb00be04bc3ab53bd94c22aa45118aa71df6186c21693bb825e1cea24bc6d1154a10842a593a70e02166c36887050cba12b426a8497154d4ee62188530a76f0efc0df515fa2be396a9dac6010c3d4ece2d793b19df24c4a871c51d21c54ebe1d98a44a053185c81453ad8d7e3f2a9d5c16502820652210c4210da225129cad3590e09318e9188ce688431b449ca87050842135c32e8aa11552) (ReplayFast.packedGroup 6 0xb146e1547b8b262d9298ec54b2639502e37a86528ae315c42b68530a74f502c2d7534787664d1a915d22b274d51e63308aa6a6d34da40da54778b363cea40dc15d103551d6050809b11e9200e2c292170a26200aa39c479017139c62678e70a8df14dc30a93bc9e0314dc78090caa8a70cbc727827aa86f03b45c044638f5e118aa0ec3711f3b052c7ce42ff85fe07fa8bcd1790466173c18046ed898e1bb2771cee314a54fce30a8792a65b0afc30a866126593f7e09983b91fbd3b8e37e900a81e70ee4079489380c618542668f6f100a201c3118ee311251a9e99187b685df1a9c177532b82ba4caa9e9c7911e594cbe36082f906c54c760a58502a5530dbc8824f4f85d650dc79f4713885a12bc15f866125fa1c4c7a7520b813a4c3a407c1a10772203a8fdc09d2365435616d8cd4a18304bc3df50bd86d6514a7c2d1f92325206e2a280631035273630a89cc9d6b3ad49f94f77826a018c865931d245120060748f768ddb0684062880087470684376419d833a0e8a784c68f28393b765ca8b3519653b366708f8519d9332e2e486c306060d8a5ebc03321810c7634f831c8e9716140d0874a972337cc79b8c84966f3cc47bd4417804e105a510c4b521792006160809d1a291fd66c1821f1ae5142e28585ae88470104211479f834214ec9e9479d8576336a3cdc2090d26081c2e580051cfd1cbe03381351e11189e09d86268dc304dc86a46278b16482a2efd22523f607e22ddc58b100110660d09172875711e483d42d5807a3b320efc10f03bd047e08f86e104964cbc31d823928de3a7c67f41df88f202f20eec155029e04fe2a58f3a823f18ec997946f049a00ec370824b0482335431381dd047207e459b92a9060e340c684879f18c233b41918ce30d12047c676802d09e2177c2058239080e0b5420c879b0f3a1da42dd872f0fea0ba40ef8611027e1a8c1d58a2085ab10fc16a8b968f3f092c11c803b03f20cbc6764419805a1062370d32f192a18ec11c86e119962cdc12646e1a65e325411c86e1007e07e41978cc28dc31e7c5c8932f192a08e474f8cc9087e009c5eb863b18b2093474f8cc90bbe00ec95481f919a20c1c27884190f3a1fd466286e10d461a24661832319811e7e3cf8bd7997e095c662479fa65e325411c80350c7609340858c83016d0ba608f82e88e33020476e406b8f3e1c64035424d849a2f745eb824b17cd51be64a8ca7049632729d5c4f11a2d4cbe12e932ea72300dc8935341a682325412d8cc4a68309241228c9c849b093466682491a090936130824d19894c9e11f8cc4a2232f7411e8bd69faf08e405e470d89e200b408f868906261c327c0c24d197d2b7e0ae85470c2a13340318adf1f010b364d883f3059a27d421088f51fa306849c891109f9306841ec91729f674c9c0da42cd859a0f54a398a7c859b0b344a789b1285e2b2c7e48ac91f662ad430a917b26813f26166894f28ee28ba7d9c13528dd225603184cd0c2a0ff43c890371e96224e6fc8f8082fb05840be42cd9362224c1668ac91fae28ba449c2cd15921f343f0879707722994a3a8a7d07aa3f2451742cd82ce0fcc44989b1059a23d41688895145e3ecc1d49475152629f40d582dd04063f427d9d42f15963dc45638539145e185c7be87910f4240a453e836d25a12256a178acb0a9a0b3447a89b10b2e16e42568a6507723df43c787911cf63f6c563932315690b364d8942f1596165c2a685b9095a059c44a8893156a18541668a6507724db456392772646417c3c88f15879a3c52166d42f159615342cb8ab50c2a150c2dc8893112a2e9c0b39423032a3c5c256836d028e4eac1998a7d145e008435f82cd2842392c2bc8fb2a8ef26c42c28737156951d61de83a9159607c4549547387a20f645498f1913e951c67d38f0ea8df2b1c097813327162992821c161208539c62c281a30766026c73885b2a3f7010c8fd546da0f214c20e4c4cd227a031438f872301ca40dc6fc81c885df1b5417747dd826a13d2022c04502be05ea27bc7dd0dd103d62c584f681e704cc07981b50e861d047a5878f02f203dc1ff40f381ea03cc7efc3ff1fbe05e2a2dc7ff100e20243a08ee30f2e04cc0da945b02f151ae35286d91ca60e72a34c00f0171519e2c58135036d4286850812f02f151962cd857aa8c70fcc38254618a9a0dc40a594270325517e7d381bc87eb0e641cf81ad24a90ade15b83f4a847059c78b94231f155176a0585b2a61f444474b930e9e0f06ec78386e8a3df026c8f7511187b24442a2dc0f107fd4c167a59304a1df167432890ee893b12743345459943e0f7c4e44ea78bf20e641958ea6a85b059ca1640698bf201a22eec1e703c60d7a20bc5dd082d0eae2c886d303460f3c1d5878d0f1e1dfc3a0838f049a06eaa2bc2bb1b855156275857aa06b40d42d8545385d60f8c79f8399067251462468408a89f03ac0bd43d783420f5aa22c08301712756a2289d4a89b079c0f283a2a89705ac1b3819b032e51260278b52a69303249a449d593aa2762a23c08d01c1511634d869f13f5510e5ec80eb17254d8696d879893ab1a644ea4ea582d23a9295fc24d1a7139762de93609c6f4aac84b443780a210da717c1cd257d38b67178e5d1c5619b47164e2f9c5e38cc33c8e36a5ef036492547bf8d3241ac3df8f989aa702f42ce808698db)))) (q (q (q (ReplayFast.packedGroup 6 0x4f8c753475ba4ce23341cf826904d6101c677845907160b4c11c8b4312f20bdc6608a3b0dfa1bdc62a8b0d17b633dc7db8e510bc219a43ad8cf90fca3b3a62acbd3193a06cc62a87f927a9233620386ef09b725e46608a3a8717499c7cd839904d6099c1348c5d19d6136c314839d0aea0e2c24546298aee06b43fc848a8c13133c26188ca89b7499c16984070732099c11591d5073a15dc675826919de2d0c1af8fbd267e182425588cd0dfa1adc26d865c8c13182431448cda50a137467988cd099e28e28eacceb19de2d0c1af8fbd267e1bbc2ba910b0dfe1adc4a3865d0956136a672cce5119e3a8400494b499cb00fc9718ce38b8207fa660c3c319d90e0667291d519c60e046605267880e499ca6194c528b1499e2038cee9e4b03140d281c71e4a499aa63c3b11c050e360d1838ca98b470c0b981d5197a332c75954c3943e0f6c50c51299456018c894540b850609ec2f8862f281553061b88078986b30fc0d98c34a97f01bc0c953d58ca216749ea54bd9b8e08746ad54bb8d364dfe1ed8fa089ef131c31e84f6a07b15dc2b480b109a60364242803702293d7e227903c9b3f104c874450b89e2156c0db41c38e3e1c9407287db0a16070a6a7d37f1ebd30465f68d4f1b3e091460850b1813a1d1c3d990b1204143b67a590ed025e1c32a4cd499141552e61199137046206bc2bd51e5a3ca335264ccc93193e0d0c64c452f8a5e1474088819a9dcf021c7734fe38b223f8aa5bcb671e3e3b4a9e9d1751e964f4a824d0490e821e3c7c744438a8a40dc7a58442a96b0cac94e54b381160382a58ccd9173603c45f154af87b227c2214c00508511c0e2de8702a95b167424454ab8b323edaa54c59d090913de2ad855d09ee119aa53c3b503464cea40cc59110323efa4e9c3db07be274aa52c40719d9528e2a491de99c7475467144b7896e44b285fc005217d52860598488a5bf068c7d452878c4219c2854c007215148ae94392de990f05ac75a836891bb3bac1b448198e9220647d145ed87c2237209bc1370d3e321a2f5c5ed0bd63cea8a9c58522a51f3e91587cea93f002403a549d87be1bb23e7c5850f9d526e25a93f2a33b10b430c919ca93328541708a1ca90304cc630545f8a963b62a20c5910346517c83554319d5e3ceaa13c3f32819436e09990daa82752043c7540d86ea33b285ac4d1089e42d48334aed95da290a0ccc36d03314ef619f86f515ed4e6e0d987e2a6c7139c39853518fea2812988c4e709da149428b9430a54f00dc9cd5297a462082a7c0c517254d350611e8c2297eb2fd47c08bfd049630225facc111b3e09246eb4bed97da094412c823f1a812fb65f68bf5047630125f6c24104a62fb2941c23905b5491e3e980691e75482e0fb8338a30f1bb44fd4d5f859a2a9224fc0150036037a18bc5a70a42127c2bd4311862e0c446af51738022005c06f4c0b8a560d9218bd441062d18a63328ee90c512f3e5e78c0a91ef031447b51298c2a2e7207cc2cb01f10f2e1e581f281030204a094fc38a724ef27afc4bf1ebd292e1608a4a83b316247e1402f805e0762846c53521191c362a391748bc7178c38647dd8a761f7275bc549284d0c4e1378eb685d30c4c17440f58a7603d2707c6db1c1d2cc6598884e968f2d1c4274b57806a4fd213cc27916ad0246048931096d32da44274ed19d66171c7684f678a863d9a876c161252d3aa62ee8ea88007102c0014f5989923d6227dc59b09f53d7e29c8f5ea1b7151c8b950d98976436a866c539230d14362d0850c949703245254fc38a723f0a862c5392505397e29e8e5e9c1f1b049a84ba98b264362342c685175245026fbc58521d9362e262940c8f5f163c3d7855b0ab24d8c81047af8b1e027423390c50f5e157440a86e89b07131c9054d79834247ba6b3c1672492417a6a5c937026a2632697c6db219907662f3912903b12ed601f832f03f110762cc841c84232ed41088d4b0432359a108c2150422378a5dacd8b1af2087c6994bab9bee0d0c707494d929a2eac6b982231b0525364a6821704322ef24a6cbb50436371a3fac7f5129a491a3fac7f51a5d253610882151b8d22b62d4857b0a4a0742454c8a9115a131c4a64e7f83ca001c00d808b1cfd349e0fd81f90b7e001c11a41d39e36074a338cd27293219c433a8d20a93333743368cda83a7074c0d4822e999f137c24448cd919612c44664cbd82e624920c7d1c3007e32f42b493ef02aa063c75793f51e7532f601f91c320e2053a142c285197a0a2c656428585220a14667549792d2080c4bf4d0f9a1e34443378d0a95f3161457c51f787ca03648e343fb858e0eec1fd4b6b82aa00840b48810912f1a647d240f9813603e2427c89723ee19845b5884f1a4552563fd833316cd524e79d833509fd5246194832b0a09523e5b78a04a51704cc945508d826a4232a46c59b28fd452e175836b2295522e08f8cdca9131864802514982ba06848a451c18356470277ac5851de9213e30a8617109d521e10182af1ad951c6a38906aa90b1a64692511382c2444aa41c40d001a007c3fd8b670d5e053aa03c699280d4f5e34c887aa09f04d43df4d658ff635ec5b346e78dce3c4c827485d875e217269ec0c927ad339667e8d6519c92c9e5938d3c862f357c18b8310a1db43b488f54818e823cd2a3fc6d909d316a40d584e8a8fb) (ReplayFast.packedGroup 6 0x16948998bc51d6e043476d880b183238743338e1a983304bc02f836f19ce0a0c5b78eb1125e274435e8fac978b15242c99359060e44cc32e86fd214a17ac5be8bc5261a28aa5bec307080e043c16991331aba38547038c1904b648da1b0cb6d0d361bf49ac8593060e17ac852865d09aa152427385a522662df46ab811105a6458c5df836096fb15242c99359060e44cc37e85eb218e42945a3865d09aa139c2d2840706ee359c6da85a126c20a722d0cbc5145628cc9568a191392150c30a842d0b42058c5be4bc58c2e37a45e2821d1ad10d8634d8a2f14564ab4502858d06c1458e31f863d1491355e70e830725621e0c96e86631aae1fd414e8e1a8bd7164c2a4910f0bd652da2a2c54500ce52225b6d3590dfa2b2c2c986fd26b2197426a8307214a18845b682d30cd219c25d4c66115a52db68b18ee30c821bf49ac8307234a164c852865d1752101c0878b6d164e4ac4119800721524b5a5d4d1d517522dba8eacf4916dd469632e84d50b26152427385a50fa647e491587fb16ce173c3468a12a2c71bf451d85490b264d6418391330c421bf48528617228a3b8c32081eb1ad14516310865d0a92139c2d282d3050604349549360a26747e4923929d274144a60a48b6aa20f017c95450c78b8a4beca5b4d679ace100c5d350a58a924abc9b994b6a0e7265453c8a8114fa118454147f18cc21fc281ac54d02ce065218bc0570a4215ec18b94469f7b465c13d8a049f231fd44a6803525793d3e0f381e118d53c963cc8cf114093b562a090349aa331a418c8d509b6b152c0c594288d171a2c3624db1832250f26d0c54b255136563498b35022535d610780bf800a003c05f4d6f8a3614743074c4b9b660a5c6254d6d8db20e822f1c1b30bc535666ac8c95992a090c1278cbe992b325c11e8c949ab3327411dccc5047633526a2c40f0822128c4274d4185e23ae269dc6d90e5934b60428ed49a57021411a4b57a2ee07f2587cb5727ea2c3c0894c0f8a8e4e1a603cc071ab2369c11d8dc2980f301c6ca824f1a75301e121823d1a8930166958d2d047a34c25ffcbff1ade08ec6ba4bff849e090c6b64bfb9e9223ba5fbcfa512652cde0d0815d166e519a5c3d29b140108fe6d08b87184a08fc6da4b8784aa08f46034b839706086410b8b8697072e0c1118bfa970b2e145fb821b181d2fd65fa8bff180a08fc6a04c0597fe36c412a8c0497ff095c12c824117fd3b5601880be9d9f139ca324ecd87b62a1a762c00b003a055273ac13b1fb639d49db4ebb802200140aa4e57823e33da728c5dd25ee33ee427905e99f3152c5fe4cf3897e10542324cf1823e33346788cdc999b047c6664cf18476329a5f7cb4116dd2fb65f68bee99cb08bc78d8c11811e073a5fec59b1eea3e14a3b41b18b361412095c12b03612fbe6088bef04be4afa5f7cbef048e2ff2670c00902563b12661c017001202da654c0072421326683982348a4717e489943638a4a148c1b14c378266151c9b4443d9a42345c21e8d1c960316f48524aff8cc619c2509d0a927de46924adc02f0811233e19892248d234bb43484853899e0f7c79247e5996633d410a8c9a89f3018476e4299899e451472b402f805e13e416982988c671bf451c429982ee18ca017c405080e33bc3f28405005e101c467892b0532192676b8a12853305ac017904d080a101c13a82d328b2470c776829910a61bfc9de82ef0c92193c0a38ea88fcb00bc20382d30fca233c4ad892a942705ac7a7495b880a0ab4826816b12b6516483881d51e4215e4061829911aa25e451a8a3914561bfc2c584cf0c421beca2e86150d2a4e6c681495b82d63b5c79f944b0c164f32476c5952669233e4958b431b22530a465c4cf0d0d1fe67758b028fcb101c9654691854630f2319c0790c4244a227cc2d311a9136e30a8a2885331534870816724ae101414c93ec894350b42a68015001a01d4870438b86120e2c14f88cf001249521c5c309287e3c242e092e919810c36184830d19823b5418a430d99ca0c266768ce11d9a0c2c1868c5f00d233ea017c405005d0a7e467929d06290a66019804b00e909ae2e48eba805f00bc50741dd87321a441cf402fa4ce101c01791c31e3209ac133839924aa0772135d267005e3c6483e879b0356470c20382d319820c5492a90cf1f360e7413582690aea2f6c3fc897909160a6464c8ced0612338214eca2f0c7a28ea14cc8c5013a284a017d267080e0e2c26d81dd0fca0c5401784f90dee1ada017c40724ce0e2c0ee84db0fca0c543198cef05a608e414c826b04d208ac1cb839517b600bc99f8a2f187a0a7445c809d12b50a7606288b1013a2352017c02f15fe2c04649857b01220a8c1528c37094232a2017ccf119ee32cc22f88cb005e0a8c15284cd187a33e47c88cf28533101c6778cc3053e0a6467c8cb324c20a7461e431599da326c18a8c5e8fcb077434782d304ce52d42fc91dd1d4e400437e86d90d720e7c8fc85770a36138425288ed19e507764678cc1024e099c757803f23ba077226dd267080e136c660827304ea099c75787e523ba431c1cf4cc1a20e33b262ac6d90eb716749e744db880e1d6c26d48cd92ea25bc9a689048eb70e2c933875b072a067c20386fd0dea1f941408979147202542c29163036e06ec18a8c9a8fcb15dc2b4827326bd1d6e933875b04ce)) (q (ReplayFast.packedGroup 6 0xf9c38a8805081240c401749b588b2071456a481b92aa2af4567881b13f9254e4fd8abb10362b32455c459038a054c53488ab0dfa254a455c8ab14d20b4c059837d136e1bfc26b811b022e012c3108077006a09ec93591e49157054c22c81c514d2254c37e88aa92a7254c8dd89b4915726dc03c88ab172d26de1d783b1136d3a2e1ef89fc838b07144dc4e1ba2720b9a577c4cf15dd07160e2901e9acf049c18447978b0a4592360c09b058e4d6a0e2cac7038a1e5c36081671ace23ec26787cd0fc21c9c5be83e703aa2af40618a352586451a5b6cb6d1505359e0b385851ace2a0c29f8e1b0b5e1f643d09029146939e67b68abc9c3712b425c8e1b159d359e1b783e71ace492c08484089c373c5c22780d9238a2cc40e784a527a2069c81e86070cca174c01046c1958e27f43e687d501ca1b043e687d50f6a27f42d58abd09921bfc55e86151c36293c1d98e1d8c42340a70dd34f17362b3a703c9fd15064e3c86e4d6786de0f9c7918e511e4215dca5f80b1284933160d193468f2f0714662895509fa1f843cb8f8f155133165be81c5158e16ac4aa84fd0faa039489589fd0dfe0f9c27e87d90f420df46b38a4f076608a40e98cc49acf359c2bc8f229acf167432886fb0d2a35768288a349aaf1b4c56b4b7d96fa2a0a610c3db25013066534915312a907164dc81c5152d2e6e06786ba853f02d494741c5a03e2b1c0e2829f13db36444fe429f93da0dbc1f1864913da5044534853f0f9a0a7c3ec88fb0f42133c06292210a264b24367429f86de0f8c20482d30db2167418482f7053e4f94654920719821bd48d0862916e50a7ea5f829e93db36444fe8f79150507164dc8a9717363c640e2489b8f2e3ec20e2c89b12aa13f43ea80e513da07144fe49ed8a8227b40ae908f0842031447d4c0b9fe6144c90b4bf38fae4b5244dc89b28212fb67a593da913725545cd8ac711363c6454b489b91362a5a5e2c9fd237a29a244dc4fd0faa03941f1907d0db216744fe889b212a452406180c5159e23ec22784d3094a4f448e28521086209ac7db86471d7e02c42444bbb8156408a5d6c47905052e6e54189b916fb16145b6ce8314692b1604d81b49427026c1df81ba9017185426491f48fbf0f14682477183420ee47a047478a9a4aa440580330fd51b0689a88fa8d6b13340628bad0d173a5c84a466395ae2af489d8a830c2a13342a2835d158e2a5c31e87af078629a485e905726f516862a28ac721fe13544fe8abd097e108430a86fd1a362b5c2f48e788a8b165426885b90a363a1c0618abd089e18542a290ff13fa068484a84210e9a1d3c37e87410f422b5c1ae87df1fca2a5c5348ed715050d760d18ad7076a1b4c2c8835d158e165422784d1157a16e430a851b1d0e030c2a290ff13fa42543a687411e263c1a2a2c17711f6018c2668b9b1a36430c92890a686bb2b5c1da9055294e0d7447d90ff13f90d761da85910342203440b80e50e8e06e481088fb084204bc86e8a830fd644ac4aa435b896a3a2c2a2432d86e23f3a026c5490b264d64026810d958a44ca026c6210cba4d6437e804d080e044408782d30cb2043414e832d0c2a28aa14ec29d06b635841308bf286b7097412f8c20865b18845df8c9b044209745dd429d985e35a412d8e30821b188491b8cf4809b164c14e93590dfa152427385a5009a3b6c8e88113021a073432c832d16de28f41b592da839b0a0c0e6827a865b188432c8ed117da281491b94bd177904362c98549009a3b6c8e8862126b21bf43cc8fbd021a0a0c0e6d3732575043632c948e809b0d7431085a126b21bf496b804d002617140f181e50ba64bec03b8653066609f43b8404da6b24b5c1ae86210b421bf432e832d039a04340268077009e0144744868b25ba4ae4199828316de4d420e6c32d26b24b5c1ae85930b420a7437e854909ce16941ad83330d62198c20492db0d821964755940b0106505c0e686b48d83169427385490b424d6496b832d06ba1bf414e835b06664b6c31086c10ee34d44792902b16dd1b069ac835d0cba0cb42a484e70b4a502c08192db0d6b197426a86678cd230e21adc593214a0d6a331d3590b420d7419692d7025e1a54310854909ce1694199840925b60f943cc892b1432272495690f486b718841bb8666865b4d6496b835d0b42164c5a3865d09aa1bf427385a516da198c19692b114250cb65a38b6d0cc61ad49ac92d706ba188432e84d50dfa152427385a5028a0ccc196840907c60d6c360940b020602a4921817518160172360c65926a22fbc79246b5a6b24b5c1ae86210b421bf432e854909ce16940868077001e013c75886c10d6a0ccc196835f0fea502c7de83e3045d198e32e84d50b7a16fc331835d0d624d6496b85a12152053c0088771041630e25b6c3e720bd0d762a4865d09aa164c9ac94b70b7a16fc3319373250d0d6e1ad835d1d692b163e994929427442c50945a18a9219742c98b470dfa4d64a3090c71ace17ac852829d09aa44cc562840706de36d45378a650c7a1682562c6fd26b2164c14e9461214a17ac333d1ab14de299431e8e1486c33c64a62429d96da4d642c986fd060e429432e84d5095a152434d83610c7a458c5628ab522660a7498988050c4615148a2894e86c315242c9865d26b21bf418390a50bd60d845be8b6d0d36431c5a384d509ce) (ReplayFast.packedGroup 6 0x73a3afc111090d1b967d386e48e230ea41dc89308c2745d47a587911fb116ce29d813527a5124e33084928693448c06e802082fb05f42d9835d01fa0d2447d82d105ba4b2480844c585ba337a1a4c54d0e02165c2dc92c90c42135433491ad1a450ba61018fdd2051070e06a805c82fb2554262835d02c2070c36f85470d7e1d7c1be8f2d057e0f543c6879102fa3a443ba87a11e960d2471191ed05d21a243098710898b25543af84c51e322a0a262c4c506b91d7e1ae85b30ebe1d9447d82d1152e0f4444a8abc8ecb43fc54b8abd159e0ea4a4d475f86ba2a5c1d48f1113f91a2e0d183a9265116ce07e8704898b4cac4fe435d81fa2aa20e2c6171fe6144c71141c38e0203f607e89b883774a3406281c281fb0d7407e8d9113fa07140dd85b3098a2b1a2d9c1bb038a0d7407e8d91158e1d7c1ae81bb0342071407e868b158e163c1b783e30812130c16985b30fae1f6c3a087ed149e4d5c1df92e71411131647d809d098a4fc43f0872723651a2e56386491b22163c34584c3158d1d7e2c784c30d1716cc3dd87d48b43185c8fa41bb83761bf456a41bb83760d741b881c515ae2b1c51a937714d106ee2d081bb0d162b5c0e28ac70eca0b4c31086590ebd1d960e2876525723b7c1048f9114691d960e28ac70c7a4b243108a35057637a20ddc5a103761a2e3d98ad711f60d7407e8d91038a2b1c31e87650d1600ba3ddc0e5162d1ece47d80fd06ba36440e28ac708120f348c38a350d17131c167868a8eff47f413e4765958e23ec32c8800837716841ae80fd038a2b1c0dd82d30c42196456b875f8c7a4b2470a41bb95ae1bfc5a381bb0ebe1884563863d2592348495c8209146a25343fa806d03c207dc13c92451d7e3a0419482bb20111d7e56386590c7a15342d2862125922dfc71892db078a363c60d8a3e8d1718f430b86870fd21dd44fe93ad150516861ae80fd06de0e3e0b583e30c921bfc2d2854d0fd64aa4019815528060bdc1af8eeb279906ee0a394be81fb2a5c1ae81c5158e0e3c47d85a10dfa131c04e81a30b1e2b543cb87d70fc21d043938fb9037604bc1d78a6906e2064c02f82c101f916860e28ac7071e23eca538ad6871f071456385a10dfa0e3c56a853f240a1f543ec87b50f421a2c8c18e788d17492c97b8abd01862e8456745a1871e071456385a121fe2af456b91ad159e28d425f919c8b4307145638ad50b422b5a340c06f06e23e4a1c7ca97071e23ec0e28ac7293a27f21c7c9fd06ba0e3c37e81c5158e2b541ef84c30b1e381c2d98af90a7e0dbc3eb87d9018637dc55e8741206e18546fc895300be293c0c982d32701198e05083b30c8208a415a82630ebe1d943bf87b3220230821c7ca9713ca071456389fd15ae355c55e84bf07be18f41da9401101a20543bf87ed071e1a0430a828b0d0d168626183b5249e1eec82a435d86ba26e2286c00528d10d764aa835d136a16848e083e51cca05c428681c5158e23ec04e86fd0cc646b433491cf17d114364aa89b5038a1bf428645a1936a1bf44aa85a1038a2b1c4fe88fb098e0274062868b23651fc61f086ec8b4326d40e2850d958e2b5c2d0850c86bb26d437e835c8dd300d413d435d92aa26d456b81c5158e163c54b863d03460d72286cacf0fe22af21aec3b50da60d743748acf101a12c4330850c93cb06840d189e4936b26e44da895496db02746c549b5936a2df40e28ac715aa3c642c78b6c89bb4a1426e4b7d95aa13f43ea80e5162e2b544da86ff178a0f8c1b58ff90d2a13f43ec87a11ab91ebe31e84c70f5d2c5e4fe905d150515d62ba8577073926d64da8a969443028483149b595aa26d460c89b8936b26e44aa8ad516fa071456384fd0fae1d044a98a4f136a05cc1f3868311f6130c04e8581058251744f6c0c303a926d67458f5513f9254e0d193a28d070b4c74b454585260aa434141c5838a15144f68545136a07144a989fd1eb6147c7a988fb1d6a25524a9c545038a3c644fe4545936a1bf44da81c50b2a151492d854d0b7213444dc88fb12a62af40d0854323062a0c5678163096d254e2a685a50fd60dbc0b583e3255200cc324815528060bdc643943506bd15164dc895512a626d42a28eb511f5151655e85a309ae15145418acf144218542168b17222528862a284b5159d254e4aa89b5038a165476d8f530b7212b42688abd11f607045c48a210c2a254a5c4c8fb00c60f8c0e08f2906d60bac20480e31e7e123419b9231215603145c44edb9dae288456b4eb5950644ec55e4a21944225520e2c1c5152d3ac634a93128c930dc41f186489d2f0f9c1b5840894433f1c53441c5838a26d42ca8a2124b6153437e88fb0b72355c25689b9149e2b5c55e93dd0c2a20543f693c08e8f0dbc1f385dd0e8d28864dc81c5136a293c1d98a2111f6135c4aa8abd0a8a2b3c566c4b51a012aee4fd8cfc9443068c37e8d5711562b5a4fdc40519a926de8c58cec915716449ee8fa723dd07160e289b50b2a496c2a685b909a223ec2a685b9095a2af4567881b8c2a1eb621682c126910d6e1da8cec838b11640e287ad137225545418ad50d7e151455e8acf06b628d23d6c8ab08b207141b587ad05a610241e683e71372255456a85a113fa068c0ae8acf0cc2288455e47ad936a23ec455836b137225542a28abd0a8e2b3c26680630c2a401440d87ad0c46))) (q (q (ReplayFast.packedGroup 6 0x164c27385a51cde3e4c32381af1d7e1b0c21a92d282df4c94075938b025e048c4a1816f059a163c406416f8246250c1d49359058d048e99280eb0b2615243578f3b27160534737912703563e4a079cfcd139103ae07580f302de0dd2075c37501e6048c07590ff0cba12b45e291ab14be1e4c53340eb81d60dd407981230a92164c5e28a650f2a236a091d1ab1fde1e447968f1914b103ce079812306e90fe62a38f4b1fde3fdc74640f38cba12b42a483b906ea03ac2c982cd0b1e0fe409980f326462a3c15f8c4c87f33c64a13437586ea03ac2a48593123a0b344a584bf201d0dd649b80eb06ea43fc166839b92961c4c4a8437587720b1e4a583e9115d05be99589da8247048c4f881a1295e436a091c6151fde03ce3c88fb081d703ac9ac88db01d64d6447883b901d64d6445781330c2a45ec3c88f3c81d703ac079812314c62b7c4ed41238a920fcc992865d058e520c2c984e70b4a11e479d8f430836528c23593a902de049485d86c31dd60dec09140f3926e0ee423940eb858e0dd40758a63178a0fa2075c3b9073604cc16383750a8e05cc99294830a92164c27385a501e611e479d8f430836528c20993a9034e110c1fc82d11efa3f7c7f0878d0f1e14443da8741036a03ac5478ab90dba3efa221c44f08a242ea1fcc0e900c6110c3c883f9079a39a223cc8dd0a8e1a5467f439b87361c44239c94b07d313347f8439b858e0dd60b980e9264a520c2a4859309ce16940d586d91f820fa47078d35289a0e6c0ce42c787e60dd423989190e864c94163865d18aa1a546768d6d211250247d7812f03661fec23c8bda923324dc32e84ad077237dc48c4d6d8a8e237467fd0b705a240723a1cbc51ce63dfa239d3250b2611cc6b682c70ca233fc2689067012a2f143a14cff88e635b45e28dc5012a1d0e73987910e860fe40da813319fd39ce2a4859320863fbc30a8a789b8b11cc6b683f306ea03a42a4859307d639a48ef8695178a414460a4d6da2fe1c447be87910f422d767b7894a88e74c941f98375290615242c984e70b4a06ac36c8d3508a640f41638c550ca21a94355905516ba39cc23791d108e641e427f86011e1235b41348dc4858f151c99286df1dc60b1c36d8513203a502282ad32517b61b7c04d8ee318aa1a54828cced077206cca04916b14b140f61f9837519da0ee449b4c4d87a23132819c06300ca24aa353c6610d4d40c601e94728953351425447dd8b161f724cec0fd13393d062a58f40875700f41d5502b803e4ffa0c7c32f031d200622c8800a0471abca354f67899a3d9a810c58d24e538be2d38e2ea01b08e492e479b83c61e6a44ac2d1112935e62c88d78a013001410344db8c2e136a803d167288603bca1b4e618b261524141827d010a4cf21b9c3731cc124667f889189cc33a349684ac5810e4cf236dc3bb07fe1e3c3c887410f422b149c48e608d531b6c35448dd8772516a0cec5930a92169427391e1294634bc20d81ad02de067436188dc833305ac0cc4ff18b2615247f84f618c2a13347b04f738b2615247b94ff3825e2c4a7b9d0430f223dca7e6c6171f9a1e447f7c7a122f64e242844fdd9eea35927eccfbb1dc51a9e25885930a921a9c87b4fad825e4b5a7d3c47716cd3e4e36c84e70b4a1abc4d2847116cd3e46358841a9f1f053420e4795813a131c2c78f7d0f1e1e543a090b1219206d27bbc143241d3d1e0d183d126b51b762a8849488a3169c36193b887370c5c22886ab073511362268f46871b16441c6419d8dba06742ec41238b263b4ca5191e102460d9257fcb6709aa135ca5b912720f616f42df8afe9edb038c0628c3e965f02545974f47895e42726fbc9371dee24fa29ec1630a7a13246fb4f4182921072792c39923620e7a734d41b1cd13c462c884f714c939ce36e8e7289ef027427b933a9e0f198454a4eab89ce4dcc7554d85894a213a5d5cbab1b093b6e54d822914a1295652a8203140d192e325923e9d6b11dc1414e8b8c56195273cc51f039d1d963b285b89ccb3b8c562900d07f5388e2608f76898b15342cb943b0b7212742624df3a45a50ec0d580d516ba059c78b90ff109e37ca703cf1906ea317a6f9cf8b0042051c81a4b7f96fe0ce26cfc2eb1e520d7c95b8363045a3bac8434d8f845a08ac2ec80210d8649fa6c5c6ad241535ce6cf848a9abb051c0fa83369aaf016c1b34cff94be0f3c52c4cfb84be2f7215ec3d511c10ac615e82b111ad337e54382031471321e2608065245131361d49033162530865a292db1ae5306e1ec83d513c5306602d8364982302cc8774bc587520ee452f4ba182d201b40cd4b9b8b2a42d25c4c4c70a6e019430c84152452401c22446c187761b047714b7f9fde0cda5bec4d12105016e2988eeb00b52c5e98290d6958b0eec5628ee295af04ec6a54ad59526432c5474acf89ae4ce23abcacb14762b0430c87568fdf14dc3f743bd902a1d8c13143bb87760ef47714abd812a4c3a54bc09521dd2a0e25a8b9a94d31654527c4d120cd28fe06c8cfa946b1e647de4a0998c233fc2788d088bfb17f48f98eac93fb31347a38d9693cb32bc66d821b172526e60188c83017119ae335926b182126d600881652239255613e92f904fd254e04a8413089e52a21a1cdf31afe0d0c701480da8263e3a3f4ceeb1d651eee09793de8f6715cc0e747658ad2) (ReplayFast.packedGroup 6 0xfac1b68dc2838b057c15f80eb02fa153400181c507520ac41668a1f17122a3a158d33708e62a3a0e2c2bf07e60b7466a41b5a66e46ac53187ad14cd057e00180eb02fa057c1dd82b1036a23941e988ae836b0ac41dd93250dbe3b8c075817d013606d20afc00301d605f40af88e5209222ba0afc00301d605f415f815f059a02740da83a91286388c54741b58b1606d409a8fb2836b3d1c4a1415f800603ac0be82bf264a19440af83a9128627a40ad83a50d2a29cc3ad81730af206d41e681d0836b2254547415f81d605f40af81b5209221ca0afc0eb02fa162c992859712860f440d1935b012a293c4a886690cc2341a0adc58b06e9000e15f800282473b0c2ff4003a64a1b642cb86df05a216941f9800302463c644ed88c105d60db40ad8ee30776026c16d8b491812354c8ab921f066d056e1b682eb1e3205ac2a685a507e6362c16e89c90c2e2d149da8dc682474c94001812305a2056c1dd815f03e2247446088470369057e49b8861036a236a0add3250006048c2c586d90b2e0fcc0af83cd02b607c4794891d118204d41b986951cde1d6c16e8271175e0b320adc2d102b5057e992800305a2056c0f8891d11820ff43c887a11e9607144e4415b9e32276a001c00307760fcc86a40038006056c1e68eef1835056e0ad88e11e5a1e343c888d50eea1e84174415b80064c942a681230db2165c1f9815b13c63bbca1d84c50b72198454082dd161238ba0add3250b1614e436c85970d7e3a441fe86950f1e39bc3ad87410f1618ec166809d098e119c28584648007048c29c800302be0eec0ad81350c2621a40da88e082bf000c091815b057a4c9436c81350b160dcc34a875b059a388c1ea8a7882b70f5449f40038006048c4578b1711c1000e99281230b1614e436c85970dbe16941f980031dc60eec3608e6501360fec0cf81350f221e8416d893f1692302482d82d509e23742001c58b0a720ff4001878f0f22156c3c587a11e96056c09a8b1702f2018c53c415ba64a1b642cb893f20b61a54737875b0c760b3404e84c708cd000e2c583fd0f1e1e443a08e7b1e960fdc09a837328ce1f747bd81790d3a056c0af806300062c5c43443f78f221e843c7878b0e824c9429c86d90b2e24fc82d86951cde1d6c31d82cd013a3ee426384f108c90f3e9aa8118856f0f3c8148e8f056d0fa631f86e51af10f5e22990f287a70f4458543b98976206a1d2c3d5162d0dd609a83739e06144c86941b5826a162c29c8fe107fe144c0ad815f0f1e1e4486987411cf63d2c809869d036a1f740bc843f00050b46075817d1fb6226c3e3412382fa03ae99280eb1ee2048c1688a5f05a24c940758f7114c60fe446d925b26060c5e166871314cd0b461f982d10842048c1b988f111ca0f4c1d2880f0f22144c8f542d186e60dd418b82d111810c5e1dc80eb0a92164c0b3865d24ee12b496b8143062e43fc41188f1104a4c8c1a487911e2a4fb218bc65d095a164c16683b90246152418b93230f220afc38983f707a22a521bac37301d6496c1dc81230a92197499b88e511f223c425693f286e715242c983b90f2a0fa41dc81230cba0b3425684d1062f2a3c55c87930c2e28aa0b7cac517b9048e0b783f301d6048c18b84210342405447843179182496c168d30313e20b3438989f882df03ac9928f7102de06841b982d11b062992168d32501d63dc418b837310ca218c0b781a102d6383c2a4859309ce298c26682d114ce1144268844f0c8e2af424442d1a64a03ac7b8837314c646ac0b782d126dd0dce1dc932102dd0c5e1f980eb062e10849928f7106e60dd49c988d886eb0fcc18b842106e63bdc4704373862e0b441eb932501d63dc452c8771062f4c940758f7102460fcc1b9416f82464c940758f7113b60ee41f489f082474c9436c80eb0a92164c27385a5291a059c0d58f191dde50ec93b857b0cba0f34061849d1c5e023422584ad01e6440c22b831708d611b429894770d2a1a942ff86bd0ce20ab41fe8e910f1a141c2a187b5092a2ae2079c4e70b8e174c2e786c50a62015c21b937481d705bc1ba80eb07524e0c07940eba64a05bc091837501d6151c9c5812f1f9227a21bac12301d64c949c5814d025e1abca4185490b260dd4166858f08f23cac32e85c5095a2bfc82f82ad079a0ff43c787910e824c8c79a8a8e88f34c940758375059a163c091816f0b2615243578f3b08264e2c0978479101a239223cc09d098e1a2c85987ff0e6a071450f4375a64a03ac0b78547271604bc36f935906ea3b8c1dd82c91f763f843c885130f421b6c7b788f086eb4c94075935906ea05cc7c881232906152427385a50ca226942bc86d50dae11e441188e511e2176422183a90c2a180447c86690cc238ca23cc0eb264a19444d2857926b20dd47c8812302de520c2a484e70b4a11e41d48fcd07d228aa23cc17310ea2a3c22184738c2a13343d68a9486eb0dd40918a7311c229e41fcc3a907d10dd6091816f0d7e3dcc4728893151d048e0759325271605342c985490d5e3cec737912702464c94075816f271604bc35786df18aa0fe477187911f7505be99280eb271604bc0b782cd0b1e0dd4406894286eb03ac992938b029a05bc2c985490d5e3cec163d1271cdd05be99280eb02de2474416948312964e6449f82c71286390c49542c785de4e2c0a686af0a92)) (q (ReplayFast.packedGroup 6 0x10ce02688e119da100c1f08cfc87a304a40d0843307a204a221bd337077229321e8c3d10bd6340c26d859109ee185455a43d18a9a4cdc1e843ff81ca4c2a1e8c0e903823db21d2c543096d06763808959033a22bc02680fd0d6e054c8d1419d87a2256434d80e90f5203f42a483a5033a250c0e29471102e204c4a5812f0f561e847b0419d905a20c41f1819d1296443c95943d1834245fc49f8163213e03f42a4804d074a0f4499b895087a3013445785490b2612ec896874f2646252a1b9c1491d7d04a622283ff0dfa29b422283ff0dfa28041b9844507fe1bf45288129026611841f3840723860f4447f92f70cd228e456882bb0cc23762094c13302ee04a40a9837719090f460bb8c6119aa053c01c80331c162f72094ca87026605dc0948a9b05c20ddc5c841298b3605dc36c83e503560e741e888ff26ba3d6c8df851f0252477a1ffc00314c20dcc382800313de11ac1ff8f1908e50ffe001843721fe4d641ff4437800623a4099843688f3152499b443782ee000c21b8aa088e705f400192df15150ffe55383ff154111ae0bb940c88cf194c591443780c610da222c3730e021bfc22289db088a0fe45014445888a29bc2338f23033e11ac7ca80fc88d7111432e84ad009a15240dac8db036a3c42233c44514b2298ca048fc501fa013489d88da888b0fe4222445787ca4d72225c9012332427c225444588ae3c8c0cf83e71e422b047d480fd0a92111451d445782662a24560870d0e2a20248c2444b809a03f221bcb9717ae31821fcc69b02663f8c3ff87350aad0dce1b983f9086e112c500845708cb0dbc230c3e706c1115e22b80fd1b220fea22bc1671b22152c22b83e706de470c66593cd1979115e5368d9122fa2a6c54382e108ae1ff47b78abe88af2a1c1ed8775068b337c1a2444b86e60fe4382443786e60fe44ab44339f5203f21fcc3f90dfa000c4f7808d01e71bf40018a6101e605f47ed869f1cf61ffc9898a2281e71bf40018a8b0346165c0b392771542000c07988e921fe496c55383ff8d4e357a079c003110622040b3854d05820ee455393372246357c96b858f013a04bc0a181bd00420d243a28433039e1fb42bb925325f9023678c943b03561b642cb84e91dde15342dc81670dfa169400183d309ce49dc7678e2f011a2a9c079910311d20ee455043f98dfa0fe21b9c37314a20dcc1ff892f13a2000c5228423056229021ffc003148a24bc6c889d087f72a6c536831d150d0ea675f81dc86e70dcc1d486fe8113152c5b2808887530ea41ff83fb0e02108c4ed43fb8e021fac0978423140627a42a6869b0f7e510407e804d118202741fd442386de05ac1f3874728f640aa1ffc937075225644a1869b038a204c3d083fda62624aa1fcc00312890ea61d48f1913b63c642a683f907c60dbc204802f05a6280c460937707f70f644fa43f99e320fde00189ee87533c6448e437386e60ea456c8a9b14da2a1c170838d87b61a6c1c643a987520dcc4ab8d9114010ea61b9800315550dce1d4870107f20dcc50189e313b627a42c8919103460fda1b9c2b114e62964544869b038a204c3d0931314310ac61588a6f14be1b4c0d1859102ce1afc1b980fd25e614e48d586e686e716442a68593009a197493b88db095a06d4532863d013a40847d681bc85631afc84f80fd009a0ac44808a9d05820f6c55d42b18a9a164434d82b107f6164c549926510260dcc54742b18d36164415883fb83464dfa158c2b111c90fe61d48959127e250c49b8591034652ea1fbc69b1f410fae50189f524de27c21ecd33707af27c41dc89f887ab10146e143d3800636e4530909f15510ea61d48701009a1adc07e8d090d3e275434c8d9112690ea638083a911820f4616083bba3fe33b21d4c3e5035636448e08f5b2386147c0b881dd29664cdc1d2c959115e1ebc4a7439b8d2a1abc846817c86f3505c2bd4375950e45f43bc4373897e4c8a18bc59b1e850b6e42780d916610b560a082ed20fd0b4630b936c859b02f42cc8e3e857f449c14142bd8c36019411242b7800e0f5a0e2c5911f45057e7a287d282b7028432082628007000ca3140eb8e9206da001c3f3000610840ad80eb02fa14e400181a1057e0f6482288d482b73f44001d3250b2e0b44075800302fa14e40ad854d24b616e425684d5059a057c4ed89f113f2185420a842d0e76110409786231df62014a0a89c882bf4c945a385970a9a16e4075817d0a720b440af8a6311120af4a118a2b151e1b241d482b714f1057e07593250b2e496c0e282d102fa0b345a3854d0b72135430a841502be188415e82d50752389a16ac4d5095a21d454a9423085a4eec81a42bd8db237ca0e2d09b084640d20afd25b062d056e0af80eb02fa24740ad904913d1056e075817d13e2056c34a8135264a1b7c30a90cd20260b343c88c551fb1057e001815f038a0b3487f80eb02fa41241cd41c5a1fe03ac0be84d70cd241244a58951096a198468f415f800643fc075817d02be07144a18a8f152a185423084b51526135c98341c5a64a07c400190ff01d605f40e282cd073616cc83941c5a64a000c87f80eb02fa0fcc7a9851f178e030c15e815b038a1a5462a83ba857b252c9968950838b07c41bc8cec82bf0b4407583f314be054c6a58e068007057c15f800305a20fcc0e288e511b60ea41e882dd1b9e) (ReplayFast.packedGroup 6 0x1b6431b40c781da023415880c702ee04cca52826284cb323437a81b111de3dd45e8825118dd031e0998177018e054c0be830f18f2099464683458dea0c8634f8c8e84cb08e41298259048231bc9f5942b18ed031e099817704723f74063826501e60c3c5b7431f9a0a33ec64e40f38a92139c2cb85a50de21bd49b98b672946049423880f2861f1bf494142659da61bd41324303880e3212161cf8318ed0ac6076808d05621bfa159c183232d098e11c800311ce026c630826317b90ac60bb87010562013415942b18e0205dc15882b382a603f409a8c60856308e40bb82b1215242bc7ee85490b2608e464e8bdd04be4d04682862f26e61952158c2391fba15242c984e70b4a3b4c76c92b10d1a425c71f94b9164d09966378c8d04be2f42131d0a9215d083e1ea8e0283d33da40fc803f0325077e1f38408838b2cb402d41b983d60b0c64b416f8a963dd47c2813e8253049c90340f38c56195a063c5490b2e169466182cd0dde528a046c0ed011a031c079895681f302ac408816502d22eea079ca6d00062aac07c80fd0d3e3f6c73d87ff01e503e607680f90472152c5fe8a6d157e185451c862103d6358207cca6d15b21a6c076934310261e84079d3131471031e07981290dfa031c07c8a6f07a24bcc1f488da81f31bf406386b701fa068409d869f01f239d40b7890124b62b2a07cc23901d2026c6338beb1986481a063c6fd0a9a0684026865d095a031c53788db1af23c44455873f266e156486f8a66818f013437e81b9018e240434d934310261e8498988d4818f19742568239038a031c56984d1159619643208800818f068406380f90e3e1c8486f87410aa2284a0e2c04d0472071405e86592695071632e863f07d21f7c34a8fa683731974256804d0dfa153404d947512024cdc34d934311e223e440b88130a8618543d587a126e2401488388e0825303cc37e893701e6256434d81b9009a0fa445740f3800625142a6800314c216940d08239084223a404d8fa9155203cc165865d17ba335416681df0dde2d9a079c00314c210844748aad0d360fa2046c08d14da24dc4ed800314c23644432874714b21bf4158408d81da02340018aab1402255c6c88a9b0346059c450889f047204a407e858b02760fec34f8fdb07ce0dbc07987c703aa470c66592b7157e1dcc3a48f1b05be0c0c750831f037a170412286150c3a36fa094c0ed011a255c0018aab140208e444f88a10a9603cc5438d9115360b8476d83db07121e047a8834481e7059c7c4408d81e6023409480fd038a1bf40b78a03153a108c18e8a88838b04ec4a187bf0dfa2562094c0f3011a04a437e947b038a280c3a382b11511071611c86fd0b2601342a485a503d227a4460869b038a026c31f82cb28822054097876328be3b4c13185c10b9e1a347c282270caa0b3459341e98dfa51ec02687470b221bf41588a7311c218fc7d182cb013608a41de4129811a01342a4859301e608e44a188af0dfa026c4ac869b038a510440a812f0ec618fc1658ed31db20994958868f061e425c6fd40f3811a1bf409480f3037303f40b7c6a102763e643e08813268503ce04686fd01e604a65018d9112b103ce046804d0a9208e436f80f31b22230404d863f07b2196405e8c2281e71b7c02685930472247445783e51e3246fc1598f5b127e478ca5181710f064ac410790970c7e2eac2038dd6811b000c4a2800313de02340798700811b023438040ed825205bc0768a51147a3f1c77140ed87a604a40b780ed14da06e437e8a6e837306847ca80fd009a236c35a8a6281db04a40b783d301da04cc0ae81a103820fe480d8c3723da110c56c80fd012a1cd42cd87410ede52940dc858f1592194414181e906421a547378b8681db3f1c07680fd0d3e0e8a076c6fd009a24041dd81a10a8e30dc07680f11cd9110e2a3841888670f8406288e087a705bc094800315562984099815d0342000c1fc8c3723da2ab404a87330e6a165c07287410372163c5528651149e452455343759a9e432a0cec9251996082a0b7c19d025205bc1e9837506de33b220dc36f05a606d21bac1a106ea28e21e9c16f12ad0676382816f8252067437e86df02de3b8a1d2c4e7158905be0018945074a000c530842111d205bc54583d3293a357a1e9c5970a9a16e4256800303423ea455484e702d616943288aa10a8618541e980031516139c0b5854d110622042cb85a50382140409f841b025e104c2198aa70886293c04194168867068421684410f461e9486f87410aa22c4a0b7c003034210844748fa91552139c0b5854d0b2e169436c816f09ce15342d28c55154218541e9c76d1a050e960018a7502c6153453085970b4a06842108db907a623a42738e6315161b641d2816f9abe02740b743a58a9a4cdc55083a5154d06d61f18408833b1c040ce893714de0f440da88da87a3496c0268a6501fa49bc53141b594de06d435b92f31a1106d6074854d14de197425681b4833b04a4380819d07a210cc07e813b0d6e1534222836f0fd64aa402f803302aa049c225846124b61d5c3df846b951e49bc549446192021efc472444b87c60c442048399091a0d7a222c0fd0896111492d80fd02763e6429c8e7b0f821ffc409937124ca29f2222d18d213d10ce02689010d36235c219836f0fd604bc7f194710ffe239498983e312b5))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13b44da4781899a1eb2341cb831709198e5ff8c04861b0c1c18642858d2a1abc3d141f191ca0ecc46b41d78dfe161433184fd0fb21e847a5828503ae07c460587c309fa1f647a5878101f907c6470918511e1075e14281f107ce05cc34187ab033e068c0eb88e501860b043e78a8e8f571eac2c284fd0fb23d2c60587af01fa1f0e2cd872114551ebe27e87d71cf61d0409a908d0fba519c7dc8695082602548778a2e8f5723542c2873711e11a0e0b983e703e20a142a0868311ca290c16089ed0f291a0e1b584fd0fb23d2c2c282d90d06302c3d5468391ae23541d99456850b0a1434184fd0fb23d2c3c080fd0b361a0c9a68a2b0b0a3a0c53c428589fa1f647a587c3050a16a42c2838103561b643c083e50f5e0e7a3c0d0d7026a200c50c438194e63a0c50f4285850a0f3420190ed201a2902142c37d2386074c3cd8381060a09ac7618285100228143c08a189003185c70087df880e336a3e1c1f106d60f9c0e98e01201a290a3c0c37d07b608a41d989fb0f011ebe89b8ecf01f91eae7388a048cc7161433187a9927e3a0c495472d8972130c4a8934f129d198e33183e702e61a0c3d587cd0fc21c9c45784cf13da1ea2331c663056a24ba331c6ff0f5e24fc497853f0cc622bc73887951286030c8e046638d7e161433191f712a212e42d0892a8cc724bc2d4894307b6198c1d98229129e1f0c2028d9704631cb411847c383a636b23d7c1f107ce24bc4a183b3045239c445792f703a619a44a886611b651eae16088ae8f5303ec819894a8f4b1a4c103817121591e8e84680fc8f2b161404d84cf274d08c62ce8e9b0f6208c41178b41011e122c2df80071d9e109a3c9c41f03611e4630a85350b0a447c926851308821e3e27886c68f1b0ad433090468cc7130c3314787907a000c43e43f787ee259a157c2af21d51e0e001899885db05ac0a082ed27f91de642780e100aa1de23c0c1d3198d1de62ee943306cd1dce78b82db1f151dc61f3836d0d0239423b7c16728391db60b38f9c8ec731f46f084f11be1097e6998d8d04be2fe2342c4b90cc21a123a3c1a11de90896878861b00ca20143ae82248e8b1a646e647198e323c3a375d15120d5113653b8a7f089a29ea2c6c6430b1a1baa3a1c12f02961efc07e473f825e052c387815701f91cee097814b160e03f2390c4cd00c61e8481b8f4b21423d9a07ac0f501f91c7e35f909e8e333cc43864711930e262c93789848dcb1bf44d744638f86156c23146238d32188a36ec53b026a05ea36dc00313191b5e00188368dab413c07e46c99d0e26ca360c3b913651a9e26384cd153d1a362a691048d171534870464780ce3c02317cb9319b6088464b40f199ae2f7c0788b988c571d54814462396c63e5a309c15d0342162c09a8f331ef517fe26b93fa8bd704d48f38f7a8b9f02842588e49021e30c22ddc6bf203116ce9c28ef327b1161e00188b68ab3000c48845578d2a3b4c9794551a85e3b8a285c15d0a82423a283c62f04de17d45ab44f78b7603f21a2caaf068909166d782451ac1104620784111b0912ee31784bb0f6113a624d8090898b18bc5ab44bb8db252e225bcbd1183a13c461244af98e63272027c04f03120dbc0c891da85131a4c312828913f9082e2de85bf15d2082a24ac23904651226042826d22ad02960528cd488fb00d494e4473847202da096c12d1f15111689b86691dd2428c222446183f607e42df9176889715a487d44458c0e1292053c0a70f0d110e10482070b7a00140fe4423840e08240078b3881df25dc1018992814f16a4a3640a581de30fa000c0a50002029a145c69901f903be0778b968513312c145828918a50fee1298e3087f332741298d0487d300f438c43d984d2453a1eac18b19cd0f4626783d087a717d413a878887a3130c26488ea877b17cc86843bb9cf6161a1d1c03121850d165588ab7097e2b0a187c66115a10ace7668a9a84cb26c44d484af1365098e33089b2848326c420a89a8818318bc31c80c1046d080615686870c2e00ba0dec63908f903ce5e58be109e22faa076c58b1f321f1c3e08749102606f42ae9300818f15340b38196811b0ac40468a6d00061bf4530408d81da023415880c701e60904132817702a6166c11c82630de21bd41008bfb007211fc23a93ef1f0251da100c24101da08e4063808d056203cc1328263040205dc85482b28607053c9f792c084c70ac4046817702a6166c85480ed04720c3c7a4803927de098c9f286d924be0b0e08f8d0484c708e45798cf1278a098c76742658e0a08e4203939704ca0c7c37a8cc084cb08e42038177275242fc0808f491662359c5dd424181da023415880c701e604cc132830318f204cc0be8345191a0e8c12982590482167463782c327d50c0e076808d056204cc06380f30605099611c859b060631e4132823904a609646378bd11eea148c0d8430386061c12079c1770472165c37e948102a642a407983bb061e4d647a443bb82ee054c1dd810f0cb90eee1dd817706f630521ddc17702a608e47ee85970b4a028411c8b2702a642a4001822f226e3a147378ecf0c522a921d1c239191a094c12c824118de4fac63b803b0a460214737925e818f02340bb80c702a65202063c0ed011a05dc15882390b36520485490af018e0c3c10082b28713094464e430f84722fd45b793e504c7) (ReplayFast.packedGroup 6 0x1bfc838819f0b0a064c09787e3036e1a5404d903b0c760ab42678687040248da080c1d11b22059c3cb84cf05821f848a180c3195e30e414d866b197d00c60e880370282208c0b385a911aa04040c2819124b2100c0c581670b5241c48e181d51dda15cc0258021009e00c401a8407190106160c28405020207440b381d5006e050446a879b0096188403a80350fc904060c68407031a074401b81010282059c0cd81930a96188446488d5080a470c3cd8155243200fc652418d830a100c0c281d1006e04040a0879b02ce23543108799031e06542a580fd031a1c7c46d418d91b223249b641858282063204cc16720e2470c0ea879b0ad215dc06a80d901321e620b6c005002213e20a0c1d1006e05040b68227028205b40e89411020200dc2d584030c420b4c16d8d9102ce41c48e181d50f3615a42bb80d501b202643cc919b10a2490a04cc1e11d5e490c08d809909b105b60e8862128220b4c0b38f17020200dc6c881c300da01bc59a82ab0fea06140b688510ee5061607f8e9303090bd62e285d7109a1ae47a742ab85a63abc23e82ff26a630440b6907f24024fe20e1d35d0c420b4c6c881670336064c232854b240e0044103894d0716283a0a0c1d1006e05040e1822788061dc20e1c141080e05040e88101282200dc2018d9102ce339483891c30f36070c17e86210f3228145078a191b46287a0e1c5790ad2489490486fa828307440b381410386041420281d483870504080803703a2064c9cb84050326059c0cd854b1d8a364479b862105b641c48e181d50f36417c2b48577240e03640848041090a19a455781c32986283c50c8df5143d070e58e8bc30cc2186455c41418c42040401b858502822cd47b487f514564ab4405414183a218846c8816719ca040401b819b0326152c9cb814102aa00441038c0726a105060028039040e28d2080c10103a200dc0a081c306e2364459a8227005e2384472820307b610146c04227966a0dc446a903911c1070e08081d106e2364416c88d511ae07c4a3e418d8c4206320a0c1d106e204040c9941102820cd40e1840505b241c413a903a838707441b88621020206361a388d4828307441b88193028e05040b381011f3a504401b818d080a0b6483881d50f3600bc41281c310460d220e1c5770ad20b6431085ab09be070c87983d111922f0a0e1c5770ad209dca22903b21f2120a0c6c1d106e2059c3108193028e0404a0880371b2206340e186930f96073c13d827d0ca251120c6c1d10c42040401b8d91031a070e3cc88d4831b07c4144410183a20dc434082db02ce3c5c7ce80fd0a6a504401b8585038601b4103862102020784398832d1f16508c82f851b0a3a06340b6907f079a101406180d901fe52d417a86690c1e0c1473390ef04fe2abc1138d1b0b5e32443ea87670cda19ec155482d8cda379a182c62103a236440b38ce503fa17d42438bf5155e48dc68d410186e21884036820705b6059c7ce8d91020210143fa8305031a21441964305a77a467c0b680ff030a0a0c78d41c386e2059c7ce80fd06e2064c0a0868105b6059c78b8621060a078419a905f038600842028d95284209e481d430586e2064c0a0868105b636440808405060a070c3cc8850860b14d434982090232172425683050b5e39f45bf410186e21a0429a81671f3a41c40ea840920be15a42bb80d9021204040f390f316fe2abc84547b38b521a4c3d992da902301a4757803f24191dc603782db02ce16a483881d520be15cc06c85cd0bae1b146d84465a7f2044a0e1cfcf0a36059c78b819303863d5a0ebc1e70b8a07842eb86b30671061608280ff0fea3ef201bc1d108ca16ac0e8816706de1bfc0eb83e703aa3c8c0cf8eed238617742c28f711d2e126407e8037030a396c09787790fae1f8c1a487410d2a172c2e881b72076199404d8d4509c2194442d449982ce0f9c77681d51e463a5c0a38036830b075c791816707ce3bb40ea91c306de17743bc8825069100de2bb836f032e43f40c9851b06ce4a24025927b0ef201d416c8185006e4f520ebc3e706de1dc41b041d18b561c1425c81d709320f940d5809702b2074224cc4990972075c8a988e509fa1f647a581331e1a454c50f441d8f2610742ec86211add075e40884b909fa1f647a581d70b0a206e6058a0e902b302c50248118932075c46d429980c20b3c14c41dd84560772400c4e7295512e625c917f1eca252a25ccf1912862004408859b097216143e687d70fb21d04589812f1eb2252a408c4b91dfa2562400c4b90f53457c07e4157827616140ab8b128973075c49b4499a03e075c24c84b90f5213f43ec8f4b0fae1d042a0858510223fd4a049217141d1ea60d583e5237e077473f880106ee4d7225cc4990b0a1ea224cc1d71e32492c97b80c3102a13f43ea87b50932454c7838a95012e12e49e1449994ce198425c8499085a298a40ad24b01864bdc2c289510cc212e429f85af0faa1ed424c842d1295204652c8fbf14e5203e4ac83c3126d20361ed8942900345e40ee42bf8fa60afa0ebc1d7203d1f3e74f949085131f2c14447c3857640920ebc5ab03ad14de29b8ffa85db0db417647938d561e4a1d1c0ff07451ebe7b88cf8877b11fc1de47ad83ca363a27ccb6b029d0d061a084f887170c1c1c547ab802e3382314c5690c51063e201818e8f47)) (q (ReplayFast.packedGroup 6 0x4f520dbc025030a026c2c284cf034206ea0c2c0fd0b0a14d402285b10fae39ec0e881550b0a16c43ec87a1050a40a44e44045a822009407e85350b0a16c43eb8e7b030a01143f1849709ea1a5404a809b08260a6c52190ef15a901160c2804506e20094267812f01fa14d42c285b10fc21c9c98a913c830b009407e853502aa0b041eb89c902aa06144f84045804a504407e85350b0a16c43eb87d90e8239ec7a582ff026a0e6c02287dd08260cd40aa8585065a068c0db915d012a43bc60589c4866b03f429a8585004a16c43eb82ff008a1f647a5874102aa16141968cc510290cb660589c085ff03f429a802502aa0bfc48e43058022527a17fc5850b621f54072819885cb1afca374185899616142d887e10e4e1f6481b815500ca186464382e5030a111c21589f485cb0b3c8a342bd8572080c15e42ab8b621f5407290e6853703f429a8585212600920ccd135128501163ec8f4b0fae1d043ea80e5034204d40ae9095289e519a012c0fd22be009402288da832f16747f541578e5a1d2a022c0fd22be011407e81571cb61f5401280e503420662022c0fd22be011407e81571cb61f5c3a080250a6a0a6c20d836f03d2065c24b870f0c4246ac652825b1479065e1f1836f02d603f40978193297e065c87e9289256e0d9c17c8b030b7a109c35c8a09036603ca14dc025126e055c8ad80fc8333396452c4157804a1ea40aa89da8147396449f402581fa055c72d87d501ca06840228025014605ea0abc02502aa2302051c0a30a6a16142d58f050331028e14d81570342028c1f088e0853714d42c281d11cf62fca0ccc37105d60f8c76b8f3f1e4e4584794816b06c62dfc77586ff0a0e2c0c73783350331074617583e306d63cfc14d8f2882af05544518135211a13f434a87d9217a3d2c38688ba804b011401280fd03a2396c3ea80e5034239641b8858501fa14d472d87d71cf6055c916868105561f6c3f687d9206e286430b82bb0d0a2a04172865f208e29e2172c86d01a612a453c84d306ea29f2012c045055603f40e88e5b0faa03940d08e5901fa0c1c1be8e5b0fb224fc434886b00490aae1f1836b1e7e3ca407e85351cb61f5c73d858505d60a6ea288b7e83a307440aa81f18b0a07c44f1428582aa278a0f8ce831391074607e864903a1070e2d5927082f73964470415783ce07845bf412193b21c7c4f040a39eaa44fc453402b80d211f40c940258056009203ec6bf280d011607e80a3008a457c52f40458242028c02288e4804b396c3ec8f4b0fae39ec3a087d501ca068429a8135211a057484a94670fba1c344018024808b03f472d87d9206e1f5c73d87d50f6a2a3c30a84c90056250c1b88375152601145418a94808b134c983402b8c2a404a012c69702f6011403e802500561c5c3b4870905ca1392090c0a302aa27a2051c0fd014604840ad8e5b0faa1f5c3ec815711b603943da87411cf640dc86e8a5906de298c1ba8a650992416453781a307be2a0c3c88a670e1e4d3c1d98a3c82b705544ed813b1fce13244f841218386396c3ec815715ae2fb449b40a381fa028c090815b20b224041b881a3050a07c41ef88f11cb61f54072911f0a2614443ec90370fae39ec29a85850c2a13241ba86c708821e4447a869508262a5c24b42859cb61f6481b87d70e820dc429a85850e7e1c3c0c9805f11e2185426484470892143c3c7415b81fa396c3ec90370faa03941b881a30a6a056c1698409079a071c88f80c3050a185426487911bf22cbc24b428585a628ac113c6210c2e1e720adc3711cb61f6481b87d71cf61f543da80e5034614d40aa85850b56056c30a84c906ea1bfc70e83b315da29245418791149a125c27a84d312a5056e52383df05350486051837102aa2304340941101fa05542c289f10b5a185426487d50fae1f643ed87b51cf640dc3f6812105a60dd44fa859d269e02cc32889f90506198435d849309221cc45d241218b0a05544f885ad0fb61fb43eb8761099218544e883b304520ad43c6815b0966411c4fc89f50c76197c2ce844f09a643cc24193d107d2374a051c0fd044e396c3ea80e5014644ac45740a3844e03f4a0882ab1cb61f647a587d71cf61d043ea80e5034614d427185850b3e04d47aa815d0e8e4254a3387dd050a0e0c1bf812107660114015807d0816104c2af845b01461c6c385889118222162155c0fd1cb61f643d087d501ca0f7c88f851316b90a6e1d982b51575089e07e81d182aa247409a88031391070e0aa815713b5067e2e585d10cca35120c7c1e703c20ce20c6c77f050506162d684c90c324e320aac031203d04060b381d50d0228fa01bc2b92596334a018c03702aa00c402f810108020612080c155080e07440aa80310b5241c42b9804f00be0402018c155080605542038031031a07440b381d5006e36440c794c31732335c65b80f71a161274485418f8062063431082b913c9063601b879a830b2cd4080c101006105560aa8031080a4a820aac03703a2059c8e181d51dda06140aa804b0c4210243cd818d0fca00d49a9418d806203a40c64155830a07440b391c3006203a401b819b0326152c3108155007e10243cd87e5031b00bc16c418583a2059c0ea80c300623e7420480fd055a396c3f08727030a017c26780fa830b07440b3840900623e7407e8e5b0fb61fb43eb87410b56) (ReplayFast.packedGroup 6 0x16602c836b06de0eac4958979139228ec7e38a0e875701641b586ff075611b423780610b5217cc4ec813305723c3439a87391cf61c947ed80fd0cba12b469e922913ee13444f945f380b20eac236846f0b520dac4ed86ff06d616ac1e1808c8b5306842cfc061018a151c736446f88da0164480836b08de1bfa287cfc711b511be2d582b10786236a236c3ab00b21bfc1b588b712ce26f423680fd0cba12b40ae80610572031407d92950e4511b60ae908113190eae37f805906d60dbc1d58910880303f40a99116875716ac1d4c80f056105ee09a853b03423fdc39980e502f50a3e8d79158850b11dc5d64217920a2424200890280b3100c02c41cda5b630e20c4c0df1c9e401a078c0e30ccd02963f88a2e80b3101c05283710dfe03c419794c10c4201643cc818880b30824103820d0c1648c402c8e8881e303c40c4cb4319ae0b0446a40f183121bfc05280f1041218945738207041a182c02c8e8901fa0734191839904de19c20e6c209040e0164106860b1d122c0400285bd15ce109c24f40f183121bfc052819501e2152476987fb09be0c9c142822b073103c637f80a5031206541b880fd27920c8c1cc826d07d2073407886210d060fac04e835e839b22bc09a8c5b1716085c62b41958b2a18843cc8331064607d40fb8ed30aea0e64213826f04da122a0c4d4c1014904865a18cb719ae0a3c62040ad99020fa2052c407039a1bfc1bb85ab015a0ea409080a51d7615c472790070a1e11ba052c1210dfe0ddc2a685ab0312065423781690ae20292090c6ff06ee02b41d4818b031204821d4c1cd0a9a0dfc2c9838a824316ac2378b43039a46dc97680fd0d6e283c1d48eaf006a07fc64485c1128e04841828075060201442ba84aa87531adc182846c824304844bb8973149625c20e6c1af002d062605686ff06ee15342d2818918264b6c1d4837f0b2619743fd81cd07561e621d4c3770dfe15340c4819502d215c432f83770a9a06540b281690b4a304c96d836320fa18843cc826d00760ea22b8c08101bd062605686ff1d6e0ddc0c48b35015a1bfc2a685a501fa1adc64189b90b3e0c14236803503fe4d4c2de85c100a21b141808ea50ae212a62b9839c88db0a0c63592a3060104861e1813b024223dc61a8bca83bb26c431e89bc802f005c0ee40ad8dfe0ddc2a685ab266e038c056846f08da062c052c0a50a0e25e2236c6ff0b560ddc056846f168615342ca85b9266e038c1b1907d0b4a11b46098fe9032a03c496d8e2502ca4a92237c8b111a61394461446d8dfe16541bb854d0b4a11bc2368f4525ba12a2236c6b708da283a237cc830b2a169405a903108de11ec03a87fb00221adc2d48a0e815b1bfc310859506ee153499b85a5015a061c0c585f30f320824103820d0c163a2475d45f386ee204497585bd0b821b143d140ad8dfe0ddc2a685950b7202b42f9837f1d6a1fea2f9c0ad0dfe0ddc2a6933701c603f42f9865fa00e143e28788e08be71adc37f83770a9a16542dc85a5166a167c236c46d0dd22fc2236c46d0aea31ac757826f091511b61cb839509d615ec2368283006a01d40ff80110b5f170418040ad8dfe0ddc2a685950b720d8c83e80b5015a40c43fd80fd0b5e3c740ca45af8dfe0ddc2a685950b7202b481887fb0d6e11ec23780b50b4a2cd403a80110b3e16a62d4839904fa338c18045a984da31ac1cb839528a9167e35b86212356167c692840114ad167e35b862113aa11922afc209040e172400883008a1f230446d88fb275a3af48624507941e0f0c51d4503923a278c8dc89da89eb24744f19069118113961e182b0888f244422388b689bf0cbc19883231f363d0a265c03306050e0e00d84ca86ff152c1c1837e8997003c0038017065912ce7a084a90f324a741bf44a99e82152c2738ea500e9127e650821d8c5e087c10e8b9c8927264448692c7116912464c893ad12c912165058a150e3e25d2232c61708c911f62bf921688cb0aec6f6445b8266200a223c061053510ae8d591bd1245107e203840187c2080c77c43e9932a22dc4b382c123e10f5e8be92b487a3319c68481b317d50e6e8f08eb923bd0e2e99e81cc87073abc034929d09fe002492a8f9a850b0e0c20f803d05090e0e05c818d0be60a121bfc54b1d5e04fc2818f9b0292338c7294335a3ba152c09f8f431d5e0104867827b066a09f21b1c49f16610be617c92ce8677099c753415f8296152c19f815f06750d7e1f08a7c866b11fca22432da0fa4a7a17fc53f092d0a6e2a091cb0fb23d2c0ae8180850b09ec141822d0ca5057e194815f0a0507463e1893e828b0bac1af8145002a4bd20a2cf29045a08ac17586a903760cdc19c814d028a1ac475441bb9e5208ac793907d03ea07dc0ba8d9e836f120c5ac8484830b4eb4518415b8c364c62022c2591ba5009607e85350b0a00942d887e10e4e1f5c73d87d50f6a03940229411099e061436c8fdb02b6031416090d923661e545b68a67012a28f4532875b0ca2167422786951ae5061629a85850b621f5c73d87d501ca05547ed93c713b5011607e8535004a16142d88185008a1f5c73d81d1036e2bbc01284cf01fa14d42c285b10fc21c9c8fd8a7c836f1614012818515de504407e85350b56161401280e9008a16c43eb8e7b03a206140db84cf0fc21c9c5208c550d2a43a420991b3012a))) (q (q (ReplayFast.packedGroup 6 0x8c5048ca1078e1e1474e81f30d3a02b62f38d188103016402983710db20e0c3ad836b0c9e02b41cc839f28a60c8c2bb80810a1a081c06f81d1250a03c2056c0590c9e014c1b886d91a820e0c3ad836b04de09c40408151246200cc0c483e9004a23fa040c0fd015a2cd4573820700af10a424f4053880e03dc34a805306de0f8c02c86d90dfa1bdc37a895500ae01a4507808112f228e430485852302144c04bc0971255020678c8a0f032a0e741a78395100203c2034c21112f1015e07b80590dea255411680531e320d8c37e836f0d2a0f8c83e806900ae400404086ab0d4a1764091834f27ce2cfc306857509ba12ac1a28d1f1a3619d466c4123a79600d43108164810303f40a98081004a0b1c09d82bb18b501a607b80590dea255411680531e320d8c37b86fd07c641f41b786d902461aac35285d900d20d3c79793e70c1a08142ba839d09563afc05a8cce80d31a944aa822d20fa1aac2ec86c30db20e0c03483690a3e05d48fc93ca80d31a944aa822d0db20e54400866927964fd4034841c832b0e5414b8303007218a2091c36f1e321a541f180fd02a606540128123058f2fdc4eb419582a63c6434a819502470a5c1a78122852f15d462e8eaf25f2122a0cac95d116644c4483412391e64f2a07bc0590db21d6c029836f0dfa3c640ca900122e6053c07b89790422166c163850481ef014c78c81952002016436c875b07c60e0c05c8bf10ae2015437e836f01ee166c0918e6e81ef016436c805307c60e0c05c8bf106de3c6407b826f03fe5014148c9470ce106560298f1900b21bf436c875b07c60e0c1b7819512f208442cd8e6f00f20a148038e4f11dd0a1646888a5118646f445c4211804a28e20cac05900a60dbc1f182111f360e64737819504de0b8c675807904cb46ac10e8ca48423016437e805306de0f8c1a8834f032a158c2cd91dd187219a4774854f08a1065636c875b1cde193c0918c391d9207440ff803502cb0aec4f2412384de4f2a07bc1531902020607e8081121a26b48208988810326ac223896680a7101c0294057a7ea0632029c0570102014c1bb8d9116864bb4349840319ae32dc5cc82911a2212744a38d0b1d5a03dc4648d0c80af470402b412182aa234451682c123ad015e0298403168604843128c4119ae0a5c688405380a636441bb405382ca020434980590ae2038c976805700a6169c20186fd06ee0654273854b06fe14c4091879882cb100c0b241d184f609f42868ec920ca1e620e6c55f09524b6a0b2c0590db20ddc37e816507323c9434783350329059602c83770dfa1b640e692630c4a19a413589470c0a3ba4756860702ca3e6c2ba84a503a21ae42a5837f096609941d2828283a31b643ad84e082cb13ac180800902ca07fc29881910f31073602c86d904220e741bb81cd03a109962a5864f0ca21bd42808f1f28ed07362b9856f0a960732108c55f06ee016436c81d106fe084437a8501258a062c76187988423166c37d8ecb060a41b20e8c0590dfa065607e8171235e11f44dd4171804a45f484f8a6c820f1ff440387751e72396c24840ef9fee39ac84a40cb926e1004488407b8752244202cc0590dfe364478c807b0196013407e8979125628ec9568fc48197016403d8d91125625e451d802f019603f47ad81591a6d032e6c886ff1e320f941bb8f5b0a3e06ac32e949509be0a140ca407b880e016437f8f5b02e2147c8df83e520fa3c643d28d9106ee01ec065804d05b6490c7a9905f03ea0a0c2f492990f3200cc19e8c8105be264c077890f17460d2a065c07b00b2364437f8f1907ca0ddc7ad817102b2147c3d291c10356032c0ca80fd137a25648cc905280f701646c886ff1e320f941bb8f5b02e2147c8df907d0f4a470403d90ff05b6490c7a9905f03ea0a0c2f48799020e00cc1088c8104c906562c9819480f71bfc02c8d9107ca470478c87a51eb6147c0b88377019601ec0ac83ab0b2603f434c81d12526405c4d443ab80f6151c37f80591b220f948e08f190f4a3d6c28f817106ee032c0ac81ab0b72065425680fd0d320eac80b82b9085f07748d792e4875722dc8c68fc483a326c48b48a7c832b169426f8eab1cc1032e99b94b31ac60e64192819480f701641f28f190f4a36440e840598dfe016403d804d12f2032c09c8a3a8197013407e80cb12520dc41b792ad213e2832065c5ab12560dc42728a0e80f7032c37f805905a6013407e807b06d604c409c8a6f2036280a09ccf8701f904c635b89bd02ee054c9a28557057631fa03dc6ff00b2013407e80cb026204e4544807b140504e644b916913c504c64de804d01fa03364b38995275a1dd43fe828e81971bfc02c83ab0b56032c1b5836f0751032e37f8059009a032c48e83710d6e275474686211a49032e37f8059009a03f406580cd06e22562066c04d05a61adc3108a6f0d3e1192065c6ff00b20eac02680fd08da0dc40d085a309c620bc415893f22fe1a6429c83e11f96058c3bb877b0eea1df428a8e7b0ea61ff47cc81cb1f861b3409c8131019e03340658611085d11b637f82d3009a16941bb86b70a9a188423691ab290911be531926f14c911b61e186a1222a2dc46ed8e3503164b6c10c822317610eae1d5836f12210eae02680fd12220dc492d871107561b948c489a687571a842c48539051e1ffc73d824109e5) (ReplayFast.packedGroup 6 0x18843ef40f18406037a073c2030566037e6bb87cb0c4a1a4c6cc8ddf0542313a056c993131e0ec44bf409787b62662040c08d00b3016454c83af14d501661e183b514b900a6101822480472a641ed8a84802302041b580590dfa008c00880290d2a283c4bc8a3900af1f343ec87a1216e025a011c02900b2008c34a801101023c641b580ad00ae166c1f182d30db21bd407380df01e21a5414180af060618844ab80f713ae04cc30b82bb18f503de0ae805d00be50a4299912e81e31a542c280f125f24fd401a91f9023614cc25693b281e31a5431080f10a8213f402e87d900be1e847a590b7030103c648e87cd0fb21e84215850881bf037c073d2f927ea00d4089811b0c42127433840df8c4226ec488805d00be490439b829b12c1015e07e8057137624449a287e280af009402b8fa5140102b601180811e3200a416980590ca24d3c0598b0f050502060408011005201641bb86af0dfa01a2040c01106ee00a419380590d5e0cc4199802305a61b6420186fd073a06ac06f8b3515ce0176317821d171e088c652401180520164008805d06de4fd40048ecb06e24be475786fd08061bdc37a837f0aea122c040405d8806004402c80230c421bf41b783711b2200a416986d920fa0fd45a1822d0dee1bd414180af016617dc04084e70a961a943558db520da13fc0c390230ade073492c832d0bb210d402e853101a6040c30283451c750046201802300b21bf41b783711b2200a434a82d30db20e0c008837f25f24fd401a80fd000a044c08d817101ce12b426991af137626ac8c040118052016401182d30dea1bdc1b7907d0dfa0dc434a8283016603c41048625040e1a4c106855f0b96004405683ce81e318841b783710f3236d407e817113762e8c4d582411f1900a620180288103020407e4053894a129c2188ee88053016401182d30dfa00a41b5836f00a6283c034859b1cde1884078834f073209bc67540f18db21d6c2cd8e6f01e20e6c28f851d0a361464697907d06d20bdc07b81130236127426c860f0936399c767800d072a2fc207bc0af029e23ba078c4cb01e1014e0148d2f06de0dac011805905a61bf436c875b00a60d541a783571f360e641ce8e6f045a09bc2b9856f035a193c171908700b6172c102832d0a9e03dc675826481ef00cc078d3910a09014e014836f06d6016401182d30db21d6c029859b073639bc28e851f06d2188417b80f1029e00fc265879881e34e8407b850480a700a41b7836b00463c6402c82d30dfa03f40a98053004a015c09a8a010f3e315c1468c5a80af0b4449940538db21d6c4dd89ab1222472c3eb8e7b0dc22632014c02305a641f402c86d90eb6014c6a08029035647dc8e382db073e0e7404880d5064622b492186f9050500a602c86d900a60dc401182d30dfa1d6c02b859b134a041c6ca80f1168600a409789790242044c08d80c3095a059449385470245059657c89c8824325e4097864f0b36017c79585330242048e4938419138d0486091892a80531b644d2859b09ce00a43ad93a10a0a0cf413d9391072a044c08d84e90af5041e4778271064a0e62078c05900a61b6402b89a50c9e166c2778371060e008c16986fd0eb61b7c1be8239020e0e64138826f067a04bc9e4805f0242188479583d50a66012c08b84ad07e603c4091917d095e32c40bc83c70e2a1e1440487f30d9e1b2c2ed86890d45048e2c28ed481e303c48bf85850b41048610b91af12be151c0bf871510123f4a083c59b06460c94282862101ef4e443cc405780b21b640298d4106e2008c16986fd0eb601a402b8f9b073239bc138826f1b2a0cf40a880332791015e1b8806901fa0c8c19280df04122cd457382070b7a015a06fd17101fa037c0128c81012a03c459b8a0081e324ec20f891a81bf46bc0838fd280a7016401182d30dfa1b643ad83771b22029c0298625166a1a4c106855f023202b62ba8b7a814f1b643ad859b027e140473783bd0083010415f405381fa014c040c081004a1212040c96912ea25c425e896e80a703f4310817100a62e8c34f8e411b260a346f6405392fe107c4ae4023880e016437e805300b2020401186af00d1008e20180590db21d6c040805300520c1c1be8239014e06ac1ce832506463d6c011851f062e03f2011c6d903560e7c3ad86df06fa0fcc8e38f5b0a4a008c37c82710af613a40908978804708e4141818d2406008c6508a090eb207b2053c36b060e1b7c1f98b4312f2344c67e8211078e166c3c28e9d03de327c19793a08103100c0298081064e0164357869506d60dc436c839d035603f41f4802512ae04d41eb8a008103100c02c86d90eb6014c1b58371010206ac1ce80a701be2692053c05300b21b6404081ab073a0c8c192836b0f4a0dc407e86d903560e7c1c1907d0eb600a418386df06fa08e41f991c71eba3d6c28f81590a4a14b407886f904e251fc4568c81014e13a445b8023095e02b495394b11152018439e8492815b32841e585e5015903c6183823907e60a0c0c6803d004612bc65083c70f0a3a740f985e10bca34a2040c0590db21d6c029836b06e202044d280df0aea0e6413793cb0c4a2cd45738693250a137410e83451945037e2cd83250646141447793cb20120afa040c0fd00a6016436c875b060e1b7c1be823907e602047378f9b064a0c8c141818d007a)) (q (ReplayFast.packedGroup 6 0x26609786690c420d8c04a81f7065209b4740860f01031af402cc0590b121a648308f9917463a343e381a101d501665608a3b12022b4c30c878080971b34402875d0579004604086fd00b20204008804b12f2026402680fd209e28ea04cc6fd12f2013407e819503de0732025c0f100230164040804d01fa026400880ad0dfa039c09a836b06e20b4c827804b020629dc8668a7a8207058456586471581012e26b80b3022e046c02583d500ee07d43498c8081cf0dac1b8917f280e2562056c01106d6026402c80810dfa26f48d7804d01fa162434c86d3051e07643ff84131e261b8c31d8acf03b9004604c805901020b4c00880e7015a1bf402680fd026a054c35b81030daa29ba081c3af0641039e05685ab0dfa05944ac40ad92221bf402681308023026402c8081009a03f4008836f0dfa496c35b80ad0dfa0dbc2d580e72332185c3138a6e815b1884388853917461a7c71a80ad076244944d386e507761ffa04cc0590102013407e8011013226641b583710022037e4a18a730d7e0584829409980b2020402680fd009a004437e86210d6e2a740ad94848103041c51c810700b2020406f8103013205040bc836b020e45f40088957150e151c0b090290ffa1dd454382b319be0d320a0c10700222a6a04cc37106de0b6c04c4103820e037c0818a0100222a6c0bc836b259a255c54385470c562b6a081c10701be0dc40bc810706de00440818a70820f016406f808101d205040838011030e1f343ea80e5034a24ac0c0836b25b227220d2c0250b3624849a68a1a830f0dbc1b88a1f139228647318a0e820f020406f8107004a00440d2836b030e185c29f92d50fb21e84989869503a204bc77f81b11d5e18846388a6283a314fc96a87d70e8216144018b13126d06967ea81898b0a24fc39b8a78820f00441b8836f0c42041c30b8fd514b20ebc68141079faa29ca06fc9bb0102037c1b7836b131a24449cf80fd0b364d344d440df937626544bc808101be0dc408389110a8e01641698841108640a44038f39240a26c4328829f03a1041e08389110a8e259c0d283dd0c56412a06fc979132a004402c82d301be0ddc02c82db01020266201862105a61dc404c40df87e2025c06f40e7876a0ac2040d41115b20044073941100b20b4c040836b15360ed40c441d18806417a0c4c2b319be0a242018d86810300440739411010105c61ed83df13bd040e546937913cd039e4dd897901ce0dac4ca80e706d614fc1b880110206080c0b8891081bf080c15d80de82e316ec3ba87fd2051039e08389bb137a3bf44c6405980b21bf40c4817101ce004450f81d106d6285c1da94c3136d0746073805902e200440e88a1e832b07441b8836b123d05d60ba89408313016437e817100b2039c0c481d106e207b407e8a3b03de065438c41ef86e224aa0f6c92b02c217ac51d41d18b5602341da83af1419073618e8a0e832b04bc76986950dd5062607380f18022287a02cc0f100b2039c0c4897903020dac50a88c50f9a00943ec859b0e4228420c0c011032a060450e419582aa06548a98a0e832b281c8de89c0831303c4073801102e2062451c816102aa16142a08e550b621f540728a1b21ba270a0c4c8c711a2055457e88b882e3039c4bc40f181ce00444bc80f106e20dac45289271242247c25c853f1c36244a078c0e701e228641b7892a81e3039c4bc80e7002203c40b8818903030604505418982e2055429f81891c3626fa0c4ce63139105c650e81550a7e133c3a589c081e3231c46888c302aa398c45c405981ce004402c80f1282205c41b588d1142a44ec513417180b250445058a1d103228da078c0e701e20dac458897712ea25ac2c184cf0d7e2e8c8fa40f18022039c4b4896d12ee3bf44ba405980b20dc40b8405981e201640b8d411124d0166a08805906de287451b8a0b29320e3450a40f181e225b44bb896912ea3eac4b540f186de2412073c0f10dfa039c0b8836b06e206240bf8061032a05542c2829b09e906567728a868313255c4578189127d05c6073836b01ef26ec45b91af0245039e20380f10dfa039c07b8011030e05e42c287cd0fb23d2c0ca8171103624da0b8c3af02e1065646d9153115d061e52f8a9b08b6250a073c0f701e2004437e80e682f3061c04640e786de100c0bc8155011a039c0c3c3af14d9039e0aa8a7111c60b3c073417982f205fc0c389e31402062635f8122830f061c35f8e63024629b20c3ca59059e0ebc8ff417f91fe46349134179953616141c041238a7e185c81782e681ef048c07b410780222662078c40701e21bfc008810702fe0dac0bc4181875e02320bfc10702fe0dc44808a89258e25620bfc0110dfe03c408381798b560ac454e83af14dd05d62728930829f07d400385490b263e3c1c5410781e21bfc2d58011020e0dac0a78165876a02320a7c5ab02ea0ac2083c0f10dfe00440bc8371020e0ed415d8cd4820f100c53988e5020e053c3cd9026820f0684083816482f316ac15883b502eb0f0c52f4171857233520b2d0770e9e3d449d6414f922e22f496389dc820f06842f683e10b3e24e2078c407020e0044201836b057603c44ca41078022041a090c123131a0ec40904123859e22da083c9bd0576041c090c98d0d36185c6ed910f1ba9041e4cc83b11319040e04b899481e3025c07840f78c2e) (ReplayFast.packedGroup 6 0x133c84c4061a0ae376a02dc0fd20ae1d1202ccb4f169a016a011c01107c60be40a282eb03762dfc07e40178022008c02c802f036a005c20483cd07ce25e4025892b139228ec8d480e5143e0ed49fb84f680b3008c00b801100fa1bfc2d280591e320f9c0b98f211e46075477685730aee020428e85b90fd2127403d849d011200ce0308032811325644a183b50c2e382404486211c41022615286211b1101ee4728901076a35fc70182a51c11016637f807d002e0164044807b1406025c4ac407b80f6018404b89e9076a01e45cb409782ba018415c80c5212a1d3c3a88f4b0e4a1b7404b80fa80f724744a182b900f5022602c807d1182239448082bb00f70f7c044405980461bfc2d5807d002e02b405282b100f616a402c40ad80220f8c17c8145217a3cfc8a58b01252d0296008802307c601f400b88af118224042878145027101f600b801100f902062d2836724c20154759805b01c210c42db84a280fb244445b806100f22e52038c02f2541008e011802f00224a8446a402380fa004400b808100460aec470806100e102261da8aba80e3334c76e8033080a30f41518cee80470204038807d0022008c48088e50c2e0ed43108e048103005c49f807100fa004400b88af057225644a183b5101a083a038c07d0022005c044808111c2018403891c1006733b45ca90c3074600cc5ed81b318bd01c603082bb19a63b745ca840500e21a4467740898022005c03e80810046004400b86ff00fa020404485a5118205ec58680fd0a924d92040c93f010202261f287a52429020635f8c3b123901f60088017132a244401188b680574bbc500402384060d0200bc02b0046005c02585ab0fd625e451d8099143d00ae01186ff0fd60044346805f002e01f41f3802b01fa020404490c101590226040807d07ce1fac09780891539020603e83e70fd626644de808112cd00ae01180110dfe1a342a685a502d6139c31087f9080a00aa040c8b70da6153406280810e76077499b862101c610146284081880a048203ec7eb0d1a017c2d5808100fa029404c80ad9406240430b83df03922b02052ca9d00fa02043f5812f011327a40d0859111ca031430b830d14be413407e86991f3241841ff87bc80fb020403e899881031774250407d937a259c3f5812f0a9a0f7c30b94c7131a413407e85890d32418435e944a8047008c00880810b5601f44e480c712f2022404c8a3a8113005c50f80818102008c2a680110b56005c04480c702ce1ecc90a8a73151202661da87430561025e80180fc8113005c03e8081002227a41ad8a028103008c0088089132a059c2a685a524b2025c15d82030101025e420942c811301f44b340238046012ea088a38804750445438017012e504403e80110046022402582b913f60ed456c404b917e23f402583b501fa1db40464089a8222a6a011c6bf2822029405681670f3641c48e181d5011203f4a03802304060262044c56902ce1db404482fd1afa217a056d41102e227fc1da8e02814b238c15c8203044a2a3204bc097132902663cd8d80812f22dc15c8203044a26a2040c405184101f600b8011038201f4017929080fb004400b807d0102185c3108d0328322a22040c1c107e24644677407d80221bfc00b89950a9a16940e083f1012e2d6c96d80ac8097237c03e88fc802f004400b84e70a96012c0b5904d1eee3e7c0da9105005e1bfc2d285930c4220443fc87e480b3280c1e189da8057164c2a580590fea00aca18404b802e0044025802f0dfe01642d589790a0e0ac202cc54b0296053c884404b8022005c02c854b09ce1bfc2d292db080a012c31087e480b3152c37f85a52542238410182bb1841012e19d815f06fd005e008838f00b203f46c88017005e280c4f188c10d32012c4f8401780b2005c0088d910dfe272407e80e70a9a4cdc46080e3200e2cd404040599b22016400b80fd0022029401780b5005e004404c80cd01d603c447040eb8d32068429c80ea819b026434c81a10a720d7c1f088e126ee18f404e8a5921722f9c097827515ed029607e8d9108120f34066897911aa029450c40cd816a068429c80990d32033407580f18dda29f2075d05b0eaa41da066c8f50c7a0d1c15d85e91b9102d606689bc80b336440088059005e1bfc2a684050c424cdc07186171a1a10cc62140ad84060f846c040598dfe153499b805111aa28ac1dc8a3280a318841a34017802e014401780111b22016404086170b4a15343108b6125b5020690a89e2802f014400b80ad080a41f200bc01100a209cc2868207016a1bfc2a6809501fa03ac0178011080a06bc00b8099010204bc74a87e481d714e4134802f055a10148ee85b9095a10ba05ace4f236e064a056c05104e609a413b802f002202d437f8b690a9a101431091090732049c952816903362cd43f24051802201442e285cd03c607840eb8ec50c3e1fd417a405181fa364402880ad01cf280c4e489f513c6230430b82cf0c7a131c29c86bf1c9502b600880510a1a081c20483cd0c4226e44a68a2f11aa1bb44bc409992022a243f88aca810306842c58e771f310166a088a0080a302d4008809501fa364437f854d0c424cdc884812f00b201440cd894d02d2081a028c0950a9a4cdc05a9109025e016431085a521220c145a9920700a21fd404c857301023a9202cd2ad00b1)))) (q (q (q (ReplayFast.packedGroup 6 0x5c169801100ee077c011896707be266204bc01700b60b4c008807703be025c7b880fd0afe259c4d485ad0faa1f5c3ec87b51cf640dc541837513664d3c4d84077802e016c01180a700ee05540f880a902aa1f343ec87a10a7e5164814818880ef005c00880230146029c03b935d079a14fc2d58033018626c490287d50fb21dd43d082e912f1030e00b80b3018501de4888967132a266403b80ca814f028c02d8f7101fa009406f40a38046022400b82d3002210244c6815507e1025e044898c8047005c1698011036a016c0538097004600942cd86d90112005c07086af134a315431d81f10f9a1f6c3f687d501ca068405480a306be4254261854481c324dc9a68a62804714fc02d80a7012e02240088911131a210c4b380e101fa1abc62a89b11292160493c812f0fae3d3473d802313290386421853f0afe396c3eb8e7b0046037e2bf80afa35e485c4bc40a7802e004422b409780b6022400b82d30836025c01285851ee2029c34a8a6328121b1a04bc01700b6004420d8089131a26a47b891af099203f42bf91410d8e1f5c3ec86951cf640dc62a83751361022605780970112037c1d7801119d9037e0aa8943237a27a2069c58525160ff2057c05b0112025c0aa8307002e0b4c0088409036a0f3428180a99eaa24fc29f8156812f016c04480250b360c1c00b82d30022033404b80af008204fc37a80a8815f152c00b8011297e421204bc54b015e42140a18096819b005c169859b01661944054c07d0505025e0978155012a02a417f8849109613e2044c01700220b4c4d4861512f218848164077932a0f744b340618b3204fa02dc0170dfe0044169805b21fe01843348a3b17520aec6e54061802e1bfc02680fd019a004402d935d07ca0f9c169806105b6034c03b8089026a025c3df80de80ef031c34581670a9a3f3c5d3876501fe4fe2030c011002e0b4c02d935d0dfe496c1f2804d0166135c08b80d50236165415b8061006a01da061c01705a6365406140d38b8a07842e984668187005c1698011006640e44bc4099897e186439740618c960a0a02dc0cd002e0b4c00886ff009a102407e83cd00b60f8c04c80c300c224ac8278a1e80c31a64069894305760ed430b80611ba9026600b82d300221bfc204805b07c6033402680fd0b56496c3f5868d025e017c3ab809908d5034e827879f13d102268bf94071285016e04480170dfe013407e82d3002210241e680cd00b6030e501879f12b1016e07e805b012f4ab47e2892a8113005c37f804d01fa0b4c0088409012e03341f88017002215345d0804d03ae2d1c340925b0a72138c1698409079a48b475f8021248608ac13d827f03ee4a6495c86531d0218b4194809324ae030c06981590112466450185a30342072c3a787511ea21cac3dc844d030a4eb42168a28819b1bfc4de8017009a25e402dc01705a6004415d861700b6371a065c53f21da1d3c3ec933120ed025e0658a6f002e1bfc02680fd0196033404b898c819b005c92d846e81971bfc00b804d01fa1adc1698011081216ac06584e5011a1c7c1d780cd02a604dc0ba83e3127903362d5808d075e1c7c272801724b603341f18a9123122a3a066ca77231229ea065c017009a03f434f80110d6e2e8c3108e188103210c01288a080fb152c75791f9253a04fa03dc8b712ce214c4cc40718b163f6c09d8e76806f05ac99782eb1e5248b46c58d5d0f5900ce5438031132900be34a86af01e900ae29c869f027642e200bc017005600bc01b801100e201ec1f381730196075437e8957006626ea038c017005600bc00886fd00f60f9c2ee8361114201c203dc017005e00dc37e8a8714720b041018225157d00ae017802b002e1bf4500407182e60f9c77681d5238601ec791402f80e200c400b85ab006e00444218841005e0f9c0b98f232386032c0ea8eed01860d8414c891100f71de424c8348805f01c40188011006e0b042d580f7005d01c601b802b0022005c267807112ce00942c287970fae1f643ed87410f423d2c3f6807b13d201f448e8c0b139101f67cf8f71025e2c4c4ed407b8b3600441f181b501c2032a038c037005600444b389e30b0a3a0c038402f805e334a01bc02b002e01ec4608031116d00ae015807d006e0b0400b86fd253628e430b8081080a4042040c6211a1900ae01583e30022032c30b92d080fb00dc00b807b8dfa23fa01bc02b006e005c0e080810a7e0b9c3ea87e101ca1c9c03e80250382031403d850b00be36840664081802206d415683e301961b6429f82e70c2e1f6c3f688cb0c76020434a90bd0df6166c07e80250d3e2632040c53f27620b9a01bc017002200ac01b88b711ca1f34012858507be1f5c7aa8741115e3dc47cf8ff311b500de0158011002e0f8c06588b7004a1f342cd81450fb2236c3d091bd26260c24457869505ee3e7c2a58811198100ae00b86fd005600bc0408011254100ae0408017002200ac0d08037281e2a1c267853f004a16143e688530b360aac3ec87db0f421fb4070c2010c763ac47374037859e334a015c1c1235e048c01580368103005c37e80e101960f3447f8081116d03860bf88b6819b22bc0cc891c819700444ad40b58b560ac2056c1330a8e03ba052c1bd046d025e07e80cb112e276a044c69907a102060aa88e1118214f4478407d92ce039489a899880f7) (ReplayFast.packedGroup 6 0x3dc41b780d301224aa4028910881a70dbc03e854b0d86512a048d43f221101f60b580410a96139c22886c30b923dc42cd807d012200441b786fd00464aa47cf81050216034c1b2943f06cd034e3348eeb01a60c3c51240d3939e2bd2048c59b0a9601ec04886d12109032e1df83ad076e265a048c14301961b4403d85bd01a63dc42cd807d0d8617342e5816b0a96139c212813f0dde49d40488531050210d492140d38b361bd43288425027d032e16b804080b302ac22994ac80831b0c2e485c700f605ac2a58f7109ce01043d7805901960d9c1b280d30c0214c49a8843501be0e4c64c40df8b9a172c2a5859b09ce465c67883bd027e13fc37981431ed5034e361816b09ce152c065836506ce0a545028add15e62cec1c987f681971b0c77581c51696281202cc0410f5e1b0c0b5854b09ce0dbc0658eeb0c060d4c1a7856d0ade0e743228b2900b21c745bb821f1409032e1b7927506de01043d780d301962dbc80540cb80f60104273854b02d618043618531086a032c37780d300f601041b784e70a9605ac3618531086a1ebc2e685cb0b8e166c04380211eee08d4678900a81a701ec02084e70a9605ac30086c30a6210d437a80cb8f5e16f42cd84e70a0204fc0a1818b1e3e1e6450280cb08fe12ec7de40cb8b9a172c5b78bbb014d0106008927500f6139c2a5816b0d8614c421a80410b9a172c2e380cb050609f404280211eee384a065cf710b3601f2060c0c11bc637a43378dea8183030433c86731bdd03064168de481532d5433b867d1c99025e33a867f1c910106328807b0b36010413886f5261204fa020c6f50ca2166c2808041027d02462a584e702d6114404886c30b9a172c298857b210a10d40478fb480f7166c0b5927680af0554046403d807a097412d8be6807b2f4c1308ca6806308f45e684f1180500be12a824918ea13c46cd4023a822008c1b7836b007a0044017803102aa28f449791bd22a6272a018c02f002225f2017c03d00460dac1b7802f133225e416291ff075a2632017c0250b3600442ef80568047008c0188979007a2664008897d07ce185c0e9836104523a5c16c8da925ee17f41318daa804700bc011803d00f500be01189790c42008c01e89990046259ca088023174600bc01e801113520b14114931b099226cc04b89b10b02190488640978b4e134c1188dba805f00444be80238046004401783cd201a24bc7aa89d0805f504401180250b3600f4008900d140a1f344978a430fae454c73d8a3d005e032c19f812f100501a62cd84e7232e33c459d80ab0dea1bc423a837911dd016ea45823d1999008ea0880250b3600f40088f7102de008c03484050c420c3451e91ab0111008e01294110b3605ac011854b1ee200440b784e7007a016c202830d147a2d2c05386f101820b348cb406982d63e7c2a581431742067201ec3e32822004401e806906d6192476b8f291e7e458404b8ff90d5a16d40fe4069807a0f8ca088011244a4824737846123b900f6a08803d06d60bac19b8339025e1a5435787e301f900f60088069147a01a401e840706de004405480d312f902a6502869519d60d3c3109237263e12ba034c03d01520dbc0a98025080e16ac034898d18ba0d3c31080de815300f41b7941100ae26342d5859b080e0dbc05486f519d60d3c31088cd01bf07ac64b8ca50432324a054c4070152026e04d824f04ba337204dcc9704ae329a02bc0570c4246ac681862123561f7c1278ca480af0efc03b91ff193a09443e680570fae0c6c90e403d807a504436c83e300224034502809b1479034e3e687d90f42034a01ec03d01fa00944c683150f76330201ed41107c600f4204816b20fa1b6400884e70a96166c9248ba125520414088810b08223afc1cf91370af6188406f92371635037e29386f50c423304066d1ab163501de1df81eb193900f61f1803d06d6016a01ec03d002225f400882d9007a01dc4c68011019a3dd491281f903f648249cb803b0f2603f450488b701e609848e640cd819a06e44bc40cda42622c203bc03d038626f201ec3e303860044066803d14a60044012859b0db228142ef8a3d0136101c03b409b99360c5466084cb172a08841098cf5246a32ca01ec0cd0022504416c8011004a166c2ef86d9169605542d5859b09ce01dc142809b019e354c05b921f007a141434a8057141d033e5ec8bdd049e2f4a011c54b004503361b783e300b7016c20440cb812e1f3c95b40c389ce1664058933281530fe48ff40a796de3b8467840a397de33c204bce9f2925022691c8b41247501de310807900b9016e00882d880a351241b2402382924c5a00bc97912ce26549bc89a88023016c37e8023002e0b4c00880511471008e008801705a601dc0ef80970146030c0548097002e016c169801100ee077c05187cd0faa03940448023004a029c0d08f55223e071c288892b0f9a1f6c3f687d9206e1f5c3a0853f0c2e1cb415d80cf0d0e25449a78949129e252c097844108be49a2054c097002e0b4c008807703be028c05480c3923a27242c2873713e102a61ef80970146008c4a18a1f0b0a1cdc54740a78f9a1f540728a5f126e44ac4ed40a380b6025c012859b002e0b4c00880891ee2152c066810d0c4232ac5074097812e01dc051801705a600440ef80231222259c4cc8adb01ca1f5472f89a88147)) (q (ReplayFast.packedGroup 6 0x184762401598aa02f2009c5672391003e00681e522a9001600d8011017a008c01980150db2004c02c800f0072001402a8057a41207e401d80e080ab00340118011017a33c43318403292e41f41cf8f25004a3afc7a08ec6800b008c00880bd000a07e467891970cc61be437a8057017d00e61038d950886015405f8cf108f60462007c011017a00cc0098059002a1b6400d8023001e081c01c40599ed246ac310923a8073064c00880bd004607a46788b3b232e198c37c86f500724c44773805788fe525c09f80248027003400a86d90066006c202907d073e06bc0d684071f162634007819306e60092007c01300da003c0c940158066006c0118011002a139c2a58bfd00b2015c96d918f167a2c5202bc011017a008c031897f1302525c1ed822900ad018e1568011017a05540318a550766274c55d4063802202f46498cad048632d202cc0150a9600cc00d859b002202f45fe919723a22cec67884e700464b6c331949702aa1bc403493a4802b00cc00d8023002202f4012897f130208a44b48015290e0a2457384430c2e367200ac025002202f44c082290046525c4bf801512ba0f8402b8207166a3aec0314057880a35c2019c01b0046004405e913708c2108c0198d3b00ae01b4037810b02220414039822f24361ec40478059094e149c5578ecf04be0094a4b4073801a004469d913703ca3afc4c680251d9e18840664057801a00cc00d81e500ae2634012906d080e44a40c94057802202f401980571a76118489b8085011e149c7678ca900c7101c0c94057802244dc0c187b1011e1b6420381931952152c2948ece8067004400d8461017a00cc02b8b6f27d2044a02bc0110046108c2308085046616fc2e3861f0f32283a019c00d002202f40f28461226e01b431091ab247202240428b591a5a1b641198af30b3a030c978401b94da1bf436d8a60801f0034007816c802b36440118011017a16ac00a91af006626644d4898d075a0b847b7880b0ffa15542a98390802b1dbc07e857f004602ba006c843002a00342cd801b081a015c29f802300c604fc34a92d50fb24df443640638036015c011853f25aa1f64445886d10621e848c24057801a006c37e88a0803f0efc046401b802a00342cd840d0036210c001884528fe055443787870ff6520c0a5885d00ad006e0e0842106c50036031800d109e17442e585c30ca6006c30e807310ee21fc43c84bf0c2a18f400f8e4480e7000c2e185cb0036187403185d10ca60034427883f106e18f441a8c8b003f1354383401b8b86018c2e88653001a0054206801b003e1fec72780ef00e621fc43c8f0b106501ce001884280c700544278479003f1c1c006c00d2822004405e85d10b86196c613801f113a20f444683c50c860284611401f802a10346b280e4801b004400a884f081a00342e8801b0b86166400f8063016d007e00a85d10b86007a031c6551ebd007e2cc80ea802b00542e180630ba203c43294015813e000c41a807316d202e404f8003001a007c00d80150102469c41c40b98dae027e0398063081a17442e180b910fe226400880bd0176196c4478857168e2084a0f809f1852105444340bb80e6018c2e885c30caa2da205cc0b905164f5c05cc0b901e202ec43c40f180e6213c2e8840f0b9619945be40b988b202e405dc5c300c6174432980730baa1acc006801b002202f442a82331c7237041248c33168e02ea05cc87b24de21da040c063001a007c00d8015107e1a6441c40738dfe018e42180031106210c0398063002202f40128363033e213c2e885cb0b86134c4468657184e18744428641014230ba039cb4706c6018e03180810dfa018e42180f50f0e213c87f80ef0b2e51fc006801f000621ec43780b902a203c409a81a30006003400a887700e61fbc0318879171a2da432893ae8173000c42790ff01de1034006801b0a9a4cdc05c8879223221da07ac155108503c64148003104d03be40e8003103d016e02d82c281d719549f040e58ba2006c11980c681c32fd413f80bc818f0a0459380bd92fa02f406380e101ca294a070c0c70dbe3b8c52840c792fa05544e8897d000629140118a411ef225f205ec0bd14a2031c4be80e10f9a1f643d081551ef224544e68fe481c3038452040e7a8223dc401240c7817a25f40018a45018e294c7b8802514a1031e05e81c314a102f6070897d018e039c52086bf0a9a000c05e8a470a72138c7718a45148649bc1728d9114921ff44e8933702c61f2452640e7948202f477180e70ffe39ec7cb892e81cf3b8c05e869920de24ba063c003017a291c77186990b2229141da904f0f7e41ac097881710261e8406382e51259031e05e8ee30da61a641b880c7216e290477180bd0d3214e43e284f3148e138c35f86e708721ca42d189cc81c325f407380e114863b8c05e8003148a413c3df812f0fd624ba073c97d000629140118a5081c325f40018a4500460dac1f18f3f05d63ca45288ee30dbe192420490bd091a0cdc070804d05b103869559233046502f607080bd0aa2291402688d6817b291c77180e701d202f436f865912fa3c2c52440e78a9210da072c4e51479038607e8a45000625ea04bc2ad012e02a206fc64101a72a8c00189ac8123166c97f407d80062102028c1e522d90106028807d05ba0102028c07d0d86172403d816b0a96) (ReplayFast.packedGroup 6 0x4405e83c50066135c3108e2d1c6e248c34c8e348067004405e863f004a0f14890402d95a62b2c5d486410b9d005e26a86fd21fe009402680fd000a004405e8621005a19641f580170c2a00cc01c8a2e802f252c55a8ac1026a028400b40398c2e162c019894f159604d4033815d0d3238f2019c4bf0c823912016d16f128e3b045cd4025809a03f400289110a76008c4bc82ad002202f44d480670c3200944d88241097e19043d38448804b008c4bc89a90c32001448880671ea6135c28d8621080e38445de84b5020a1b22011c005002202f400f8023122225e4016836b132a00944d480670c361b34402875d055d0096011804d01fa1a64012402d804601344bc8005122203f400880bd02a626349a281eb0d3e00b46379225191d00b6011898d002202f41e080258dfa26f2011c6fd004628ec011804d01fa001400880bd12b204d456086210c32019c1628c7b18c62eda011c011017a0f140118011017a188416286171ba9008e00880bd078a013407e8005125604d430989c921fe28cc34c8f970f8e1f043a48813004628bc26b8acd1455008e1e281bf0aba163200fc011201a02f200bc3c501d9001600b8979002e00b4011801f06e200940028011017a0efc1b792ad0a7e05543e687d70fb21d043d086cb0d2a1404097870f1391007e00f8023805a005c319401f803e005c0128978803f00b400887af1ee20014019801f00460c246608f090629007e008801f017900b60168017009500ce00b8978805b005c92d804d01fa28ec517926f1455005e310861700720dc43408033005a004405e8017247a07f42df85f51c2a3814130824b182e0f646d44017805a1014019803906e2064c8718011017a0124702801708461a4c312804f048636a2027cd3f18920a846b54017806600e41b8802d080a38340f181010d1a192400b4049865250e42214039807200b420386210c2e381201cc6210c2e00b401c8033005a004405e840703d20124121825d177e2d646d44049805a101c00881e9194900e600880bd080e07a460b825b1ab500ce0168407005a042c088806f0066188430b83d300920f4c60b87e5002202f459a8b031cba167402082b721e6060c2b580390489012600886590e061be476f8b03164a381460b8039802202f4124825b1a7e2cac25d4033805a04140858011017a1884019829d0f1216f44a38b031a46310c1538cb8806700e492d804d2136188401681110dfa042c00880bd174600cc682843d17ce0f140508ab28067003401c804d0a9a1bf401681110092075c2028105232a3a342dc85690aca496c0858011017a013c600809307c23e2c1768032809f00e40168405022204148ca8e8d0dfa012492d810b002202f4222804f0c922b9401e404f80660f846874039802202f4016810b007a003401680110f1217e474f8f69263a042c01c840500de078482f810500da04440278ae51d7e1bfc0088ae5226e03f474f80bd1a76014c575834500aa3242027c011017a300437f801723ba39ba00bcb8701ce008c00b403982161d7a016c621005a018c1b8801108c200e2024c011017a46ac0348ba280730034016806306e2006400880bd0092021401c8af300ba3e2c276804f00b246ac0f58057245e34c202cc0591ac20fec6ea405980b2093c12e8de880b335a412b8d4c80af46ac1df8ba28093018c1b88011017a48e48d58077174500e6006802d00c60dc400c836f00221fdc042803900da01bc7c58ebf09da01f41cb82fb00922c843d54049877a06440c5836f06e2004405e8049050e15842de8e5d09fe1ae400280fd03d62bc4599831915f500e600887991da2046423d87031ae900b60318011017a00b41b78038809300341b8801906de0044036804f050e13b45dd8702805b004405e806306e2015c310923b0cc6086403183710022015c05e866303b6006c8cb836f02ee48ec3cc8215245e062c02c883b1a720efc1de8c690102311c6a4830b005a17c4024807f0816350c92a868f023a1ae4277813c80c7018c00881e90d0207f42f785f50521018e2048011017a018c00d8b6f010a08cc2df85c70c3e1fd410483e300e5018e00880630cb2496c37f40638dea10240088063000a0ce46368409002202f431087f506b200e659a803880c7003437a8409002202f418383110fa2018c83a943f232e3b1c07c8128810335446a3407d801a062c09640738022028c05e401f860e007a034c307077e02d2030c9eb0006258a01ec03d063d0156680826117c500ce320863f14f5007608f8d1c8033006403e8880803709f467880bc8033004405e8863006607940f38069073201cc2e981e10b8a006c00c805500c2355412386551b49006600681e503ce0e642eb85d3003a002c00c81e30b8a101c754834310cd01ce1e083ad10e1006e0f281e1002202f48cb8cf10b8a174c019865b08fe218c2eb91e9003501a60198863002202f42eb81e503c2079c2028cf1080647a418840338066218c031c405002202f40f281e119e207840f3840300c500ce01981e503ce0e6443a403390c6004405e81e503c2079c1d6803300aa01846aa82471b4a101c031c6f50621018602a8863002202f41d68387080e380a02ac863002202f41d681e5080e369a019c011017a07940f08cf125c2079400880bd03c2465c678847f10c61bd400dcf4f2752))) (q (q (ReplayFast.packedGroup 6 0xc408786f9003b020c7c1801c8063009c37c804f0b3a00c2013c59b0b3a009c563864100c71be45f340278592166c2ce802717c62f6437c86f7021200f412690e5091a03cc91980770185009e0bb82c90006166c2ce8bdd17c62f6437c86f7076e044401e824d17ce018c5c090e5091a19040798be117aa0ca4197802701122f920a1c0ff05d604020a0c5a50b260e9209fc263000604b209dc01f027504f65ac80ee82770ad466a407f8b3a01fc37d41138226401c05a413999ee095c67640b58b0e04e2053c0a7016903b64d98003023102760838117013a049a060c0c101d904e606088e880c7030403140178182005a030c0c100c104de060927c81a7030406940df8182037a09ac0c107ed04c606089ee825b0304a3c412981821a9a093c0c11abd0496060876a824703046dc412181820bca08fc0c114e904760608aa482330304553411781822512086c0c1133d042e060899a820f03044d0410381820dea080c0c107d903fe06083ee81fb030453040fb81822a2a04ec4c1013903e6092936a81ef105407840f58182188416e8de281e303c400189a881e30304550409d826a0272073c0c112f2000c51140e581821c02023c0c1273a130c26480e4804f011c0134097818207840f280e6808b19a404b403981e200e40228c1e8073098401c40f19a0a379412a8c2c81df0304073c0111bfa039a076c01125063562075c0c10e09039e6ac80118022014c063805105ba006a013c21b004d0026191800881cb000c4d140cf81821c1a043c05d010d007e00f8dfc80d305747fe403380662f1a02ac02500a900ee01d85f500d1030600f80cf01ca2d6404280c10c6a474c33840e5819e007c008805b01ca08ec13c8c9c81cb007c0088c95003e004402d8279019f007c00880cf01b7036c0728255049232fa072d32719a9036e8888bd8819f004400f80cd15c600bc039831300221be405740cd95c22c2412a8b10805f00bc6828cdd04aa2f9a017c0cd04c200ba066ccd504b22f72004c34f0011026e04d80e0813b02742c787ef21961054231407f8db201fa065c10f1fad028e35794b6811317bc044408780220b72035cb05047a2d42013c43f082e009c035401f880e007a041cca31a3a097468040699fae11cc2408083010e1bc405140638db6260a004c06300d200242d740c397aa2f241538be8806f0db401b404d809a1082002c0050841030624a801080af465c02b40bf831e0062044c18f011101665b780588153075c00c407380e6033c12a838880e7033c66a825b192d00e66168257181900d601683a0802f032c00b83b3074e260a00bc9810006296a009c3c900060f1a003c013002e001c37f40138e02004c02180350e0a02dc6fe85fe80271c040548705016e004c2fa8066802702dc26b859d0b72147c0f084870906004c0258577013601cc19581cf20fe035401c40b780a602da054d3950e61025e06080970cf602a200ac695002902f60298a68817708e49114091812202f205cd4a10179003600680bc806f00dc05e40a78472029a05bcacf017902d60c680bc8023004405e40b384723a8a057c2390975028e11c8e8a8143362c05e409f8472060a04dc2390a45024e9a780bc811f08e45da408b84724fa2044c2391fd9020611c8f6280ff08e431b407d8472464a03bc2391d3101ce11c8d7a8047008c05e406f84ea02f2036c267017901a611c81fa80cf08e40fe4063847207e202ec23905b1016614180bc80af09ec05e40558eb602f2029c6510179014605980bc8097165c37d402f97b2095c5f34007800e1bd400885f9163e00bc05e8ced17b6098467b400780223a7c00385f503fa00fc0d88279017a03f402b8011000e17d42624007805e0784008903b000e2c7c2de85bf0b82014420280530db2012c7c1839e80a7004405e8d2b1cad014600880bd000e2c7c2df85bd0b820144695805a80a3078400880bd0db2012c018cf8300b5001e00380e100223a7c018803f03fa16fc10582330116251c61c4007a076001c0088e9f080a00c419491b5002202f4572824c8063004405e81b101fa282407982611a524eac6324007802202f49049223000e349c1264007802207e4004800703f617042df920920761b64018830107c62dca018c6d900222d7a017c0111d3e2ed4467802f2412488c018402f8022233c191802f00a207f42fa840300a501460088bb51d3e233c003803b0062060c02a402f80222ed474f88cf036202f40288007007600c4234802e80af28240798249199231642788cd080ab00445da8e9f119e06c405e802f880e08fc07e802f141100c60d88011017a101c018405180222ed474f88cf036202f40fe85bf0bea101c02d8d2b006303f402880f304aa1d8c1308bce805f00bc0188bce80a73e6c73740519c3e12dc12c8c8d1c5213c471c404f8136341464e825319a900360068050806f003401b404b801a065a024c00d01b500e60068bba8067003483c402d801a3afa012c00d207d008e0068e668043003401040178dfa005c012804d01fa004405e8033004618ec72e8edf005a0f14311402d8cd22ea426d8d228047005c3348025002202f4310802309ae165471683c51752136c726825d049635ac6de8e9f226e06da011c0250046005c3348011017a00b41e29366806700144ac80170cd2009402680fd000a) (ReplayFast.packedGroup 6 0x45405a403180a202d2017c4d7016900ae26980b48053135405a4027821202d2012c1110169008e06a80b48037035c05a401981b202d200bc0d10169004608280b4801f002c27d400da95a002e0048052800f156408b40058f0603ea001c0eb000e0394076800b026a16ac001800f001a0232001c0050016000c05a80f1026a1ad408b400f8016004409a800d8012024c0058005001a000c09b811d022e44ac3a68e7b001e05f407b87dc801f151c9c5812f0831001600380ed002e0034011800b000604dc008800f0a562df409a811d000a1bb405a4011801a0ebc00180fc801f00440b585a500321534005836d001d006600b80230a9a0044006837d0016040400181370a42139c5bc817d025a00645be801b023a4efc0784017801a0df40058101000604dc4a38019002e3ab45ba40178032003401180e5075e00440058003026e03f413585970cd205ac2a68451128e19942e980170b4a18c4774837d02020db4073800f0c9a0aec2958db71bba37fc043852f08aa04aa011c00d0016000c09b837d020233f200cc61701cd003607280090006009c006801901f6008c0498005023a009408b835d01e202640734023800602d401181170d6a03c2011c00900220bac001836d006e3dc405083cd0dda04740298b9a8033001c076400d804e068407280070006046407e80fb001a0d7400c80b50012000c0158071023a025405e40198b16000c0348005022d00360038003023203f4004800d0126001408e811702ba04cc0568c0f23da0aa414987390fda4bf4078400d8022002436c80911c1e152400180fd003202d406280ad022e0104011800d0052050404380e0805301ec004809103fe0302013c00b0269009636c802e801f355c0a18c188017001c0018119004a03ac0088173001649b407280090d5e003c7c8809700a9003e3578b672716053489386af16ce1f4c9c5814d21fe021c053400b81d6002c87f80b50582134487f80b501e2133430a80f48017004407580250016003c0be90ff016a000c04e80f0801f43fc0b9854d06da0b5477d904d224644140e79337028e46dc06e8049001e078405480bf0dea031a005c0eb004a0044078800b0a9a0db477d904d220a4cdc097805f000605f48ec811c801700a40d3803102a200fc07c80eb035606a487f800b0b8e08dc0438056801700a40d3803102a2002c0758579004a0044072800905de008c013817c806303ac2bc80250a924cdc072802f80120244051402981ca03c407590ff016a15e4012800300124e2c0be802700a60272013c0f10006012c34a86ad234e2e6c08e401b8006006a012c0111e320554001808d003703f41d780fa800f03ac0728007096219842cb80f1085a43dc30a87b7206e14dc0be85492645001e2478003025a19a4003801b01d203240718c44803702d400d84d7091e19a4001812d01ce185c0788621096a391a003c01b0b2a004401280b51e32135c00380e501de00240298639017100961dc80f08037000c08e40118052006c0088027004a001409a4025800600bc7a58025022d009e07880b5003600a40088039004e00c201cc01101fd00c630a817d0a721afc09a84cd0582162c27185a30342058c062905d039233f468a874d0e9e06cc21d4029806203c4008801b000600a43a787a1230a045a018c0eb0022000c01880b5009a04c2018c03901e20044075801b000604a42a48593006100e607880eb0a92164c008801b24b602d42668031a64600be3a78029a0ba04d2013c3e10269009600190d706b9004600d8011016a03c4160802901cd00562cb80e4802303ac87f801101e2000c00d80150c2a150c35f8ffe802b04b43da812721ee0462008c5a50006165426b93591ea603c4072817d0c2a145c28f8123000e002405b80530b163c5c00880510826112c88d80150149006e001811e802f002401280230df5002600f8027005e005c042801b001202ca00dc0310036002401c813d1fad00e600d801f009d00c601c801b8062007c00d80da8063006c00f802f0036007c0458112803700247eb813b001202d400f801b01760484018847b007601ac26680f08063002405a82cb0036007ca45401b8912002600f802700b6009c01e8009003e00c2004c027007a007c0558009009e005c03f83310272334a00bc027003e016a004c03d003e02c401380ab0012011c03f4009804e007c004801b013639bc00b813a808f01f40274027807a009c01e8279003e356201ec01f005e007c004803d01b60334057403d803e2b8a01cc01f00e5009e042809e803b12d407640098b3a00242cb80f1008e12fc0694009803a025437c803d0dee007409d82610df200242f7808100ce00fc67b859b0b3a439436f832300c1002601380390df2007402e813b04c2039c67b806300122e7c690821b1975018e2ce859b003a1be409d826121ca33dc04786df00c334a468b8c650bc633a202ec11100b900e600e809500ed009e37c801d012a007c01c401d8df21674013801d0df21674065805b019600c67c1804e804f009c2cb859b0b3a00c44ce810b021a450432087d70f1633cc078403180c6165c2cd859d01be1904563859b0b3a15f429a80310df21bdc09780f321ca00f2018c1552282125c3f387d700c2156c3c58a20804f16740138fd7006201de37c802e80630174013c59d004e)) (q (ReplayFast.packedGroup 4 0x18e406340039d5e1f4c07886210bf6010c21380030d5e0392001c5fb0086109c075801100060014769832901ce186400782cf007a01945dc8bc1176e0e140368bb2801f03ac2fd8043084e00c4017800f01c900462fd8043084e3dc406780110bf6010c02a8047084e00fc00d81691f39004607580e7008e17ec021805501e2109c032801b1729000e024803b002e000c02185fb002211dc0178427134a033a00dd3f525d63d12008c031002200da00bc0e7002e009c1134017802200c400b844b00de00e200bc01100060484021936303c211c400d8021073e00d417880170285006e011801b024a01b43108044804300c403680388023039c0088025044d004601081210c4207849b1804300061cc42cc802b08e2004402240218aee0082015c02b1f6e113c778802c802300c40f0801100da04948a6803280071b6407240018006000202dc05300161674004803120ce03ac09f8669008e039c08186170c42385a02bc02f01d501562a5842680a7000c075802f01e2134436040518006041a007c00f2715013e2dc8565003212942968764809b039c01d82268097039c30b93068093089c0734015802a16e2023c02f11d90106227802181ca003600480310019005e00b8020807f03a403a403d81d201e201dc0e9010d00e608d80b4806f) (ReplayFast.packedGroup 3 0xc0008009000205740034003800603b2000c0010269000e026800501d50006075804d01e2000c000400781d6002c2a68006801703c402680150052000600080ec800b00a400240098b660142000c0010e260142002c00101e212fc02540038032000c2bb80291632013a001c029003239e40274001824e000407884cd00a6012a000c0570002002c07240018082000c078800d08b2121c310801f01ce186407286df00b60014183837d003a30ac715800108ba004a001c00d01ca00240058002801b00c400480e48007121c0018058800b0024006800b0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29089 : (runProg 6 (evenMask 217) (s29089,get4 s29089 0) p29089).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6673 := (m.poolC false [51, 53] [40] 0 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h28 h56 h60 h63 h64 h78 h80 h84 h87 h94 h100 h120 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29089 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3860,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z934,(R (R Z5306 u63 63) u127 127),Z934,Z934⟩,⟨Z1656,Z6963,Z1656,Z1656⟩,⟨(R u113 Z2604 113),Z7708,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4586 u63 63) u127 127),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1146 u94 94),(R (R Z5692 u63 63) u127 127),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1989,(R Z7239 u94 94),Z1989,Z1989⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨Z382,(R (R Z4903 u63 63) u127 127),Z382,Z382⟩,⟨Z1304,(R (R Z6236 u16 16) u80 80),Z1304,Z1304⟩,⟨Z2204,(R (R (R Z7364 u16 16) u80 80) u94 94),Z2204,Z2204⟩,(R u128 (R (R (R Z3312 u120 120) u124 124) u127 127) 128)⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z5116 u78 78),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1468,(R (R Z6715 u16 16) u80 80),Z1468,Z1468⟩,⟨(R u45 Z2331 45),(R Z7523 u28 28),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4044,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1005,(R (R Z5373 u84 84) u100 100),Z1005,Z1005⟩,⟨(R Z1778 u100 100),(R Z7004 u94 94),(R Z1778 u100 100),(R Z1778 u100 100)⟩,⟨(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124),(R Z7771 u94 94),(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z267,(R (R Z4708 u63 63) u127 127),Z267,Z267⟩,⟨(R u23 Z1164 23),(R (R (R Z5760 u63 63) u100 100) u127 127),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2038,(R (R Z7300 u16 16) u80 80),Z2038,Z2038⟩,Z2965⟩,⟨⟨Z429,(R Z4941 u84 84),Z429,Z429⟩,⟨(R Z1333 u28 28),Z6296,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u107 Z2232 107),(R (R Z7388 u16 16) u80 80),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3393⟩,⟨⟨(R u45 Z622 45),(R (R (R Z5156 u63 63) u78 78) u127 127),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1517 u94 94),Z6779,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7576,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4186 u63 63) u78 78) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1099,(R (R Z5453 u63 63) u127 127),Z1099,Z1099⟩,⟨Z1858,(R (R Z7060 u16 16) u80 80),Z1858,Z1858⟩,⟨(R u56 Z2750 56),Z7810,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4783 u63 63) u127 127),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u56 (R u23 Z1211 23) 56),(R (R (R Z5816 u63 63) u100 100) u127 127),(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,⟨Z2062,(R (R Z7321 u16 16) u80 80),Z2062,Z2062⟩,(R u107 Z3041 107)⟩,⟨⟨Z488,Z5010,Z488,Z488⟩,⟨Z1360,Z6420,Z1360,Z1360⟩,⟨(R u43 Z2249 43),Z7419,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3452⟩,⟨⟨Z724,(R Z5197 u84 84),Z724,Z724⟩,⟨Z1537,(R Z6851 u94 94),Z1537,Z1537⟩,⟨(R u113 Z2508 113),Z7628,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3710⟩⟩,⟨⟨⟨Z158,(R (R Z4465 u63 63) u127 127),Z158,Z158⟩,⟨Z1115,(R (R Z5616 u63 63) u127 127),Z1115,Z1115⟩,⟨Z1964,(R (R (R Z7179 u16 16) u80 80) u94 94),Z1964,Z1964⟩,(R u56 (R u23 Z2797 23) 56)⟩,⟨⟨(R Z349 u87 87),(R (R Z4848 u63 63) u127 127),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1255,(R (R Z6038 u16 16) u80 80),Z1255,Z1255⟩,⟨(R (R Z2101 u100 100) u120 120),(R (R (R Z7343 u16 16) u28 28) u80 80),(R (R Z2101 u100 100) u120 120),(R (R Z2101 u100 100) u120 120)⟩,Z3176⟩,⟨⟨(R u43 Z522 43),(R (R Z5064 u78 78) u100 100),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1408,(R Z6550 u28 28),Z1408,Z1408⟩,⟨(R u109 Z2313 109),(R Z7456 u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3528⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5256,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u23 Z1589 23),(R (R Z6925 u16 16) u80 80),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u49 Z2529 49),Z7669,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3864,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z984 u84 84) u87 87),(R Z5346 u84 84),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨(R (R Z1672 u80 80) u94 94),(R Z6973 u94 94),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u113 Z2614 113),(R (R Z7738 u28 28) u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R Z4618 u63 63) u100 100) u127 127),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u23 Z1151 23),(R (R Z5707 u63 63) u127 127),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1993,(R Z7257 u94 94),Z1993,Z1993⟩,(R u49 Z2902 49)⟩,⟨⟨Z389,(R Z4909 u78 78),Z389,Z389⟩,⟨Z1312,(R (R Z6246 u16 16) u80 80),Z1312,Z1312⟩,⟨(R u43 Z2213 43),(R (R (R Z7368 u16 16) u80 80) u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3317⟩,⟨⟨Z599,(R Z5122 u78 78),Z599,Z599⟩,⟨Z1487,(R (R Z6732 u16 16) u80 80),Z1487,Z1487⟩,⟨(R u45 Z2335 45),(R Z7534 u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3603⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4084,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u23 Z1044 23),(R (R Z5388 u84 84) u100 100),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1782,Z7018,Z1782,Z1782⟩,⟨(R u113 Z2708 113),(R Z7778 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z276,Z4743,Z276,Z276⟩,⟨(R u23 Z1168 23),(R (R Z5778 u63 63) u127 127),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2047,(R (R Z7304 u16 16) u80 80),Z2047,Z2047⟩,Z2982⟩,⟨⟨(R u65 Z446 65),(R Z4950 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1341,Z6320,Z1341,Z1341⟩,⟨(R u107 Z2237 107),(R (R Z7393 u16 16) u80 80),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3401⟩,⟨⟨(R u109 Z659 109),(R (R (R (R Z5164 u63 63) u78 78) u100 100) u127 127),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1522,Z6794,Z1522,Z1522⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7592 u28 28),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4250 u63 63) u127 127),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1103,(R (R Z5487 u63 63) u127 127),Z1103,Z1103⟩,⟨Z1863,Z7077,Z1863,Z1863⟩,⟨Z2769,Z7837,Z2769,Z2769⟩⟩,⟨⟨(R u23 Z310 23),(R (R Z4790 u84 84) u100 100),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u56 Z1216 56),(R (R Z5831 u63 63) u127 127),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u56 Z2066 56),(R (R Z7325 u16 16) u80 80),(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩,⟨⟨Z500,(R Z5024 u100 100),Z500,Z500⟩,⟨(R Z1383 u28 28),(R Z6458 u94 94),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2269 107),Z7427,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3458⟩,⟨⟨(R Z749 u16 16),(R (R (R Z5207 u63 63) u84 84) u127 127),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1544,(R (R Z6885 u16 16) u80 80),Z1544,Z1544⟩,⟨(R u113 Z2512 113),(R Z7648 u28 28),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3716⟩⟩,⟨⟨⟨Z164,(R (R Z4509 u63 63) u127 127),Z164,Z164⟩,⟨Z1124,(R (R Z5642 u63 63) u127 127),Z1124,Z1124⟩,⟨Z1969,Z7190,Z1969,Z1969⟩,(R (R (R Z2837 u87 87) u120 120) u127 127)⟩,⟨⟨Z353,(R (R Z4867 u63 63) u127 127),Z353,Z353⟩,⟨Z1279,(R Z6064 u28 28),Z1279,Z1279⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7349 u16 16) u80 80),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u107 Z547 107),(R (R Z5075 u78 78) u84 84),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1412,(R Z6572 u94 94),Z1412,Z1412⟩,⟨(R u109 Z2317 109),Z7479,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3553⟩,⟨⟨Z883,(R (R Z5267 u63 63) u127 127),Z883,Z883⟩,⟨Z1610,(R (R Z6929 u16 16) u80 80),Z1610,Z1610⟩,⟨(R u113 Z2549 113),Z7678,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z990,(R (R Z5354 u84 84) u100 100),Z990,Z990⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6978,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u60 Z2637 60),(R Z7754 u28 28),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4645 u63 63) u127 127),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u23 Z1155 23),Z5730,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2009,Z7279,Z2009,Z2009⟩,(R u113 Z2937 113)⟩,⟨⟨Z398,(R (R (R Z4920 u63 63) u78 78) u127 127),Z398,Z398⟩,⟨Z1316,(R (R (R Z6258 u16 16) u80 80) u94 94),Z1316,Z1316⟩,⟨(R u43 Z2223 43),(R (R Z7374 u16 16) u80 80),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3328⟩,⟨⟨Z611,(R Z5133 u78 78),Z611,Z611⟩,⟨Z1491,(R (R Z6766 u16 16) u80 80),Z1491,Z1491⟩,⟨(R u45 Z2339 45),Z7558,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4120 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1090 u87 87),(R Z5401 u84 84),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u107 Z1827 107),Z7031,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2718 113),(R Z7787 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z286,(R (R Z4752 u78 78) u84 84),Z286,Z286⟩,⟨(R u23 Z1203 23),(R Z5791 u100 100),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R u56 Z2052 56),(R (R Z7309 u16 16) u80 80),(R u56 Z2052 56),(R u56 Z2052 56)⟩,Z2992⟩,⟨⟨Z466,Z4980,Z466,Z466⟩,⟨Z1348,Z6340,Z1348,Z1348⟩,⟨(R u107 Z2241 107),(R Z7402 u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3418⟩,⟨⟨(R Z665 u78 78),(R (R (R Z5171 u63 63) u78 78) u127 127),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1526,Z6804,Z1526,Z1526⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7601 u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4310 u63 63) u84 84) u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1107,(R (R Z5502 u63 63) u127 127),Z1107,Z1107⟩,⟨(R u109 Z1924 109),Z7113,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2780⟩,⟨⟨Z328,(R Z4794 u84 84),Z328,Z328⟩,⟨(R u56 Z1221 56),(R (R Z5846 u63 63) u127 127),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2077,(R (R Z7330 u16 16) u80 80),Z2077,Z2077⟩,(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩,⟨⟨(R Z507 u78 78),(R (R Z5041 u63 63) u127 127),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1389,Z6470,Z1389,Z1389⟩,⟨(R u45 Z2299 45),Z7432,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3464⟩,⟨⟨(R Z773 u80 80),(R (R Z5221 u63 63) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u23 Z1574 23),(R Z6908 u94 94),(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u113 Z2516 113),(R Z7653 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3733⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4546,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1131,Z5658,Z1131,Z1131⟩,⟨Z1975,Z7197,Z1975,Z1975⟩,(R u56 Z2844 56)⟩,⟨⟨Z365,(R (R (R Z4875 u63 63) u100 100) u127 127),Z365,Z365⟩,⟨Z1286,(R (R Z6108 u16 16) u80 80),Z1286,Z1286⟩,⟨Z2175,(R (R (R Z7355 u16 16) u28 28) u80 80),Z2175,Z2175⟩,(R u128 Z3186 128)⟩,⟨⟨(R u107 Z556 107),(R (R Z5080 u78 78) u84 84),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1451,(R Z6594 u94 94),Z1451,Z1451⟩,⟨(R u109 Z2323 109),Z7493,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3569⟩,⟨⟨Z906,(R (R (R Z5284 u63 63) u100 100) u127 127),Z906,Z906⟩,⟨(R (R Z1624 u87 87) u127 127),(R Z6937 u94 94),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u113 Z2553 113),Z7683,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3879,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z996,(R (R (R Z5362 u63 63) u84 84) u127 127),Z996,Z996⟩,⟨Z1755,(R Z6997 u28 28),Z1755,Z1755⟩,⟨(R u56 Z2647 56),(R Z7761 u28 28),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z258,Z4688,Z258,Z258⟩,⟨(R u23 Z1159 23),Z5745,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2021,(R (R Z7296 u16 16) u80 80),Z2021,Z2021⟩,(R u60 Z2958 60)⟩,⟨⟨(R Z404 u80 80),(R Z4928 u100 100),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1326,(R (R Z6273 u16 16) u80 80),Z1326,Z1326⟩,⟨(R u107 Z2227 107),(R (R Z7381 u16 16) u80 80),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3359⟩,⟨⟨Z615,(R (R (R Z5147 u63 63) u78 78) u127 127),Z615,Z615⟩,⟨(R Z1513 u94 94),(R (R Z6771 u16 16) u80 80),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2360 109),Z7570,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4166 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1095,(R (R (R Z5411 u63 63) u84 84) u127 127),Z1095,Z1095⟩,⟨Z1840,(R (R Z7054 u16 16) u80 80),Z1840,Z1840⟩,⟨(R u113 Z2726 113),(R Z7792 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4768 u84 84),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u23 Z1207 23),(R (R (R Z5801 u63 63) u100 100) u127 127),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R u56 Z2057 56),(R (R Z7315 u16 16) u80 80),(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R Z2996 u124 124)⟩,⟨⟨Z477,Z4991,Z477,Z477⟩,⟨(R Z1355 u94 94),(R Z6364 u28 28),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u60 (R u43 Z2245 43) 60),Z7411,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3436⟩,⟨⟨(R Z694 u16 16),(R (R (R Z5182 u63 63) u78 78) u127 127),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1531,Z6834,Z1531,Z1531⟩,⟨(R Z2483 u80 80),Z7608,(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4365 u63 63) u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1111,(R (R Z5597 u63 63) u127 127),Z1111,Z1111⟩,⟨Z1943,(R (R Z7175 u16 16) u80 80),Z1943,Z1943⟩,(R Z2784 u120 120)⟩,⟨⟨Z335,Z4826,Z335,Z335⟩,⟨(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R Z5868 u63 63) u127 127),(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R (R Z1250 u84 84) u87 87) u120 120)⟩,⟨(R (R Z2096 u100 100) u120 120),(R (R Z7337 u16 16) u80 80),(R (R Z2096 u100 100) u120 120),(R (R Z2096 u100 100) u120 120)⟩,(R u109 Z3141 109)⟩,⟨⟨Z512,(R (R Z5056 u63 63) u127 127),Z512,Z512⟩,⟨Z1397,(R (R Z6536 u28 28) u94 94),Z1397,Z1397⟩,⟨(R u45 Z2309 45),(R (R Z7444 u28 28) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3493⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5245,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u23 Z1580 23),(R (R Z6920 u16 16) u80 80),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u113 Z2521 113),(R Z7657 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3760⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z4560,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z1140,(R (R (R Z5679 u63 63) u100 100) u127 127),Z1140,Z1140⟩,⟨Z1982,(R Z7229 u94 94),Z1982,Z1982⟩,(R u56 Z2852 56)⟩,⟨⟨(R Z377 u16 16),(R (R Z4888 u63 63) u127 127),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1293,Z6160,Z1293,Z1293⟩,⟨Z2200,(R (R (R Z7359 u16 16) u28 28) u80 80),Z2200,Z2200⟩,(R u128 Z3198 128)⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R (R (R Z5087 u63 63) u78 78) u84 84) u127 127),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R (R Z1464 u84 84) u124 124),Z6618,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2327 109),Z7506,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3575⟩,⟨⟨(R Z930 u84 84),(R (R Z5297 u63 63) u127 127),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),Z6953,(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2557 113),(R Z7695 u28 28),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3861,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u23 Z941 23),(R (R Z5312 u63 63) u127 127),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u128 Z1658 128),Z6964,(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u113 Z2605 113),(R (R Z7733 u28 28) u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4588 u63 63) u127 127),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1147 u94 94),(R (R Z5697 u63 63) u127 127),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1990,Z7246,Z1990,Z1990⟩,(R (R u56 Z2864 56) u64 64)⟩,⟨⟨Z383,(R Z4904 u78 78),Z383,Z383⟩,⟨Z1305,(R (R Z6240 u16 16) u80 80),Z1305,Z1305⟩,⟨Z2205,(R (R (R Z7365 u16 16) u80 80) u94 94),Z2205,Z2205⟩,(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z5117 u78 78),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1470,Z6717,Z1470,Z1470⟩,⟨(R u45 Z2332 45),(R Z7526 u28 28),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3596⟩⟩,⟨⟨⟨Z35,(R (R Z4046 u63 63) u127 127),Z35,Z35⟩,⟨Z1008,(R (R (R Z5381 u63 63) u84 84) u127 127),Z1008,Z1008⟩,⟨(R Z1779 u100 100),(R Z7005 u94 94),(R Z1779 u100 100),(R Z1779 u100 100)⟩,⟨(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124),(R Z7772 u94 94),(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z270,Z4734,Z270,Z270⟩,⟨(R u23 Z1165 23),Z5763,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2043,(R (R Z7301 u16 16) u80 80),Z2043,Z2043⟩,Z2971⟩,⟨⟨(R u65 Z434 65),(R (R Z4943 u84 84) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1335,Z6304,Z1335,Z1335⟩,⟨(R u107 Z2233 107),(R (R Z7389 u16 16) u80 80),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3394⟩,⟨⟨(R u45 Z628 45),(R (R Z5157 u78 78) u100 100),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1518,Z6781,Z1518,Z1518⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7580,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4188 u63 63) u78 78) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1100,(R (R Z5463 u63 63) u127 127),Z1100,Z1100⟩,⟨Z1859,(R (R Z7063 u16 16) u80 80),Z1859,Z1859⟩,⟨Z2754,Z7819,Z2754,Z2754⟩⟩,⟨⟨Z300,(R Z4786 u84 84),Z300,Z300⟩,⟨Z1213,Z5818,Z1213,Z1213⟩,⟨(R u56 Z2063 56),(R (R (R Z7322 u16 16) u28 28) u80 80),(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R u107 Z3045 107)⟩,⟨⟨Z489,(R (R Z5011 u63 63) u127 127),Z489,Z489⟩,⟨Z1371,Z6440,Z1371,Z1371⟩,⟨(R u60 (R u43 Z2250 43) 60),Z7423,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3454⟩,⟨⟨(R Z746 u16 16),(R (R Z5199 u84 84) u100 100),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1538,Z6869,Z1538,Z1538⟩,⟨(R u113 Z2509 113),(R (R Z7643 u28 28) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3712⟩⟩,⟨⟨⟨Z159,(R (R Z4466 u63 63) u127 127),Z159,Z159⟩,⟨Z1119,(R (R (R Z5624 u63 63) u100 100) u127 127),Z1119,Z1119⟩,⟨Z1965,(R (R Z7183 u16 16) u80 80),Z1965,Z1965⟩,(R (R Z2834 u120 120) u127 127)⟩,⟨⟨(R Z350 u87 87),Z4854,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1275,(R (R Z6040 u16 16) u80 80),Z1275,Z1275⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z7344 u16 16) u80 80) u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u43 Z531 43),(R Z5065 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1409,(R Z6552 u28 28),Z1409,Z1409⟩,⟨(R u109 Z2314 109),(R Z7457 u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3531⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5257 u63 63) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1599,(R (R Z6926 u16 16) u80 80),Z1599,Z1599⟩,⟨(R u49 Z2530 49),Z7673,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z985 u84 84) u87 87),(R Z5347 u84 84),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6975,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2616 113),(R (R Z7739 u28 28) u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4620 u63 63) u100 100) u127 127),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1152 23),(R (R Z5716 u63 63) u127 127),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1994,(R Z7260 u94 94),Z1994,Z1994⟩,(R u113 Z2921 113)⟩,⟨⟨Z391,(R (R Z4912 u78 78) u100 100),Z391,Z391⟩,⟨Z1313,(R (R Z6248 u16 16) u80 80),Z1313,Z1313⟩,⟨(R u43 Z2214 43),(R (R Z7371 u16 16) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3321⟩,⟨⟨Z605,(R Z5125 u78 78),Z605,Z605⟩,⟨Z1488,(R (R Z6748 u16 16) u80 80),Z1488,Z1488⟩,⟨(R u45 Z2336 45),Z7552,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4117 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1076,(R (R (R (R Z5389 u63 63) u84 84) u100 100) u127 127),Z1076,Z1076⟩,⟨Z1784,Z7022,Z1784,Z1784⟩,⟨(R u113 Z2712 113),(R Z7782 u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z277,Z4745,Z277,Z277⟩,⟨(R u23 Z1172 23),(R (R Z5782 u63 63) u127 127),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z2048,(R (R Z7305 u16 16) u80 80),Z2048,Z2048⟩,Z2989⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4951 u63 63) u84 84) u127 127),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1342,Z6330,Z1342,Z1342⟩,⟨(R u107 Z2238 107),Z7398,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3403⟩,⟨⟨(R u109 Z660 109),(R Z5166 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1523,(R Z6796 u28 28),Z1523,Z1523⟩,⟨Z2435,(R Z7594 u28 28),Z2435,Z2435⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4252 u63 63) u127 127),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1104,Z5489,Z1104,Z1104⟩,⟨Z1890,(R Z7098 u94 94),Z1890,Z1890⟩,⟨Z2770,Z7838,Z2770,Z2770⟩⟩,⟨⟨(R u23 Z314 23),(R Z4791 u84 84),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R u56 Z1217 56),(R (R Z5837 u63 63) u127 127),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2067,(R (R Z7327 u16 16) u80 80),Z2067,Z2067⟩,(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩,⟨⟨Z501,(R (R (R Z5028 u63 63) u100 100) u127 127),Z501,Z501⟩,⟨(R Z1384 u28 28),(R Z6460 u94 94),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u107 Z2272 107),Z7428,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3460⟩,⟨⟨Z750,Z5211,Z750,Z750⟩,⟨Z1545,(R (R Z6901 u16 16) u80 80),Z1545,Z1545⟩,⟨(R u113 Z2513 113),(R Z7649 u28 28),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3719⟩⟩,⟨⟨⟨Z165,(R (R Z4511 u63 63) u127 127),Z165,Z165⟩,⟨Z1125,Z5645,Z1125,Z1125⟩,⟨Z1970,Z7191,Z1970,Z1970⟩,(R (R (R Z2838 u87 87) u120 120) u127 127)⟩,⟨⟨Z354,(R Z4868 u100 100),Z354,Z354⟩,⟨Z1281,(R Z6068 u94 94),Z1281,Z1281⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7351 u16 16) u80 80),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3183⟩,⟨⟨(R u107 Z548 107),(R (R Z5076 u78 78) u84 84),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1440,(R Z6576 u94 94),Z1440,Z1440⟩,⟨(R u109 Z2319 109),Z7480,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3557⟩,⟨⟨Z894,Z5269,Z894,Z894⟩,⟨(R (R Z1620 u87 87) u127 127),(R (R Z6930 u16 16) u80 80),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u113 Z2550 113),Z7679,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3876,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z992,(R Z5355 u84 84),Z992,Z992⟩,⟨Z1731,Z6980,Z1731,Z1731⟩,⟨(R u60 (R u56 Z2639 56) 60),(R Z7755 u28 28),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z244,(R (R Z4646 u63 63) u127 127),Z244,Z244⟩,⟨(R u23 Z1156 23),(R (R Z5731 u63 63) u127 127),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2017,(R (R Z7293 u16 16) u80 80),Z2017,Z2017⟩,Z2942⟩,⟨⟨(R Z400 u80 80),(R Z4921 u84 84),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1317,(R (R (R Z6260 u16 16) u80 80) u94 94),Z1317,Z1317⟩,⟨(R u43 Z2224 43),(R (R Z7375 u16 16) u80 80),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3337⟩,⟨⟨(R Z612 u80 80),(R Z5136 u78 78),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1503,(R (R Z6767 u16 16) u80 80),Z1503,Z1503⟩,⟨(R u109 Z2356 109),Z7559,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4152 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1091 u87 87),(R (R (R Z5402 u63 63) u84 84) u127 127),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u107 Z1828 107),Z7032,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2719 113),(R Z7788 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z289,(R Z4755 u78 78),Z289,Z289⟩,⟨(R u23 Z1204 23),(R Z5794 u100 100),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z2054,(R (R (R Z7310 u16 16) u28 28) u80 80),Z2054,Z2054⟩,(R Z2993 u124 124)⟩,⟨⟨Z471,Z4986,Z471,Z471⟩,⟨Z1349,Z6344,Z1349,Z1349⟩,⟨Z2242,Z7405,Z2242,Z2242⟩,Z3432⟩,⟨⟨Z688,(R (R (R Z5177 u63 63) u78 78) u127 127),Z688,Z688⟩,⟨Z1527,Z6813,Z1527,Z1527⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7602 u94 94),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4312 u63 63) u84 84) u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1108,(R (R Z5508 u63 63) u127 127),Z1108,Z1108⟩,⟨(R u109 Z1925 109),(R Z7142 u94 94),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R Z2781 u120 120)⟩,⟨⟨Z330,(R Z4797 u84 84),Z330,Z330⟩,⟨Z1241,(R (R Z5852 u63 63) u127 127),Z1241,Z1241⟩,⟨Z2079,(R (R (R Z7333 u16 16) u28 28) u80 80),Z2079,Z2079⟩,(R u45 Z3115 45)⟩,⟨⟨(R Z508 u78 78),Z5042,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1391,Z6476,Z1391,Z1391⟩,⟨(R u45 Z2300 45),(R Z7434 u28 28),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3465⟩,⟨⟨(R Z774 u80 80),Z5235,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1575,(R (R Z6917 u16 16) u80 80),Z1575,Z1575⟩,⟨(R u113 Z2517 113),(R Z7654 u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3756⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4549 u63 63) u127 127),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1133,(R (R Z5662 u63 63) u127 127),Z1133,Z1133⟩,⟨Z1976,Z7200,Z1976,Z1976⟩,(R u56 Z2846 56)⟩,⟨⟨Z366,Z4876,Z366,Z366⟩,⟨Z1287,Z6120,Z1287,Z1287⟩,⟨Z2176,(R (R (R Z7356 u16 16) u28 28) u80 80),Z2176,Z2176⟩,Z3189⟩,⟨⟨(R u107 Z557 107),(R (R Z5081 u78 78) u84 84),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z6596 u94 94),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2324 109),(R Z7502 u28 28),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3570⟩,⟨⟨Z908,Z5290,Z908,Z908⟩,⟨Z1625,Z6941,Z1625,Z1625⟩,⟨(R u113 Z2554 113),(R (R Z7688 u28 28) u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3881,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z999,(R (R Z5364 u84 84) u100 100),Z999,Z999⟩,⟨Z1774,(R Z7001 u94 94),Z1774,Z1774⟩,⟨(R u60 Z2648 60),(R Z7763 u28 28),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z261,(R (R Z4692 u63 63) u127 127),Z261,Z261⟩,⟨(R u23 Z1160 23),(R (R Z5746 u63 63) u127 127),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2026,(R (R (R Z7297 u16 16) u28 28) u80 80),Z2026,Z2026⟩,(R u60 Z2959 60)⟩,⟨⟨(R Z405 u80 80),Z4932,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1327,(R (R Z6276 u16 16) u80 80),Z1327,Z1327⟩,⟨(R u107 Z2228 107),(R (R Z7383 u16 16) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3375⟩,⟨⟨(R Z616 u80 80),(R Z5149 u78 78),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1514 u94 94),(R (R Z6773 u16 16) u80 80),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2361 109),Z7571,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4168 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1096,(R (R (R Z5417 u63 63) u84 84) u127 127),Z1096,Z1096⟩,⟨Z1841,(R (R Z7056 u16 16) u80 80),Z1841,Z1841⟩,⟨Z2734,Z7803,Z2734,Z2734⟩⟩,⟨⟨Z296,Z4772,Z296,Z296⟩,⟨(R u56 (R u23 Z1208 23) 56),(R Z5805 u100 100),(R u56 (R u23 Z1208 23) 56),(R u56 (R u23 Z1208 23) 56)⟩,⟨(R u56 Z2059 56),(R (R Z7316 u16 16) u80 80),(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R Z2998 u124 124)⟩,⟨⟨Z478,Z4997,Z478,Z478⟩,⟨(R Z1356 u94 94),(R Z6368 u94 94),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u43 Z2246 43),(R Z7413 u28 28),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3437⟩,⟨⟨(R Z695 u16 16),(R (R (R Z5186 u63 63) u78 78) u127 127),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1533,(R (R Z6839 u28 28) u94 94),Z1533,Z1533⟩,⟨(R u49 Z2505 49),Z7618,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4368 u63 63) u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1112,Z5598,Z1112,Z1112⟩,⟨Z1950,(R (R Z7176 u16 16) u80 80),Z1950,Z1950⟩,Z2785⟩,⟨⟨Z341,(R (R Z4837 u63 63) u127 127),Z341,Z341⟩,⟨(R (R Z1251 u87 87) u120 120),(R Z5992 u28 28),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R (R Z2098 u100 100) u120 120),(R (R Z7338 u16 16) u80 80),(R (R Z2098 u100 100) u120 120),(R (R Z2098 u100 100) u120 120)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u43 Z516 43),(R (R Z5057 u78 78) u84 84),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1403,(R Z6538 u28 28),Z1403,Z1403⟩,⟨(R u45 Z2310 45),(R Z7448 u28 28),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3496⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5246 u63 63) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u23 Z1583 23),(R (R (R Z6922 u16 16) u28 28) u80 80),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u49 Z2524 49),(R Z7658 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3761⟩⟩,⟨⟨⟨(R (R Z193 u84 84) u100 100),Z4568,(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨(R Z1142 u94 94),Z5685,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1985,Z7233,Z1985,Z1985⟩,(R u56 Z2853 56)⟩,⟨⟨(R Z378 u16 16),(R (R Z4893 u63 63) u127 127),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1299,Z6176,Z1299,Z1299⟩,⟨Z2201,(R (R (R Z7360 u16 16) u28 28) u80 80),Z2201,Z2201⟩,(R Z3209 u94 94)⟩,⟨⟨(R Z587 u16 16),(R Z5096 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1465 u84 84) u124 124),Z6620,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2328 109),Z7507,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3578⟩,⟨⟨(R Z931 u84 84),Z5301,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R Z1649 u16 16) u64 64),Z6954,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2558 113),(R Z7701 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3862,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z982,(R (R (R Z5326 u63 63) u84 84) u127 127),Z982,Z982⟩,⟨(R u128 Z1660 128),Z6967,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u113 Z2612 113),(R (R Z7736 u28 28) u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4604 u100 100),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1149 23),Z5700,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1991,(R (R Z7248 u28 28) u94 94),Z1991,Z1991⟩,(R (R u56 Z2865 56) u64 64)⟩,⟨⟨Z385,(R (R Z4905 u78 78) u84 84),Z385,Z385⟩,⟨Z1306,(R (R Z6242 u16 16) u80 80),Z1306,Z1306⟩,⟨Z2206,(R (R (R Z7366 u16 16) u80 80) u94 94),Z2206,Z2206⟩,(R u128 (R (R (R Z3315 u120 120) u124 124) u127 127) 128)⟩,⟨⟨Z593,(R (R Z5118 u78 78) u100 100),Z593,Z593⟩,⟨Z1471,Z6719,Z1471,Z1471⟩,⟨(R u45 Z2333 45),(R Z7527 u28 28),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3601⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4048 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1014 u28 28),(R (R Z5384 u84 84) u100 100),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R Z1780 u100 100),(R Z7007 u94 94),(R Z1780 u100 100),(R Z1780 u100 100)⟩,⟨(R u49 Z2682 49),(R Z7774 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z271,(R Z4735 u84 84),Z271,Z271⟩,⟨(R u23 Z1166 23),(R (R Z5767 u63 63) u127 127),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2044,(R (R Z7302 u16 16) u80 80),Z2044,Z2044⟩,Z2978⟩,⟨⟨(R u65 Z437 65),(R Z4946 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1336,(R Z6312 u28 28),Z1336,Z1336⟩,⟨(R u107 Z2234 107),(R (R Z7390 u16 16) u80 80),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3395⟩,⟨⟨(R u45 Z634 45),(R (R Z5160 u78 78) u100 100),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1520,Z6788,Z1520,Z1520⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7584,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4216,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1101,(R (R Z5472 u63 63) u127 127),Z1101,Z1101⟩,⟨Z1861,(R (R Z7065 u16 16) u80 80),Z1861,Z1861⟩,⟨Z2759,Z7833,Z2759,Z2759⟩⟩,⟨⟨(R u23 Z308 23),(R Z4787 u84 84),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u56 Z1214 56),(R (R Z5822 u63 63) u127 127),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2064,(R (R (R Z7323 u16 16) u80 80) u94 94),Z2064,Z2064⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z495,(R (R Z5020 u63 63) u127 127),Z495,Z495⟩,⟨(R Z1381 u28 28),(R Z6454 u28 28),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u43 Z2251 43),(R Z7424 u28 28),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3455⟩,⟨⟨(R Z747 u16 16),(R Z5200 u84 84),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1539,Z6874,Z1539,Z1539⟩,⟨(R u113 Z2510 113),(R Z7646 u28 28),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3713⟩⟩,⟨⟨⟨Z160,(R (R Z4468 u63 63) u127 127),Z160,Z160⟩,⟨Z1121,(R (R Z5631 u63 63) u127 127),Z1121,Z1121⟩,⟨Z1966,(R (R Z7184 u16 16) u80 80),Z1966,Z1966⟩,(R (R (R Z2835 u87 87) u120 120) u127 127)⟩,⟨⟨(R Z351 u87 87),(R (R Z4858 u63 63) u127 127),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1276,Z6044,Z1276,Z1276⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z7345 u16 16) u80 80),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u107 Z542 107),(R Z5068 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1410,(R Z6556 u28 28),Z1410,Z1410⟩,⟨(R u109 Z2315 109),(R Z7459 u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3533⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5262,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1601,(R (R Z6927 u16 16) u80 80),Z1601,Z1601⟩,⟨(R u49 Z2531 49),Z7674,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3873,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z986 u84 84),(R Z5350 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6976,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2617 113),(R Z7743 u28 28),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4632,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u23 Z1153 23),(R Z5720 u100 100),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1995,(R Z7261 u94 94),Z1995,Z1995⟩,(R u113 Z2924 113)⟩,⟨⟨Z392,(R Z4916 u78 78),Z392,Z392⟩,⟨Z1314,(R (R (R Z6254 u16 16) u28 28) u80 80),Z1314,Z1314⟩,⟨(R u43 Z2216 43),(R (R Z7372 u16 16) u80 80),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3326⟩,⟨⟨Z606,(R (R (R Z5126 u63 63) u78 78) u127 127),Z606,Z606⟩,⟨Z1489,(R Z6755 u94 94),Z1489,Z1489⟩,⟨(R u45 Z2337 45),Z7553,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4118 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1077,(R Z5392 u84 84),Z1077,Z1077⟩,⟨(R u43 Z1789 43),Z7023,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2713 113),(R Z7783 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z283,Z4746,Z283,Z283⟩,⟨Z1201,(R (R Z5788 u63 63) u127 127),Z1201,Z1201⟩,⟨Z2049,(R (R Z7307 u16 16) u80 80),Z2049,Z2049⟩,Z2990⟩,⟨⟨Z455,Z4954,Z455,Z455⟩,⟨Z1343,Z6332,Z1343,Z1343⟩,⟨(R u107 Z2239 107),Z7399,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3412⟩,⟨⟨(R u109 Z663 109),(R Z5167 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1524,Z6801,Z1524,Z1524⟩,⟨(R Z2456 u64 64),(R Z7597 u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3660⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4262 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1105,(R (R Z5493 u63 63) u127 127),Z1105,Z1105⟩,⟨(R u45 Z1892 45),(R Z7109 u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2777,Z7843,Z2777,Z2777⟩⟩,⟨⟨(R u23 Z317 23),(R Z4792 u84 84),(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R u56 Z1219 56),Z5841,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u56 Z2068 56),(R (R Z7328 u16 16) u80 80),(R u56 Z2068 56),(R u56 Z2068 56)⟩,(R u60 (R Z3076 u28 28) 60)⟩,⟨⟨Z505,Z5031,Z505,Z505⟩,⟨(R Z1385 u28 28),Z6462,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2275 107),Z7429,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3462⟩,⟨⟨Z764,(R Z5213 u100 100),Z764,Z764⟩,⟨Z1572,Z6904,Z1572,Z1572⟩,⟨(R u113 Z2514 113),(R Z7650 u28 28),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3722⟩⟩,⟨⟨⟨Z172,(R (R Z4512 u63 63) u127 127),Z172,Z172⟩,⟨Z1127,(R (R Z5646 u63 63) u127 127),Z1127,Z1127⟩,⟨Z1972,(R Z7192 u28 28),Z1972,Z1972⟩,(R u56 Z2841 56)⟩,⟨⟨Z356,(R Z4869 u100 100),Z356,Z356⟩,⟨Z1283,Z6088,Z1283,Z1283⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R (R Z7353 u16 16) u28 28) u80 80) u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z3184 u64 64)⟩,⟨⟨(R u107 Z551 107),(R (R Z5077 u78 78) u84 84),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1442,(R Z6588 u94 94),Z1442,Z1442⟩,⟨(R u109 Z2320 109),Z7489,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3561⟩,⟨⟨Z904,Z5271,Z904,Z904⟩,⟨(R (R Z1622 u87 87) u127 127),Z6933,(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u113 Z2551 113),Z7680,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3877,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z993,(R Z5358 u84 84),Z993,Z993⟩,⟨Z1742,(R (R Z6992 u28 28) u94 94),Z1742,Z1742⟩,⟨(R u60 (R u56 Z2645 56) 60),(R Z7759 u28 28),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z247,(R (R Z4648 u63 63) u127 127),Z247,Z247⟩,⟨(R u23 Z1157 23),(R (R Z5737 u63 63) u127 127),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2018,(R (R Z7294 u16 16) u80 80),Z2018,Z2018⟩,Z2946⟩,⟨⟨(R Z401 u80 80),Z4922,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1324,(R (R Z6264 u16 16) u80 80),Z1324,Z1324⟩,⟨(R u43 Z2225 43),(R (R Z7377 u16 16) u80 80),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3339⟩,⟨⟨(R Z613 u80 80),(R (R (R Z5137 u63 63) u78 78) u127 127),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1509,(R (R (R Z6769 u16 16) u28 28) u80 80),Z1509,Z1509⟩,⟨(R u109 Z2357 109),(R Z7568 u28 28),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4156 u78 78) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1093,(R (R (R Z5407 u63 63) u84 84) u127 127),Z1093,Z1093⟩,⟨(R u107 Z1830 107),(R (R Z7037 u16 16) u80 80),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2720 113),(R Z7789 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z292,(R Z4763 u78 78),Z292,Z292⟩,⟨(R u56 (R u23 Z1205 23) 56),(R (R (R Z5795 u63 63) u100 100) u127 127),(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,⟨(R u56 Z2055 56),(R (R (R Z7311 u16 16) u80 80) u94 94),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R Z2994 u124 124)⟩,⟨⟨Z472,Z4989,Z472,Z472⟩,⟨Z1353,Z6356,Z1353,Z1353⟩,⟨(R u43 Z2243 43),Z7406,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3433⟩,⟨⟨(R Z692 u16 16),(R Z5178 u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1529,(R Z6819 u28 28),Z1529,Z1529⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7603 u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4340,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1109,Z5587,Z1109,Z1109⟩,⟨(R u109 Z1931 109),(R (R Z7173 u16 16) u80 80),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R Z2782 u120 120)⟩,⟨⟨Z331,(R (R (R Z4798 u63 63) u84 84) u127 127),Z331,Z331⟩,⟨(R (R Z1248 u84 84) u87 87),(R (R Z5856 u63 63) u127 127),(R (R Z1248 u84 84) u87 87),(R (R Z1248 u84 84) u87 87)⟩,⟨Z2084,(R (R (R Z7334 u16 16) u80 80) u94 94),Z2084,Z2084⟩,(R u109 Z3137 109)⟩,⟨⟨(R Z510 u78 78),(R (R Z5046 u63 63) u127 127),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1394,Z6480,Z1394,Z1394⟩,⟨(R u45 Z2301 45),(R Z7435 u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3467⟩,⟨⟨(R Z775 u80 80),Z5241,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u23 Z1577 23),(R (R Z6918 u16 16) u80 80),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u113 Z2518 113),(R Z7655 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3758⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4550 u63 63) u127 127),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1134,(R (R Z5671 u63 63) u127 127),Z1134,Z1134⟩,⟨Z1979,Z7215,Z1979,Z1979⟩,(R u56 Z2847 56)⟩,⟨⟨Z369,(R (R Z4882 u63 63) u127 127),Z369,Z369⟩,⟨Z1290,(R Z6132 u28 28),Z1290,Z1290⟩,⟨Z2177,(R (R (R Z7357 u16 16) u28 28) u80 80),Z2177,Z2177⟩,(R u128 Z3195 128)⟩,⟨⟨(R u107 Z558 107),(R (R Z5083 u78 78) u84 84),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1462 u124 124),Z6610,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2325 109),(R Z7503 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3572⟩,⟨⟨Z926,(R (R Z5291 u63 63) u127 127),Z926,Z926⟩,⟨(R (R Z1646 u16 16) u28 28),Z6942,(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u113 Z2555 113),(R Z7689 u28 28),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3980 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1001,(R Z5368 u84 84),Z1001,Z1001⟩,⟨Z1775,(R Z7002 u94 94),Z1775,Z1775⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),(R Z7764 u28 28),(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z262,Z4704,Z262,Z262⟩,⟨(R u23 Z1162 23),(R (R Z5752 u63 63) u127 127),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2032,(R (R (R Z7298 u16 16) u80 80) u94 94),Z2032,Z2032⟩,(R u60 Z2960 60)⟩,⟨⟨Z406,(R (R Z4936 u63 63) u127 127),Z406,Z406⟩,⟨(R Z1330 u28 28),(R (R Z6280 u16 16) u80 80),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u107 Z2229 107),(R (R Z7384 u16 16) u80 80),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3378⟩,⟨⟨(R Z617 u80 80),(R Z5151 u78 78),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1515 u94 94),(R (R Z6774 u16 16) u80 80),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2363 109),Z7573,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4172 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1097,(R (R Z5442 u63 63) u127 127),Z1097,Z1097⟩,⟨Z1849,(R (R (R Z7058 u16 16) u28 28) u80 80),Z1849,Z1849⟩,⟨(R u56 Z2748 56),Z7804,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R Z297 u78 78),Z4773,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u23 Z1209 23),(R (R (R Z5806 u63 63) u100 100) u127 127),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2060,(R (R Z7317 u16 16) u80 80),Z2060,Z2060⟩,Z2999⟩,⟨⟨Z481,Z5000,Z481,Z481⟩,⟨(R Z1358 u94 94),Z6372,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u43 Z2247 43),(R Z7414 u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3439⟩,⟨⟨Z696,(R (R (R Z5192 u63 63) u78 78) u127 127),Z696,Z696⟩,⟨Z1535,(R Z6843 u28 28),Z1535,Z1535⟩,⟨(R u113 Z2506 113),Z7624,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3707⟩⟩,⟨⟨⟨Z139,Z4432,Z139,Z139⟩,⟨Z1113,Z5603,Z1113,Z1113⟩,⟨Z1959,(R (R Z7177 u16 16) u80 80),Z1959,Z1959⟩,(R Z2786 u120 120)⟩,⟨⟨Z344,Z4838,Z344,Z344⟩,⟨(R (R (R Z1252 u84 84) u87 87) u120 120),Z6000,(R (R (R Z1252 u84 84) u87 87) u120 120),(R (R (R Z1252 u84 84) u87 87) u120 120)⟩,⟨(R Z2099 u120 120),(R (R Z7339 u16 16) u80 80),(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u43 Z519 43),(R Z5060 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1404,(R Z6540 u28 28),Z1404,Z1404⟩,⟨(R u45 Z2311 45),(R Z7449 u28 28),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3512⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5247,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1584,(R (R (R Z6923 u16 16) u80 80) u94 94),Z1584,Z1584⟩,⟨(R u49 Z2525 49),Z7662,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4572,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1143 u94 94),(R (R Z5686 u63 63) u127 127),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1986,Z7234,Z1986,Z1986⟩,(R u56 Z2856 56)⟩,⟨⟨(R Z379 u16 16),Z4896,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1301,(R Z6200 u94 94),Z1301,Z1301⟩,⟨Z2202,(R (R (R Z7362 u16 16) u80 80) u94 94),Z2202,Z2202⟩,(R u128 Z3306 128)⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R (R Z5101 u63 63) u78 78) u127 127),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1466,Z6673,Z1466,Z1466⟩,⟨Z2329,(R Z7512 u28 28),Z2329,Z2329⟩,Z3579⟩,⟨⟨(R Z932 u84 84),(R (R Z5302 u63 63) u127 127),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z6959,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2602 113),(R Z7703 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3863,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z983 u84 84) u87 87),(R Z5341 u84 84),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨(R u128 Z1669 128),Z6969,(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u113 Z2613 113),(R (R Z7737 u28 28) u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4616 u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1150 23),(R (R Z5701 u63 63) u127 127),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1992,(R Z7255 u28 28),Z1992,Z1992⟩,(R (R u56 Z2866 56) u64 64)⟩,⟨⟨Z386,(R Z4908 u78 78),Z386,Z386⟩,⟨Z1307,(R (R Z6244 u16 16) u80 80),Z1307,Z1307⟩,⟨(R u43 Z2212 43),(R (R (R Z7367 u16 16) u80 80) u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩,⟨⟨Z594,(R Z5119 u78 78),Z594,Z594⟩,⟨Z1477,Z6726,Z1477,Z1477⟩,⟨(R u45 Z2334 45),(R Z7531 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4052 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1042,(R (R Z5385 u84 84) u100 100),Z1042,Z1042⟩,⟨(R Z1781 u100 100),Z7012,(R Z1781 u100 100),(R Z1781 u100 100)⟩,⟨(R u49 Z2688 49),(R Z7777 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z273,Z4739,Z273,Z273⟩,⟨(R u23 Z1167 23),(R (R Z5773 u63 63) u127 127),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2046,(R (R Z7303 u16 16) u80 80),Z2046,Z2046⟩,Z2979⟩,⟨⟨(R u65 Z440 65),(R Z4947 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1337,(R Z6316 u94 94),Z1337,Z1337⟩,⟨(R u107 Z2236 107),(R (R Z7392 u16 16) u80 80),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3399⟩,⟨⟨(R u109 Z657 109),(R (R Z5163 u78 78) u100 100),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1521,Z6790,Z1521,Z1521⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7588 u28 28) u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4249 u63 63) u127 127),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1102,(R (R (R Z5480 u63 63) u100 100) u127 127),Z1102,Z1102⟩,⟨Z1862,Z7070,Z1862,Z1862⟩,⟨Z2768,Z7834,Z2768,Z2768⟩⟩,⟨⟨Z309,(R Z4788 u84 84),Z309,Z309⟩,⟨Z1215,(R (R Z5827 u63 63) u127 127),Z1215,Z1215⟩,⟨(R u56 Z2065 56),(R (R Z7324 u16 16) u80 80),(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z499,(R Z5023 u100 100),Z499,Z499⟩,⟨(R Z1382 u28 28),(R Z6456 u28 28),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z7425 u94 94),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3456⟩,⟨⟨(R Z748 u16 16),(R Z5203 u84 84),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1541,Z6875,Z1541,Z1541⟩,⟨(R u113 Z2511 113),(R Z7647 u28 28),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3715⟩⟩,⟨⟨⟨Z161,Z4470,Z161,Z161⟩,⟨Z1122,(R (R Z5637 u63 63) u127 127),Z1122,Z1122⟩,⟨Z1967,(R (R Z7186 u16 16) u80 80),Z1967,Z1967⟩,(R (R Z2836 u87 87) u120 120)⟩,⟨⟨(R Z352 u87 87),Z4863,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1278,Z6056,Z1278,Z1278⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7348 u16 16) u80 80),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u107 Z545 107),(R (R (R Z5072 u63 63) u78 78) u127 127),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1411,(R Z6560 u28 28),Z1411,Z1411⟩,⟨(R u109 Z2316 109),Z7474,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3536⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5263,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1604,(R (R Z6928 u16 16) u80 80),Z1604,Z1604⟩,⟨(R u49 Z2532 49),Z7675,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3874,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z988 u87 87),(R (R (R Z5351 u63 63) u84 84) u127 127),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6977,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2626,(R Z7744 u28 28),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z237 65),Z4644,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u23 Z1154 23),(R (R (R Z5724 u63 63) u100 100) u127 127),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1996,(R Z7263 u94 94),Z1996,Z1996⟩,(R u113 Z2928 113)⟩,⟨⟨Z395,(R Z4919 u78 78),Z395,Z395⟩,⟨Z1315,(R (R (R Z6256 u16 16) u28 28) u80 80),Z1315,Z1315⟩,⟨(R u43 Z2222 43),(R (R Z7373 u16 16) u80 80),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3327⟩,⟨⟨Z607,(R Z5127 u78 78),Z607,Z607⟩,⟨Z1490,(R (R Z6764 u16 16) u80 80),Z1490,Z1490⟩,⟨(R u45 Z2338 45),Z7557,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4119 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1089 u87 87),(R (R (R Z5396 u63 63) u84 84) u127 127),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1807,Z7027,Z1807,Z1807⟩,⟨(R u113 Z2714 113),(R Z7784 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z285,(R (R Z4750 u63 63) u127 127),Z285,Z285⟩,⟨(R u23 Z1202 23),(R Z5789 u100 100),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z2050,(R (R Z7308 u16 16) u80 80),Z2050,Z2050⟩,Z2991⟩,⟨⟨Z459,(R (R Z4965 u63 63) u127 127),Z459,Z459⟩,⟨Z1347,Z6336,Z1347,Z1347⟩,⟨(R u107 Z2240 107),(R Z7401 u28 28),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3417⟩,⟨⟨(R u109 Z664 109),(R Z5170 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1525,Z6803,Z1525,Z1525⟩,⟨(R Z2457 u16 16),(R Z7600 u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4280 u84 84) u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1106,(R (R Z5498 u63 63) u127 127),Z1106,Z1106⟩,⟨(R u109 Z1918 109),Z7110,(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2778⟩,⟨⟨(R u23 Z320 23),(R Z4793 u84 84),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u56 Z1220 56),(R (R Z5842 u63 63) u127 127),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u56 Z2069 56),(R (R Z7329 u16 16) u80 80),(R u56 Z2069 56),(R u56 Z2069 56)⟩,(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩,⟨⟨(R Z506 u78 78),(R (R Z5035 u63 63) u127 127),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1388,Z6464,Z1388,Z1388⟩,⟨(R (R Z2294 u100 100) u124 124),Z7430,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3463⟩,⟨⟨(R Z772 u80 80),Z5217,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1573,Z6905,Z1573,Z1573⟩,⟨(R u113 Z2515 113),(R Z7652 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3724⟩⟩,⟨⟨⟨Z178,Z4516,Z178,Z178⟩,⟨Z1128,(R (R Z5652 u63 63) u127 127),Z1128,Z1128⟩,⟨Z1973,(R Z7193 u94 94),Z1973,Z1973⟩,(R u56 Z2843 56)⟩,⟨⟨Z359,(R Z4870 u100 100),Z359,Z359⟩,⟨Z1284,Z6092,Z1284,Z1284⟩,⟨Z2155,(R (R (R Z7354 u16 16) u28 28) u80 80),Z2155,Z2155⟩,(R u128 Z3185 128)⟩,⟨⟨(R u107 Z554 107),(R (R (R Z5079 u78 78) u84 84) u100 100),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1445,(R Z6592 u94 94),Z1445,Z1445⟩,⟨(R u109 Z2321 109),(R Z7492 u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3564⟩,⟨⟨Z905,(R (R Z5276 u63 63) u127 127),Z905,Z905⟩,⟨(R (R Z1623 u87 87) u127 127),Z6934,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u113 Z2552 113),Z7682,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3878,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z995,(R Z5361 u84 84),Z995,Z995⟩,⟨Z1754,(R Z6996 u28 28),Z1754,Z1754⟩,⟨(R u60 (R u56 Z2646 56) 60),(R Z7760 u28 28),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z249,(R (R Z4672 u63 63) u127 127),Z249,Z249⟩,⟨(R u23 Z1158 23),(R (R Z5742 u63 63) u127 127),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2020,(R (R Z7295 u16 16) u80 80),Z2020,Z2020⟩,(R u60 Z2949 60)⟩,⟨⟨(R Z403 u80 80),Z4926,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1325,(R (R Z6269 u16 16) u80 80),Z1325,Z1325⟩,⟨(R u107 Z2226 107),(R (R Z7379 u16 16) u80 80),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3351⟩,⟨⟨(R Z614 u80 80),(R Z5138 u78 78),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1510,(R (R (R Z6770 u16 16) u80 80) u94 94),Z1510,Z1510⟩,⟨(R u109 Z2358 109),(R Z7569 u94 94),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4160 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1094 u87 87),(R Z5410 u84 84),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R Z1833 u100 100),(R (R Z7053 u16 16) u80 80),(R Z1833 u100 100),(R Z1833 u100 100)⟩,⟨(R u113 Z2725 113),(R Z7791 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z294 u78 78),(R (R (R Z4767 u63 63) u78 78) u127 127),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u23 Z1206 23),(R Z5797 u100 100),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2056,(R (R Z7312 u16 16) u80 80),Z2056,Z2056⟩,(R Z2995 u124 124)⟩,⟨⟨Z475,(R (R Z4990 u63 63) u127 127),Z475,Z475⟩,⟨(R Z1354 u94 94),Z6360,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u43 Z2244 43),Z7408,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3434⟩,⟨⟨(R Z693 u16 16),(R Z5181 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1530,Z6824,Z1530,Z1530⟩,⟨(R u128 Z2478 128),Z7607,(R u128 Z2478 128),(R u128 Z2478 128)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4364,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1110,Z5596,Z1110,Z1110⟩,⟨Z1939,(R (R Z7174 u16 16) u80 80),Z1939,Z1939⟩,(R Z2783 u120 120)⟩,⟨⟨Z333,(R (R Z4812 u63 63) u127 127),Z333,Z333⟩,⟨(R (R (R Z1249 u84 84) u87 87) u120 120),(R (R Z5862 u63 63) u127 127),(R (R (R Z1249 u84 84) u87 87) u120 120),(R (R (R Z1249 u84 84) u87 87) u120 120)⟩,⟨Z2090,(R (R Z7335 u16 16) u80 80),Z2090,Z2090⟩,(R u109 Z3139 109)⟩,⟨⟨(R Z511 u78 78),(R (R Z5050 u63 63) u127 127),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1395,(R Z6496 u28 28),Z1395,Z1395⟩,⟨(R u45 Z2306 45),Z7442,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3491⟩,⟨⟨Z776,Z5242,Z776,Z776⟩,⟨Z1578,(R (R Z6919 u16 16) u80 80),Z1578,Z1578⟩,⟨(R u113 Z2519 113),(R Z7656 u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3759⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R Z4556 u100 100),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1137,(R Z5678 u100 100),Z1137,Z1137⟩,⟨Z1981,(R Z7218 u94 94),Z1981,Z1981⟩,(R u56 Z2850 56)⟩,⟨⟨Z372,Z4887,Z372,Z372⟩,⟨Z1292,Z6140,Z1292,Z1292⟩,⟨Z2178,(R (R (R Z7358 u16 16) u28 28) u80 80),Z2178,Z2178⟩,(R u128 Z3196 128)⟩,⟨⟨Z565,(R (R Z5086 u78 78) u84 84),Z565,Z565⟩,⟨(R (R Z1463 u84 84) u124 124),Z6612,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2326 109),Z7504,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3574⟩,⟨⟨Z927,Z5296,Z927,Z927⟩,⟨(R (R Z1647 u28 28) u64 64),Z6947,(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u113 Z2556 113),(R Z7693 u28 28),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4012,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1002,(R (R (R Z5372 u63 63) u84 84) u127 127),Z1002,Z1002⟩,⟨Z1777,(R Z7003 u94 94),Z1777,Z1777⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z7769 u94 94),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z263,(R (R Z4706 u63 63) u127 127),Z263,Z263⟩,⟨(R u23 Z1163 23),(R Z5753 u100 100),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2035,(R (R Z7299 u16 16) u80 80),Z2035,Z2035⟩,(R u60 Z2962 60)⟩,⟨⟨(R u1 Z414 1),(R Z4940 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1332,(R (R Z6284 u16 16) u80 80),Z1332,Z1332⟩,⟨(R u107 Z2230 107),(R (R Z7385 u16 16) u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3392⟩,⟨⟨Z618,(R Z5152 u78 78),Z618,Z618⟩,⟨(R Z1516 u94 94),(R (R Z6775 u16 16) u80 80),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7574,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4184 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1098,Z5448,Z1098,Z1098⟩,⟨Z1853,(R (R (R Z7059 u16 16) u80 80) u94 94),Z1853,Z1853⟩,⟨(R u56 Z2749 56),Z7805,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R Z298 u78 78),Z4779,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u56 (R u23 Z1210 23) 56),(R (R (R Z5810 u63 63) u100 100) u127 127),(R u56 (R u23 Z1210 23) 56),(R u56 (R u23 Z1210 23) 56)⟩,⟨(R u56 Z2061 56),(R (R Z7320 u16 16) u80 80),(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R u60 (R u43 Z3009 43) 60)⟩,⟨⟨Z484,(R (R Z5001 u63 63) u127 127),Z484,Z484⟩,⟨(R Z1359 u94 94),Z6384,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u60 (R u43 Z2248 43) 60),Z7418,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3451⟩,⟨⟨(R Z697 u16 16),(R Z5195 u84 84),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1536,(R Z6844 u28 28),Z1536,Z1536⟩,⟨(R u113 Z2507 113),Z7625,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3708⟩⟩,⟨⟨⟨Z141,Z4450,Z141,Z141⟩,⟨Z1114,(R (R Z5607 u63 63) u127 127),Z1114,Z1114⟩,⟨Z1962,(R (R (R Z7178 u16 16) u28 28) u80 80),Z1962,Z1962⟩,Z2787⟩,⟨⟨(R Z347 u87 87),Z4844,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1254,Z6012,Z1254,Z1254⟩,⟨(R (R Z2100 u100 100) u120 120),(R (R Z7340 u16 16) u80 80),(R (R Z2100 u100 100) u120 120),(R (R Z2100 u100 100) u120 120)⟩,Z3158⟩,⟨⟨(R u43 Z521 43),(R Z5061 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1407,(R Z6548 u28 28),Z1407,Z1407⟩,⟨(R u45 Z2312 45),(R Z7451 u28 28),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3527⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5253,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u23 Z1586 23),(R (R Z6924 u16 16) u80 80),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u49 Z2528 49),Z7664,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4584,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1145 u94 94),Z5691,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1988,Z7236,Z1988,Z1988⟩,(R u56 Z2859 56)⟩,⟨⟨Z380,(R (R Z4897 u63 63) u127 127),Z380,Z380⟩,⟨Z1302,(R (R Z6234 u16 16) u80 80),Z1302,Z1302⟩,⟨Z2203,(R (R (R Z7363 u16 16) u80 80) u94 94),Z2203,Z2203⟩,(R u128 (R (R (R Z3311 u120 120) u124 124) u127 127) 128)⟩,⟨⟨(R Z589 u28 28),(R Z5115 u78 78),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1467,Z6674,Z1467,Z1467⟩,⟨(R u45 Z2330 45),(R (R Z7522 u28 28) u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3589⟩,⟨⟨(R Z933 u84 84),Z5305,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R Z6962 u94 94),(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2603 113),Z7707,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3859⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29089 ok29089)
