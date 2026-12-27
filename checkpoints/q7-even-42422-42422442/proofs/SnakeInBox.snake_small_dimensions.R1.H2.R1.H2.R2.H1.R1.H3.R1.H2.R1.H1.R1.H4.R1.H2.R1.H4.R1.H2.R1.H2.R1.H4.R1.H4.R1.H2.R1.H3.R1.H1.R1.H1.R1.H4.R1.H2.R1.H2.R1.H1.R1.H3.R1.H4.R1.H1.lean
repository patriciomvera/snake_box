import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s29028 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008913528579162128) (lf 90117) (lf 90117)) (node (lf 29140078370853) (lf 954849988058529820) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564859) (lf 96766418878476) (lf 1564859) (lf 1564859)) (node (lf 16443547813) (lf 1071986466303623276) (lf 16443547813) (lf 16443547813))) (node (node (lf 11342520455) (lf 878304193461829676) (lf 11342520455) (lf 11342520455)) (node (lf 837764100167843978) (lf 6862999530218191224862) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 13893214411) (lf 12349243412) (lf 13893214411) (lf 13893214411)) (lf 1657384043480219696)) (node (node (lf 113810124955783) (lf 7084234350616960499728) (lf 113810124955783) (lf 113810124955783)) (node (lf 401449) (lf 7600977387255553949740) (lf 401449) (lf 401449)) (node (lf 15101206733) (lf 13154877508) (lf 15101206733) (lf 15101206733)) (lf 3195149)) (node (node (lf 2080579607) (lf 810731499300290584) (lf 2080579607) (lf 2080579607)) (node (lf 9002857885867424645268) (lf 14161133582) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1728667) (lf 8560226092389193351210) (lf 1728667) (lf 1728667)) (lf 3408207))) (node (node (node (lf 1597587) (lf 954852741401444376) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 927836086473162780) (lf 1368103) (lf 1368103)) (node (lf 869299194305118384) (lf 6494001588452941152268) (lf 869299194305118384) (lf 869299194305118384)) (lf 128108541542568)) (node (node (lf 9597722763) (lf 954862082686738484) (lf 9597722763) (lf 9597722763)) (node (lf 97318390292645) (lf 864777998195752990) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939109294114897932) (lf 91270471270436) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 134706483601589)) (node (node (lf 79724190736521) (lf 6346391609265000529936) (lf 79724190736521) (lf 79724190736521)) (node (lf 97318323159184) (lf 7600923348458071916596) (lf 97318323159184) (lf 97318323159184)) (node (lf 134704738771093) (lf 130857722298476) (lf 134704738771093) (lf 134704738771093)) (lf 3391773)) (node (node (lf 1261056275853262868) (lf 711652312329994264) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 12953526425) (lf 1098994319367241776) (lf 12953526425) (lf 12953526425)) (node (lf 15101305045) (lf 936852088397889584) (lf 15101305045) (lf 15101305045)) (lf 3440993))) (node (node (node (lf 13221568645) (lf 107214866432028) (lf 13221568645) (lf 13221568645)) (node (lf 57727649128457) (lf 102262903357468) (lf 57727649128457) (lf 57727649128457)) (node (lf 117111747289221) (lf 8781695091172493295628) (lf 117111747289221) (lf 117111747289221)) (lf 7315497005)) (node (node (lf 42334217707533) (lf 1008913531397734458) (lf 42334217707533) (lf 42334217707533)) (node (lf 8707709976289488486564) (lf 7822230227550390878248) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100948774286038799349235726) (lf 130853024677926) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 2056315)) (node (node (lf 10134659219) (lf 7527046280379342618640) (lf 10134659219) (lf 10134659219)) (node (lf 16308920467) (lf 7822284280641524072506) (lf 16308920467) (lf 16308920467)) (node (lf 1777863) (lf 103366442385444) (lf 1777863) (lf 1777863)) (lf 3162407)) (node (node (lf 10671579283) (lf 7084360455804573614104) (lf 10671579283) (lf 10671579283)) (node (lf 103916399648939) (lf 90169080578056) (lf 103916399648939) (lf 103916399648939)) (node (lf 106994141370981130044981282) (lf 9003074054247129382960) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375481))) (node (node (node (lf 11208351879) (lf 810737553727979550) (lf 11208351879) (lf 11208351879)) (node (lf 128104447385737) (lf 6346436652957855711262) (lf 128104447385737) (lf 128104447385737)) (node (lf 14027366537) (lf 8560054940210190172174) (lf 14027366537) (lf 14027366537)) (lf 16040911055)) (node (node (lf 7527046280383705464964) (lf 954875276826345539) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 2886000655) (lf 7084360466799689891884) (lf 2886000655) (lf 2886000655)) (node (lf 53331750412365) (lf 114361021104176) (lf 53331750412365) (lf 53331750412365)) (lf 16779165886)) (node (node (lf 83418980840614172431630340) (lf 837748703850086416) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702322573477) (lf 8265069192104676802624) (lf 134702322573477) (lf 134702322573477)) (node (lf 1843417) (lf 9002803832771928522790) (lf 1843417) (lf 1843417)) (lf 3440961)) (node (node (lf 10551960982613777367054) (lf 7600977376260437671960) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 105565801365684) (lf 828753600028393480) (lf 105565801365684) (lf 105565801365684)) (node (lf 1876069) (lf 1062977067757174888) (lf 1876069) (lf 1876069)) (lf 3383707)))) (node (node (node (node (lf 1138821) (lf 774708756306296856) (lf 1138821) (lf 1138821)) (node (lf 99517413531813) (lf 810740295393411100) (lf 99517413531813) (lf 99517413531813)) (node (lf 175926223028272) (lf 107761535320076) (lf 175926223028272) (lf 175926223028272)) (node (lf 15638257863) (lf 9003083069142965534782) (lf 15638257863) (lf 15638257863))) (node (node (lf 92919001325701) (lf 1008900885470511148) (lf 92919001325701) (lf 92919001325701)) (node (lf 1053944578863022218) (lf 7822230222052832739358) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8634004080183119200394) (lf 134150351650836) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16846315699)) (node (node (lf 927828394321764486) (lf 684626316519211024) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 3288703017) (lf 7822347323339725979692) (lf 3288703017) (lf 3288703017)) (node (lf 1008921229322190992) (lf 15973449838) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3457297)) (node (node (lf 10268893331) (lf 927825091356753944) (lf 10268893331) (lf 10268893331)) (node (lf 12819308711) (lf 1728696) (lf 12819308711) (lf 12819308711)) (node (lf 1126020867216195738) (lf 9003074050948594499626) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 3539279))) (node (node (node (lf 1409359877) (lf 83571205759000) (lf 1409359877) (lf 1409359877)) (node (lf 15503515783) (lf 837768490630152220) (lf 15503515783) (lf 15503515783)) (node (lf 1630403) (lf 846770197829599244) (lf 1630403) (lf 1630403)) (lf 15906726091)) (node (node (lf 10403045515) (lf 98966986260532) (lf 10403045515) (lf 10403045515)) (node (lf 130303739125925) (lf 8265096195010743402526) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724033677) (lf 12617809956) (lf 114912724033677) (lf 114912724033677)) (lf 134706416484532)) (node (node (lf 114908697059465) (lf 7526983229984559317008) (lf 114908697059465) (lf 114908697059465)) (node (lf 1466419) (lf 7600977391653600460852) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406036) (lf 6494001601647080685604) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3522845)) (node (node (lf 101715094462601) (lf 7084306412609045069848) (lf 101715094462601) (lf 101715094462601)) (node (lf 101716973658265) (lf 127557510332520) (lf 101716973658265) (lf 101716973658265)) (node (lf 794719) (lf 1098981674983522352) (lf 794719) (lf 794719)) (lf 3539297))) (node (node (node (lf 11074183301) (lf 107215269134364) (lf 11074183301) (lf 11074183301)) (node (lf 101716168335525) (lf 1008911876090232860) (lf 101716168335525) (lf 101716168335525)) (node (lf 1695943) (lf 96766553096206) (lf 1695943) (lf 1695943)) (lf 130307497500845)) (node (node (lf 81000834017446539126980612) (lf 107214866972730) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488437388) (lf 7822257249148155150376) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131405666967751) (lf 12617859114) (lf 131405666967751) (lf 131405666967751)) (lf 2056427)) (node (node (lf 7748434236364146507923) (lf 774698309066784784) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64324987412517) (lf 7822338323837052616762) (lf 64324987412517) (lf 64324987412517)) (node (lf 1630359) (lf 1098981674178215972) (lf 1630359) (lf 1630359)) (lf 3359023)) (node (node (lf 12550627467) (lf 810731504132325400) (lf 12550627467) (lf 12550627467)) (node (lf 105015911276715) (lf 12349145096) (lf 105015911276715) (lf 105015911276715)) (node (lf 1876163) (lf 1044938479589195826) (lf 1876163) (lf 1876163)) (lf 3473785))) (node (node (node (lf 1122313) (lf 864780749256523806) (lf 1122313) (lf 1122313)) (node (lf 128105521160329) (lf 7527028273677414498334) (lf 128105521160329) (lf 128105521160329)) (node (lf 15638077577) (lf 8560081961807954444302) (lf 15638077577) (lf 15638077577)) (lf 7449976881)) (node (node (lf 1171471) (lf 954876383787122766) (lf 1171471) (lf 1171471)) (node (lf 7449436175) (lf 810742499248603180) (lf 7449436175) (lf 7449436175)) (node (lf 53331750412305) (lf 134152230699056) (lf 53331750412305) (lf 53331750412305)) (lf 3195139)) (node (node (lf 117110136283283) (lf 8265006115321614434320) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702859493557) (lf 1008911877969543232) (lf 134702859493557) (lf 134702859493557)) (node (lf 1007709) (lf 9003083055948826001446) (lf 1007709) (lf 1007709)) (lf 3547567)) (node (node (lf 104464276209806) (lf 8265069170114444247064) (lf 104464276209806) (lf 104464276209806)) (node (lf 1564735) (lf 846773496096096264) (lf 1564735) (lf 1564735)) (node (lf 7315693605) (lf 1062953978281427006) (lf 7315693605) (lf 7315693605)) (lf 734173610343907344)))) (node (node (node (node (lf 1138823) (lf 810731500307120152) (lf 1138823) (lf 1138823)) (node (lf 125906229469349) (lf 927833887449874460) (lf 125906229469349) (lf 125906229469349)) (node (lf 21475369008) (lf 130851279847436) (lf 21475369008) (lf 21475369008)) (lf 15503777959)) (node (node (lf 10268844169) (lf 837768490630152227) (lf 10268844169) (lf 10268844169)) (node (lf 59926672416811) (lf 7527109338470707314718) (lf 59926672416811) (lf 59926672416811)) (node (lf 59928820162629) (lf 846773496901402644) (lf 59928820162629) (lf 59928820162629)) (lf 7852679253)) (node (node (lf 26939175854093) (lf 810727101253779472) (lf 26939175854093) (lf 26939175854093)) (node (lf 4362477609) (lf 1008900882853265452) (lf 4362477609) (lf 4362477609)) (node (lf 1728707) (lf 129755123646526) (lf 1728707) (lf 1728707)) (lf 3178773)) (node (node (lf 10671546515) (lf 6198817661073102192664) (lf 10671546515) (lf 10671546515)) (node (lf 104465954128022) (lf 15570985064) (lf 104465954128022) (lf 104465954128022)) (node (lf 8389402717) (lf 882806693846089776) (lf 8389402717) (lf 8389402717)) (lf 3490133))) (node (node (node (lf 2483134469) (lf 107212987154460) (lf 2483134469) (lf 2483134469)) (node (lf 22542605918217) (lf 954862082686615580) (lf 22542605918217) (lf 22542605918217)) (node (lf 11953940565910645915652) (lf 846773496364531724) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16040943787)) (node (node (lf 1155085) (lf 864793393975787578) (lf 1155085) (lf 1155085)) (node (lf 130304007577765) (lf 6862963506918730334248) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898132676) (lf 129753378816036) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 974951)) (node (node (lf 792713258540826760) (lf 6641584550441164013584) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 11289920812058490978322) (lf 7822347327737772490804) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 974937) (lf 8560054952304818077732) (lf 974937) (lf 974937)) (lf 3473695)) (node (node (lf 972878684850667668) (lf 6641602569237720039448) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 34638576115755) (lf 6124949611188743929864) (lf 34638576115755) (lf 34638576115755)) (node (lf 12986944728738600517712) (lf 8560172052492199690288) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3285391))) (node (node (node (lf 1105927) (lf 116559171977244) (lf 1105927) (lf 1105927)) (node (lf 97318121824393) (lf 1008918473160097820) (lf 97318121824393) (lf 97318121824393)) (node (lf 13893165191) (lf 130851414065166) (lf 13893165191) (lf 13893165191)) (lf 130307833036972)) (node (node (lf 112709673787531) (lf 954870336271843392) (lf 112709673787531) (lf 112709673787531)) (node (lf 7449485355) (lf 7822284270745919422504) (lf 7449485355) (lf 7449485355)) (node (lf 131405532717199) (lf 127554758180906) (lf 131405532717199) (lf 131405532717199)) (lf 14020088513050675347548)) (node (node (lf 46731190509587) (lf 7600869285471334072336) (lf 46731190509587) (lf 46731190509587)) (node (lf 103916265447603) (lf 8265096210403906191418) (lf 103916265447603) (lf 103916265447603)) (node (lf 729173) (lf 8781695104366632828964) (lf 729173) (lf 729173)) (lf 3424565)) (node (node (lf 1279072873654468628) (lf 7822257240352062128152) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 9224227824150619963546) (lf 6272631650169745866760) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892547) (lf 114361827262544) (lf 1892547) (lf 1892547)) (lf 3219847))) (node (node (node (lf 79790579942186610048679940) (lf 1008913529518686238) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8560118009301034107016) (lf 6641602572536254922782) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1044949476048404616) (lf 855787292823371790) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 7315726417)) (node (node (lf 2080497675) (lf 1008922877850550356) (lf 2080497675) (lf 2080497675)) (node (lf 11142328842870677880846) (lf 7822257251347178405932) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 5436448785) (lf 1540280) (lf 5436448785) (lf 5436448785)) (lf 3318163)) (node (node (lf 117110136283269) (lf 918813497142902800) (lf 117110136283269) (lf 117110136283269)) (node (lf 103915996881045) (lf 954875279510765644) (lf 103915996881045) (lf 103915996881045)) (node (lf 1007643) (lf 9002803834970951778346) (lf 1007643) (lf 1007643)) (lf 3293509)) (node (node (lf 319523) (lf 1008889887736987672) (lf 319523) (lf 319523)) (node (lf 4228341791) (lf 6051171644292049518604) (lf 4228341791) (lf 4228341791)) (node (lf 15906709733) (lf 1098986073835339844) (lf 15906709733) (lf 15906709733)) (lf 810727102260609040)))) (node (node (node (node (lf 1204363) (lf 918817891967852568) (lf 1204363) (lf 1204363)) (node (lf 8412526040113757855906) (lf 810742494416699420) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115557171377) (lf 846766899294666764) (lf 106115557171377) (lf 106115557171377)) (lf 860261)) (node (node (lf 1138699) (lf 878307492533633076) (lf 1138699) (lf 1138699)) (node (lf 26941055082509) (lf 837756400431480862) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114947140) (lf 936852086518841364) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7852564565)) (node (node (lf 44533509398537) (lf 954842291477118992) (lf 44533509398537) (lf 44533509398537)) (node (lf 97318390276241) (lf 7822257255745224917044) (lf 97318390276241) (lf 97318390276241)) (node (lf 64327135043605) (lf 134154378182736) (lf 64327135043605) (lf 64327135043605)) (lf 3408153)) (node (node (lf 1237127) (lf 7084261376612771282968) (lf 1237127) (lf 1237127)) (node (lf 12953526453) (lf 16376291444) (lf 12953526453) (lf 12953526453)) (node (lf 6241820701) (lf 1071957878195994672) (lf 6241820701) (lf 6241820701)) (lf 3490139))) (node (node (node (lf 4630814725) (lf 98966985670684) (lf 4630814725) (lf 4630814725)) (node (lf 57727112241161) (lf 918836583665713180) (lf 57727112241161) (lf 57727112241161)) (node (lf 13758931077) (lf 936852085981970444) (lf 13758931077) (lf 13758931077)) (lf 8389501035)) (node (node (lf 42334217674763) (lf 954865381221548067) (lf 42334217674763) (lf 42334217674763)) (node (lf 103915460010125) (lf 774711503206318120) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854107422429315212) (lf 96768163708966) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 206716105818216)) (node (node (lf 936845489248239752) (lf 756683910557270032) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 16308936883) (lf 954862085371232308) (lf 16308936883) (lf 16308936883)) (node (lf 974919) (lf 8560081973902582349860) (lf 974919) (lf 974919)) (lf 3227941)) (node (node (lf 1269787) (lf 7822194189957278826520) (lf 1269787) (lf 1269787)) (node (lf 11585104751532957843482) (lf 78074452492296) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1585320401457315920) (lf 8781587024572645507120) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3457393))) (node (node (node (lf 10134560903) (lf 10939760668) (lf 10134560903) (lf 10134560903)) (node (lf 97318121808009) (lf 113258019799068) (lf 97318121808009) (lf 97318121808009)) (node (lf 15638077639) (lf 8781388847497343172622) (lf 15638077639) (lf 15638077639)) (lf 909419)) (node (node (lf 112711552868493) (lf 107215269625920) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228259855) (lf 8265096200508301541416) (lf 4228259855) (lf 4228259855)) (node (lf 1071971074416656526) (lf 12349472816) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 1711436585663037532)) (node (node (lf 46730922074117) (lf 7084387473004291375120) (lf 46730922074117) (lf 46730922074117)) (node (lf 103915996995749) (lf 7822338327135587500096) (lf 103915996995749) (lf 103915996995749)) (node (lf 729113) (lf 9002776811174164250662) (lf 729113) (lf 729113)) (lf 3522875)) (node (node (lf 1302559) (lf 7600923333064909127704) (lf 1302559) (lf 1302559)) (node (lf 106115557187757) (lf 8560027915313891016712) (lf 106115557187757) (lf 106115557187757)) (node (lf 1925283) (lf 1044939579503476798) (lf 1925283) (lf 1925283)) (lf 3441021))) (node (node (node (lf 92918464454791) (lf 1008913530189774888) (lf 92918464454791) (lf 92918464454791)) (node (lf 7181131819) (lf 7600833264370896437278) (lf 7181131819) (lf 7181131819)) (node (lf 1663051) (lf 8781587005880947834894) (lf 1663051) (lf 1663051)) (lf 1657385143260479568)) (node (node (lf 113809185431691) (lf 5829855753602429288464) (lf 113809185431691) (lf 113809185431691)) (node (lf 3288702993) (lf 7600923344060025405484) (lf 3288702993) (lf 3288702993)) (node (lf 114912858316945) (lf 15570763880) (lf 114912858316945) (lf 114912858316945)) (lf 3178761)) (node (node (lf 954862087049461892) (lf 1008885489690476560) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 6936804533563976614036) (lf 116011094310920) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2056413) (lf 1062952877561839658) (lf 2056413) (lf 2056413)) (lf 3391821)) (node (node (lf 1368227) (lf 837756396002066460) (lf 1368227) (lf 1368227)) (node (lf 12953575583) (lf 8781289767206029213708) (lf 12953575583) (lf 12953575583)) (node (lf 16443613413) (lf 1098992670905106512) (lf 16443613413) (lf 16443613413)) (lf 954842291477176336))))) (node (node (node (node (node (lf 90119) (lf 107212048400400) (lf 90119) (lf 90119)) (node (lf 88255274414894044227608610) (lf 1008893184392282140) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12819325087) (lf 12349177868) (lf 12819325087) (lf 12819325087)) (node (lf 15369543845) (lf 1099008064067895404) (lf 15369543845) (lf 15369543845))) (node (node (lf 84122371432581) (lf 918841537910636588) (lf 84122371432581) (lf 84122371432581)) (node (lf 1053944578930204834) (lf 7084360459103108497438) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 15772262603) (lf 12617678868) (lf 15772262603) (lf 15772262603)) (lf 7852679219)) (node (node (lf 711647915559436422) (lf 7526956208386795044880) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 4362477585) (lf 7822338316140471222316) (lf 4362477585) (lf 4362477585)) (node (lf 14027432081) (lf 13960183888) (lf 14027432081) (lf 14027432081)) (lf 3244301)) (node (node (lf 1677910023) (lf 837753097467166744) (lf 1677910023) (lf 1677910023)) (node (lf 12819308723) (lf 1098994317488193556) (lf 12819308723) (lf 12819308723)) (node (lf 2056395) (lf 8707800044979138199594) (lf 2056395) (lf 2056395)) (lf 3440975))) (node (node (node (lf 7158066364012550996100) (lf 954870333587488792) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144904496058220550) (lf 954857684640038940) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 565315) (lf 8560036924712169029644) (lf 565315) (lf 565315)) (lf 7315742763)) (node (node (lf 10403029131) (lf 954870335466537012) (lf 10403029131) (lf 10403029131)) (node (lf 97318390292621) (lf 7822338308443889827870) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886871749) (lf 93469494558756) (lf 130305886871749) (lf 130305886871749)) (lf 134705544077493)) (node (node (lf 97316511015053) (lf 6641539514444890226704) (lf 97316511015053) (lf 97316511015053)) (node (lf 105564995944592) (lf 7822284277342989189172) (lf 105564995944592) (lf 105564995944592)) (node (lf 134704470204565) (lf 134156257230956) (lf 134704470204565) (lf 134704470204565)) (lf 3440925)) (node (node (lf 10330573011789929414664) (lf 6346436649659320827928) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12416524441) (lf 1098975073887051824) (lf 12416524441) (lf 12416524441)) (node (lf 15101305037) (lf 1044938479454978096) (lf 15101305037) (lf 15101305037)) (lf 3473761))) (node (node (node (lf 10000375941) (lf 105557411520540) (lf 10000375941) (lf 10000375941)) (node (lf 10920940892388331929636) (lf 918839882200645660) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 8412670172895966150788) (lf 8781713105571002810380) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 68726792429613)) (node (node (lf 42334217805837) (lf 102262903357475) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707655931444491223180) (lf 8264952085320225423400) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100949364644900102929465358) (lf 96768432144426) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8389615723)) (node (node (lf 10403094675) (lf 7600833256674315042832) (lf 10403094675) (lf 10403094675)) (node (lf 8929061900174174208146) (lf 8265006138411358617658) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1777815) (lf 936852087592583204) (lf 1777815) (lf 1777815)) (lf 3424553)) (node (node (lf 10671579275) (lf 7527082313574408159256) (lf 10671579275) (lf 10671579275)) (node (lf 103916399648923) (lf 91268592222216) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892581) (lf 9003083061446384140336) (lf 1892581) (lf 1892581)) (lf 3408249))) (node (node (node (lf 13355835527) (lf 878300893987373086) (lf 13355835527) (lf 13355835527)) (node (lf 101716705222793) (lf 6641584558137745408030) (lf 101716705222793) (lf 101716705222793)) (node (lf 15638143173) (lf 8781415869095107444750) (lf 15638143173) (lf 15638143173)) (lf 131407344877774)) (node (node (lf 918828891648401546) (lf 954875284275494988) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7449436199) (lf 7527082324569524437036) (lf 7449436199) (lf 7449436199)) (node (lf 5436465229) (lf 127555160834096) (lf 5436465229) (lf 5436465229)) (lf 1843393)) (node (node (lf 83418980840616371454885892) (lf 7527136352371890192400) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 134702322573461) (lf 927847084676726848) (lf 134702322573461) (lf 134702322573461)) (node (lf 15101272217) (lf 855787294433984550) (lf 15101272217) (lf 15101272217)) (lf 3473729)) (node (node (lf 105014032031887) (lf 7822338305145354944536) (lf 105014032031887) (lf 105014032031887)) (node (lf 105565801365676) (lf 8560036922513145774088) (lf 105565801365676) (lf 105565801365676)) (node (lf 7047258181) (lf 1099005864776204392) (lf 7047258181) (lf 7047258181)) (lf 878285499884830736)))) (node (node (node (node (lf 1204357) (lf 878296495538143256) (lf 1204357) (lf 1204357)) (node (lf 95119098552453) (lf 837761893560287260) (lf 95119098552453) (lf 95119098552453)) (node (lf 21475369022) (lf 114358605185036) (lf 21475369022) (lf 21475369022)) (node (lf 15638257831) (lf 9003056050843736145988) (lf 15638257831) (lf 15638257831))) (node (node (lf 10268778629) (lf 1008913530458210348) (lf 10268778629) (lf 10268778629)) (node (lf 1417261) (lf 8264952079822667284510) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 846766899831537684) (lf 1679437) (lf 1679437)) (lf 1126034063570387122)) (node (node (lf 927828394254614662) (lf 711647907975233552) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 35737416605713) (lf 927836089560449068) (lf 35737416605713) (lf 35737416605713)) (node (lf 696403) (lf 16376103028) (lf 696403) (lf 696403)) (lf 3522833)) (node (node (lf 10671562903) (lf 954846689523630104) (lf 10671562903) (lf 10671562903)) (node (lf 12416508055) (lf 1507423) (lf 12416508055) (lf 12416508055)) (node (lf 1810525) (lf 9003083058147849257002) (lf 1810525) (lf 1810525)) (lf 3375445))) (node (node (node (lf 2483101701) (lf 107212585271320) (lf 2483101701) (lf 2483101701)) (node (lf 1035920284480454790) (lf 864790088797028380) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1663171) (lf 8560054939110678544396) (lf 1663171) (lf 1663171)) (lf 15906726059)) (node (node (lf 11476787339) (lf 98964368547892) (lf 11476787339) (lf 11476787339)) (node (lf 130303739125901) (lf 954849990743326750) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306155323533) (lf 104464611000356) (lf 130306155323533) (lf 130306155323533)) (lf 1103514964915290292)) (node (node (lf 97316510998665) (lf 7822131135164449013776) (lf 97316510998665) (lf 97316510998665)) (node (lf 63225878437907) (lf 7822338320538517733428) (lf 63225878437907) (lf 63225878437907)) (node (lf 9002984002601856041108) (lf 8560036937906308562980) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3359007)) (node (node (lf 101715094446217) (lf 7822176175558769311768) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288604825) (lf 134154580099188) (lf 106115288604825) (lf 106115288604825)) (node (lf 778319) (lf 7674701315354766327856) (lf 778319) (lf 778319)) (lf 3162467))) (node (node (node (lf 13221666949) (lf 112161125400604) (lf 13221666949) (lf 13221666949)) (node (lf 92919941079177) (lf 105561438289948) (lf 92919941079177) (lf 92919941079177)) (node (lf 1892551) (lf 12349194254) (lf 1892551) (lf 1892551)) (lf 130307833233612)) (node (node (lf 81000834017453136398098442) (lf 918839888039215168) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3288686631) (lf 8264979106917989695528) (lf 3288686631) (lf 3288686631)) (node (lf 114912858267791) (lf 104465013653546) (lf 114912858267791) (lf 114912858267791)) (lf 2056379)) (node (node (lf 1220629) (lf 6862999522521609830416) (lf 1220629) (lf 1220629)) (node (lf 64324987412501) (lf 918836586887086138) (lf 64324987412501) (lf 64324987412501)) (node (lf 118761350283414) (lf 8781532974780047196196) (lf 118761350283414) (lf 118761350283414)) (lf 3162419)) (node (node (lf 837756402512576650) (lf 7084387477402337886232) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 7010609527555859234970) (lf 12617580552) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876131) (lf 1062952878098710578) (lf 1876131) (lf 1876131)) (lf 3506553))) (node (node (node (lf 13745036271623) (lf 878307491057238046) (lf 13745036271623) (lf 13745036271623)) (node (lf 6789194545579406164104) (lf 7822176178857304195102) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 15638143113) (lf 8707655914397899292686) (lf 15638143113) (lf 15638143113)) (lf 7449944145)) (node (node (lf 2080514063) (lf 1008919579315667022) (lf 2080514063) (lf 2080514063)) (node (lf 4228177935) (lf 7084387488397454164012) (lf 4228177935) (lf 4228177935)) (node (lf 5436465169) (lf 12349489202) (lf 5436465169) (lf 5436465169)) (lf 3227907)) (node (node (lf 99516071190661) (lf 864770301614358544) (lf 99516071190661) (lf 99516071190661)) (node (lf 101716973625493) (lf 7822347340931912024140) (lf 101716973625493) (lf 101716973625493)) (node (lf 761883) (lf 828759099868315690) (lf 761883) (lf 761883)) (lf 3178821)) (node (node (lf 104464276177038) (lf 927825094444171288) (lf 104464276177038) (lf 104464276177038)) (node (lf 4362592315) (lf 8560081958509419560968) (lf 4362592315) (lf 4362592315)) (node (lf 7852564549) (lf 1071961177536184382) (lf 7852564549) (lf 7852564549)) (lf 774708755769425936)))) (node (node (node (node (lf 1204359) (lf 878300893584719896) (lf 1204359) (lf 1204359)) (node (lf 99517413499013) (lf 954855485616750620) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115691421873) (lf 6125057699778824273932) (lf 106115691421873) (lf 106115691421873)) (lf 1908841)) (node (node (lf 11342585993) (lf 837768497676632116) (lf 11342585993) (lf 11342585993)) (node (lf 24741897609229) (lf 7600896314765679738910) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388872717) (lf 846774596413046804) (lf 44535388872717) (lf 44535388872717)) (lf 8389566565)) (node (node (lf 44531361898509) (lf 837748699420655632) (lf 44531361898509) (lf 44531361898509)) (node (lf 3288670225) (lf 7084387492795500675124) (lf 3288670225) (lf 3288670225)) (node (lf 1990867) (lf 130854635290686) (lf 1990867) (lf 1990867)) (lf 3277077)) (node (node (lf 1237139) (lf 6346391613663047041048) (lf 1237139) (lf 1237139)) (node (lf 101167016493206) (lf 15838576723) (lf 101167016493206) (lf 101167016493206)) (node (lf 6510321693) (lf 936849889374634032) (lf 6510321693) (lf 6510321693)) (lf 3539285))) (node (node (node (lf 4630618117) (lf 107213658325020) (lf 4630618117) (lf 4630618117)) (node (lf 57727112241189) (lf 1008905279020367900) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681115943859833552900) (lf 8560081960708442816524) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16846250155)) (node (node (lf 15944059559947) (lf 878307492936286266) (lf 15944059559947) (lf 15944059559947)) (node (lf 103915728511117) (lf 7084324435803647606824) (lf 103915728511117) (lf 103915728511117)) (node (lf 8117504253868195217548) (lf 130852890460196) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7986913385)) (node (node (lf 936828446616682632) (lf 6862945479326081286160) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 92487031319405306755432466) (lf 8265069185507607035956) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 729111) (lf 8707628904894762926116) (lf 729111) (lf 729111)) (lf 3490079)) (node (node (lf 7969822186296669536392) (lf 6862963498122637312024) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11584834533905444192282) (lf 6493884492663606050824) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 12986944728738600517712) (lf 9002893910262034235440) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3375473))) (node (node (node (lf 1006706695) (lf 116561319460892) (lf 1006706695) (lf 1006706695)) (node (lf 128104984289447) (lf 112158508154908) (lf 128104984289447) (lf 128104984289447)) (node (lf 14027382981) (lf 134149948997646) (lf 14027382981) (lf 14027382981)) (lf 1067481769849749676)) (node (node (lf 112711552835723) (lf 1008911880586788928) (lf 112711552835723) (lf 112711552835723)) (node (lf 4228259879) (lf 864783495753891880) (lf 4228259879) (lf 4228259879)) (node (lf 131405532684431) (lf 129753781469226) (lf 131405532684431) (lf 131405532684431)) (lf 1711436586065756268)) (node (node (lf 15944596496389) (lf 7822230214356251344912) (lf 15944596496389) (lf 15944596496389)) (node (lf 101716973740197) (lf 954865383906115642) (lf 101716973740197) (lf 101716973740197)) (node (lf 5973385241) (lf 9003074047650059616292) (lf 5973385241) (lf 5973385241)) (lf 3359035)) (node (node (lf 1279072873654468620) (lf 8264979098121896673304) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 9224218816401005428890) (lf 6493992579054663139336) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1892515) (lf 127555966795880) (lf 1892515) (lf 1892515)) (lf 3375485))) (node (node (node (lf 9740061023700435124228) (lf 86869740380190) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1400875) (lf 6862963501421172195358) (lf 1400875) (lf 1400875)) (node (lf 1044953874094915720) (lf 882808890587643918) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 7315726385)) (node (node (lf 2080497671) (lf 116561319788628) (lf 2080497671) (lf 2080497671)) (node (lf 11142328850567661928462) (lf 8264979109117012951084) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 6510223377) (lf 12752191550) (lf 6510223377) (lf 6510223377)) (lf 3326211)) (node (node (lf 810731505810817156) (lf 927820696397660176) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702859460773) (lf 1008918475039309900) (lf 134702859460773) (lf 134702859460773)) (node (lf 104576584825608356753915930) (lf 103366442434602) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3342661)) (node (node (lf 352291) (lf 756691601501437980) (lf 352291) (lf 352291)) (node (lf 12953575611) (lf 6124958620587021942796) (lf 12953575611) (lf 12953575611)) (node (lf 16443580645) (lf 1044949475376562256) (lf 16443580645) (lf 16443580645)) (lf 878304191582781456)))) (node (node (node (node (lf 1335435) (lf 918817891968114712) (lf 1335435) (lf 1335435)) (node (lf 8412490009117514285188) (lf 837764092583575580) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953559225) (lf 7231862344203410636812) (lf 12953559225) (lf 12953559225)) (lf 860201)) (node (node (lf 1006739467) (lf 927848737702264884) (lf 1006739467) (lf 1006739467)) (node (lf 59926672416805) (lf 7527136360068471586846) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344237589254090412032012) (lf 1044938477575929876) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 7852433461)) (node (node (lf 10035389090457605750796) (lf 1008885487810871312) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 106114751766673) (lf 8264979113515059462196) (lf 106114751766673) (lf 106114751766673)) (node (lf 102762974726248130400632900) (lf 129757942218856) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3424537)) (node (node (lf 1253401) (lf 7526983234382605828120) (lf 1253401) (lf 1253401)) (node (lf 12416622761) (lf 116011094540324) (lf 12416622761) (lf 12416622761)) (node (lf 8389369933) (lf 1098979475960266800) (lf 8389369933) (lf 8389369933)) (lf 3318163))) (node (node (node (lf 9463472261) (lf 107214463729692) (lf 9463472261) (lf 9463472261)) (node (lf 26940786647049) (lf 927843783054671900) (lf 26940786647049) (lf 26940786647049)) (node (lf 15369674949) (lf 1062952875548573708) (lf 15369674949) (lf 15369674949)) (lf 8389501029)) (node (node (lf 15944059559941) (lf 954865386523361338) (lf 15944059559941) (lf 15944059559941)) (node (lf 130303739076749) (lf 7084360464600666636328) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898083468) (lf 12349390886) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 206716105818200)) (node (node (lf 1204243) (lf 6641602564839673528336) (lf 1204243) (lf 1204243)) (node (lf 102816485367955) (lf 1008905280899776564) (lf 102816485367955) (lf 102816485367955)) (node (lf 581655) (lf 8707655926492527198244) (lf 581655) (lf 581655)) (lf 3260709)) (node (node (lf 2080612379) (lf 8264916047727113371672) (lf 2080612379) (lf 2080612379)) (node (lf 11585104749883086422042) (lf 6051171642093026263048) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101305041) (lf 8781695110963702595632) (lf 15101305041) (lf 15101305041)) (lf 3482023))) (node (node (node (lf 11208302727) (lf 13087244316) (lf 11208302727) (lf 11208302727)) (node (lf 128104984289445) (lf 1008922871206674460) (lf 128104984289445) (lf 128104984289445)) (node (lf 14027382921) (lf 846767998940528654) (lf 14027382921) (lf 14027382921)) (lf 909415)) (node (node (lf 112711552835717) (lf 927853686511222860) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449600049) (lf 954855488301465640) (lf 7449600049) (lf 7449600049)) (node (lf 1071971074416623758) (lf 12617908272) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 2056431)) (node (node (lf 46732801155093) (lf 7527109330774125920272) (lf 46732801155093) (lf 46732801155093)) (node (lf 103915996995733) (lf 8265060184905422045248) (lf 103915996995733) (lf 103915996995733)) (node (lf 15101272277) (lf 828759099599880230) (lf 15101272277) (lf 15101272277)) (lf 3350935)) (node (node (lf 10551960965571011592206) (lf 7822284261949826400280) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 103916399665325) (lf 8781388844198808289288) (lf 103916399665325) (lf 103916399665325)) (node (lf 1990851) (lf 1062953978012991550) (lf 1990851) (lf 1990851)) (lf 3473789))) (node (node (node (lf 9731907719) (lf 107213659013160) (lf 9731907719) (lf 9731907719)) (node (lf 90068884532266470469812234) (lf 7822194193255813709854) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5302231115) (lf 9002947934765865107470) (lf 5302231115) (lf 5302231115)) (lf 1657385143260479536)) (node (node (lf 87420906365063) (lf 6346364587667236257808) (lf 87420906365063) (lf 87420906365063)) (node (lf 401453) (lf 7822284272944942678060) (lf 401453) (lf 401453)) (node (lf 15101206735) (lf 15839199340) (lf 15101206735) (lf 15101206735)) (lf 3211529)) (node (node (lf 954862087250813060) (lf 711652306021744664) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9002857885867424759972) (lf 950363984107126792) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810587) (lf 1098981674580869162) (lf 1810587) (lf 1810587)) (lf 3457357)) (node (node (lf 1400995) (lf 864777994168942620) (lf 1400995) (lf 1400995)) (node (lf 1581247) (lf 90169349013516) (lf 1581247) (lf 1581247)) (node (lf 15906676933) (lf 1062977068025610344) (lf 15906676933) (lf 15906676933)) (lf 954852740864573456))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 89620398440472) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 86869740339228) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564831) (lf 12617613324) (lf 1564831) (lf 1564831)) (node (lf 7047274535) (lf 1099009163579523182) (lf 7047274535) (lf 7047274535))) (node (node (lf 92918464454789) (lf 927848737165393964) (lf 92918464454789) (lf 92918464454789)) (node (lf 1053936882281627786) (lf 7527082316872943042590) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13758980235) (lf 114359142055956) (lf 13758980235) (lf 13758980235)) (lf 16846332147)) (node (node (lf 927820697673220230) (lf 7822104113566684741648) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 532529) (lf 8265060173910305767468) (lf 532529) (lf 532529)) (node (lf 123709085556881) (lf 15570796648) (lf 123709085556881) (lf 123709085556881)) (lf 3375377)) (node (node (lf 2080563219) (lf 864774695634042904) (lf 2080563219) (lf 2080563219)) (node (lf 12416606375) (lf 14161313828) (lf 12416606375) (lf 12416606375)) (node (lf 1663131) (lf 8781587021274110623786) (lf 1663131) (lf 1663131)) (lf 3457359))) (node (node (node (lf 1089541) (lf 1008913529116033048) (lf 1089541) (lf 1089541)) (node (lf 11342766215) (lf 1008900880973791260) (lf 11342766215) (lf 11342766215)) (node (lf 614467) (lf 8707610877302113878028) (lf 614467) (lf 614467)) (lf 16040960235)) (node (node (lf 11476770955) (lf 1008913530995081268) (lf 11476770955) (lf 11476770955)) (node (lf 130304007577771) (lf 918821193724297246) (lf 130304007577771) (lf 130304007577771)) (node (lf 130305886871693) (lf 96768029491236) (lf 130305886871693) (lf 130305886871693)) (lf 134706416615636)) (node (node (lf 114908697059469) (lf 6862900443329807499280) (lf 114908697059469) (lf 114908697059469)) (node (lf 105564995911824) (lf 8265006135112823734324) (lf 105564995911824) (lf 105564995911824)) (node (lf 9003002018649834406084) (lf 134156391448686) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3473693)) (node (node (lf 1261056275853262856) (lf 6641584554839210524696) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 106115288703145) (lf 129754720993363) (lf 106115288703145) (lf 106115288703145)) (node (lf 14832804045) (lf 1062952877964492848) (lf 14832804045) (lf 14832804045)) (lf 3490145))) (node (node (node (lf 11074117765) (lf 105564055535644) (lf 11074117765) (lf 11074117765)) (node (lf 10920940892388331929608) (lf 927847081589604380) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1630279) (lf 846758103335731214) (lf 1630279) (lf 1630279)) (lf 68726792233005)) (node (node (lf 80999653353768227677749252) (lf 102265521143866) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709976289488486540) (lf 810740300225347624) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100949364644900102929432590) (lf 97867943788586) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 8389615675)) (node (node (lf 12013707411) (lf 7822194185559232315408) (lf 12013707411) (lf 12013707411)) (node (lf 1482805) (lf 864793391358541882) (lf 1482805) (lf 1482805)) (node (lf 1728711) (lf 1044938478649671716) (lf 1728711) (lf 1728711)) (lf 3457321)) (node (node (lf 12550660251) (lf 7822230218754297856024) (lf 12550660251) (lf 12550660251)) (node (lf 103916399583387) (lf 93467615510536) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925349) (lf 103366442500146) (lf 1925349) (lf 1925349)) (lf 3424633))) (node (node (node (lf 13356032135) (lf 837759151492251678) (lf 13356032135) (lf 13356032135)) (node (lf 128105521225897) (lf 6862945487022662680606) (lf 128105521225897) (lf 128105521225897)) (node (lf 15637979273) (lf 828759097989267470) (lf 15637979273) (lf 15637979273)) (lf 7449976937)) (node (node (lf 918828891447050372) (lf 1008918479804039244) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4228210703) (lf 7822230229749414133804) (lf 4228210703) (lf 4228210703)) (node (lf 44535523155985) (lf 129754184122416) (lf 44535523155985) (lf 44535523155985)) (lf 1835200)) (node (node (lf 99516071190675) (lf 7600923328666862616592) (lf 99516071190675) (lf 99516071190675)) (node (lf 103916265447589) (lf 8265096213702441074752) (lf 103916265447589) (lf 103916265447589)) (node (lf 1777817) (lf 1098981674312433702) (lf 1777817) (lf 1777817)) (lf 3506497)) (node (node (lf 87421510402190) (lf 8265060162915189489688) (lf 87421510402190) (lf 87421510402190)) (node (lf 103916332548268) (lf 8560054936911655288840) (lf 103916332548268) (lf 103916332548268)) (node (lf 7047258149) (lf 1099008063799459948) (lf 7047258149) (lf 7047258149)) (lf 89619861569552)))) (node (node (node (node (lf 1335429) (lf 810731499300347928) (lf 1335429) (lf 1335429)) (node (lf 125905692598437) (lf 864783491727163420) (lf 125905692598437) (lf 125905692598437)) (node (lf 175926223028272) (lf 127552744914956) (lf 175926223028272) (lf 175926223028272)) (node (lf 16040911047) (lf 8781695128555888640080) (lf 16040911047) (lf 16040911047))) (node (node (lf 11342520453) (lf 94568939749420) (lf 11342520453) (lf 11342520453)) (node (lf 26941055131685) (lf 810734802667208734) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928551710789) (lf 9002749779680795328532) (lf 59928551710789) (lf 59928551710789)) (lf 2007157)) (node (node (lf 1187857) (lf 756683904920027152) (lf 1187857) (lf 1187857)) (node (lf 4362477613) (lf 8265096202707324796972) (lf 4362477613) (lf 4362477613)) (node (lf 679955) (lf 114361960628286) (lf 679955) (lf 679955)) (lf 3358995)) (node (node (lf 10268893319) (lf 1008889885857382424) (lf 10268893319) (lf 10268893319)) (node (lf 12819259559) (lf 1540179) (lf 12819259559) (lf 12819259559)) (node (lf 6510321749) (lf 103366442483760) (lf 6510321749) (lf 6510321749)) (lf 3391829))) (node (node (node (lf 4630585349) (lf 86863767650332) (lf 4630585349) (lf 4630585349)) (node (lf 1384489) (lf 918833285130780700) (lf 1384489) (lf 1384489)) (node (lf 1613893) (lf 8707628891700623392780) (lf 1613893) (lf 1613893)) (lf 16846282987)) (node (node (lf 13624270987) (lf 107214464319540) (lf 13624270987) (lf 13624270987)) (node (lf 103915728511141) (lf 1008893186271871006) (lf 103915728511141) (lf 103915728511141)) (node (lf 130305886822541) (lf 107763145932836) (lf 130305886822541) (lf 130305886822541)) (lf 134705476960436)) (node (node (lf 114910844559501) (lf 711647914283483152) (lf 114910844559501) (lf 114910844559501)) (node (lf 11289668610479358230546) (lf 8265060178308352278580) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 9003002017000365523092) (lf 6494019616045590200356) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3408159)) (node (node (lf 828746454143238280) (lf 8264898033328603856920) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 864792845361676440) (lf 1098994321514725456) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 778271) (lf 8707718983484380266544) (lf 778271) (lf 778271)) (lf 3309923))) (node (node (node (lf 13221798021) (lf 112163272884252) (lf 13221798021) (lf 13221798021)) (node (lf 128104447402149) (lf 927853678659469340) (lf 128104447402149) (lf 128104447402149)) (node (lf 1630343) (lf 12617629710) (lf 1630343) (lf 1630343)) (lf 130307833233580)) (node (node (lf 81000834017453136398098436) (lf 918841539252813888) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 4228259883) (lf 837761897989619752) (lf 4228259883) (lf 4228259883)) (node (lf 131405666967695) (lf 107763548586026) (lf 131405666967695) (lf 131405666967695)) (lf 16846315707)) (node (node (lf 15944596496403) (lf 7084360451406527102992) (lf 15944596496403) (lf 15944596496403)) (node (lf 64324987297813) (lf 7822347331036307374138) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777753) (lf 8560226089090658467876) (lf 1777753) (lf 1777753)) (lf 3309875)) (node (node (lf 1279038238836817932) (lf 7527109335172172431384) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 9224227824150620029098) (lf 127552476479496) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925351) (lf 1098981675117740082) (lf 1925351) (lf 1925351)) (lf 3539321))) (node (node (node (lf 13745036271621) (lf 927848736225869854) (lf 13745036271621) (lf 13745036271621)) (node (lf 8560081976655523119240) (lf 8264898036627138740254) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1044953874766020804) (lf 9002803819577788989454) (lf 1044953874766020804) (lf 1044953874766020804)) (lf 7449944113)) (node (node (lf 43432789811215) (lf 113262784905294) (lf 43432789811215) (lf 43432789811215)) (node (lf 7449600039) (lf 7527109346167288709164) (lf 7449600039) (lf 7449600039)) (node (lf 6510223437) (lf 12617924658) (lf 6510223437) (lf 6510223437)) (lf 3260675)) (node (node (lf 117108257235077) (lf 7822338300747308433424) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702591025317) (lf 927853681746493516) (lf 134702591025317) (lf 134702591025317)) (node (lf 1007691) (lf 846773498377797674) (lf 1007691) (lf 1007691)) (lf 3227973)) (node (node (lf 855771350710796430) (lf 8265096191712208519192) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 35738356244511) (lf 1098981672299167752) (lf 35738356244511) (lf 35738356244511)) (node (lf 7852564517) (lf 1098982775300456510) (lf 7852564517) (lf 7852564517)) (lf 878296495001272336)))) (node (node (node (node (lf 1335431) (lf 864780748853870616) (lf 1335431) (lf 1335431)) (node (lf 125906229502117) (lf 1008898681950502940) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575609) (lf 6272631652368769122316) (lf 12953575609) (lf 12953575609)) (lf 860263)) (node (node (lf 11342651529) (lf 878304193998700596) (lf 11342651529) (lf 11342651529)) (node (lf 59926403964965) (lf 7822257243650597011486) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928820162573) (lf 103366442254356) (lf 59928820162573) (lf 59928820162573)) (lf 8389566549)) (node (node (lf 26939175854089) (lf 864770297587531792) (lf 26939175854089) (lf 26939175854089)) (node (lf 4362477585) (lf 7527109350565335220276) (lf 4362477585) (lf 4362477585)) (node (lf 1728659) (lf 134153170223166) (lf 1728659) (lf 1728659)) (lf 3293461)) (node (node (lf 10671546503) (lf 6641539518842936737816) (lf 10671546503) (lf 10671546503)) (node (lf 104465954029718) (lf 15839420524) (lf 104465954029718) (lf 104465954029718)) (node (lf 6241820749) (lf 1044936280431722544) (lf 6241820749) (lf 6241820749)) (lf 3359067))) (node (node (node (lf 2483200005) (lf 94568939094044) (lf 2483200005) (lf 2483200005)) (node (lf 26940786663433) (lf 98964368424988) (lf 26940786663433) (lf 26940786663433)) (node (lf 14295867589) (lf 8707655913298387664908) (lf 14295867589) (lf 14295867589)) (lf 15772246187)) (node (node (lf 24740957888523) (lf 918841538850160698) (lf 24740957888523) (lf 24740957888523)) (node (lf 130304812916909) (lf 7822194198753371848744) (lf 130304812916909) (lf 130304812916909)) (node (lf 8707800064226900869260) (lf 134151425392676) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7852597337)) (node (node (lf 7674638247921714299016) (lf 7084306408210998558736) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 12550840499) (lf 927840487606960180) (lf 12550840499) (lf 12550840499)) (node (lf 680007) (lf 9002776810074652622884) (lf 680007) (lf 680007)) (lf 3522847)) (node (node (lf 972878684850667656) (lf 7084324427007554584600) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 11585104751532957909034) (lf 7231754255613330292744) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1585320401457348696) (lf 8560226095687728234544) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3408241))) (node (node (node (lf 2617319431) (lf 123156241842204) (lf 2617319431) (lf 2617319431)) (node (lf 101716168335497) (lf 954876376337989660) (lf 101716168335497) (lf 101716168335497)) (node (lf 15637995717) (lf 6125057700878335901710) (lf 15637995717) (lf 15637995717)) (lf 130307430383788)) (node (node (lf 95117487743109) (lf 1008913531800387648) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288653839) (lf 7822338313941447966760) (lf 3288653839) (lf 3288653839)) (node (lf 1071971074416656582) (lf 130853293113386) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 1711436586065756252)) (node (node (lf 29139004497941) (lf 8264952072126085890064) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973740181) (lf 1008908579434659898) (lf 101716973740181) (lf 101716973740181)) (node (lf 794713) (lf 846770199574429734) (lf 794713) (lf 794713)) (lf 3391803)) (node (node (lf 10478164980977407000588) (lf 837753101896597528) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 9224227823600260169882) (lf 828752500516749320) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990891) (lf 129754990051436) (lf 1990891) (lf 1990891)) (lf 3391869))) (node (node (node (lf 9740061028098481635332) (lf 774711505823563816) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3959791659) (lf 7084324430306089467934) (lf 3959791659) (lf 3959791659)) (node (lf 1044953874766020744) (lf 1098981672701820942) (lf 1044953874766020744) (lf 1044953874766020744)) (lf 7315529777)) (node (node (lf 5301854223) (lf 123158389555296) (lf 5301854223) (lf 5301854223)) (node (lf 1450033) (lf 837764097012875308) (lf 1450033) (lf 1450033)) (node (lf 14027448525) (lf 13154844740) (lf 14027448525) (lf 14027448525)) (lf 3350935)) (node (node (lf 954846693886673028) (lf 8265096187314162008080) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 134702859460757) (lf 8265096221399022469198) (lf 134702859460757) (lf 134702859460757)) (node (lf 1810643) (lf 855787294702420010) (lf 1810643) (lf 1810643)) (lf 3162443)) (node (node (lf 417827) (lf 774706000279355420) (lf 417827) (lf 417827)) (node (lf 106115691405471) (lf 846754804666581004) (lf 106115691405471) (lf 106115691405471)) (node (lf 15638241477) (lf 1062963873886077008) (lf 15638241477) (lf 15638241477)) (lf 864780748316999696)))) (node (node (node (node (lf 1597579) (lf 918841536568459288) (lf 1597579) (lf 1597579)) (node (lf 8412526037914533249156) (lf 864785690750451740) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953559217) (lf 8707601870102859120652) (lf 12953559217) (lf 12953559217)) (lf 15638257833)) (node (node (lf 2885787659) (lf 954862082686615587) (lf 2885787659) (lf 2885787659)) (node (lf 59926672416781) (lf 7600923336363444011038) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344827885064449117683724) (lf 1098981673104474132) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 68727329300565)) (node (node (lf 10035389090457605750792) (lf 79173158928400) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 106114751733905) (lf 837768495059386420) (lf 106114751733905) (lf 106114751733905)) (node (lf 102762089264516544363790356) (lf 130857453863016) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3490073)) (node (node (lf 1261021641035644936) (lf 7822131139562495524888) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12416622745) (lf 116011094556710) (lf 12416622745) (lf 12416622745)) (node (lf 6241755165) (lf 855787295105073200) (lf 6241755165) (lf 6241755165)) (lf 3375457))) (node (node (node (lf 10000343173) (lf 102258473984028) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128485) (lf 954865381221548060) (lf 57727649128485) (lf 57727649128485)) (node (lf 14295801989) (lf 8560226075896518934540) (lf 14295801989) (lf 14295801989)) (lf 8389501005)) (node (node (lf 24740957921293) (lf 954865381221621818) (lf 24740957921293) (lf 24740957921293)) (node (lf 130304812884109) (lf 7527082322370501181480) (lf 130304812884109) (lf 130304812884109)) (node (lf 1695823) (lf 12617826342) (lf 1695823) (lf 1695823)) (lf 206716105719896)) (node (node (lf 3422724115) (lf 6862963493724590800912) (lf 3422724115) (lf 3422724115)) (node (lf 12550824083) (lf 7527136375461634375738) (lf 12550824083) (lf 12550824083)) (node (lf 974871) (lf 9002803831672416895012) (lf 974871) (lf 974871)) (lf 3309861)) (node (node (lf 3959660571) (lf 774702707113295896) (lf 3959660571) (lf 3959660571)) (node (lf 105016045559979) (lf 846754804398145544) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101272273) (lf 9003056039848619868208) (lf 15101272273) (lf 15101272273)) (lf 3506545))) (node (node (node (lf 13355786375) (lf 774708756708950046) (lf 13355786375) (lf 13355786375)) (node (lf 101716168319113) (lf 116556554731548) (lf 101716168319113) (lf 101716168319113)) (node (lf 14564335813) (lf 846770197963816974) (lf 14564335813) (lf 14564335813)) (lf 909391)) (node (node (lf 774698310208405636) (lf 954875276826345507) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449485327) (lf 1008898683830009896) (lf 7449485327) (lf 7449485327)) (node (lf 1071970524325265550) (lf 104465416306736) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 2056383)) (node (node (lf 46731190509573) (lf 7822257235954015617040) (lf 46731190509573) (lf 46731190509573)) (node (lf 134702859460787) (lf 918839885421969472) (lf 134702859460787) (lf 134702859460787)) (node (lf 1777877) (lf 8560081975002093977638) (lf 1777877) (lf 1777877)) (lf 3375425)) (node (node (lf 10551960982613777399830) (lf 8265006119719660945432) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115557138605) (lf 6272640657369000624136) (lf 106115557138605) (lf 106115557138605)) (node (lf 1990819) (lf 1071961177267748926) (lf 1990819) (lf 1990819)) (lf 3506557))) (node (node (node (lf 92919001325703) (lf 837764092583575587) (lf 92919001325703) (lf 92919001325703)) (node (lf 102815948431499) (lf 8264916051025648255006) (lf 102815948431499) (lf 102815948431499)) (node (lf 5167996939) (lf 90169885884436) (lf 5167996939) (lf 5167996939)) (lf 1657385143260282928)) (node (node (lf 113809185431687) (lf 6641512492847125954576) (lf 113809185431687) (lf 113809185431687)) (node (lf 4362477609) (lf 8265006130714777223212) (lf 4362477609) (lf 4362477609)) (node (lf 14027448465) (lf 16376070260) (lf 14027448465) (lf 14027448465)) (lf 3293449)) (node (node (lf 1237015) (lf 756688302966538264) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759956) (lf 1062926485121818636) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728715) (lf 7674701312056231444522) (lf 1728715) (lf 1728715)) (lf 3490125)) (node (node (lf 1466531) (lf 918821190502694940) (lf 1466531) (lf 1466531)) (node (lf 12953575583) (lf 91268860657676) (lf 12953575583) (lf 12953575583)) (node (lf 15906676901) (lf 1071984267280367720) (lf 15906676901) (lf 15906676901)) (lf 954842291477438480))))) (node (node (node (node (node (lf 1106053) (lf 107212584484888) (lf 1106053) (lf 1106053)) (node (lf 88255274414894044026257412) (lf 774711497837576220) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1581121) (lf 104463000387596) (lf 1581121) (lf 1581121)) (node (lf 16040927463) (lf 8707800055974254477374) (lf 16040927463) (lf 16040927463))) (node (node (lf 9731907717) (lf 954870334929666092) (lf 9731907717) (lf 9731907717)) (node (lf 8633913990596238000266) (lf 7600869293167915466782) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13893197963) (lf 129752305074196) (lf 13893197963) (lf 13893197963)) (lf 16443662515)) (node (node (lf 927828394321764490) (lf 8264825971336519286800) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 401425) (lf 918828890305691692) (lf 401425) (lf 401425)) (node (lf 15101206673) (lf 15839232108) (lf 15101206673) (lf 15101206673)) (lf 3408145)) (node (node (lf 2080563207) (lf 918817891967795224) (lf 2080563207) (lf 2080563207)) (node (lf 12416606359) (lf 1507411) (lf 12416606359) (lf 12416606359)) (node (lf 2056347) (lf 8781695107665167712298) (lf 2056347) (lf 2056347)) (lf 3490127))) (node (node (node (lf 872488965) (lf 83571205496856) (lf 872488965) (lf 872488965)) (node (lf 15503532199) (lf 94566321848348) (lf 15503532199) (lf 15503532199)) (node (lf 1614019) (lf 6494019602851450667020) (lf 1614019) (lf 1614019)) (lf 16846266603)) (node (node (lf 13624254603) (lf 98964368424995) (lf 13624254603) (lf 13624254603)) (node (lf 95119232770189) (lf 7822347315643144585246) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323589) (lf 12349374500) (lf 130306155323589) (lf 130306155323589)) (lf 134706416615604)) (node (node (lf 97316511015049) (lf 7084261372214724771856) (lf 97316511015049) (lf 97316511015049)) (node (lf 864788446778294416) (lf 864790092823658548) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 8117540287063797563540) (lf 6272640672762163413028) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3490077)) (node (node (lf 1261056275853246472) (lf 6862945483724127797272) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 106115288703129) (lf 116012436914256) (lf 106115288703129) (lf 106115288703129)) (node (lf 123160135106764) (lf 1071960077219250224) (lf 123160135106764) (lf 123160135106764)) (lf 3514795))) (node (node (node (lf 13221601413) (lf 105557613084700) (lf 13221601413) (lf 13221601413)) (node (lf 97318121824421) (lf 954868679756480540) (lf 97318121824421) (lf 97318121824421)) (node (lf 6912860231) (lf 90169483231246) (lf 6912860231) (lf 6912860231)) (lf 130307900154029)) (node (node (lf 81000833945388945089052676) (lf 102262903431226) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707709974640019669132) (lf 7084387486198430908456) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644899552838074382) (lf 12349423658) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 2056435)) (node (node (lf 12013756563) (lf 8264916043329066860560) (lf 12013756563) (lf 12013756563)) (node (lf 29140480991253) (lf 7600977394952135344186) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728663) (lf 1062952877159186468) (lf 1728663) (lf 1728663)) (lf 3244331)) (node (node (lf 12550627475) (lf 8264952076524132401176) (lf 12550627475) (lf 12550627475)) (node (lf 138001394393259) (lf 96766150443016) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990885) (lf 936852088532107314) (lf 1990885) (lf 1990885)) (lf 3449251))) (node (node (node (lf 7305658333200028598407) (lf 878304192522305566) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128104984289417) (lf 7084306415907579953182) (lf 128104984289417) (lf 128104984289417)) (node (lf 15638143185) (lf 846773496498749454) (lf 15638143185) (lf 15638143185)) (lf 7449976913)) (node (node (lf 918828891648401540) (lf 112163273277516) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7449600043) (lf 8264952087519248678956) (lf 7449600043) (lf 7449600043)) (node (lf 6510223439) (lf 130853695766576) (lf 6510223439) (lf 6510223439)) (lf 3162371)) (node (node (lf 117108257235091) (lf 7822284257551779889168) (lf 117108257235091) (lf 117108257235091)) (node (lf 103916265447573) (lf 954868682440998976) (lf 103916265447573) (lf 103916265447573)) (node (lf 761931) (lf 8707800042780114944038) (lf 761931) (lf 761931)) (lf 3522881)) (node (node (lf 104464276209814) (lf 918817895189413912) (lf 104464276209814) (lf 104464276209814)) (node (lf 105565801316524) (lf 828759097586614280) (lf 105565801316524) (lf 105565801316524)) (node (lf 7315693637) (lf 1044939579771912254) (lf 7315693637) (lf 7315693637)) (lf 107212047613968)))) (node (node (node (node (lf 1597573) (lf 810737553325326360) (lf 1597573) (lf 1597573)) (node (lf 99517145063557) (lf 918826688060915740) (lf 99517145063557) (lf 99517145063557)) (node (lf 175926223028272) (lf 129751768203276) (lf 175926223028272) (lf 175926223028272)) (node (lf 16040911015) (lf 9003074071839315427408) (lf 16040911015) (lf 16040911015))) (node (node (lf 92919001391241) (lf 107213927448620) (lf 92919001391241) (lf 92919001391241)) (node (lf 26941055131661) (lf 7084387480700872769566) (lf 26941055131661) (lf 26941055131661)) (node (lf 59928551710733) (lf 828759098391920660) (lf 59928551710733) (lf 59928551710733)) (lf 8389566579)) (node (node (lf 9346855575561) (lf 774698303697944592) (lf 9346855575561) (lf 9346855575561)) (node (lf 3288702993) (lf 954857687324721196) (lf 3288702993) (lf 3288702993)) (node (lf 1745107) (lf 127556100358206) (lf 1745107) (lf 1745107)) (lf 3391763)) (node (node (lf 1253527) (lf 83571205439512) (lf 1253527) (lf 1253527)) (node (lf 104465954128038) (lf 1728700) (lf 104465954128038) (lf 104465954128038)) (node (lf 6510321741) (lf 855785096081817648) (lf 6510321741) (lf 6510321741)) (lf 3424597))) (node (node (node (lf 1409392645) (lf 89620801110044) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663461) (lf 927840484519739420) (lf 26940786663461) (lf 26940786663461)) (node (lf 11953940561512599404548) (lf 828759097855049740) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 16040943819)) (node (node (lf 13624500363) (lf 864793387331960867) (lf 13624500363) (lf 13624500363)) (node (lf 97318390243469) (lf 6641602578033813061672) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306960629901) (lf 127554355527716) (lf 130306960629901) (lf 130306960629901)) (lf 974963)) (node (node (lf 114910844559497) (lf 6346436645261274316816) (lf 114910844559497) (lf 114910844559497)) (node (lf 11289920815357093109794) (lf 918833288352202804) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 729159) (lf 846770199440212004) (lf 729159) (lf 729159)) (lf 3440927)) (node (node (lf 972861642219094152) (lf 756688308603781144) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1531963) (lf 76974940848136) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 9002866888664269963312) (lf 1843297) (lf 1843297)) (lf 3342691))) (node (node (node (lf 7231862348606289805445) (lf 113262784528412) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101716705222823) (lf 954875276826345500) (lf 101716705222823) (lf 101716705222823)) (node (lf 15503843527) (lf 104463134605326) (lf 15503843527) (lf 15503843527)) (lf 1067481769849749676)) (node (node (lf 95117487743115) (lf 927848738507571264) (lf 95117487743115) (lf 95117487743115)) (node (lf 3288686607) (lf 7527136365566029725736) (lf 3288686607) (lf 3288686607)) (node (lf 113813078204559) (lf 114360618450986) (lf 113813078204559) (lf 113813078204559)) (lf 16846250171)) (node (node (lf 46730922074131) (lf 7527082309176361648144) (lf 46730922074131) (lf 46730922074131)) (node (lf 1387172460461588500) (lf 927843786141843514) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6510288981) (lf 8781587017975575740452) (lf 6510288981) (lf 6510288981)) (lf 3326259)) (node (node (lf 10478164980977407000588) (lf 7600896311467144855576) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 9224227824150620029082) (lf 6125057697579801018376) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990887) (lf 104466222612542) (lf 1990887) (lf 1990887)) (lf 3187075))) (node (node (node (lf 22541666230281) (lf 954852741804097566) (lf 22541666230281) (lf 22541666230281)) (node (lf 8560118005452542083208) (lf 756691607138664478) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 972891882010476680) (lf 846774596010393614) (lf 972891882010476680) (lf 972891882010476680)) (lf 7449747505)) (node (node (lf 5301739535) (lf 1008922875703066708) (lf 5301739535) (lf 5301739535)) (node (lf 7449600015) (lf 7600896322462261133356) (lf 7449600015) (lf 7449600015)) (node (lf 53331750395921) (lf 129754318340146) (lf 53331750395921) (lf 53331750395921)) (lf 3293443)) (node (node (lf 117110136316053) (lf 8265060158517142978576) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702591025301) (lf 8265096220299510841420) (lf 134702591025301) (lf 134702591025301)) (node (lf 614427) (lf 8707655929791062081578) (lf 614427) (lf 614427)) (lf 3260741)) (node (node (lf 303139) (lf 954846692208443416) (lf 303139) (lf 303139)) (node (lf 4362592287) (lf 78074720927756) (lf 4362592287) (lf 4362592287)) (node (lf 6778560549) (lf 1044942878306795588) (lf 6778560549) (lf 6778560549)) (lf 810727101253836816)))) (node (node (node (node (lf 1597575) (lf 878307490654584856) (lf 1597575) (lf 1597575)) (node (lf 6641602578041397330052) (lf 92367298560028) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953575601) (lf 6493992581253686394892) (lf 12953575601) (lf 12953575601)) (lf 7047274537)) (node (node (lf 6198790635083801870468) (lf 864790095440904244) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 59926403964941) (lf 8264979101420431556638) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928551661581) (lf 1098979474081218580) (lf 59928551661581) (lf 59928551661581)) (lf 8389566517)) (node (node (lf 26939175837705) (lf 918813493921284112) (lf 26939175837705) (lf 26939175837705)) (node (lf 106114751766697) (lf 7600896326860307644468) (lf 106114751766697) (lf 106114751766697)) (node (lf 1744981) (lf 129756331606096) (lf 1744981) (lf 1744981)) (lf 3375385)) (node (node (lf 1302679) (lf 6862900447727854010392) (lf 1302679) (lf 1302679)) (node (lf 104465551376534) (lf 15973638254) (lf 104465551376534) (lf 104465551376534)) (node (lf 8389369941) (lf 1062950678941237296) (lf 8389369941) (lf 8389369941)) (lf 3391835))) (node (node (node (lf 4630683653) (lf 107213926793244) (lf 4630683653) (lf 4630683653)) (node (lf 57727649128487) (lf 864793387331960860) (lf 57727649128487) (lf 57727649128487)) (node (lf 15369609413) (lf 1062950676525318156) (lf 15369609413) (lf 15369609413)) (lf 1941613)) (node (node (lf 42333143932939) (lf 927848738104918074) (lf 42333143932939) (lf 42333143932939)) (node (lf 130304007577741) (lf 8264916056523206393896) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898132620) (lf 93469628776486) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1693418338862825560)) (node (node (lf 936845489248256136) (lf 7822176171160722800656) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 12148170899) (lf 8265096207105371308084) (lf 12148170899) (lf 12148170899)) (node (lf 679959) (lf 846773497975144484) (lf 679959) (lf 679959)) (lf 3178789)) (node (node (lf 972878684850651272) (lf 7527046284777389129752) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 11585104751532957909018) (lf 8559919828922833928200) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1585320401457348688) (lf 8707800048277673082928) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3441009))) (node (node (node (lf 9597689991) (lf 123158389325852) (lf 9597689991) (lf 9597689991)) (node (lf 101716705222821) (lf 1008919572671741980) (lf 101716705222821) (lf 101716705222821)) (node (lf 13356277897) (lf 7010501416418004992014) (lf 13356277897) (lf 13356277897)) (lf 1957999)) (node (node (lf 112709673787525) (lf 105564056027200) (lf 112709673787525) (lf 112709673787525)) (node (lf 7449485351) (lf 918826691282436136) (lf 7449485351) (lf 7449485351)) (node (lf 936862535504150670) (lf 134151828045866) (lf 936862535504150670) (lf 936862535504150670)) (lf 1711436586065690716)) (node (node (lf 46731190542357) (lf 810727106085814288) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702591025331) (lf 7600977398250670227520) (lf 134702591025331) (lf 134702591025331)) (node (lf 6510288921) (lf 8560054953404329705510) (lf 6510288921) (lf 6510288921)) (lf 3506491)) (node (node (lf 1279072873654419468) (lf 7527136356769936703512) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 106115557187765) (lf 7231862342004387381256) (lf 106115557187765) (lf 106115557187765)) (node (lf 1925315) (lf 134153036562548) (lf 1925315) (lf 1925315)) (lf 3416479))) (node (node (node (lf 84122371432583) (lf 954870334661230632) (lf 84122371432583) (lf 84122371432583)) (node (lf 3020251147) (lf 7527046288075924013086) (lf 3020251147) (lf 3020251147)) (node (lf 1044953874766004360) (lf 8781532962685419290638) (lf 1044953874766004360) (lf 1044953874766004360)) (lf 7047094321)) (node (node (lf 87420906365067) (lf 684626310076760080) (lf 87420906365067) (lf 87420906365067)) (node (lf 3288703017) (lf 7527136367765052981292) (lf 3288703017) (lf 3288703017)) (node (lf 123709085573325) (lf 13960151120) (lf 123709085573325) (lf 123709085573325)) (lf 3514795)) (node (node (lf 954862087250813074) (lf 954842294161932304) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 134702322458773) (lf 1008922873085821012) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810635) (lf 1044938479052324906) (lf 1810635) (lf 1810635)) (lf 3375437)) (node (node (lf 1351843) (lf 810734797835190300) (lf 1351843) (lf 1351843)) (node (lf 12953575611) (lf 8559928838321111941132) (lf 12953575611) (lf 12953575611)) (node (lf 15638241445) (lf 1071971073140834384) (lf 15638241445) (lf 15638241445)) (lf 878307490117713936)))) (node (node (node (node (lf 1335443) (lf 927848735823216664) (lf 1335443) (lf 1335443)) (node (lf 8412526040113556504708) (lf 918828887084204060) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953526449) (lf 8781388846397831544844) (lf 12953526449) (lf 12953526449)) (lf 15638241449)) (node (node (lf 5033517067) (lf 954862087988478004) (lf 5033517067) (lf 5033517067)) (node (lf 59926403915789) (lf 7822284265248361283614) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114947084) (lf 9002866873271107174420) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 68727329169461)) (node (node (lf 10035389090457605734408) (lf 6198817656675055681552) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 105564995944616) (lf 7527136372163099492404) (lf 105564995944616) (lf 105564995944616)) (node (lf 102762974726248130400632852) (lf 134155988795496) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3375389)) (node (node (lf 10330573011789929414664) (lf 8264852997332330070040) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953526441) (lf 1098975073886953520) (lf 12953526441) (lf 12953526441)) (node (lf 8389369885) (lf 882808892869345328) (lf 8389369885) (lf 8389369885)) (lf 3408225))) (node (node (node (lf 11074084997) (lf 102265520603164) (lf 11074084997) (lf 11074084997)) (node (lf 57727112224777) (lf 1008908577555300380) (lf 57727112224777) (lf 57727112224777)) (node (lf 125908377247941) (lf 8781587004781436207116) (lf 125908377247941) (lf 125908377247941)) (lf 8389500973)) (node (node (lf 42333143965709) (lf 954870335869190202) (lf 42333143965709) (lf 42333143965709)) (node (lf 6936768500368374268044) (lf 7600869298665473605672) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100949364644900102929465414) (lf 127554489745446) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 206715971502168)) (node (node (lf 82814444134824463330082835) (lf 7084324422609508073488) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16308986035) (lf 7600923351756606799930) (lf 16308986035) (lf 16308986035)) (node (lf 1777875) (lf 846774597486788644) (lf 1777875) (lf 1777875)) (lf 3326245)) (node (node (lf 3959676955) (lf 6862999526919656341528) (lf 3959676955) (lf 3959676955)) (node (lf 105016045559963) (lf 8781289765007005958152) (lf 105016045559963) (lf 105016045559963)) (node (lf 123709823844560) (lf 8781713125362212110384) (lf 123709823844560) (lf 123709823844560)) (lf 3252619))) (node (node (node (lf 10134610055) (lf 878296495940796446) (lf 10134610055) (lf 10134610055)) (node (lf 128105521160357) (lf 123153624596508) (lf 128105521160357) (lf 128105521160357)) (node (lf 15638077637) (lf 7674611224670521081870) (lf 15638077637) (lf 15638077637)) (lf 16040943823)) (node (node (lf 918813498284261508) (lf 954875282128011340) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4228210727) (lf 6862999537914772619308) (lf 4228210727) (lf 4228210727)) (node (lf 1712209) (lf 107763951239216) (lf 1712209) (lf 1712209)) (lf 1958079)) (node (node (lf 46732801187861) (lf 8264979093723850162192) (lf 46732801187861) (lf 46732801187861)) (node (lf 99517816152213) (lf 7822347334334842257472) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564368537) (lf 8707655927592038826022) (lf 14564368537) (lf 14564368537)) (lf 3408193)) (node (node (lf 10551960982613777399822) (lf 864774699660869656) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 864795044787683500) (lf 6494001586253917896712) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 8929278100447367282850) (lf 1098982775032021054) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3539325))) (node (node (node (lf 10268778631) (lf 837764093187670060) (lf 10268778631) (lf 10268778631)) (node (lf 129205167038635) (lf 774706005648179230) (lf 129205167038635) (lf 129205167038635)) (node (lf 99740291179273090748661770) (lf 93468420816916) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1657385142991847472)) (node (node (lf 113810124972175) (lf 6862873421732043227152) (lf 113810124972175) (lf 113810124972175)) (node (lf 3288670225) (lf 864785694777147436) (lf 3288670225) (lf 3288670225)) (node (lf 123709085573265) (lf 12752224318) (lf 123709085573265) (lf 123709085573265)) (lf 3326217)) (node (node (lf 1677910035) (lf 774702701744455704) (lf 1677910035) (lf 1677910035)) (node (lf 9002857884217955877012) (lf 1062965519932293132) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2056403) (lf 9002866885365735079978) (lf 2056403) (lf 2056403)) (lf 3359055)) (node (node (lf 1351717) (lf 927828389891653660) (lf 1351717) (lf 1351717)) (node (lf 12819325087) (lf 93467883945996) (lf 12819325087) (lf 12819325087)) (node (lf 16443547845) (lf 1099005865044639848) (lf 16443547845) (lf 16443547845)) (lf 954870333050617872))))))
set_option maxRecDepth 524288 in
private def p29028 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x281c38d8f5d0b42298455a8ab90376154434a8ec11dfe052c0af89a3155e063c2b1839d03611c6e5038ab30b162adc2d48f490f3e1e943d087d70f4e1f1c39087650e363c744978f6713463d6c75084110816045c1f481d31ed606ec5304f6d817e074a78eca07156e16a45598f490f421f1c38d87a50f4e1d943cf87d70e421e743f0872b0b163d9c4d18f5b1d4201a4208840b05ea0fa47b58a6103763c740ed4f6b8af63bca7adc17d03023d6c5304f6988023ba27b3ca0715662adc2d48f49031e3d6c5308f658f4a1e9c3b28f6387de102a7b0c0911c713d7e71a87c280ef020c03b80229dab1b1476a4f5d832e3d6e2bd8f59880a079a75fc5a90aaa164475f47558fae1d527abc7c30d753d56721892f15660c9c18a8cd88ecf1da43b347858f761e127a9c1570d2a3b1a7a8c31508213d3e0ab81a09e9b02fc6074f4b8d2e1aea7a4c5550b2616d2729ce5307a13d1e0b785289e8b03fc7124f438a2616227a0c15503a13cfe2fb82189e7b0fe479d805703d53cee1fc8ef51d4a07040114e1b87ea386a771c5931dc53c163ae87650fc21e9c39587a51e0a0772746c50f1d193ce677181810f52077439ac7690e693cde2d185050b7d3cd61ff8e1a9e67164c2ab8ee31e630684797c7a11e5b1f1c38d4eb19d620772795c7d70faa1b5a794c75d0eca1f843d3872b0f4a07742b585b49def16a40df85b30f3a1f840c083f11ded3be677c872a9e4f13343314f258d921b1c2ef4eeb808605cc00c80e48e671ccc775840c9e471b2c20186e09e4303fc26b4f1f8a1e14a2292c4350a493ade3b28eb703bd3c7607481d3016204c278dc30508213c6628785249e2f1e9c3d24f15837a0742789c1d11e233ad438c4eab8376060475581dc9e1f387c0d04f0d83023b6a785c195089a152a784c30308193c1e32b867e9e0b14cc2da4f038b5a3c061f881dc9dff055c760c50b1d813bf619a83ca9df71b1436a4ef98fc21e7277bc72b03b93bd61fc8ef3832e079a778c327062a336a777c1c301ee0792763c5530a163b1a776c40b0f4a3bae3d387649dd30cd41c84ee7821e073a765c15f1d953b961ff81971c353b4e76987269dc7155c2da4ee1860a103276fc44908e93b763eb87d49db716b41f681bf03b93b663ec878f0a3d3b5e3cf8e189dab1e44769c7a70fba1b52768c6511d9f02fc31e8c0e9d9b38b470c478f8f8e1e3a765c5991d93142c2a7851f1c6e3862763c51f03423b163c687d70e313b0e3c687d70e593b0628f878f0f8e1c8c0e84ebf8daa16d4716ce2d0fa93af60c781b09d770cd41f34eb981da047275bc7a70e653ad63eb87209d671e943d387ca9d63102c757c72b0fc21d72756c18f07213aae0e88ea98e561f8438f4ea78316386a752c1c303cd081601c82049d47169421a85269d4315640d24e9f890e388a74ec0a51ca11d0603987410f9e1be2308c6110a953a2e0fc854b0c223a2a74dc5d50bb2051c1a14e998f4e1c7274bc5ff0a461ab274ac5f10c413a4e2f9862081cf048c06e40e381c600240734e8f83fa3a3a748c5ff0d4d094e30582531cd5017e081805f0a953a3e0a283631cad3a362d085289d1701941154e8981560a12743c60908dd1dc63cd87709d0b17c43d74e839cd21cda252c4a5095e1622143c2a3050d3a0622680229cff108c28c84308223026c08880c49cfb15742a54e7b8c4a193273cc1c9038e008a380c7d10e011b9e37380049cef071c1e746e98dd2001273ac5fd0c99110e21384ad088539ce21185eb0a3210ca738c55d0a5139be388874b8f9e1d2a736c42708850ae60fb80450572085a735c061045539a63e787409ccf07dc026860304391ebe30386208deb170437a87ae9ccb192c731c6270c521622114c5df004608a40118e6183320e5272fc6870d4d396e12381f71cbe086c2e185c51cb5397e00380090456173414247158c560a12196c13d06591bc60b086f10e2939762d284b09cb708ac00882848977150c1ca44b5897615dc25a4e598e061db63df876c9caf1a1c1a14e5583ee0134301821a8e731efc39c45e98bd200d41034e538156394631882848cab16842ad85be8ca319442e286549c9f1c14084c7e10e55041e083801102111aae34383610d5539366a2834d1935392e05785889c931a1c2f986a49c8f02ac31582889c8b103c3e287c70ec1390e2b085070b7d3906287855b0a952f6611b822f17b1118e27b848109ad115623184550a9538fe31886629b2b365433b86751bc136566ca86711b2d38f636786cd0bbd18be70e81ed08ef070c011447188ee1504238462d8c5e18b42c44e3b8aca06ca71cc565036938de3cf8e358fae1e32719c1cf0f1e1f1c3914e318b26073c2d98e2f8e4238b63eb879e9c5711ec24d4e29995a095c66f478797f6095c60046f78dee1e1a26dc6df09b5389e1d4816f03653896224848109ea135a26dc4fb0892136a711c44909f6135a710c63105111a262e785d50d12198c3704e1f8e561f8438b43cd837a0eda0dbc6350b1106b60db854303590f2e1e68587079538760c881c103d9386e0e281e69bf719ac3338dfa9c3316a42a7858d0b69385e0f381c102e538562c784ef0935384e2d484f30aae16e22d8c5570b61029e05180a70b11306e2ec85c50092087a5ebc1ef04092ed65eb803100562ed25ebcc1b004e2f5a708c04301bd) (q (ReplayFast.packedGroup 6 0x1c3a09fc7e1027d1d4e3f087528e931f843a4475b8eb61dca37ec79b0df91c4e3d887128b831f3c2e0447f8f9e11fa373c7cf0dcd17063d585c08eeb1eb42e045738f3215ca387c7950ae51c363cb857288ff1dd423f413f8e1a04fa379c70f027d001637980048ddb1bb400246eb8dd60012111c60503e307c411141dd8b5a077280fc5570b6716a42d945258aba1694292501d8316079a7f0c5651fc139ce01b8e729d1307ec7444e6b83f239aa74ec1fb1d39391e0fd8e468d5718043554e5783fa395a80dc60f1c7d38860fd8e20843f07dc10f421d83ee0872345c5130d15052628a8148843307dc10c421b83ee086a10bc1f7042d0a060fd8280845707e4115452d8a1e14b2293c50f0a4d14ae287852a891310ac244501981463842144c1fb05110a0e0fd8282850b07ec142434383fa0d0a80bc5611ff540561ff8f7e84a707e41294e5b8542396a225c44b0a95404e22484fd08e93f562738fd51f7916c62ab85a9034a3cbc2d85011890212da807c03b012d40362f986a50b9e18827e4c15b1f91402e224854aa0130d346a050078eaa1cb2802c3ff032e0e42801c479016212da76cc69f1db14006189867e9fff167c78a4ff58d3e3fd27fec7dd0efb1e9c3be4ed98a16167c76c4ff98f221f7276cc6d502be3b62771c5a91dc53fde7fc89b50a522bfc372861b1ffa2bec2d085290caa390c280893f064e0c4c7fb4ffd8ab21a5438d80fb9ebe1afa07bc0f701f6008a38dc5590b3e1c6a7fccff90ac61b927fcc5290dca3fe449f832706263fdc7fdc5a30a0216fa7fcc6e51e6e141c18f81369fef24fc57f8af70ca2038c31e80bf18693fd62cf8fc08b6b16a42da4ff38d8a3afa0cecf1303393fc62d184f709613fbe1ce816f1ce13fb62d6818103b93fae2cc81571e293cfe0fb8f3e9fd3186c3954fe782963c7a7f2c5330e5513e627c84b08e531da43944fe38b32055c0ce8f111e291c763d3871d03393f860c58fdf812206ba7eeceb30d793f6e3918f2d0339302e05f8c0a9fb314542a54fd7880a1b82790c44909fa3c827eac0ff15f13f4e058849e9fa3035c011451d8a1614727e7c61b06220fbc3954fcd82aa3e867d084109f9705542cc8fc98d363b1a7bcc5ad1ef11cae2d6840f0eba1d843f087c70e561f140ee853d0d793f1e75a875e9f8b1ecc33f4fc38efe1c12780c59d1e011ede34087c50f8e1eda760c5991d813f060af8ec09f7f057c0e84fbd89da139c57b8e2515f13eee1a581d09f731d34377c0050f361bba7a3c4011e8d3ede2c981bb1e7316b479c4fb5839239460fd8e509f6706040d04fb1839212142c44faf80de06927d6c50b0296147a7d5c18f0a953ea60c781ae826f15940488139026e02840728047008611bc7d3c549035d3e5e7cb87c88f231e9c3c8470b8ed21c2a7d2c06302091dfe3f0877e8e2b00ec06e41a783f61c520cec1a70a6606727d1c5710ad207427d0c1a11f3f3cb43b04f9d8a1615440af869b0b32147a292c50f0a493e6e05f84e502353a8e2878ea29f331d9c2084f978cfe1ee63dd87b89f2b16a47a483110f4b1e943d3876508213d1e19a8f469ca7394c7914ea788063a9a7c9c75d081d3d3e2a98f4e82cb062c0f281b5036203dc0b280769f230bf42084f8f82ae07427c6c1811f170fbc758c5ad1d613d1e1ce8eac94c3143c7a347d594c21f527c4c3ed0302102c7578eda9d6f16b418180eb1d6e10327c3c40b10ea3e1676e875e9f07167c0aa8f411e220682729c6cb080207147298f7e9f033d7c35d471b8a16055c38d416982e205a40114f7f832e3df60e281ec9ecf1a5c75f4f5b837a3d027aac54907213c0605f81ce957312042c44ab787d63bb255ac381070a0dfa558c7d50fae3d5a557c15f0b321a6c7604a618fae1f0a390c321084114a629486e30e41281e39387a70fb9268e2cc815703023b1a43ac6c50f1b1a5c36a4721940e14a455b85550b52164c2da879d0f3e1f843eb872b0e421f543c68ab1037a21d45308ab90d8a1b540e886970d2a052c5578ab5073239c44d181811e0139c60c78ab38abe06c243ac1bd0a5215542d485930b6a1e7c3eb87d50e420fe477a8f6b0b022ae436286d503a21a3434a814b1ce22ad23c6c529156e15542d485930b6a1e7c3eb878d0e4221d47728a6103762ae455989a31e822abc1cc833507e61b2c3708391071e183c0cc822a9de315e42bd83ce95673b9453081bb0a520fcc0c783a11ede06c42af8391156a0cd42858695155e057c28f492f8a161c6e34a851e8a531c6c5598a071ece3d6c4d18ab91de229840dd8f77156a143c2ad8e43125e0c9c7aa8315075a336c1b483670a513dde2cf85590d2a3bfa778cab3032e3cd47bb83e31de224ba7bcc73303b93d6e7b38a07031e158c7ad8a6103762ae42cf8f790e363d9c721892f15660f9c7784f7b899a041a7adcf670ac6063c5038ab31e6a2ac40de8ab90b3e3d6c5578f79873a06c40a5816f156a154434a8ec09eb7167c34b8efb0faa1f5c3af8f5a9eef3d9c38d8e429ecf281c5598ab70b523d243ce87a50fc21e9c39587651ece268c7ad8a61037606041f781dc9eb7065c7ad4f758b523d247b9c7a50f4e1d947a84f67940e2acc55b8f6714c23dc62d48f651e913dbe0a581d09ecf281c55985a91e921e943d38765031e3d6e79a8ab11e3b0fac205471b8b16) (ReplayFast.packedGroup 6 0x43a468550f38d3616547c050f18d36255a877c6bb1d6616ca876c5590ef23cb435e853d034143ae0048284a1d333b41a48ca8834f0aac0d350e780860b22872c3170591438e13f85dea1c31a6c34b89ee95632ac443a50df837a167c0e950dd89e616da86dc5550f4d43662c987951c5e41a286bc095074643560c78e38a15b42b423650d39e26067a76bce371f3905ee75a8ed682ef05ec0058176a1a301a413850cf89de02fc3d350cd82ae1efa865c6950d753b9e7948edd0e593b160c081bb0aa6055c2cc8ec50a3e1e2c3c981090e523b9c0ed50c99dba1b52863c1550f7d431605f80b3085e430e3ad8004a183011406e50bf811a09c285ec0ab004542ee37a806b000942e631c86ee8d9f0fe41eb86cea16f055c7ab50b59c321e7c71a871a9f6b0cd4365908f07963ed43704e758c5639d2859c60b033208aa858cfff215f38bc77150ad808239b2855c42b0b1142a607a81da823b1ea4385811ca14f16342d950a5860e03ac08e50a38d3e3bea850c6130cfd427e30d831300de091284ec635015e0a1284dc1bf21330fc40ef5097808a087a84ac081011a008a30ec61d0c3e177a3bac7750ee210ba849c61f086e11b2847c335211b1b2c1e74ff780de41c43e58e99034926d607689b509852bfe07681da95f706fc1f88fec95ef18f450f473f8eb61cfa49fc6610cbe177a356c6ad15f624fc0b78aff07ce422457b8e5f8c7a2b863288d06943b06ec0ee493f8dca2bec570908d143a2bfc1f38af70b42390c49f80e30ca202fc31e8c3a95c32bec37285a10d5a158c2938f1f0bfe1104846821f07ce2b846418ca9068e397c6764afb95fe422457b8afb211e052c7fb8ae10aa21a7c2ca851f0f1e1f6431e86d89fef28747fb86ad07521ab43728563012a29d2848c7d30da1423e57d908d15c228741f3815f190542363568a1d1fee0ea404a81aca1171b143875089a02e1b92843c69f02be3272842c71f02121dfc575caeb03b5420e07581dea103173c3534759876e1d643ef507fa0d241f671785b48d0b1a14353507b8142037283cc6cb0dc141de22484d4a0eb14a4839c095074606b2838c61b0d7d408e3469022a0df1e7c836ceb51dba408a835c56d093d41a60dd81d0a05b40b428f5067811e06b279ec63709713cc619f868a9da3180c7364e4986f239241c04eab8f0a1e8a57ec18b03692bae29d84c081f703ec28f4a75831e06d24dac56f03b5193e312864e8d5b1ab480b8ed08d5b1ab449f8afd09e62bfc76889b5143a2bf4755879f1dba3cf457d855d0a4a1a347518f2902962bac798818114e93b4657f86ad127e287457b80e31da14196183867c9e7b2bfc50e89b502ae2bf42ab86ad127e13cc79e449b885a126a7c0cf810a3d418e7fc86d094eb3b9453a4ec59d8a147a830c49f0ada1b4282fc59702b61a7c28f505d832e10141c8505b885a052c2935059816212e282bc49f20ab1dec3925053802605ca828c7850e613eb63468faca09f0684826c53d0d75412e3098472a093010401d84b4a08f15bc24d44838906177a822c3390d15410e0469041887a11ba367c1c5066a40541e783cb0d9e3a2281fc01902e540f62e786a4a0771dfc26250398156394281bc63b0da13f9e3468fe689a318b42688488a06b112426b4fbd890a12ca718c5f90c992be624185888d5b2bfc7de86ad09be195457d903515ee38c44da865109c618f457c856101261124809846f0c3e287473681570096321a3ebc1990fad3a7e07c8e9ea06b405c7de5033830206ec0ed4fd58b1a1a5470c8e370a353ef64da8afd0aae1ab47de8fd501d229d40c08a1d2063164c2da81bb0f3a04240ed502f9d52076a816ce350f3e16d2815c79f0b651ab635685070dc940a637b87bc9e6326d42ab8f30a04f3cb40d050258322008a811cfa30da9408631e867ca03f1f6436a4fc19ebe146a7a4c48109a91ab67a486e50caa33dc6428afb15fe1a5468c836f0d531ab42e386a89eaf154c34a85970a3e3b1c71a853d1ead3d26372865515f626d40ab8a1c9e8315bc2604f3d8b1a1a542d98e370a3d1bbe37787749e77157478f4f338c2611c2794c59f1df53b16762819e9cc308947304f058c7a19e277fc04d0c06087a77bc79d0b7112fe23d84be9d933ad43cb4eab8b26407a374c335071d053e31b84b6805300a40a780730dd21bea718cff71439389e01e80410a4d01760cc805d0a952f660a5852a8fc3012429547d78326008a3e8c4e30c7a126425f877f0eed1f3e2cc8fc08f8f065c79d47c5832e3cf23dfc5a91e651eee2d48f288f6316b475547ad8b323bfa3d5c5a91e091e9e2d48e308f37155c77b47998b1a3b223cbc59f1e8108162f782048f2b16a47a4428783f60a1a196c23517b107d60fa832c8bd307bc2f447698abe389a0efc5ad03bd16e62d485b8866307d4198432f83ea0cba199c1f5066509ee0f9827a885f108c2174431884610c2219c4230865080e0f78202840f07bc10344c18b56130228fc50b0a3d146e285851a8b6f16a42db41db8b5a076a0f0c5ad03c1131e2d584c6898b16ac26244bf8b5612fa261c5ab09851d663b487588ae71e9c2b947278f4e1c9a375c7bf0dd51ba63e886e88ef71eec3bd47098f761c223a2c7bb0e891d0e3e387428ef31f1c3e247518f8e1d42386c7d70e191bce3eb86f28ee71f5c3bc470f8fc2))) (q (q (ReplayFast.packedGroup 6 0x152a8fec6410cf93f0606780d5004536262a88fc09a6b34d48fe829b051a36228fecdc1052a35c229fc53f0a8e06c28fdc1fd03f20e4a648cd9f1b5214646484fa78a823e9a8fcc44d00cd47de23a846f0bea39b28fac50b0b2a1c328f9c85110a6008a8ccc18f23311ae635c85310d7d47c634d85510622186c7cb90709f833f0435f508b837e422a8f7c18f011e0e8c0da4be38aa22f8a81ac4fd206947b61868408a3d7158427d85bea1e715640ad90f2a3d315042df517589fe16fc2a0854309ae16140f2516da2da45d28f3c59b221d3db62ce8f6c9f5f15647d751e58ab241c275bc3ef1d6d47261d291c8a30b17cc3d742038bca080a87fc4012309423e14690fea08715748214fd58a9e3f52834c401211d1bce2c990688a1b1434379413f8a1a04fa23fc42508fd039605280e4a3c702ac1404f59832e3d6282fc55320bd08160f782049c37062c70d47ad8ab61eb287dc37721f5478619483bb04e60b141ac82c29ea7167c7a9518b8742063c8c54eef8aa23bba83fc15f20fd471e39981de9db71ee43404e7d866a084410791c68a6f143c73e44d1821216b43628edb037e14dc38740ad8b1202b42684769831e02543b447d188f6166c3e851bfa37e0e028e7c4ef0942473c8534eef9fea15c476c4077831606d47778076a0ff16342a7907ea0c7109c21485d10b92157483148839106223c32088e6a3bb477445186951159477e2e885c90c41477634d869711e5220e31e863f11053fc6213842b1fe1476e2ad85a11e314766213842b0b46141425851d7884e10a42e885c90ac2141c831c46d08de024c3104d5d8a063572695c4270bb617242af85271e3205bc3534beb9ff21b4a5f1c69520c50cb65e98beb065a34ac11d8be2a3ab109c214856508e5474e89e82c0a3a314442148faaa39f1dec3d14d5d884e10a4048856508dd2fae5e98beb1a7208c46ae51cd832e0e528e5c3fb1d594726104831704e10a1e0528286a38f0e3c11282271cf238f41e7448787b608241bd40f981f2121c26b50638b2e418c28f502189e240823d6c5a10a4d0ed605e80bf14ed0ece1da857107651b662a987ac8da71b4c2b486d8a38b18fc33e51c38ad215c479c51c1870217e48dfc3790d0e1a92221c0470bf6110a8decad10d2a2b4a8ddc069023d069e05281a6a2e701148b951b9814a0a028dbc5f7236b011410d51b387360c7a199c683066546ae01891aaa36306fc7f651af8dfa1cf28d6c031013646ae0628206a3531a0c8d3c13d0661469602d822a8e730e9421040c58e7203128d1c25100b64686307822aa33f01540f8519d821a041a8cdc10d01bd46661ce81b48c8f191c2ef5197815638828cac1bb0b26073a8c9c5550b71429e2a790a69c13183c7354d7f9afe36bc6b882e71b85327e0af8c9e9aff464c70482d11afd464e16682db1b15031e019842f1cb2031a8c8c06500c2135a793c6250c1e3c9a8c7c03117ad46362b18f36a317158c0d8514d807604848a651898c4a192a8c3c1430152008a8c2c3db211d460e0cb83f903d546062c98eed0b6945fe6188d37053e369289ec283051202941644d1d9a42339c3398d1c81cb0a9c02280e497bf15545ef85b89a531ee43d14bdfa27a1e8a5e9cbd3047a08dc1208bce97a72f4c11f823317bd2f4e6948bd2997f2f3465f8231195d45f60d58176a2d745f48b58c29052a30628b5c29722d545f661d8d47052635e2101c233040545ee091812d09ad45e6003801302e945de00e800f01c945d649e8a1b017e2bb28b9c5fd043535de6f383b11aed45c638587a8a2df180410c516da2da030c05e895aa2db244c0608a38a2d70a7c697502b9c5e074a6a9ceb5205534d669a8d53052234f28b4c631050501f6044807d004534a611c8d289fbb155430d8fdd0b6942be8578f5aa2cf00640bc5165814e065406e51638aa22aba8b0c0ff0cc5457e2fe821883af010c0bc41cd839a15ac0eb515d8d2e27528adc04b0045456626185670b65455e0a58476a2ab163c2d9515387fa03da8a8c58f09da16ca8a7c047229b028406f514b8836452620f8cdaa28f029406f5145809214b28a1c049009a149a8a0cfdd0b6544fe2e28662a27b1ee433e513ba27618fc31e8ae2a2772cbc3208ae8912707f40fd83cb112506862ac81a0a27317e435351339e3244cc78f51378b4a14b289acf1f1e320514899c04b02e53a8e28484778aba3a8a0cac043008e149a07bc19101ee06440f581e9032a11da898c6510c7e348a897c0a1020944b62ab85b4a19b0604866512b88a203f426b5129812611ba893cced19060d1c6544191838206440f351258d3e1e62816c58d2059448e39f842ea2431aec3ea86d8a23f060486350c58176431288ec1551905446e2668508a233138488bc47b098544560758307023540960ca9024a227391c15f51118c7a1b5a887c63d0d8a1b5a64fc69f193d443634b8ff2a21715cc3ee51098d921b8239cc7390e053b562a985970d3e3b5482f51078c8a1b5a882c2bf1c8e0b22558c6971561440e34b8695166d43f687e9105220635b2882c28d053230a2881c293186143f669b90fd1a5d4406146829b1af143fe14a8da4a1fb0a3c60c50fb809243e6300821ea1ef024c23844678aaa119a787c1811e1e3fb287ac04b1cd9119e2a8855913d9116623384590a951826304854aa1d3) (ReplayFast.packedGroup 6 0x4a3634b928d2592102a7c1c1bb030215647c152c98ec214cc96451a787de3c2237bc495234e1bda975c59d017e0c540e98fc708214a6e0dd855b08163ac43af87610a7a3ad43bc86bb253607428d3d1a702654b460dd8eb6a34f100483c86570caa137c2d08e4309f60fbc2ce81bb08163ac43ae875f0a761dfc75a84bf03a602fc4b946f7826619542d0840120f2195c26f8e4309f6247452c831501da104488b86f70ec9415e0df83ed0d8a0ece0ef840d059e0ee2099d057076604cc354840707c2469c96852e9a43e254a968cb1923e34b9c3af8edd23cd469e34b8d0aa0af04cc1d98b5316720fb40df840707c229742ce92e925aa33fc67883838ebe0e0c75a8fbb19d9196e1f08d0a876704cc354840707c20ecc32cc6951a150ece099840707c216543549057146a2c7468586910d320fb467f81bb114e22ac36f8d09060a196c32c840d238e1bd43ae875f05d21d3c3a98eb50766469c78a50578aa21a6c9688459148104ce9778132892b101c37244598aa21a6c978413388b204cc24a8a31138a3f3e0dd8f8c9a3302fc82b8f6c892b11640998d1913de2ce452e818102aa06ec2ce81a19e260682099c45902ee04cc34a86a925d504ce2ca8407092a28d459d89c902ae06ec0c081a119021c5c38c83ad02123ad40ed8f01039e03a44ab80b10a0e024c09944958aa23f2434d92f1131d116624a84591f9e435c560840120f218f430d83110cae488433d4fcf892a3466354869725d5125622c8a5d0376167486b8adb080241e432b861b062210443af87631d6a1ee40e9867b092a19fa22cc4590d2a1aa42038d0b07ce18f469182b517330c1467444598aa21aa422c869b146a06ec86b8fcf158911665cc8565031e435c8f88ac52016186c59a8d1f09c6116468c51f1973215449788a17080241e4805865714b2138c8f852f183761f3a977c40725db16bc37252eb88020fbc68a52e996a64b9e1f6840aa5c30c4430d92e0898311ec2605277875249da972c20905914b8e1048270a5c31edc35f52cba596162296bd2d722062cea91dc47924754b7e2009078a5bb063c1ce853708ae38ea96dc18f074606ca962c0e925894b661d19066a20f166c88352d7868a440c34d8b76a5ab06fc1f692d125a714cc75852d187da06fc2058eb125921d828fec30d23f93f4e16082bf0c6e3f4a967c61b0d71391672286baa59b3e1420552cb8d96392c1e884898c6a1222715c4e51c554a8e18a92a2a5931de4826521587da4852963c7b52041130627284c0a58b0bd409852c3870e152a960c63d0c82252295fc5c30cc54af62ad8e8ca577158422484fb08dd4ae60c0920e9d0310a474052b5866a4ad2830c7731dba418295bc42d09394ad61cd837ca5670e6c73052b182961eb2957c32319c948869108410a15b13ec2248561215a3b7a956c5fb0be211b2955c26507594aa60848afaa54f1c0437d4041885a01046c492a58c263b7a951d20d24110f7e1ef8ae0a54313c40608641093d4a7e727811aa25713fc895529d86d233ea94dc14b0d1a3a3294cc42d0d1a476a94bc3110c363f9294ac68d23c9486e90d840aa5271a5436a529188163ac4795c75f0ae23caa033c06700454a3e0cc9270a41f0c0c907528d8b36487207ec4e301ea485a033c7d7044a01e407e845100cd14d623d877f0e1e14d425f528b8b96177435352898272133409850818b8642023acc7591df54a1e2e485db0d4d4a16023852ca507176c352525f8b86497a2e9c5cb0ba618827c0c5511f014a061528650a4ff015c0814ed1809a3b4293ec5c50b9a188293dc36b24f3012410e51138412444c935527784120e0293ac61b19f137960a283429bc737946cd86731bc549ce0578288a4e3113429b526f8c3a09c2250c1fd067a08a224ec49d0ace1282340c3130c361a0276dcedb0fb549b61fb8420a4d7082487252698f864792933c145079d49962a8892e8c5317ec314864aa4c717f410e52618c56192a92fc5cd0c9549762a18390a4b717142ea86a6a49f493c89c51b58b8a175435242af8c020abc8da5259871e0e540c98342a4af011c73650918d8a422c8485255856e1942929c687247149462fc85fb0a59493e2e385d50c9549361838cd8a49713c468b524987f61082845c5ad2115491e34b923e8e3b1c743e5524584fa0f42921c4490a6d49067168efa85f303ac17c811aa47f15542da87a10ef23cb4827523d83b648ee07484dca3eb1d4c13a83ba81f3112407c448d9dba38d42cd85510d2a146c24691f4a473180435352378bf248d68c491090c95392e3658e4b07a148ce32286d2891b123436852318bf2474a917c1f706f148b613a83b8842308441c0522b8b1e44b2914cfb31e5e44b2913d209244b1f5435c5223860a0fac32e84090cfe48863dc8762a43f06fc75b521d88163ac43af85711dba1e3290dcf850da543ce32e9217205219f27e4d0f30a7a3f2290cc4f10cba485c8149020a42f197488b52158b36443c909cf8508194846003800902053b7e2b084fb1dbd483e07583ef0e6607827f2c1bf07da3f94905520d9f0a1042905c1bf07da3de2835c6d70ad315a48354fc98b2a3f22904c697240f18f4369520587da06048d88e1f1d41480e2ac86bca40306fc1f691c69bd337a434b8695164537a6593869b16cd372e6f48d790762372a8ffc4290a22)) (q (ReplayFast.packedGroup 6 0x165c2b191991d7a052c932878f0fb23bec760901714713b062cb869524ca1e3c3ec8efb0aa218f486b809114164b844894eb992da1d341d981331fde28f475c921f12313ae68c691f1149d25b63a681bb0766158c099896d1d82158c2d185bf09ee137c8c68fef23323af4034814b20521c9475a87090ebe4b9c4ae8b4d062a3ae24b6c1bb0766158c099896d1d83154434a8ec092db0ecc2b181331fde3af40a590290e521f7c97481bb221e2d2490f896ca5d302448cc510f8b3e443c835895ca5c313c497052d383763b0676092c582963af61ce8ebca53b483c48c474d87663d1c09946f18de21d321d9d01707654a6e32e8f96a5230e6c7b4521b9d323a827cfcf9f082147a605e81d29cdf195c96f46bf8c7e1b4a1d9c6bf0766261c7c481811cde390c8f44e6f947204cc19a84010af63bc487f8e6f0c7e287a8f4d20f122d39be09983db0ca233ec1a881f48d7f1afc677c63d0302166c1f79290990f01840814ae18c3634120fac3450ca22b846778cfb06d20d941b38cb1190e348c01a813d03ea1a547378162a09b065406f404f887a389c0ca9143009d1afe1d986bf1d1b47c44c146bf876618f409986bf2436262a35fc63d0caa137c94d92990ebe1044188839b12f90ece0dd8f8d0d7e3a344f18695076641344e643b383760fb43628f290fa61f7c08487530ece0eca826c6bf1d1a278c34a81bb026647a472191eb120641344f051e988020cd42bd8ef121fe26dc328863f253a348a835c63d0b3e02fc27881d3134f1c94394877b0fbe41aa35fcfcf0b3e06ec09986bf25d64ba496288fe8d7f3a342cf863d25a64ba44e886950aa21b4c89087d30fba1f643ef853d02121c9c3bc876723d21afc049861b134d4ba69738f85221d486e34a83ef24354b4e09992c588020fbc96252c987de03d418291c69d1b4b240dd8f8d0caa16842ad81bb0a0e240c18a84110ebe3ad4814814b23d63a344f0868d20994b1667f83db25894b3619a9069079607ec73c52c987de195426f863d25323b863af8ee0a58b194431e8d10a5473ecc7889028a53733c41ed86510c7a33ea90ec5551d6140a60dd9028a42b165c93251e98376074c0ed841101624b1286cc43508e134963ec8779259d1ad62cb8efa826704cc24a445981b204e2099c4590d6a04cc80b8b2e8d6b1ad424a4d15829643623d5c7ab1dc11ad609984590d6a0fbc90a921d1a2a1a5458c8f89138a46349744d158266116435a83ef242a1aa490e8d150dbe3494182865d23d22cc458b8597251b1b1490986d4a3d3168c27b91e91e91487658a8b2b0d8a165c34a92cd0da9485632a813308b21ad41f79017162a06fc90f8305129e471c27f80f516511ad635a8494a34f157c8f750ef89ee16fa35ac3ef08b204cc20090ef0d2a405c35a4d0f8ac616fa35ac68d16560c1432a855b1d1a476c0a5845f1a1e1ad430d8cf3081e2af43b083a31e5a3ecc4e150ef880241e41f7845902663454354908124b6195433184f709fe133497f894ea0af10fc8ed504d862a03b4208875d0ec204243bc84d103b5116622c84948d0b1aa42c185790d0a10fc2fc84b0a053167c0e84f998ada159c3c64eb18b2216d25b6c5910aaa43ba22cc1330dee116480b8b4b16da4b54346869b16e2063c32a91db08a639025b6cb4b1f12279a22cd0171d621bdc09984590ac6143c32a84df0a0e13ec4b88b6d062a03b4200818f21ae41e42a58ad70cae111430d8f978cfe40a42624eb1a02e1bdc09989e71d6211665b8845914a53ac60c086550a0e483c4b846f787de1bda5c6d2cf06221f367cc87cc92a3056c7ab46f78d2e102c3b0877909a248742b58eb089a314cc82644c9861a4712247d2c91d610f7e0c790790992152a1c1d2cf0622186c7cb41338dee0e0c0998b1d037e4a3475b895682670e0c2cd813307be28cc2aa85b50f3a1ea408487530ece415c1c1929b07bf04cc2cd928d07061bdc20385ad0376469c1f08b8d0d8a123c90f895482674a341c186f7026624445148315242904ce37b840707c204cc32a84df251a0e0c1ef92e70376166c3ae875f09a23ad44a8929887bf122c203894b017e18f418a8c0507be341c15b8cdaa5371bdc514448f8aaa16d43ce879f1d6a3b7424781d2a51b101c96986e4a34f1bdc2cd8383163615547b285b4891f166c387848f0dad0e0e37b930125360e0c9468a5f0aaa163c2da87a90ece4b9c8d3896087070e0c94dd3010dee4a6c951891d2607487c52052a38d2e4b549518912a53704cc98086f703761674946929b25d62582980c6f725a64c049468a5f0aaa163c2da87a90ece4b9c5205301a5a60e0e37b84070b3a0f849468f7107053a462938e911e3d0e0e67881bb16aa0fb496a840b070633fa969d2f502654a6e1f692d325354bf631e8d06a5e719140608569220d254624781d28def1254979895102664bf437b52ff81d6313a97ec63d0caa137c97a8911062a4a643af83ef08194a663b98edd25f64a643694951a5e61bdc09984950376166c32a855b09be25443468e8d23b6052c21681d10e4a1ca43bd87df0c7a4bee2cd86d70ada126297cca0703a54bde3dc87da92a3195426f81bb0b364bd427d863d25d61b4c4a887dd08f61c9c3be849903a210b495852f58a0e1952842c0ed08f642140e952f38dee4a361f7928ca5e34204977d25b0cc5) (ReplayFast.packedGroup 6 0x3bc2618fc31f35050e0a18172a40b025476f5181880e00a28bac3eb2301135e07f91750aee15ec26b854903c913a61d08f60891b13a4398879d269612327f6c18b03d53bde66c87cf883a33c20b2c1bd0f9d01de0b281c100ed04661f681bf0aaa48147f6920b0212046477b53518d2a3fca3e2c18f074238e404587c4a69f164c2da523d83320e428acc1570f611e160be854924791cc63bf81091369159e39891590f0a14bc262448d8b6e16e42b3848ca4e716442db4015802a006c08152178b224cca314c4e3242d128e25186288c6b18d49394e7d83ee39f28b2c50f22c93fde2ac8ff6a09f156482741f583ea12ca920c59124823ac29a6c5912669321e0558c86891b14cc246534b8ad616da246c0ed091a130a864d0c90ebd498e1629263057d306614e8c18887f43e421f821ea69310ac21384b889430cfc250534181ea4d02108c3a504213d062ab840c83c31dfc08480ed03c2077c29d8f40a68f06040f0534582124262996c3a9265903e627e80f8a68715547d9534187de078299fc39b04e14cf62c888749e0f186c1898f06a67742644ab50ab8a2242aa905c18124154ce68398e54a66f13cc2dc51bb816246ea917c1fd245d4cd671686d68edf1c4c3b753338d8a4cc631f86d6a65f0c2c208532d812a38ea575c77f021215c42b68aeaa6571104293532988ee4c9e7478524936b03b44da532581d619744dac9b50a76131279cc3f11e7142660df9098a647120427a90769e87177c71e8f42a64311ec0768aeaa2b31cc408487850f3a456284cc0eb213141f62c9907d23294b861d492e09daf3b5c70c46098c121882759ceb3259d4c7e75a86f2a63b02442b29198a637055c28f4fcb83023f2a98cc6570dc14c5e1f88fb6a62b003400f817288b3024c18c8458a62743b43d05311888214b2987c58d02b61a6c91f52cd8bf639b2934c2951991489e8768760a3f30a7c672509182963c527f4c5331fd11e9e0a587a6a11315940b6804e9ea714540a1814520163d4a7b2cf6f1e3d3d7e0fe81f9072d3c3e694867e9e071a3495e4e23844a47e223ec1fd03f60f2a22cc50308b103ee0dd8f8a808306047b2912d0ad63e2a014c041026611f45b3802913be1b948c68b5d0b2a063c5b385510122159486b9199035e2b4c6f4814b0c3603ea020d0890081383e0a58ffe808300a409986e508fa01044eb8b590d2a158c0488a4323de46645678f03163d24be70792ce80831b94020847d0266388c2a886950ac647bc0c7859b1c86141c04885750af215ec8cc81af2016052c4978e350f1e1f0c3ec86b90c2611c40258179028a3c3c7948f530c362b1a7a9c40120f20e5c80d83d49e1f186c5064f039f3a3d7c9674e238dca01042b191ef08fa04cc568861b012246646f492271645383e3e188439dba4822020c47d005204cc4c289db0082270442188479ff23e72020c6e508fa04cc01489db0d2a390c2bd85790a0e18f42858815102e166c02089d909c611ec84889cb08020cd483490ff20f20f54328901b1c1e0da41c740419c8615d4283856108923a7c80587d7010e0104237484393ae48244e047178bf617e478c4029826600a49768b69202e1c5a3c4c1bb0ab21cd61f88f0e8e2f00a409992ed16d22d74525873516ce06ec0c08f4f0e2e04243bf8e4303b615dc0748e2301fa2d8a39ac13300524bb45b48b5d149606ec0c0865509fe2d8c07e80f5091b1e2439a81da80531b9480b802903023d4c246471988024b32246c0290dca06040998f83091a11f45ac8b230e321ab4721857b21fd1c660dd930f221e137c271871f16be04242248e4303b615dc07484d68b5b0d9c1b48f1e891b167c0dd818125ea2d645a0863d0d8a1b5c3e981091e0507d62fd864c80531b9480b813314861b94099847d148e3f24515863d005228dc721857b21fe0cd40fa447da5ea1b92014c6e50a0e04cc3728655148e1a542cb850b0d8a06fc0998559030204342d68f5724d208b4521863d091a211c42190910e5a1c6423e81db034a014c01452698d2a1b140df81330b5a290c506848d24d14c3e061864520ab4c3488790550ad14c362cf8645221e4c2e50386d6a22f138407a9116a6131a342955307a5521e7224dc47b09354c162e6864ca49349243e553018c7e380a97fc7dd24933c5c90e5229888212ca865c6a120893ce62c88f389fcb0e649244ec186361082206c59124510ece2a890ca844710347e381d284073f1c20541339d8212540998345080e0ecc2b1839d031e46641828fe5241633640c392ff045a023c1288259064632ec653828b04063a0c11152ff880e3d8419243b39d8212541d983051fca482c90086130302487c07a890913d6186c4d780931dbd4b86044929f82d606b2932c68d2053184c35c4ec19d8240a40998fef03760ecc7a38b530aa20fbc182872b0c36435c56650299d8240a41f781bb076604cc2008cf307360c147bc853303021cac30d89aea3e3141432a510f8b3a030c0e950299d8206ec1d98f8d13a93b0624a83b3026640a41f78ec1080241e4679898f0cae0e6c2ac8a170622186c207872b221e06e487f8a26a21f0c343b187b90c3619ec320901714a540a67a38a409d830ecc5204eb9a53e077a4b6c5970e9b1a5477d448f891e102a378c13d0de110fe21f852c8767101c372896d0e9a0ecc0998eb90d2a)))) (q (q (q (ReplayFast.packedGroup 6 0x3ff436b5107a21e15c488352478b3e055492353058b324c6a80fc78f0ae2407a7edc1551fb6073294dc171009d49e60a5804ea4af168c27b84b2a48b16640ab81cea39715742954e2b8b3a02fc715515588be14aa8a7c14b1e011ad68b885b68ae71b1428586950ae61f7435a5085837602fc2729084a2034c8438f508387de420a803d0070ff103060608c0e81af16142bd85030872035c25950f18952453a02bc18b00ad18262fb8608a1df180493c50b183fa07e41c7508f8bc610ba838c1c50d96100c1e84bb5805a2ed2804c5a5086a12c271cc3a9012a38e272dce5b0841400630d900092873bb477147ed821e067a3f5c697209d04061fc819703d61554804879f1c6a0c8483884df09e6139c3f687eb1286112408087c72086252438d8252a0e30fe40cb81eb1dea070c19090711cc20412284c5250a1141c61fc819703d63bd42c386e1083a13346815009a0124cdc47d50099c263b8c4874e059c0638143328dfe9e373e1c78d4ff983fa07ec1ea4fcd8a260d0a7dfc0ef25353c6e78d8a8c9f0f1a5c34d8aaa9e371a545444e019c023292696c2971a593a0e2e193049c03330c1498c009bf746d47184d479a8e094a6e2c6950d2e2a226a3c69521e134fe1f18cda9a6f158c8f74d2f9a5e37ec6f986651be934be6fb8dfd0ce2380264acc952202423c6b64c959a6e351c1488d2e991703fc8c14af98d2a3ca47fc921492ef02549a5497592a632524b3cd41069237124a9d0091bad251612d8f3e80ff01fc0458937804639e4922492b8b323efa48cc4eb0e61241626981068fff00ac8cf8e8317ad1fee2d190ee881b167c998425395f2254c3fd890512ea1fec48282531dca24ac20689768ff72be44a989771232185c4b38d3f0b3e185c4b382531c3624ac0dd869707420fcc3ff87fb0aaa16d43cf87a11d6a3b743bc8ead03a61b4c19e80b10c6e18fc8388945126e0f6418b82c904160b14730827d00452be630b896704a60fcc1cc83351d5a094c30b896707ae0fcc19a8399120a2be41be897702961034495819726ed10362ac861712ce103469f4af984a6185c4b383f307321ba457c860f25bd2be612983350c2e259c1cc83f3072206641eb83cb0dd246d483481c90456108418b828492eb055448c495d87e2167c36281bd23621cb475a87551dba437c1dc82970dad094e4ba895d12ee1644129894525fe4cca129c61712ce322c1ee8af912563c6c7c3841f062e24dc30d8197072a07ac1298dd29f0f322c30b8fe512cd2be62aa897712ba06fc7c3890507e22be475889450f3a1d4c3fc4f8792ba06fc79c89769e37185c1fd89669ce738b48aa4dcf837e3ce26e6c1552161352634b83f10eb125d64ba86170dc6259a645c61712ce34fc4ae8953221a25da57ccaf90c2e259c64583a707f6373a69fc6e312e9322e4bb861712ce254c354869707f637b257cc97712ba185c4b383dd1232254c2cf81bd0d2e1d6419487fd8742472a3fcc6c524591d3e36283cc8deb1ea4341c7671e35185e24a80b9817204cc49544cb95f2177a198c0ad0dc102e613c80b880af158c02b8fec84f3158c0cb84051eb23d747f68ea50b0216fc2a584cb1f4902e648c81970ff21ff4645895d037a10144bb86c50b3e0fac2058f870eba1d7c3b089530ea63ad476e874307720edc7ff8f290dae09d413c83290d0604f4349839707220cc4110839b0e9e1d2c49b86f50e6e0bf430b80b90485322e4bb83ff202a241448c81970d960c146458953066a324e9488712991710443b087790ab21a5c2688fcc80af015c0f3477584e60b0a3acc6c50eb11dc60c6807f1c711cee10a86490586034e06980db00451c4e3708e09072d1bb623e86cb07a2398473c462388461dd2248c491085d17ae6238cab05ca328a2f4c419063d0ec667f83b1199110ce1c58e8a869b0a2c18f427b8bea495a0b1c62304f502e61a685e8816f02dc6458d49069634fa05bc0b719260d2464e40b7869a0d1c6e640b58022002404b4005869a14640f785eb084602dc10380b5000a1bb43ad87131ce6030c0b140b5816a02e42198162816f146421187370e761cf437387130ee2058c05b8e72a6fb1a0c19851af805a46bc03941ed832e1b842c381eca6f71594740802300fe11ba9bcc63d060a43ca9bbc3991dd14c863bf810903764c8226bc4ff09ad4dd604885650b4a10d423b8503211211bc0b38e8101a23ef23b7c1ad08c21952219c76f08654dce009801902094dc692f8e9489d3063c274536f8d3e05928d7d1af040946562c991951d6a1e7c2db492f8d2e24ba5b6c69716d94db62aa85931aa61bca9b5c555206145062aa9140a6d30f6493653679f8645c68b8811a995b32b465353659c5e3ffa8c3c7dd1e2e429a02bc1b50362015c01e9186a6c714542878178a6c30d0c1c8535f8dbe339a9aec59b017e354c86f527986ee49e2013c053004e043c0394cb581560a2260cccb518314d6e20181c525971b2c9654a618abe2982027c55d009d39f61f98e7ca6b3167c75a8edd1ffe3c0c77d53578e3e1f4c7ff8f291e07052c781535589aa13642288102a31f3944008822aa2ff08f48c74cb5996a45fc14c8c3a996b0a7c14d8c309833351c60c917e995b336411e8cf898fb32d463e8519195918ce3198282a6a705543d8534b831638e27e1c58f09de16da7cdc47b09ca) (ReplayFast.packedGroup 6 0x1ab22f5cea713e906260488507202e04dc42f885d14ee158c32885eb14f23a7c80992bb277206222f5ca7f0c7a158c2718df523320f9a2f4d10b23cd16b63e991e6863f062c0f38f610dbe0c7c1328d2e81731b8c35680b9202e26dc32889bd0c7a16b42f485e79eba390a2d6c97f136e038c7a688fa8173405c2b086e3017247ac72185e70bd61ab432880e30c0625049608d07216e0f9c67d85ad0c2d180e32886ad062a3b3c5808133216e29dc58183230a1e03bc32e8d3f1892339c36581c5015917ae32886ad143e243c18a8a270c7a4aba2f3c0e30d5a2c1c5138949017e0c541918c008173405c37185e7017216ec2f580291eba29fa2f5cb0701c625242788c0a8173179c35690170ca216842f580e30c0618f47a690b70171180e2d086028bd7179c2d090170bd6180e85b8b028bd716ec2f386ad202e19442d0863d1a2e138c30184d70bd5180e85b8b088bcf405c3288a27143e18f42dd924b121e179c01489f48bcf405c3288a1f144e18f42dd924b121e135c2f38a208bd704cc85b8a7a8bd304cc4c945e789c6345a24bc1bb22023c02248c3ef01cd106631292bf0c9d104e8a190f886b316647c7425b837603ac12d41dd83761bcc75481dc869738bc7b641b7836e0f52193cf11033d08be5f38be1045e2f52157c5cf26c106260488f610ee206b40c4915a84ef00b4847425b860e02fc75c425987f60e5209cc007001204e409884cd021507ce29985b28397140c25b412d87e2167c9a9412b803a00840e590aa824706ec7fa41218aba3c6478f843d1c2d039e2cc915880a31674842404d880a29fa01bc1e301524d540834025804a00dc9da4025806e009467a8037009a0a4466c828b052e039c67b80511805039e1458e5504b619c467c4051825a014201bc025009a0a5c14893b3051600dc6548d0119b6095c72a4037806e039c60487871ca9039e1b290970572180c7144037994a00dc5fd40518952038a01bc03708320c8a01bc123188e0b84650824f0bd10096026829705224ecc1458037004a01440738365024230049de8ce282430d9412b894505723032073cca5195e10649dc4051a76a009467c804d052e0a44601828b236e096c66c403b8abe3c62012c037009a0a5c14893b301ce00946528c0127420ae2012c0e7006e01340128297051600ec02282b904360dc41ac83650b860c9c13b85e7084607cc0958123025a312c1708cbb045601445e48cf7190233ac0168491027a430a01dc03b180e104c18f403b85be0b9c1728bfd182238245f74025809a4ecc145803701ce0a5c5fd8025194200ec65383890bd500ee0918326804b4ecc302802500762f0411c82ae80774ecc026829717f604ac14b8bfb00760a2c12c4025a766013414b8bfb0516009401686fe81cf013414b93b305160d2c012802d0242125c0738bfb0dff2f040958259a0f60b8462340e78242125c14b829104b20b840734121852e0a446528bc7049604841708cb88697013414893b3069618145d7834b0c0a1bfa1a5c04d05224ecc1a58baf06961bfe3b593b30dfe00dc026829705162fec623812315791bfe01b804d05224ecc17085e705161904217875b0dfe2b045d7cca51972092466c4ac1845a125c0298073021a2af620e83228ed7095c1238cba892f125c5e182471781125e1288259194104861458ca51802312401f8120869708b401b804d052e0a449d9828b05c20b8c16f82af01ce0d2c12c8bfb195604ac209832286974d7c66e40e785162f045e38baf1772011407342af8c82423c3b58e69233d00de0268291276632a466d803704ae33c201bc637276632a49d58045009a0a4466d828b042e0abc1a28d0b0696320c678835319da04f42f380370ed61d2c9be434b8516011410b836b19e101366648cc7009a33349d98ca30c6e0a2c1b293ad0696095c9dd8cc28697335c1b285e7042e0ae410c8049007e2ffc2fb8c7f178a125c6688519006e1dac734874b0696335c55e8239196e0e148d48cc4957b2af42928ac0806f00dc73f404d998e4ecc651804d0516180c10f836519910d2e1a58cc5070a32dc0f8c0550c0a08e40f853bd8bee425a9ddc25f0ce63342090c12120f54ece0ff93b327690c9e20e8326a7670a6c14a8cc30c6e49a420c828b27664ee6132831ea76718dc9d9863705360a54661926908320a7c5ff828b0ce2333c096832281cf028407353b5994e0a5466353ad851645bc3009097276a4e6412b93aca76f1d6c37f8074a76b4e5c12b8c02a7574eac60253b399a20a5468d5269a4d2341a9d8c3c31d354ebe664829319514eb667d8297198d4eae683829719914ea6488869712394e9e9d38bff051a2fea9d3c299051e328a9d2c28f19914e769ce93a3851619429d0c36519b14e7e14580e2a73b0a2c9cc80e3272d4e6e1b990f8a7334e6414e829719854e66669828f19c94e5e6008c0f05222ffa9cacfc71e394e4e97080229c73062c71c53919caa14aa9c7c3eb1b1d4e365038ffea71705bc95e502ba6b21d7a39fc593037a02f481585b6886317bc218873f04094e2665c8ca504622f1a9c3c061020942ee03690baa28b01348a246898d120d0a9c2cf590b0e3f5a3d8c59902ae0fb43d85383a04a152a9c0c3a107294dfe18e808f02614dde0ab851ca697014c0c1819ea6631a54816433188061b2c19881e8a637)) (q (ReplayFast.packedGroup 6 0x3e2451388708e4702448ea86132445165642b85950aca209442787651e3916562ca91d11049165621384290e45037e3cd881f084e10a45848abd0b2a037c400856123a21f8c391cfeb02ae3f8c39190ed00d2412a06fc59501be2134474882481bf15842ca831509d62c44426800f0bae00742e48b0701be474440e484d9fd63f1c7a8459590ae1f9c27583150b562c44426847b0b2a216c2b981b91eb2226a55ecb090f36207c55e885310ae1f9c18a84eb16222134245842723b61eb42eb85db0b92216c32586a70c7a0dbc1ba8dd4957b2c243cd881f001e175c00e85c9157a094c478831509d62c4447180df11e52c462b08427001e10ac214801d0b461404259846d08de12c406e91df04ce0af46d040df8b3e06f424580bf0c7a17a406f864b16f92af637284270bb617243d691db157a1a9a587d38d1e512c263cd8b09161e164c3ca879f1d6a3c540a587a90ece3b745888f5104a52c460de84270aba11dc295868d1e52200c7b688e6961f155442987e7266e1e7c76e885b23ce164477d868d0a4a2132584c79b103e163458484e70b6e1e7c76e8b0b8e9a216a584c51108521e543cf8eb51fd63dd446d87e2960f144421488db10552ade55b8794957b0dbc1ba8cf08bd31b142d5847b0bd126f62cf86c5084e10ac79486d70d2a18dc72e88f091db169469548eb8bae1744331938491a31a5446848d582ae2be2435c7ad21f6476a3cdc79b0fee2354014886a91ab065c3cd87f723ae2354214853711a24d4446c41ed880a07b23cdc79b11d6205c46c88490d8a109c0de859f1eee23443d691db02961a347698ffe91d714442148b0a8f371e6c40b88e98a2210a446dc5651f551e6e46a881f09d621242c9810d003a005c082879b10d6233e202819703d522de08281ea913706fc0de883090db1c943bd8e2a909f3c5c3938feb1c32215a40fc84f11da2c1c40f886d137a226c45b84271ffe42dc39188e90ef23cb48ed868d209d226e5848b07103e156443688ed109e26f4951488583763c4c7d9486d960e207c475855711da3ac43cf8edd1d6a21b44279247216e226c47488cf116e1b2c58081c50b4a236c88390ff1109233e583881f11d6155c55e88cf11da2adc758486d957a233c099886c960f10a42888b0711d62c2e2b18faa960f14442148b07116e3eac2af88e926a223b2583cb0716133b944364b0791da2af44678f470dee226a580c1c521552af655e8af58bae174433192de95d315549984ac18b4234aa55ec8ed0dc623ac42788b7084e48747f993510f3e1a344748eb51ffe2ace0a591ca94ff0f749354a79a4d232a2513c19723fd26f6213814b02ae1eb447449498afe152a4a2c695134524868b885b2911f0f64328488d8b263f7429e87be90bf3b8c0aa906e8e7f16448c390a28e7313cc39f461f82de2aca2f5cf171dc510e636583d484b70c7439c420f83ca161479041cb89e2096a0c4c47508e210e4740409780ba389c04b404d911a072c203820f14fe01340c48af507c60fac67f448d864636720c4d015038a4b7c3658188841f12344de81cb1f9e289a0e5c101063e2c42080c48d137a289c0808a7f1f6e072c1f88af48397123408085af0bd504060808ee515e90406513848d137a155c08091750d59040642f8a270b2612344de8ee30f3e3ad47ad8ae9039624840cb840507360e4419c8e61091a26f4513888f111a07ac75293850f8e0414107893f0c3e040485f49218736101424689bd144e3b8c3d187b9111e2234645831d01ee4e14585820f010a195c27390a104e1072e42f8197080a289c2c9848d137a3b8c3cf8eb51eb62ba41cd8395044e06f43ce877f1242322c7ac91831eba4e14585858501d2198c314862503a62c1c05881ca92430c1c4a4485f880a289c2c9848d137a3b8c3cf8eb51eb62ba40cb855722ea1ab41cc839510bb460c70493848e3f01bc30d82448c0b1b8c014448d891a02e4588860512921c7c3568f731c311c7e38f8a7f111e22343e2476b867e0e423adc63720b11c7e24680b9162218144a48e190f3a04243ad8a27091a02e45888f471dae2ba2246c605129202e4588876b14fe123458384ef1f861e7438f8b0b2642289a38fcb0f0abe11242878faa891b1dac53f8b0f08ee289c0a5848d0e3e2bd2246c76b14fe2c3c51380b9162211dc0b3816d0296169421a86051292223c446885f232a02c442e84f5161639bc246485f8c0a252405c84f316211c7e05c8b110c0a252437993450e3d1dae447888d0f8a1daa1a5c34b1f8521767de937a8f0f02fc7e18e2f03991dae35680b9162218144a48f75144d1d6e84c8af48c0b181427486ac8c9f0e8453a46058c0a289a2f5ca7f1622193c2f58ae900521bfe1eb83f71f69193e53f89bd0c9e1ab40c0920f1291193e4a48a7f0dc62c444de85590302289c30bc0eb206117ae4de81810bd5181630280b916211816203802914fe3a9c57a8f950a5218148d38b0e8c0b2adc70c46038ece3c722f5d0c7144d0c7e37186ac8313394c81c8ebb07a904de05f911481731b8c05c85eb0c06405c72186510af6141c09b81891d4e0f8c18f45eb8172405c30186050bd624844a48ea707c6397a2f5d0170c06181407190170ca2185c2f58a2707c64bf230bc0bf181e18f453f8ea707c63012302c6ad14ee250475383e3062a0c8c66d46038266) (ReplayFast.packedGroup 6 0x347c0aa83ef19d5347e2c38f590d9604cc1f589f899eb161c7ac8433196e1b2c20383e102ee33d43548d1e99eb33d488e899d07da274268fc69f193a057c0ad8d1d93060fb44bd4d1b87d6286a68cc55b1d2133d651e83ed140133ae36583eb132d10ce1f783e90866161c7ac8cb70d9627e434b859f0b0e3d640c786c70d961b042bc878d0fba1f643c887791f3a2a5466b8de5259e0e441d18a648867161c7ac86cb080e0f84363857907da10cc6f28cd70d523e1c6854cd78abe3a42219c3ed0b0e3d640c783e90d96101c1f0857f0af20e44219839699a335dc6e444338746334468586a90abe10ca668c68d1f0e43a42af8e671e3133368648f50998f1a5c6eb4cc58b3e1b042bc8eb51dba07447f386d4996f1b7461684070d960f8467f8cab87de0fac54c4ca3857e43f402641f583ea194263fc3a30865311e36e81e6985b161c7ac4c15940a06fc75b80291239304628a8fcc981b18f476d91e698170e740d94c098a26143c3524c07875e391a5ffc6251c612ff62fa846e95cb1a545724bfb8c4a198a029c053022a01ca5f3c04326c52f866d28c31052e35b226ac4d505320a741478d3289ab135460e828d18591356148829b1829133e1458322806f135401b84ce97ab005c00e8102978b3be484c44cf8a8a133c2c4496792ce375a5e1c0130032040a2dcd34d0b712ee69d38e00976b071484645b3861e16ca092c305060e1fda01ac0a1024a13349c34005806a001255ec4ef26b908161838abc807300e4102483b8a9e20ea218c03908612ebe0c793809727154c9bb4b7d853245fa154c2a91ce92c460348bb49617049487848eb8aa64c12244c19911d50aee15d9172815f02bc2444b099fe2037a583ce6b0b9a3a22114d0b1045105060a08f5295eb108c8624aeb89d64c921efc40107bd14d62d5853495c3138c8794abd81de4862559c58f239d10fe2d2843e944f15647a549bd82de4b724bbc1c91c9523b62cb90a291d7020471148e986e201240b948e787e2401a460c4ef26cd1dee2ce877b0ade15b49858f6c8ef7167405f849f1a321dec2b887db0dad22ce0dd91e8915b1b3479842058bde448c102414786ba0f0c0a38e5691374ec4316489585360a745fd422fa71232ec11a822e9103169499541e9a3c607a243dcd1d10f619a43368d1a90f733943328ce283d307a40e18280839f166405d815d039d21e619a84870509213642688f4903f186c68f481d84123922375c14d0dd51c8e2eb85c90e45037e57a80de8b6702f408d40df81be207c40e88790dc6210446084e70aaa23242c885b30f3e3b743ce887b0fe6220407a8aea910323244608f67081a2254440888787ba0c6c7f2487b89ce15542c885b30f3a1dfc084932490f3037c40e8133116521de3d6836f23b52076475881c90e33c641bb852690cf4a1c0b9852c909f109c007802102e64a1c295483b82ae40b2419c6950da5207606f8af510cd1c8e8ec884f0e451f8e0128ce48f371b8c466453189c2163c29885390b663aac25f4723884e10ac28285a309651426764879e820306040dd90a881bf037c40f85090202139c474885b0aaa16442d9879f1dba4cf441d87a10ef24ccc41b839907ba003c2ed8021003a172400b88070e4647cc35281750d2a0e048f2820910651c8e403885b0aaa16442d9879f1dba4cf441d87a10ef24ccc41b83dd0e461e6c2d688328f37109c8f2868d23951c8e403855510b616442d987a10f3e3b749998837267a20ec0a585d11066186c87645d187ba16b22c6c5931f1d040647485090b26207c06f855509ce16cc3cf8edd1d6a17442e481010b1a1b14999933d1e521a5436b8887114618dc1ee90df016249ac3108ae110e116362c981bd10563e3c4794101903e142406f88e90b26155427385b30f3e3b742c6810123ce1e6a080c5c90bae163432585930aaa139c2d987a10ef21e7c75a81bd084e20ac4738f5b115a07440e98f6d221e052c058880302020c6c391855d10f64a5429545ad87f60e6418b84208b1b164c2aa84e70b661e7c75a81bd0b1a20ac40e81d08b1b16942c985550b661e7c76e81bd0d8a4ccc2d6858d0dae202c3f1863701b24d22438c87b26a221da3adc5191a3d16b6771875b0f3d14262d685089003052c3468b0e8b5b1b8c06f4509903e197442b88f50b3e1b1428481bd103e16ac40088f111da239427185350b59200642b88f50b3e1b1428481bd01be207c28585510d2a3b642f48f29114a23943e987db074e04243bf87b91001213634a88f09003357440084eb136a4004438897710f1142640f884d104a215c213842b11ea235447885a5113614243ee872721be3ffc058814b1d4612ca284c8570b3e1b1436a89bd0d1a142244dc4270856175c2e48503096212cc427c0d90c991d6e2cf842708563ad476e81d30eb61b5a426c857037a175c2e488e50b3a23d4325863d172617a240ec14b02ae11dc479479b8f3e3ad421388e71fe64d447ff868d1566238a391c3dd25c9165605f92448b1b164c2aa85b30f3e3b7475a842708561b149ae90df103a1b5c05885a51e7914461fe901c81bf1e6c288842901be2adc2c688db100d16360078021103e1e6c06f8ab7003a005c2738555085216e43ce879f02123b747868831032e14dc8f9858d1615037e3cd80df23ae207c2ca88f10aba418c26f8723104a))) (q (q (ReplayFast.packedGroup 6 0x27762a78ff492a7089c1ca489982f616323c4c15f02aa276a2a0c009207d04f636583e1050e077c29181bd0b3e04f436386c90afe15e436e878913ba226444b8aaf19ae157c662814b1bca1e7c0e885410e521f7c79491e70d1a2c7c82b818f12a52abe6f486a91a15277636e859f0d8e161c2bc901d0d2e21d477787dd0e4e3ffc0a58cd70d522a7c1f88dec8f130a1c0ef8523037a167c09e86c113ba2abc3c4874d03a12abe4ee828703be148c09e86c70af2167c43a8eef0fba1c9c7ad8fff13b6052c68c49dd8dba0a1c0ef8523037a167c09e86c70d921b2c2bf85791382226444b8f7716461b942ad8d19029637940e887290fbe3ca48f3868d163e44cc82b819312a7177c4a1c611072d1e260aa8f6713b91d3639487df10e9150690e8b248a47077c143859f027a1b1c36586c10af2148c58986970daa1f7439387911f3a2d042a08c2d151d1506589859f1f0606ec3a689ca8a47077c143859f0d961b0429186e3163615542a0934f0f3e3b743c4929316311e2636585870a222a040dd8555269e1e7c75a86c70b0615e466b814b20fa02c466b814b09d2252c7808b150a4a10d435385f90971150636585230a8230b454045418d96148c14381df0dc62c6c4df8ee30f3e38d438d8b190f423cb436385790db61504748814b268515060c0936b01d23b8c3ce81090d96160c2a084dd02022c5a291c1df050e167c36386cb0b0e1b042bc83cd0a4614443718a970d2e06ec36a87dd0e4e1e447ce8b510e9b3dbc66b4523879a167c36586c10d2e1b543ee87d91d321de42918155209d148e37189d2879b1b047b342878d96148c1e682870e9a260a342c6971a4a4cf2291c2870f12148c34248ed873e25f23c4c3cd0e9b159439ac6c70d960fec0c783a11d5a37940d8471d978a4872342c1df130244344c645238dc60f3609e81df0d9628dc51583cd0a461b7414389851d5a0e8c506892f202e290a291c6dd027a28ac0ef86970d9628dc143898507c21b1c2bc8de519ae148c3548a4711da1f643bc83cd031e158c9678a0d07464b6c4a9824b07290f368868a48850f04f414383cd14561b8c51943cd985a0f3414386c70d961a145018a3f0e3a1a9c2f985f907e20fec36d87351bb2106c6f347358c3628541cf8ddb0cca377238ec3cd0d0a0a1c50181df0d9628fc1fd869707e2377c20d8dec8d0b1b8c1e6c287027a1b1c3658579149228dc2ac83cd1a32052c61689fb037e1cd21e6c19b02ee148c0adc15b148d0a1e0ef813d0d960a1c51b910d14550a1e0ef86cb050e28a46168dcf13ed0a1e0ef8697050e16443638579247e052c2ae8e90850f1aa40ef828714621a5490e87a10ef233f41cf91e514110a1e0ef86cb221a4c3c51e41df83be0a1c1e6898f0d0a05dc3548a5d02b61a6c644468583be04f4525874d073e285c1e6898f0d8e15e42ae8e9102961b8c52f878914a6149434686850a062474037871d23c91e262ac861b262645423a6c28703be0f344c785590dba04f452586c70d9615e43718a5f261e29742ae874d1d22294c0a58de522a20e443d0817d204d1d3623b84350a4a379435385f307223d542a181931d2205cc71384728de3056c34d8c96879b1b740ef813d14961b2c363818f07423ab46f285650361077e0ef83cd0316161c62343cd83be0f3409e82870e9a1e245b485630d961b1c2bf85790dba063c3788de50f7f3ab463f83968f1306ec36386cb0af21b74371818f07420e446f28cd722c62dda3a6caa10dc62ab21e6c6dd050e0f3409e8aa10e9a077a3c2c5f50be63c623a6c5550d962a640de86c70af2063c1d083911bca335c5578aaa879b077c14386c70d9615e43a686dd031e0e841c883291bca335c2aa934f0f3e38d41e68f9d16a50f362aa934f0f3a1d4c36083cc8e9b04f414381df0d8e15e483f8b671a2a335a0efc74d185a077c14386cb0b26055477187bf0f3e060475a8f5b15311d36616828703be0554365874d0dc62d543c48aac8e9b30b414381df02aa04f43658b450f122a822b3c1550f11077e09e89df050e1b6c0ef8c2d1341077e36589d5037a160c37189f103be27ac76b879513de1e7408487852485077e36589d5037a197407a83f103be139c2b343cd87e20f32378ccd716ce057c291c6a907c237a464e45218b2642ba143c587050e3d6454641cb87e2072a143c13d164e1b8c09e8b27146a1b2c58e8b3b0f2a1e74084933b0d962c743ca879d021213a457d89c8827b1b74143813d0d962c741f5840707c233fa09ecc2d0279102e34a8a30827b0a1c20385230a4204f44fb81bf08161d7408480292106244209ec5210b3e148c14386c1196e3ad43aa8edd0e9e1d3436a894303363c5486f802f827a00bc378937c9287167c76e874d02662654544894326b22a2a65bc5231dc1148636582870a41148e3658287086514860998a8088670fbc1f58a80850f1b2c20383e1196e0a1c205875f1dba1a5c36987610ef21b6c36e86970d7219946f54287996e161c7ac8d1f0d9604cc34b89f9086634743638ceb1bca052c67a83e9080e0f8436485830d8215e4676878d1a160ec42cd86db0a42148c35389fd0e2e17cc25c828710f5347e1f78cb70b3e1b2c675814b0b0e3d6421986c11a3e1e3634b878d0fba1f6474c8779209d347e4cb8697161d33ae2c38f5908661b2c20383e11906) (ReplayFast.packedGroup 6 0x3447e84ad58c7642e255bd1e90ae21032551c4a90591293e7a28a5493c72d4c51e89d1248e2c62471cfe511bf0c5c68948dd91be2a8c46e89e316e2238c5958f83149d238e46f8aa31bea2d644718b4907ee2adc1cc8d3e956f237c5518df516b20e944718b4907ae33c246ec8e3169223747a38b2a91bb237c5518df516b2238c5a48b7111ba2dbc90e879f1dba0d1434b86a90d7e2c0c1ec8d0a91c72dc446e8b6f11be2a8c90e879d0212238c57d89e291c7237c5518b7111ba2dbc90e879d0f3e3b7475a87530336293c1f8802e91bf23745b78ee51692237c5ac8ab7149d23861f5802e91bf23745b78b711dca2d2447188df149e23845958dcd0f8a278a470c197073209641fe8ee516922dc452786c511ba2dbc2c8921d0f3e3ad476e90df26661b5c0588b030c6e29fc68f48dd96d62a8c46e8ad513c523765b886e316b2293c5b58aa311ba238470b82531c523b945a44e299ea21d8479687790ebe3b7475a859f0d8a33343478f1521be1b5c0a9814d016618e47148693240614f435890bb1d4138a630c86150dde42ec0c18ea09c2f1b8c70b8b5896d72dac3718b589c470c3c05e8c349c2f37d42f38aa29c0302446754df5949e2dac7b88b6e96d72dac4f18fcf149d35e695c82528233101c08c802904a52dae56a81331545015e202805695ab158c0c788e311be1b8c20293851eb23d745ac805703d6195c2c085bf074603a4266854b09be2b545b584450c360c447cb402f837a1d3c2cf8f291ffe437c7dd802e9ae7393c8194d41837a1b149864c29a3723062610c3dd23a50abe77282ae835f158c0c581ae97c3168c55c4ae58d2e2b923c4c1fd03ee02da0adc78902b62612327c55f0c9d0eae1d59066976732a4146ccc9051a336a19dc33b1ced2ec62168f328d1735046b9828d1b1905d6006801f02ea48ba11ac68b046e08d45db468b9762090461142919766308411c8c32851f2f84148868b051e30ea345cd7905230a741488c288683177401183410d1537b6006801f02f1004e009800702f134b605e8c02984f057c2cc8e331f39305e77b8cfb0ce619d48a040f7a162322c06f80f689ab009444a84d519c922560128cd289ab0a346584413882622546588299181d104e65291f918010a4e26a8292852b104c78c429385260a5414f8d2c852b305c14a8c268017006400580dc9bd700248b34de5807a05ca300c601212d37762a383909bb300fc10b4dd58b8640f26d2c41d19c935de1fb8cff083633ca6b7c3f70f5e41e2310c5f70c41182e30591a521a935b61fd8bae997f32fc119823917810476279811d1c25357627991711c2535260c78ee89a27344c1c74d3f8dd24b7c19a8d138c1e344a699c1971a3e0e522bfc57f0dc134ae5378a6d26a229aa68fd3851c1207aa66ac16f0359330666a8cc105c2314268ec2eb1895345632e8f9a9a2748f41154cf5883e1f3a157c191032e07ac8e682af1cd533b604181ac8a3f057c28f4ceb8aca404a5fec56501223d842a486e10c0e18842e28bfd09fa198a143c4f10c7a0a1a27cc48109f1332e2768f0480fb0eac03e81ac8e0b146436841f38e0a1c2408487a303e6076a0d0c59f03410a4e26a8d3b1ade0a4c61a4cb7817e1c9c3be90471ed932d62cf84f1017e18f41438f6c993f199c3378ce485070a1484e828303921622616d399272d2ed614189770509227e2cf906c90cf4e547f548618ebe3c72363cf9f034917ae2018bb48a4702ac08243cd8bca08fc5eb43b78cba262216ec5a515710a1e2b785712636127a0efc1bd20d504f60de86d91e522cdc2f587dc825b0edc09e828703be1b1c2c38579025a07f40fb931507f63d7c8588f590a863a443548861083602da096c3cd076e219c0bb82dd027a148c14381df113e04b41fd86e313da0fc43548c9e913f0edc09e8587113e1b8c7ac899e913f04f4371828705ba219c0ef8523037a161c44f8f591551219e1db813d185a332c1e688670dc6267a433c3cd19960b7465b83b7027a0a1c0ef8523037a167c36386cb0d8215e41fd8867196a0fc434b88750fa61f643ac81090ea61de41949099245a0ee49678907137609cc4d6839f1cc249641c882270a86064c7928fc10e2e083416143cd879a0b72665c1df050e148c16e874d8b3e1d347ad46c9938e235459b42dd985a1b7465b83b70a461b243658ccb132a1b6c16e4ccb8dba32dc09e828703be148c36486cb0d821b6c37182dd1516156446a8b251d7e2a245428cc58d1a149216ec3f105ba337265ac6e302790b7668982d105ba332c65a8c4e996f04f420e813d083e33c263fc1bd0b3e4be47944c479b9a29b45e2c6970c361cd25b4c6e314f925162ad913287630ec467648678042003c21388668eeb02c43ba489f8d3e1b62430c80f10c2251444f4aaf800e414a3abc9c726a2271239ad2251e510ede0ef82870a4604f41db87570e6a1b8c2c385110d82157c2a68543037a167c1fd83a107220ca476c8d4915510f361e681de8eaf077c291910d076f077c1438523027a1b7455783b707e215e42c385110aaa15943ab8ff30d1a3c64592843515092c962768e7323cd1d5e9a88a88876f06f4360818f07421cd41c8854d06520edc3ab8f17269d2abe09e86e30b0e1444545852307e204f437186dd03be0a1c29181bd0b3e063c1d087350722157c19491030eb1)) (q (ReplayFast.packedGroup 6 0x31b45cf8aa90e1e3d740c88ea50f8e11e408c807d01b61cea3ddc68f0742122c05d8a5b037a1eea410c59f26651a3e24580bb081e208458689ed14b62ddc362859f081a1f74393813d04a625743478aa8904327b41ee817714b60f7459b815508361aa496b8c96903b33fc20b8cda8f77063c1fd839116ee0ca4362840d23ea1f4a3d5c6c50b3e103450391e8881f1b8c2074775860e3efa207c40f091602ec52d8cf1073e0e9c56c861b16ee4b5c39a440f891602ec25c83990dc6103a25cc3fb0f9e1082207ca5b13da05dc35492d7166e055464e42f18c6e29fa08cc3fb0d120e4205dc8dd017604741788a47023212e420787bb1401103e20784b984a60bc452384f323261ea43b3881c82330bc4523898b0972046450044b98972103e1788a4707d60c1420787651e2e464c2738a4e89730bc4523898b04a613cc18a8e130f3a1ea43d181090e161ee47868a01080a065c9c28f591eba07ac32b85810b0a03a433e811b0c6e02c425b84b908a611742a542f18eea094c27482f1140206fc52e8f3913151dd61788a010e3a2972178c85110a62dac0cb83fb10a2214c12982f113160e8480e8baf270a3d7468f819103d63a942c28e6100fa47cc08287ab03ae1cee02584cd09650bc60cb8a5d0b220fec4288853075e384c3ce879f0f421ea43a48edd0e861c2c9998a23267a28c41cc82590722088419b8339213e284c18b8e6104120bc439d8a5485e30c1c279865d01de2f7c08d82f10c6e1dd239dce25264624fc8cb873a903b0fac784411d823a4bb238fc6df1a111ace2c990dc861702f418582228bff0e7499c83810bfe46fa08ec11d0d661bbe0c583fd0742096486b8d1e8d6702ec2c986b304a61bbc3ca879d0f3e042475a813d213229ea377c6b304a602ec08e83fb07423ab419481bd0b2616bc3ca879d0f3e1e8c08487531d6a3b743dc81d301621bbc362910d0e9e1b5c1dd86370e3e29fc27983f105ce4004695471fa1322a22377c0bb0d66094c3ca879d0212426455546b389d204722d8c11719b104f60de91e8823b4bb405d88dd07f606f42c9811d0a423b8c3ce879f0f4604243a98eb51dba1ee457d8821032e04f41cc8391065216c436286d50dae1d3c1dd8637059a0b9c347825309e619fc3598c168d1f0fec0cb8f5f1916037c5b545b187f6065c1cc8391067209641108f5f1dc61ea438587a10e8606f44798b6b04a61ce42798307009a0f7438f8adb04120c5c113811f016229fc651862b0c92177a08fc3dd21b6047c0a58069103a472209ec5af0b2604742908ee30f3e3ad476e879d02122bec41087a30f720fec0de812d1142227459c813d0dc207440e986c50dae1a4c347865702a6053431c882304a613cc18380b30cfe185437790bb030616c2411c8a307f6065c7af8b6a90432a2455583990d8a437c36b9333016218dc53d8a7f14d60c0477b411d8b5e119c1fd81bd1042208c4f786c5023a27141cc88b9032e0e445b5832904a6487439c84f30f3a1e7c3d189b90b721d4c75a87b90c6e1d3c1dd90df05ce02c48008a7f135522e64ce87a58f2a1c461f881618f3a1e7c3a98eb5005f3b74017411da21a27ba05dc11d017628f43888a47060a15540b082530f4a4cda0b0c161148e1eee1f785551ec61d843b287bb0ef23c5c29e91930d7a139c309809119d62952388ce1b07e628042aa84e904a60c1c27980eb266e1e743d487a30e921c2c3dc911525be2ebc0588a5d0cae08848e2867d20020bc45118637142609cc1ec8317058905867728a0081772d6408e88dd01762a543888b41060a05842c987a50b6d1eae0c58ea527251c4605d8a95117e22ec3e2416189e6139c1298f45169902ee2c981bb01761eac5a040bb917a22e42c9819b16a613a412980eb060e13cc9b586b50a7a06140c380bb01661b9c3888b6d02c24db25b8cee5153d2d665ac92ec96df41cc56842c38c4a0b0a3d5c3ef0f552d6608e8ae595ca3d1c70d8aab0b262a242748253243a3d9c3cf85711d6a47a453d88e387b2238a572c3a107e635240dd85930d5213a412988e307b210743ca879f1d6a074c05e804d15ca2d261838ce891c70e84678411d823a28f44718ee51316291c500818100524a72471cee514ba0fcc4c5855714023ac40c0879f0f423b743bc8f2d25be238c376ca5d07e6214c3548a310d2e1afc8f286b9034a288c509861300d20f641cf831704e2378c10582a90dd91bd618c92e2823b047497645ad866a1b2c649411d8dea23742d688bb117e2d245ac8b6b023a094a2d9cfaf0a7a3f7208ecee30f521c2c18384f3230603a408e8d5d0b6601bc0588af115920f7418b911296d7454c06b8f5896b316b44f14b498b5a1bd446e8a951dc61e7408481810aae40c407481011c4a2d32598c79f269d16b677285ac96570c1c17845ad87e62cac1cc83d70dfe16b469f4b2b8dea2cac46e46eb82a61baa595cee30f3a042442f8a89206603a40808e251661217e771859310be05543d08f2d2685217e5558f8710bd2c0e0dc8ef48deb2c0c4ed86f50f292c0e4e884a11dca2742250c9ef07e6164c2d7899d03761b2c96f8467269e1e7c3d08eb51dba1de425089c511c70cd41cc83d711c61bfa250c3f31046208434b81d30d7e1b4c96780b1137218dc4d583d9062e0b14164839f1cc218c413e820b041a39e425083ce81a3) (ReplayFast.packedGroup 6 0x463446e80770fa61f7c3bf876708120fa41f58a95169a036c7f640778ac647448c688dd00ee179c5554077a3ce482445d8b19152a0e7403b477b80521dea451ca6b1e364b3a443c39d1ec11dee9688252805f02b405d807d005e2a7c5b38ea716821dec13c47c1899a3e923bdc6c5037a167c8c684d711ba2d7c27187558ef6479a017c07d017602b40178b6725be3d1c32b8de9031e00a412980eb0376158c2cf875503b614cc29e84d122421f043e1863712323ad45af81d3201602c427d863d0aea404446e47558e5a1cbc44f877902964b3c5b7402f8052094c5b3819b16820fc484c872d1d6a1d540174585860e3452261c8a31e69046e32e84eb01de19f4261811b0c6e400a1fad3230892424c49f414fa3ce03ee27185350fa502ee03e92ed07ea221c07d80bb029e3b94555414f9af227ba05dc07d0dca094c7a8875f1d6a32d405d40fb910e0fd477280fb13de3f3c55540fb9dca4b7c32b859f01f6053c46e863d060a10443af87631d6a3b7442f87b9240e1b5c53d867b0d1a37147d183db0c36052c95a8a6a829f01f43728ee501f6267418284110ebe1d8c3dc814f151237140aa889e829f14142d18ee525be195c45e8a6b117e186c87f80d90cf616140a740fb81f63f3c37b89c481f706ec07d8fcf13560c141f78fe91f1503ee948817d01f522fe5358a7b0c3618fc33d48bda522228e2a18f36910f0fd403e8b6716ca221c12990170b062372443c02916e1128607e905102010fd603e811f110e27445a08b5316a218f41fa84a104a50fd631e83f5032e101426b81eb169a03a41828ae0910f01f408f88871146094c0de92ea914701f408f8887114622742f38b76914722744f78f89155522768f386038c061f7a443c1bd16ce2d948f387d30fba04243bf87271eda094c4438a9f032e101426b81eb01b62d7a443cafb13b50fd61fa8f8d15291ad630d8faf0a7a480a08fc8dd202e02b205dd01711b902b6372807d815a0e8403e8a5d023e1ad405d88dd04a618f405d88dd09e201f437192df14b6195c1838bde90f3107461a46b5823e01f405686b514ba02ec46e863d07ee1b2c210831d0636284c5fe86510c36378235ac07d14ba02ec46e863d07ae0f644478a310d52288c34b841d05f6370208fc07d147a01f452e80bb11ba1b8c4298a5a80fb047c0568ae500f91a0665a8aaa8a23451c16041398c82013208fc07d015a1b8c09c41198aaa2af203ec0bb11ba01f408f80ad0dc62d44276818b0b3a0ff40f5855501d245443ce877f0232094c05f83070d69046607480ff0c522d3203ec0bb11ba046412980ad00fa047a0f9c9a703a901f637181bd069613c405f81bd0b3a2ddc47788f10a2218f48f381c10386269c3ed81d50f72052c03e868115b104660568119023d020e04183a7253d04660c583a107f2322c07b819119da05ac08c411f87ea02ec46e859d015a21e412980bf023e2a5427880eb222a1c1c0f98eb516a2453c8c5411f91ba077c08f487989d202b2429c4ed24e638b48f3485189e202fc0758d73222902b637180ac8ef71bb43e9440f87ba103a376c65d0a690fd60dd81bd1529047e0e58aaa815b047c77280ad131628040c08a5b017623742ab91510b4e047c3d08f2d0ef21e7c76e885110a602ec44386ec82eb02fc46040ad8176047c2d3817507ea07147bf81e70a8e1b2c0568f228b0718f4250c4f10ef505d60ba889d0942047a1e7c5830b0a0f3a42fcedd1d6a441a0bac89d0176169c08f885f1dc61e8c3dc8557017623740ba8b3915123edc0c085b9206105d61fb83d707323bf437f817504fa09fc69f888710f21724941489d93da2aa405d85a7023e2ddc47888ef1f062cdc443c39907e60cd46ee83d71dfa4b7c37f8f6912ee18c468987d710f239f491b83790f77010c87245b989da18f4450411f8b722d4c3dd85b9023e29744f785211671047e2dc8a5d0b7227bc3dd85b901762374771879f1d6a208c3d4870b0f421d0c0de8399009a13b498b8aab032e221c12c8253044202fc84f8307023e2b6a411c1bd221d1eee2dc8b76881f0c6c20745b98b72227451e45b98f76119c05d88dd1046227405d88dd0f762744771879f1d6a119c2dc910f15e20f7431e84ed0f421d0c76e87730b360e644518a95032e0964110888704a602fc867909f0ad2052c56486d1041222e63468ab4914702ec46e89d11dc618f427687a30f721e740848fb72066228616c82ef0cf922763dd80bb11ba119c5924823964a278a2dcc57109da18f42dc47bb96a2296c0de80bb11ba479c3e987dd0efe1c9c7b6825310461eec5544823817623744f687c7a3ce4aa43e947bb9916460c5ba80db81d218a205dc6e3091602ec06d8b510f7604e63e392d716ee04e44718b0c82730fcc1d08a5b0b3e386c55486bf0fba1f64393877911664b3c1298ad925be3ab496c831d011e0cf40bc81d702711f1e1d383f31a911eee06d848b01762d44772848b0176296c55487bb166e27b47c18b768f77036c24580bb16a21cee1eb83f71fca4b7c37f83350732237a347c66b1b45103e1fc83990841036e371848b0176296c20787bb161a2ddc2cf83dd166e1a3c35492d710ea1f4c3ec8779259e2b6418b8753091602ec52d8b770b3e1b141ee818f074206f447888ef075e0fec756812d1cc20ca4370874f07760b9416683f11746))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc544dc87cd150a298c32d84f707e9196e0868107150e03bc62940578d2a018c2038ea70cb60e7402b465b8d52196a34cc699216e405c58c4699a16e1a542cc8ee506061a644dc899d13991f363e692ce8d331a6434a859913391a6677285010b4642dc34a8599082233343ae875f0ec615c43bf8eb51dba1c243dc81d3023620cc05889cf0c6e238a0c1c1570b3215447d084110a7a05fc0c1875f1f023ad471a8699039a2bd421c468380c600bc7ce86830f25126e492896d125906d6031802e8343126c3d640afa1c60f42031c5a11c8602bc0d081b500c609e457840af8b42390c03181b50caa06842ad850f121225847c4892d032e02ba0d0c5a11c86068409981b500c6218449241a18b42390c0d0449789ca125a3ffc2310ffd1dd6275877484f3179c13c48bb880a34ca459c41f0dc91fa627293208f831b2c45d43cd80560f32306c5f3181110f61b09252887316645c943df8bca2df21c9c07d148d0e0e2af89e280ff11f403f426b84d649ba0a0c6cb02810a0e2cf88b2836b4bd41418ee500c619542ad850f036a24b40dd83df259225ca0dac283031e3b94031865509be16842ad850f026610e496f8fab0cae116c0da83a30706247a141d2f51dca018c141892d1f9e2422141cee500c6195426f855b026623e43f480ad12460cd496f840115ca195c48f839b25220e4c0c98283060a257449444398d1a1a5c530892280c70434203860d1fde168421e83e104f2018c2ad8cf10746405c21c8a8916964a5c56b460d8c1a405c21e8063021a16842ad850f062a2a245a5920b23d610e40cb84051e16187e0f58ea50209183680b80630b42156c54489e6887b1684287901706624b4421cc0630b42156c5448aa4876b29841b4861e80c7018c09983b5202e167c4dc8f5120562a421dac10d034316848f58197080a07ac7529271020906662ad8ffa815f4e147ac84050a96070c3e081ea80c7018c7f78063021a19542d0855b0a1e101c181818f25be10041ef8fab14621834331845b113606d466d83a30649018e099810d0ab6143c0d08063066a296c200819903262a5414180af0736043467883db076a038c60140af866a1004287855b14b606640c98a9505061b2c2d08d3f10ee109c8f5843d015d0a0e36585a10ab6143c3fd8aa701be39e44e281b7887206dc14140638b42143c03183309633167c4dc899a834304cc2cf8ee5034226e454280ad13352c36053904c940f11dc1ba852492873ad48f443ff838a16842ad850f066a065c1ff8a9512861b3636690ca928b16842ad850f226a25144569057038e064c4a1c943140d12160e484851e852c060c78c0a95e3258449692d515e21a342ce91db086a25c2057ce79015d2bc697392d50ebe1a3475a9091257914d6271853495cb186c7c88ae50ec121869ac886095cb1de48768f030d71018e20181c50d961684287806315721b5254ad0b1152a11f256dc6b90ce61b4a56cc61b244e3e42564d157113d06862cf830508221d7c23b85251d6a3b740a59022815b1a5c05681550ae2227c0d087c309a102be2d0850f0b1202bc1ea83d115570d6c1ae92bc80c7168428781c50d96162424284031ff22c042ad8aa7204a008c7be80631c812aa63519056866307141984a9586ce2a52553c17111012a561b492bc951302fc278859d1ea21d7c3b28eb5196e416c0e64a7b8e5a1e044da4a6b82124d5a228cbe108a239e252dc33508024a44745839681a314142d0850f09022f8489581c701a248a473c495d8c7a167c33e895d0f6921b64368f6c949f0b2c65e4a31831e1efa1c9c199044a0e4a503ce3d036e177a4f7c1ff21a127b6129834b0239278e0b68880938b39e4011827d0871077637981dd1d6a14cc59840978a1e025a36ad3731c3913063bf84c08adf3f0c3c3834b0ade1e7c0a58571085a3b7498486d48adf02fc7e1834b0f3e15bc3b98e14933b0fac946462d9d3618b2265ce3d09951386270899d223126e605f828720d526ae2bd81b91ec9269e28787171cc9267675585b692bb3ad43b98edd240e1a3431e895d0dad25de27193788fc33bfc3f0495da5f63e8c2168bd8887710ec29540db8c7a036a400c47710021492479ce630c990de61bc837a877b0ef41e0839091e33a2c1ca448787b6121a25bc15f02ae23f2241c4b5096e10dc241430b86160132227c4f709024644115844f0c1e3d22243c209090e0de67d6837891d713dc7a446d98b321b6480f88ea84d707e40fb826a80af158c8e8818f23f6015a323c6490c8d23be289900a8b5b10142d648e389ee40422d6c1970b5a4052470c1271efd237e1a88396918310148e648bf9906340428c8d0a917b181c89f87ae9177100c0e283d4914732e46718239178d21be65f8cbc8f1b3a7460c477b927e041a179c0e905e51d9e50386d28d03057c8924409a512042a06dc4ed0cf902ee31e867a815b167c0aa878c80ef186c606402f817602b4017807d0ef601dc129831504f210443af8eb501b61a0446e40db862a104406d8aa70ec21de43af8edd1d6a1d743a9886f0ac647440cd84f71556238454a8f470d52228c45683f481b7197406d8f9b11b9036e2d1875d0ec61dfc38487b90a02046a03bc77b231a237469b840900ee1f643bc80db09ae4c7445140db9a6e463446e80db08133b947a38a6b155624bc54440db860a) (ReplayFast.packedGroup 6 0xe425accf631d5e4d022b5c63f061a47b47bc856b1e55246602b830d062a243a17ec05705f9030632880e3018122de31e92988d7b48344b646b588f63ff424c46418ee63b7497d44cb80ae190420384cb1d4e2814014891d062a015c208875d0ec21de496f86571232296490785330a7a4a9435e44cb80ae101c1f08a41035e30520fac481202212cc2ea8e8303ea17ec26586250a8a3d22320c64116b23b9420383e10bce3d7402b891d062a10443b087791e5a1ad450b91eb080a3d640cb839b1cc2070c45b4b5980ae263a52ecedf13fd190680b8057080e263c5298a051f122904320804d07b628d47e48a5d0b424b7c32b8029123a0c54208875d23d6246452c464180ae3e24520830d08221d8c3dc8e6f0c820c3402b91fd0cf6138c3098edf14b112462228539092211d257ed2a926ad1b0e2cd88dc8c874cbc3b087790ebe3b7471a85590d2a165c7ab83b3169a1b4c919851b02b21ac435786c30c86188a0d7c563035e0d9c57e4b5380ae04cc4bd4b51805e0e4a5a6c59725251b1e2ac81810d8d2ce609989f4966f3bac29548d391a6215210ed2510c9900fe01f821c91a7015c4694b31a75e30123c2c78517952c66307918e887f0a2c142400b808a002c0b9843e95af029415390c08f0b30140878c4c82b7056c4e0405fa706017a170c00715ad0b7e170878518b60b7c62e478585d60b946aa42e198e2358c1708d7485fb0c0c17e890c868f16943c240cd94c2292a065cdc71a860d1c64c4001819600040664b0d8d2a01f257bcca90536341a578ccf506492b9601580c50799148e030852295af170c1154aa7800601ca063c09b0226124c2f180c6952b133471f4a93860e0c1448a4a89951203ac07a89649513249c0778a9c94c31a541c94a5b8d2a4892523c695147928c654d863d1541276e4ed804d0c82294a4edc63f15ed04e64ed813916e5278e52f863d14a1276e31f863d160925764ae91da92e71eb44aec4a70ca917562e385d50c99247e02b859d0b3e2d723c9c029154107562cc92150f261e3c39487d903aa15c494941f38b3e18f405f81f291f31a544ed48f380ae077c54d41b18ac606c2477cb410d2a2d123b7c76f0f5906c60c581b091c7015c5508c7f151d237e02b8927017e2a6a456c1730286499a443c0251a0d21e614c8ca890e71c5c32648678e2e23ca024cdd9042e01240d64861a2de1f8410b483387f21082415c24722d520a661d841b186d209e3208767817a0c3c3b347cd8c7e19045ae47b180ae02f406189628ecf21e461d473388363bda395c14b1ce11c962878b0c8e131c9434cc70921491a0e4dc8b3c87873bbc12943bf877e0f0c1c8465b8b460ad415988e28c3b156c3fd460389024022057ce3d015d14be19f90048a3313c405f8c38850f157c0c78cd71e3e1a1c1c841f389e20a1c0f944db8fba052c3be92b70f59131e05f8ace89371f5c92144918c26480a219c197080a10ca232c68d0d2a2984017430b8d2a33a2111c3eb2425080e48c84eb1f8906d607185a522c906262cf887483071a340b885a5262101c63ae875f0ec21dfc76e87791f32131c29785391e95015e24a8203080e00a40c4818304060fbc0dd807100ae06d42cc868312ae258418292971e3a3de449c875f02fa3ad478a814b2659080e038856303061a0c10185e725d22a32101c057030601c413c892c80e306d402b81830312080c11181bb0b320fbc07389d51052209c1828f1d252e4b247bc91c70ebe26bc4f5817d030a061c07480f11d6a3c540ae86e70df201c404984db16f61584805422392121ec44b04203844606240c181b50bce268454c8feb1956080a111c1890306015c0da890910ce25820c4c223080e00a402b818303121a0c7a3895684471a0c0c181891dca3d1c5464189831206ec0c181b50d0612442a889c907de0c147bc872b02fa186c94889ae8313060c0da85510d063b944d08a8d02ae0c147d08ad902fa4a445374183826606d434181830312158c13c818f04460c2c57c814b1fbd0c2e0c788871501088e0da80570306062413c89250c06126a0c4c1b500ae060c85b82230bce06244cb4223a16e23fc0c4c60312d9060e0da90b70d2a015c2cc868303063a9c7a38923231a34dc5428a631a4a481a0c1d2df0cae1a542a881831dca0c1480b899b240e1f743ec87db0f221de43dc85070a364b3c05d842d1322184c87b418391fa16b447c40578606015c0dd83ef0e66420a08dc63f0ece0a0a02bc1b500ae062408d8a990d062a34439810d0b320c0c7a881830ebe268475a85631e2a052c1ce8b0120e6101c53783250c361f34671851908ca364208dc30304f2166408d818310ce230a08dc405032e3d7c0868683080e20ac4e489d51e3a0fac0de875d0ec6088c185877f0e121ee405880bf13ce168c280811b13d6404430e839b11820e4411383390c8d18762028197064a113c6ce843391be23020c4c3030d063b945468f471dca21cc0c189a080c7187428090950311015e0da865b06061a6402b86950b32018c4dc883280c71a640c786830b321a5402b8433073a47ec2b187cd23a2018c4ce869514ca218427b88ef07e921860868107152613ac32e80ef0a0231ec63c8dd5236a198a219ca8108664a32419c99d1521196e0da869900ae158c34a85990d06018c0c78f47080247447af86a9115a)) (q (ReplayFast.packedGroup 6 0x1ae05d86e300d6043c525417f93be0c34550410f82fe01ac37181af02fe043c1b48367257a00bc03586e30176277c18681f385862a820d7c0bb035e1e4a0bfc10f06d20d9c95e802f06a201ac37180bb03e62d141ed817f15423c8c20187c1040f40e47bf417f837605fa0f9c1bd02ff0e744b5859913be055c0ce806f07362b4a08ac0f90935043e08a92f5021d045603586e30176043c2ad85a1022a25ac5a286cb07b6459469686ac822b043c2d0851700d61b8c05d8cd5037a0ebc4b583e313be0a2c5e4806f15a6082480b91eb194e2d745b1843110d9043e017806b0dc602ec52389df02ae0c346408aa106b64172035c6e3017601ac08a817f06d20d9c95e802f021e4af40178695005207cc09f83db22621ab20f9c695231a04fc1ed84c30d5a266431f81ef97d61c6a087c8d5021d045608a817e83331f1c521417f81761b8c03582c3005227ea08ac06b022a053697a802e822b01ac37180bb005204540a68f37027e150c7b4414d822a00a409f83db0d5a19441db413f85862a3a08ac695075e235457c873507c6052c309861b035a1bd44d4410f875e0e7408a406d838a1f0484e858880d71b8c05d806b06d20d941b392bd021e0e4c530859700da0c8c1ed8a371df61f643bc86b90c360e6c506406d8b2e01b41ed8a371df61f643bc86b90c26186c99f8a0c80db245403686ac821f0da41b392bd005e42dc087836906ce4af4017813f0645043e1b48367257a00bc08786ad027f0f6c52381158d2a272c39a861b073626a2087d2bd005e1a540368a47120101b61878ce880d71b8c05d806b00da0c8c15a8cfb202e18f4521406d95263362035c0bb0dc604540f990b7005e16842cf834509920a2c1ed82b5055a0acc1b981bd00d606644b1863d174a17a48f5896480d706f4362865509be167c67d8b8b17922e1c9ab81df194e300c31d863900da01ac387877f03de081c059810f084a1cdc23f86e70cba05fc0a6813f0656131422385c083e707cc0178cd509920ad467d863d06e3405c4eb41f383e60c8c1ed848f139507ce34a8735091e184c48090171dbe275c10289d8822b02ec37181f3216e00bc26483db06e604541b883e9080a0dd64938a6b23610dce2cf89591372405c59e437181761b8c0f990b7005e04542658371257a1a341b987350c26186c138893486e319541b8837523b622ec22f82708997249c08bc3f119e5045632a8cd91792045c08a8c7f1806312c3468b0b23b5132635683e7076f18fc67d41f381760edc1ed84c9005e195466a84df1202272c80b89d70c7a479c0f980bf09b513261ed8695091e272c39a86130c364b8c4d4448f8d2a06b41ba8cfc876f1ab4247802f0caa33541db8900891f1ab431f859f0aa21a5436987dd0fb21e443bc92150a361ae40a5842d0c2606b448083b708e10f9e328897306ea25721dbc63f061e02f46cb8c2f09561942186c181037616640ab8f131e9d07d64eb89b9120104d654788f3124d02ee1db80bb231a2db418684cb03ea015c26484cb076e2db405d81f5061a0c14208875d0212060420383e701b2141402b83ef0dee4d049a38a2f01d2196c09a430d8996101c1db8b6d017607d41f0840125be015c4fb918d12f620bc096872312a2034650080d125e225120fac7230a0a463452e848f07b61b2c02b92df0802195c0fa897f061a18fc208875f0ec63b743dc86d30cf61a5430988cf131507d619a85a303020f6c02b83ef1f162d642b581b9106a28841ea8e9d03e9123e20383e301b214148c6805716e2260c0df83ed091e1a3434a898b086a476a5b8cb75063204d407483ef1ec63abc9a34a5d80ae29741ed89f5061a18fc737805708221d7c3b18edd0f721b4c33d86950c26233c5004a5d80ae27e43e8cf1d00ae1d7c76e896d0923281c50040bb880e132c1db8b6d01760f8496f865700521242264c6f71301124602b89f713fa1a5c904892f0fb227cc3bc8d370d7225ec3098edf0ac2141c238849113fe10b43e840bb96e20f6c96f84010cae02ec328805713b6101c18283ef1bb646cc6d640bb80ae27f44fa830d24420c3402b84c90176138c3098a5c96e3291c5b84b7580ae3e245058b8d15b21a3434a814b257a28f25b8c057113a2dc4746898696e3015c7c48cef14712dbe16183e096db0edc5b684070587135c06f8ee50866065c202938507c607e43078d1f044a406c0c88663063208247e082c292ef03a44bb48cf8a0243621dbd017076d0bce219938505e6233a516d04506720da41c8440b8736363a179c65704420bca1dbc4cb076e101c1f08b6d00ae4b7c32b840b12161bdc488440b80ae102c4fe86f71459102e18a840b258d22de02b813313fa3d44205875e80e301c4208440b9dba015c2789209240e22dc2054b6d880e3b941f04b6b86a21f02523c56323310ede1db84ca92333b743b9805709e24bcc45b8a22913b015c4fe889d13f10ede1db8057080e291c1ed89db0ca22464957407789e201da523c057148e1d7c76e8133122f27f48f389f8876f015c0d785ad0866065c2028221122e261c47b898309e20c548f38c0d0fb6184c3dc8edf076e408248bc917148f015c2038a930821245e02b875f1dba245c4898a3909e2481c45b8a46922f1d843a1875f1dba2d9402b91e7122e25b484f88dd141e390495e839b06ba3d525b2c36706b6) (ReplayFast.packedGroup 6 0x2d940cb805711ee0c5422386bd1315016e371805b1496016c03b86e300a201b41f0817f13be2c9c034896b1fb602fc80b8b5c80db02f402d806d0dc607ca036c0c100da016c03b86e3012e06f42d68b44812f014409f8097005d04fe034859902ae0672060c05b017a1b8c550406d80b601dc37189de80b701dc371805b056a02f4371805b13f60b0c05e86e300b627ec2d680bd0dc6016c4fd807700a201b404bc55b0b422aac04b406d8dc6016c51b86c500ee261405e89fb00a229841c9859725261f643bc91e5141a0e6c2198a9320ba09441ae8ce880b71b8c05e807700b60f8477282b31dca266202dc6e300b601b406083db0d5a18fc08d814c8183016c0a686e300b602f4060806c826b138c2cf86c5037a1d52060c8d5027d01b602d86e3017a01dc161899880b71b8c05e807700b60f6c36586ad0c7e405c32887b101c62dfc060811b005e1684555806d124e3d3454d411b8d2a07ba02dc6e3017a01dc028805b018242dc017855b0b422aac09a80978866417412a80968183167c0fa405b8dc60f8c05e807700b642dc503802e80b7168c3718051102e20544cc8433032e1404202805b270a1b6c3078a2d0c8e4124115862f0ac20fd48978482817b014403480bd01820c1436340c180ee02f40ec8b52817b01dc37180bd056a1b8c01486e3017a292c48a811b07b61ab431f90170181046e03b80bd0dc6292c4c28a37202e066205ec0770dc601440dd80bd023615641b9818100d2195480b891f21a61184958411b93be27041ac811b13ae24bc04989a88237277c156835913821a5c04984771352052c967889f0f8502f637180290dc60af41ed86ad0d9606ec03b805100d202f40c08327005e156c2d083e722ca405c25840bd9202277c05e8583023618fc4eb868d11f225748ed86550952303a15ec6050dc601dc0288359202e0d6c5a282bd12d50d6e03481d903760604193802f06b601a40dd8181064e00bc57e848e86b324044ef858306e103060608a42864f154c1ac8157064d01de1b4805700ee1b8c028806907c23a9c80b845714a62814014891d062a13c420886990ec5115e03b86e307c23a9c1b4805700a2115c4fb869700ae02545c689f288af04cc1b443b58d2e366a1b4c3b500a201dc37183e1231a023c753879300522a0c1b48a9a876b01dc371805100d20f847539017076a292c4b58aa116ba06ec27887091ed90ed61da8a2b148624bc04a8a0c876b3a9c1da8457005d0ed61da8963129a211c90444578ac6143c32a845b1f550ed62a883b51506237c0af81d4876b160c0918b1e80ef014404883b500ae01dc2648457140a3d7402b8ea71482247452984f11c72285c30d91eb2446296222bc3b500ae01dc48e86e308ae0f6c98144579e8e0f8a1dac051012201dc3718a4b1e8e01dc3718b4504f20ed21f6cf5d0b7d0ed6371896b1542405c15ec1cb16b901de02880911e8e014415e805707da13241da8077147228f431e86950da61f6404a8779259e282a03bc457012a01da1dac18b0b420ed203bc2fd00ae237412980771425115e2b1896d0fba1e449629214888f1eb422b853687db3fbc1f682bd00ae1b8c1298447243e28f21f6c2bd00ae1b8c2cb869507da0edc4fc831513390fb634a82bd00a21b8c5c6859700ae0fb404a8a0a87db015c1f68a9325190af637183e3098228dc15e827913f50af6371891500a20af426584c50725132e52191e70fb61ee43e984f10b3606fc28585e9211602545228479141a13ec7839076857b281c2d186c514c20e4c28585510b2e2d343e987dd21161e4423c851b085a140415e44c184f21302264c5631ff513063719017098200bc262c16f137a1eb2260c6950982237c47144c18d2a15442b192d289631f343d88c0e89373e1448b448f80ae167c34142bd89620af4259447f9196015c4254447953e015c500443180ae27e2212c95900ae244a1dbc92700ae242a1bac16f0edd0dce0178de913450da64978a6686cf00a45334365805226621adc95907e20dd21a8c1bd0f550cae311851a8647296c5a6430d8a0a25aa0d7cbc719c608fc65240bb979216c4601406b8a1e219a028c0bb00d61b8c02881af056b0f844c285591456292c34b82b50a1e168497a8915202e47ac5218331148a166c31e920913f603b489087d30a72130215aca4b130a28ac4a88b50835f014405d86e300d628ac5259017148624bc86b8a0c80a31b8c03580bb07c201440d782b502ff05fc2d0850f23e20cc43c9417f805e3b940bf42b5817601ac3718051035e4bd415642b3815a2a0a0d7c3e1231a3a9c3c9802915062a6c90487dd0f223e740a6405180d61b8c1f080bb035e0acc4b58ee502fe2a84017855b00a10ace15a859f056602b44dc8370855b37a401786d91dde27020d7c06b0dc60f8405d85631d4e0ab4593896b154206ec8b1802f00a316840d78b5d00a247ac5b141af8caa137c3fd81af16c61cbc3c18e6f13690ab603586e307c202ec1918ea7124e06ec4a685631dde00bc18682ac864701ac05d86e307c23a9c15986970b3e158c4dc901715360c340dd859f1372227c39687c30d7213443098aff1dbe2d5a186c14b1f510ace2cf89b905650ad64a680ad12010ace80b8b1e835f1de40d742ad8d2e167c44f81d10f861ca43ef920912c606be2929265119d043e51a86f1131d))) (q (q (ReplayFast.packedGroup 6 0x22a13ac14b02990326064895a84ab1a544e841e98d1a065c0f3855d1355027e1f8809e83bb10745dc40f78a9e055c0cc408387f20e7404180f683334d947584161924a054c54c409f837a1b142d481dd269e49043ce879f02c204243a9819902ba054450e83b90e9e027c9be81871f71047631f81e90da63b3408e41f383f642f431741ef880234fa0f4c63f018613b482a419d833a04720edc4d51d3a104a0cec1bd0b19066628585970e19013e027818380a21b92027c04f031e0fec5b2814c82b7052c0b786f302f601f20a9c59f033905362b28ebc8193167c90e89430f3d02ee3ca879f1dba2082027c3dd0176013c026897f07ba014451283d71436155c592815b143d013e05d80c9009e28141fe83d714820f7413a404f819202ec1eb814d13f20f5c31f8051147e1644420883f243a06dc3cf856d0ee63b74369869500fa054c489915302e2013a0a9c3d72542281c51c414d8d8a032405d815300a2280c028885710aa0f741eb814d1236454c004828104a9053631f83dd061e36943288a07083a01f46fd830a819302ec1eb8051019226344c78983037e48743ce87530299054e2c881ee829b0fc43fc40c9817603241eb8a41260e014452f922b1c32066452940c9817603241eb8051147e48743ce81090b2206041ee863f036e15c436091c303b60fa4370841d22d20bec1728cc2827338b489640f99d063a52064c1bf11ce2bea05dc3dd0176053402680c907ba01444dd8555101620241eb89b3164a26dc07c899322a64d447f9818300f903e61ee8051137615541eb89b303e64d3a064c14d0176032409c83dd009a0f5c85b807d01f229cc1fe81e9083a281c026865115da18f40a940f987ba013485b807d1dc61e7c75a859f0d8a3fcc7ff90df036e1a340a580b101f20ff420d90b10c6e0ab42d293490a5a11048a942ad87ba220c8a9804f9eba013a09cc0bb029a0f7402680c907ae01444448af3111629f446a83fd22a607a403e817107fa0f74028841d083604e42d284410a5a0d7482e41398ca204e40a9cd1119ca0b3466940f98c7a281c53b40c987ba053402680bb07ba0ab42ab8181206206ec2cf8ee30f3e3ad40e9809b0de6054c7db810d07ae0fc443f887d01e603d417286eb15de1c0c06480f909fa13b41408cce855b0f741eb805115e642dc57d807d0e5a3b748f38a07160909d60f4825584ea0bec20e841b1ad507d69a8807c83e74d4438841ef8c7e06de99a921c83672bec5a5417f85b240c20a6c2fb0e65046631286e081770f741eb805101760534026817f137626cc08c88fa82ff01440bf8ee30f3e3b742c191e7127905fe4a381df15e505360a680bb0b3a0f5c028817f13e224244ea855509de354c411417f82fe01446a089d282ff487442f879e829b01440bf855901760f5c0a6897912c24544717882282ff0f7405d848b0ca2038c413414d87ba02ec24586510186038c3228c0e8237157421d40bb87ba02ec08d804d07ba0f5c028814d128e24f40add3510331053620d83071ded046e05d83d700a2046c0ad814d1211056e1eb805102fe056c4f8417f8b3e05fc0cec6b30f3e3ad476e8ab682ff01441eb835113a5046e0bf819d0c7e046c0cc419d87ae01444bc89611dc606f43cf8eb50b1a0666503807c82ff0c3c399415b8e7227520a6c90702d623fa05dc3dd07ae01440718651029a01f40ad841d083605fc4a08b0515da48742798ff30f3e1a3475a8fff029606642ae852b08c202ea0ccc30719c105fe31f8e2312b625bc0b5d2ff242d056e09f804c829b0f7432880e307ae01440a6813f0c7e1d9c08d8902829b01344db88d515d904fe5b989710e722d2a068c59b0d69022e1ce818f02d6022c0d940c1a68a1f4a05ec51700ae055c0ad40978d2a1a6c51a407794b2015c5b1406d9542015c502405b8b2e1b0a028c6e3017a016c02b806d00a228147728b6e80a3016c04b806d017a01dc3718051027e0f84772805713ee03444fe892f0181034602b8831105e04b496f840101a2015c4a889f6827f016c036805700a205341ed813f09ae130c2018f231efe10644ed830511c240e45b58d96827f05341ed86cb00da016c02b80bd00a220bc41889f508020cd40bf813f1402143c2ad85a11c4e017473c81b6827f015c4fe8695027e1f54919417f829a016c02b80bd07b627d431f809700a201a424885590b2e1a5489086d30a7a486c3ee414d80da1b8c161805b00ae02f44fc87d1113904fe02b8695259e030604989f2812f01b402d8057017a01dc371898f12f6135c4c4809707c2130c2018f7f12ee261a04bc05b00ae01dc03680bd12f61b8c161406d80b6015c05e86e300da0f8404b8ee51409025e371806d07c2016c05e8ee5076e405c45b406d80b601b402b80bd00a2025c502891d080a16b421983151ea2290411087610e86427c50b839b04a24e3a04bc05b00da015c05e86e3012e0f6c2d689f5105a0edc80b932f0c8627f448c875e812f016c05e86e3012e0304212805b00ae101421986e300a24e148d1860f152646941f5840a81831b8c05e805b00da025c202819716ca015c0288069062a3d443ae87610e921de47968ea105e614f426883b30d1a4af41f58a3c812f015c1db8f51202e126a036c05b00ae02f403b897b1dca016c03b8057017a25ec4c786e300a20f844c18405032e) (ReplayFast.packedGroup 6 0x258413a8ae882f7062c2748924829b053403e80d71c321e7c71a834503d205ec38d88fe83d3230c463802713a905ee0dd83fb073201f4027889913aa095408e8ec11365053603e80d70316265c0ab8ae91531035e03e814d03d205ec27480d683d3053403e817b0b5e07a43ab89c8833f062c4d08521151905360cf824302b6053216cc3fb1ada0d4412d831b074e013c03e815b035a0d6c8d28dd5117d090e0cf807d031613a49a8892c833f01f40cf81e926a224220cfc19f07320fec0278ec100fa4d44026804f0485067e03e818b26a207a44d040279c321e84796879f1c6a3ad43ce81090376153c0ab883b030240cc9228439111a1a440cf934b0136009c01986f90e961b9c197850c84870fc412142cf81d240d427e86351b560b3c6be424385f62072107c69d206d07a60de88988383164c2b7419d8a220b2207fc0ff041d062e05d92ec828719946dc40bb8dde02ea041c18b07f207ac77a8e1b01063a6c8b040d792964d444ab40bb8176050c2c984051dca035c0aa8ee30f3e1e8475a87791e5a4c3c82781e9005d035e02b82d9139502ee05d814300ae035c7728b13032e101475281eb025a3f5c0ce9271081d067602b894d09e627042d781771646067405e911b1909050e77280bb05e2035c771879f1d6a050c0aa85210382090c9238b4b16063c02121d30f00fa3b8c3d08f2d02aa1de4662904e8383491c1c04143817604b417880d7074a3f5c1fa840d0876106420882431dea07042bd81c302863a3c80c8e21228a0afa0e0cef50382395c2bd8f3a848702ec06b82f107ea106499380bb01ae0bc41d284f307ea103420880bb0b4a04b47eb841905e610ec1fe81971ebe0bc406b84330cc60b740dc81c10386395c71082428877107c18b88ba8867173c33086d5068510660cb83fd20ba0e5c1cf82bc8487169429684270882008c121839f1cc1090e2ab824324c510460cb83fd083622ec0f58ea51cc2103e9218104881b3b8c3cf8edd1d6a10340268adf1e52479c346852515c510362c98153027a2c721d2c3a512ad0fd6771879f1d6a164c03e817702ae20ec85a8d47163a04f4446804d158a0e7c18b8307191d0e96771879f1dba252c8f380f7129e200403e438192c214844ab42dd8a1e0b7219cc79d0e922caa178cee501ae0bc41c0833911fe27548ae85830f2a2734564879e8673035c17883810b2606f419c834b074a279c3ca879f1d6a0f9e8ab8f14874b4434178438180fa057c1f3879886734434484417b82be164c0bd8f1485e3035c05d89bf11fa0bc403e89c90aaa2af440089c285e302ec4df935113910b6688689de81af16bc06b86e4833b122c771879f1d6a067206bc0bb05e20ff40cb8f591eba4e14772918319163d7c0dc865701ae03a406f8ee322a61e7c75a83390a421e5c5a782d916950ce6771879f1d6a155c19c82d9162a2cbc0ce92791ffd0ce659a8b17164a2ca2178c2f101760ff40cb8f591eba4e14645858101ae0ce41c0855d0242112c977438180fa0acc71b90a6867313b427389e081af322c06f81971ebe035c8a942f1817627242aa880f1026454c7ac8ee5137e2c9406b89c28567164c2d7807d08ce0f9c28f42af88420c74157424381621e9c79d42118c6645a47eb40bb81764bb2103c3390721073602783071b1905c610483a50b2605c40588a7f0c6e1b5c369840f1f4505c62c981d3039a15c40a581711d7d05a686f86c50dae02c417840bb817605a40278307229105a605d830719ea013c6c640c9809e33c205dc0c901763b8c3cf8e3507ea102c103816882e31a341c0416987fa08241d28317009e065c2d690b1072239844a987f312c20cdc19c871b03fe00bc351821102e205a40f9862f01420afa103c557037a0ebc1fe8209074a0c5c0278197216223041c88e610566254c19b8339100607fc2e291d30be2191c2fc827112e20844276814b007a436c0f980b1194507fe2ef813f9e4a1b8431886250581032605d83fd009e07fc1d2825b027e081c771879f1dba38d475a893d12c2103438d885f0ae23e8c0179157019104fe0de83af1dc61e7c75a85930b5e065c46083910652090c026882303a206748ab813e848706f4771879d0ea6155c02786c505661d3c1dd8247059a36320ffc0bb07ea1bfc1cc88c10442090c0ff893284873b8c3cf8edd03fe24e4410852883ff3b8c3d087430ef2223430d91e502961a341c081ff0602090a207c68d02960e0205dc0bb0b5a0e6420788c1121223fc2aa840b04120aca205c3991175081e791820720e102ee37f83f5017623fa1fac39911820ff412d885c8177242405d88fa836f16440db43e78a2e43821f2c04f11350f8e027871887c3014468343dd80a233c21edc04f24ed0af620282bc87af013c55a425b809e096a108c04f04210ee60278efc8767013c834437f809e0dfa1bec04f06f90e06027838086f7013c1bd4393809e0f921bcc04f07c10dce0278be68573013c15c4371803612121b4c42908a10d7627a83f486b7013c2ff4037806e13621acc5970ae50d460278fe48683013c1bc4327809e4702185c05119fd0bce608862c85b3163c27042c380a2336a148c5db068108d611a8290857b065c68f42b58b423462159c04f033249040a588b8850313cc14042ad883e338a140c3070cfe19f4309863704e246ec164408b8aca)) (q (ReplayFast.packedGroup 6 0x27c03f80d701e61e543ce810901b62bec0e5890881e7027c03f87950f3a1e7c084877f1d6a03cc411804d06360fec09b84ed07e2426c07e82cf13d504de3ca9307013d03ce3ca879d021201fc06b80db8366279a04fc07f03162a6404f8b1d223e27543ca87a90e16035c5a584ed09d204dc4b0409f827a062c03f8a9913aa06049b5809f01d6258204fc399031601fc54c87950f421de406b8b4b09da013c013855d013e2b348f2888d0c363744346814b22aa374a04fc8c5119205842508b4e80ff036c04f86c500fe035c0c5910d036e18f454240db804e3fbc04f807f01ae036c42986c5036e48743cf8eb521be06f43ce87531fe61a342aa8199029603cc19483bb052e0e6405887a11e5a3b7431b818b0b2629dc0ab8169063629a42d98928813f01fc06b818b152203c40c58163150101fe04f817100fd027e03f809f01ae4874886879d021205d457d89c282eb214c03f4163a43a210c3cf407f80fe48743cf8eb50742009c39586f280ff035c04f81bb00fe1e543cf8edd24121e8c3dc879d0212058c4df41718336009c28b87a4813f04f404f415d82de157c580818f0a1e35b402e86110ed208aa04fc15d10a6035c0ae9317068a206c40c8555013d05760ae83fb004e1e543ce879f0f461dfc42f87b902e226cc276863d01fa273c0bd80eb11fe0c6c0ba417b8aaa40c40be924282eb228416741718f2a1e8c3dc815d0f3a04240b1cfb70b7240ca09fc5c50b9a04fa0b0c4fd0892410c08a415d81ae48743ce8109139a155c0c0903101d222d41cc83fb2162009c08080eb168e256c81a81150aee4a6a0adc4ed199634a4939407f962a01fc4e64157a3c20df206dc18b10a6266a06bc0d701b6009c279915726d9035e07880270b4a062c06b8a9915021e5492386970f3e265c0ab889e82a3155c0c0861681b715540a8934f0f3e3ad406d80270b4a054c379815782960e841fd828682a705bc23b415182a2036c0c589250316009c432937482a3009c06d85550b264d3c3cf8eb50b4a0fec1d08fef21220a1a09ecfef004d03ce1cc837c81b7036c0dd87950f3e3ad4013859322ae074206dc18b01ae265c4928a990316491c540802707f60e642ae8477086a1494281814b06c622347aa912914c9035e2aa934f0f3e3ad4013859307cd02ce0c78d6d23de3a2a03fc5091dc501d678785b4804f01f476b802700fa153c2c980d702a216d43cf8eb5031601fc54681bb039e13cc45388ab0f461ee43d4870b01e6066c07590a5222a40c40598187030a4b7c37386570df2400403a407f80fe035c013807d0a9e164c2da879f1d6a06ec14187a30f721ea4385879d0e9203cc279813d01d6429488a80b3060e13cc1d792df1ada195c1108b2b0cfa19fc0b187470eda09dc7ea407f80fa153c2c9802701ae05442da87a30f721e7c3b980f3021a062c4318153060e29c41ec83f70d961aa478d8fd5085a15940ab844901b62a1471284f5178601fc237415783160434543810701de31d20a8c0d71e8e03ca09ec4f30a9e164c2da879f0ee602fc31e85690a9e164c2da879f1dba02fc31e8ab30e0a433a06dc4f30b2602fc31e80db02ea127c32b923a81af009c03e854f0316164c2da879d0212035c09e8b1d21322a3209ec15702a2035c448807d0a9e164c01385b50f521c2c3d0877901d604f4818415780fa153c2c980270b6a1e74084909902a3035c03e854f0b2616d43cf8edd031607a478d8f2881af035c03e854f0b26009c2da80f3074e1ea438584f3214a01a40ad81ac827b14f40c3818509e61a547ea86b7222a186457a40f7a36a1a94355923081af03cc1d3818b00fa153c2c980270b6a013c06b8a990f3e3ad409e804d1ada073418b8a6f0c36182c68240d780fa009c0c5854f0b2616d43cf8eb501ae07d453983fb004e13cc03e854f0b2616d43d187b90f3e3b7475a818b02e22d3453286c126324002079c07d0a9e009c0798e1901ee05440bd89c90f3e3ad414189b107b21aa432c415181e6009c03e854f0b5e386407b80f113921d5c4df411d873212e207bc7a11e5a1e7c75a879d021206ec0ab818120661fb492240f381e6062c03e817b132a3c6c41d40f380fa062c0788a8d132a03dc54040f199ea0d4206bc10d0316164c09e8160804f009c08e807d1a8e3b2c03e80d7023a009c6a380f312ae1aa40bf83f30fe248743d087790fde1e8c3dc8ae902a205740a5854f01e241cc498417f82ee12dc64440f38316248c340892c804f13a403e82551c321e7c71a8027219a0aca013c07d04aa38643cf8e35023a035c1d7854f0b2603cc3cc851d08461a544e488a7004d03ce08e80d70d520fcc03e82551c321e8c3dc87a10ef2153c0ae815102ae20444e4880d0d2a03cc4d8831b01e205fc1cf89a482ff13446cd817f1bbd0956274811d02ee035c03e818b0d523c6c41d899513420acc843878f07b21f6435f899281e3186c07886b68487013c19a83f307321ba412183b8823b05ec06b40f383760472078c53d0d621abc83c90310cae0c0407980f115aa19ea121ce5b068107be1cc81ee82f701f42c9839903de0e6419a854f0b6a1e7c71a84870dfd0536027833a81af01f406b814d048605ec0dd825513ba13a44a5424383d206ec12182559dae2c72121c9dd216a26fa0f4c18b15021a0454c414d80fa035c0a6817b05b2) (ReplayFast.packedGroup 6 0x1bc027806707b2014403f815d02d1019e037804f025a0f64028805d012e0fec3fe8d6d21621b84608860f0166020c2af817f01aa036406785a702560f94307805d009e025c33181870756051403341878c1e46848d2822a82ff01bc027805d07b21ff460880b30abe04b41fd86e11ada183c041808f80ba013c18d809702fe0eac0478e6126fe37ac204417f8c1e38248d281308077169401d414787e2051a0bac4fd20c505a651a89f7146626046e78a2882c7155488685910d2e48744c1923f0f4225440a5877900fa1aec0b08477147614c451c415da21a061a0abc0eb01de27fa0a3c3011b1d044e6c78d9318ca044c7bd8d98827f13d43014015802a2f543bd41218bae04fa089c2e705b60bbc1768d6b18ca321c6ad40f79e5a1de43f540e98ab6195478c84df256d02260aa855902fd0176371808900ba0c5c04b80e9249a25e2074c05d02ae022418b809700fe493448e40c1946a009c59d40af8ce2368a044c6e300ba1744044815700fe017404b83fb1cc204b43708317015e065c0c8905d21ae3d740f58ea51cae30440e8810509a6152c2a6812100fa4dbc36440af80fe0fec0578a8b12aa2c6c18383f119b902be03f80e903a202bc2cf80ad10ea03044cf40e987f604b43708ead18223bbc03e855f1ce23eac0a58e8f120a1a5c587825518a502be08989068113017418b80970112417407b80af01d2215c0b1830714660ed46c681471de903a602e8089015e03dc18b80970b220574027820901921ea43d1870b0f721554074416387f6025c0cb82070412013c4a988c12162398418b813f03fe308432485f90be20f5c99f803d0c5e453488240e989e60a04183865703da03a488280b1124105761fd812d0dc2017404480f7012e398418384f3012e017418b819703d63a9408284cd1b2502be07b80970112230411083fb00ba065c4a990b1062e0f640e2852f202a16b496f907101d2148c32b84cd04e6057442b8a33015e0c1c34b8d9b1b2617cc89c8d9482bb0ce406440f787f6017404b8089032e254c82e88c12162398418b87e7123603dc489815d009e08241038337027e07fc8e985f90be20f5c99f803d004618bc050910482bb246c886891081ef0fec04b90b101ee23dc460819707b240542d692df20e2148c2698911261e14dc03e40f78fce1f12044c05d062e025c926805d062e025c485808911ee4da40f740899236164402e83fb062e025c0c78ead0652022448981bf07e2058c027815d040e01f407b8ae902960f6a0b1d3a90eb102261fd805d012e063c4a98ead0fce42c4730831707b23da40fa833f067a24440118089041609c409f81ff02d217c43dd897482af017418b81e8822725540568978816b02d446040c989e649ca05ad2df1c12405202ec09700ba33d49b4817500de014402780b500fe26b40e68adc816b01bc0278051012e017467a9369036d01d60758c4a80bb025c371805d02c601fc13589790192067a037c09719e1017603a8097117605d40ab81ef00de2f2405a927f189649d45c4846b08d2017467b900f0226300a0f7c913121624746e7891a82af23dc4c1898f131a1c744bd4075812e22ec0ba93690dc607d496f81ef0602195c6bb80750ab209d40378bc924fe468c0ab4275923a246c75893a91d6501d647b898f00ea2632135c3131ded09564af80eb152d05d61fd80971ada1dc42b291a10afe05d211dc3471add08ae00981ac82c7025c0b141f587b20fdc365801083d3025c9b441cf8cee34120e6c0ad1585046e442868d0f5e052c08d41b38d121c4a0c3ca0b0d2e492496740978dc6061c04b81cd073206cc1cf81ce83a306945aa41cf80fe2b0c565874d15b907361cc8097030e0e7c0dbca091416285c8868a14836706cc1d0807f073e26b20d9c3a111d906be2a88122834b274c0568b1a833f257c5e289548333384c79785b280eb16442aa861b09e601d20c3c41b0602452206dc1af01b62f041208cae830b0dac79d417f9f66387c819413d894e2a8a04bc6e3012d006601e88ac802300740088009003204f206dc1af047a08ec5e640978732036c1cf83a1012d054630d8150812f01f40c2841f0d5205fc309809725ae0c04674409780fa009c70c87a10ef2025c35c4185830e009c4be930f141105461808dbc81b73b941cf839907424b7c20f819901b605fc4f98a6f14c626449238a6c81b70e7c1cc83a125be107c0cc83d901b605fc0c38151121a0c1c07584f318923dec6704151830a24c40a889a481b70f641cf839907424b7c20f819902fe036a0ccc6cb07ee0f6409b8d6f0bee3a1487388ac81b74b7c32b83a10732036c0c3cac3135a28540568adc81b715540c3897d1412285c7a085911d6215740a580db0f4211dc0348779141e404c51385311421061e2aa934f0b261e74084855d030a269406d80692026040455f41858aaa4d3c3d087790f3e3b7488f89af0d2e2b6c8a4417f8c360c04156417da26a39dc899417b8abe143c0bac18f1d1635b20b8d191234105a621e868704d5058e1ec8cf0826f35bc2e1813682af347465d413d88fa24da09bcd6f1d26046a079d09d1ca2137206dc557225a1e8479680d78302069204fc35f272101fe04f81bd00fe035c013850f0316036c55280f1033e157c1a580b31259036e013809f0b26036c1d087950f3e3ad43958f1481b7)))) (q (q (q (ReplayFast.packedGroup 6 0x21c2035c06b0e2e161c08c864c80cf1574012804f07321cec1fd805d00ce194409f8139012e15e4370809f1a2504e609c916a827f45a431986e0827346e453c409f86c2027a08bcc291929019e037802507321cec1fd8066812f39544384067a65210d42818f55071e0e44859846c804b01bc041805d004a019c41a8837143227d44bf921d221a1a5c7a0879d0f42286c0a5877f0ef24b3c96f85290cae058423b8a21222e287a033c02500ce0e7c04b815d1412033e184914a812f15741f9806701060e7c20d847d25be107c02e88610272076a033c06f022e0c740128083028e0fec09690b10dc2195c033854d1d621e7c76e9217019e28a2033c3fb025a1b8402e839300ce1694328813f1dfe45a40a0828e80cf025c0338bff027d051e0378117007b020c2ae803c8257017409f83bd09a9045e012811702ba05ac51441178aba1f3c96f805d10c204aa012c55d004903ee312821c804b0174041811700de00941cf807f07e642c409c814701f61e543cf8eb51dba053c0a592070d1a14ac2168697227613b4320414f8b223e8c8884147909e42c42d280672102496c0a38e911102171c3b583710fad051e2d292df2102496c74b84f90cc504de92d843d273643ac1ea411780de009418e839f00fe0fcc210812d25be04dc2a1925d12a60ef41df811700ba194403f8d77112a0b343f1413780fe00940378083007b01741f9839f216204e418e92df084200f477f80970b4a04dc0a0c601166d04de61683c120720e3c1258130812f3bfc14a403d873e4b7c02e80971d3a1352012c55d00fe0fcc01e808300ba009420d847d25be195c20f852910c204e409b80fb0c7a3394658823d02b504de02e8861025a0fcc11d80db003211da01ec55d00fe020c02e80250a5201bc3e7805d10c24b7c6568137047605040b98eeb007a04c4704822e827f1e3464a41398ca2169442785d51d0644e438b91352266177c71e81c70c560f52012c08300fe0fcc02e80252296106c096855d10c232a414c829b180a341c32885d5095e44e40be402580fe0fcc037859100ba4b7c09c854d09763ac458c8e090f3e009475a8edd0dae15c40e980b1027e37648af8131083a221a09fc1dd166104e602e886100fe1f3c095c3f300ba108404b807509aa223c257862510e501d61e08b19071d01be041805d00de01d4079c73b00fe286c4fa80c99b9e25fa03ac06f07f6017409686e101e60e7c06489f5121e13cc67b8f7b00e9032602e808300de0fec09686e10aba032208bc50f0b4a2ae41f28662819303240e080fb0a4a420492d8bff027e198a07dca7715c63e0c4db40f380de020c2c8805d0a52045c07d80f2822f243c0cc897e81e701bc02e8529010601fc06480f30626452a079c05d07f604b4370872100ba14a420e8cad230a04dc292814b0f2a1e1c3cf931f14ed032647d9247127501be041805d01921cec1a8807f05ea01bc3ce879f0f5204243bf8edd0e1618fc90b891313f213cc5758bdf05f228ec32b932322d903261fd808300ba03241cf81171dfe03cc2a1925d097610f4123842107260ef419e812a81e7017477f839f07f603cc210824704b20e3c0c9843d0fc205cc29540f380ba03cc1c9411781920e7c1fd812d0dc2143c08b854319e2046e02e811b0725045e09680d900ba06d4598811722d1036602e8117072503261fd812d0dc20174064841f0836036410b821922be002402285c5050a30b206cc55d036a43f420986310ca219342d2871681930fec096805d01b2157402e872100ba03241c9412b91d244dc9ce40f380ba0e7c1fd812d0dc21074079876b077a48e4292939c81e73bfc2a4819311d214ac293908124b64e6c21e857b0cc6002490880f307a9046e20e83bd077e13549ce84a51771045e287805d036a025c20e8ca916623014318829f176a341c2d2865081f7157443040d990c2085c10c82e10975032602e81b50642025e02e926d08262ee444783c50b4a01aa047d2431441020e86b817a80df1644064912d11ed019e899913503260e4202ec06f07b2013c02e809707f6020c037804f00ce0f6402880d9155a297c59d8b55011e159c4f8408f80a2297c55681bb009e0fec1ec8b3b025a1b8402e87fd1ada3044059855f00fa309c058808e81b301bc1fd806707b2025c03f8a05022e2902033c06f07b2013c02e809707f6019c041d05d0322322c344406780de013c09683fb0dc2195c04b90b100ce0f64028805d0106036407d81a502361b24028804f114a1b140de859f08b20584596814f1665046e027805107b2069402e831b012e046c0aa859f03121a5c2ac87dd0fb21cd45588e990ea2184c29e81a313de0d3a08dc04f00a20f641fd81a50d8a06f42cf812d0dc2195c04b90b100ba06243e987dd0f223e7403e882508b205844f2853513d103ee04b90b100de0f64027805100ba280c4c68a3f146606fc76a86970d8a01f442b845902c2278c5288a570da6166c07d40d9810601bc027806707b2014403f81690b22013c09683fb0dc2195c04b90b107b2017406780d902724cf206cc555164a11644c340cf9082058a041c06f009e04b41fd86e100ce0f6402880970106033c2cf81a501b22a2c4e38ac30d92186c2ac8735023633e206cc0d91f06311a06ccbc51359033e04b83fb07b2014402e831b140628540a38a3e8107) (ReplayFast.packedGroup 6 0x1b7c8388017152636bc1f5884080df013c010805101be109c0078b0900de477c8eb92bb04c2099c0ce406f80422c242e490ad01bd013e02788830b92175c32983e10041009e01080270dc62362027c0210bae17243268b08804f009c58688d1004f008402885db0b921a942eb80270e462c2403a864d00de0adc6d44027804e1e6c01040278b92122c2eb864b0042176c35280df084e009c31e91d7257642b409291df04ce3702013c6e30043009c3724017801e008400e801710b61a548f9402780ba0134013863f013e01742eb85c90c9a003c00e8285009e025c18e841d0175013e2eb805d003a027c2e4864d050a01342ed86a501be003c215842922f6030469a821f009e380a060c09f085610a406f917b06a2477204fc05d0bae1724326800f003a027c06e80df084e13d425a409f80ba007400780e10bae1724326809f00ba175c2e4864d003a003c070804d083a0a149d5402790b60174026802711ea213403e85db0b921a9400780210182013c0bc88a5043e3e740af878f191a07543ec829f0da5030602e804d004e23d442685db0b921a942eb864d2601005606f85db08521724475801508c502ee10d80828173205c02b880681671f9c02b87f6813f0a1404bc05d009a003c2e4807f0526013c10f408f8c9a4d22041c5d7003a0a14032407f851e0b14026407581be109c215925680df0494035c05d05f60132032c2c722d6013603a806f00fe01d4026808f01062b9c03281af00d50196041808f009a01d403f8ae71f0626ec34b8889111604b402b86ad0a1e157c1fd83a11ada02cc7d5894700ca160c58283830b4a0a1c0a58167161e008c7d88af2811f020c03f807500ae1ab40478b69009a020c03f807500ae1ab437183fd1dca1a5c57983931e521f643bc92cf0a520e7c0c88cc71cae4172047c6e315cd020e03a8057011d01fe03a805701e21ab203ac07500fe1ab404183ef13e9020e03f86ad00ea3b9468d407580ea020c3718a248107002c03ac075012e020c01489f50106139c2768a211e8a287a04bc6ad1dda464a041c0970106125204bc083144a023e00586ac8107020c59c831e8107014448788350dc61ab41838e53080a286c1f5848c80ff1b8c0058a2480eb02e4512406f80ae0c7a035c07d0d5a015c5114067831e07f40fb91fb1ebe0e74200928b007a0de4874404996b6015c528404580ae2932021c18f0abe143c3df403d912e015c41c4025804a19c43358dbe804b050c6db400b804a002c1cc83a1073e01bc8a5805d05ee0132005c00b00ba0e4c678400b804a01742d783f300161bfc96f86cb009a00f41d0839f083e106c037804500ce010c2ea913900fa03040bb806a808b376410b915f1e7e011402440438836107c02e80670ca23a0c74a85a501b6006407d403d80ba009402686ff0016010c01e805d0dfe002c01284e90105010e678800b09d2107402e8025009a4b7c37f804300dd01ae8938387070a08040358b8508aa31f2035c201194a32bc11b8ca080930a3c0988b07114608d414e8d068017009402e86ff009a012403a839f01061f3c1cf86cb25be017437f83f3084201fc005806b185a17f473d4083804e01f40bb86a9021d01fe1cf850f01b2150c08d40758092009402e804d0dfe01bc067805d009a4b7c37f832100870fcc02e842100ea01fc8af804280ff135407c8cac80df01bc50b4049804a017402692df0dfe0e846b6804900fe020c20e91a3048e06b453a8a790abe37ac7284083804a4b7c772807f00ba01340248d6d07e60e840c7812b0496020c48e8a0509e60c3c07581128107193c013407f8cae017402686370ca22ffc312864d0bf600ec013891d09e60c3c5ef40498742017437f817b06420122037c18b158a29bc88f89ae804b01bc03f8025004e017404783931436020c4fa84e90191023e02e86ff00fe01bc02e8025004e01f450c84e9261e25fa041c3f901060e6412d88ba81070fe40cb81e70b0e064477291831916020c1cf81b281070fe4157407f804a01f4013805d00fe01bc4878ee50726286c279873f023a286203fc02500fa153c013859100ba01bc48789f51c321e743cf81091c6a01fc4bf905f1432090c84c8a1a80ff009402e806f00fa2ba40a586951c321e843bc92cf20e901be012807d0d2a38643cf8edd0d7d01261f992df025a01740c78ead1ada0cf458c804907a20724037915f21820a3a037d0fd03ae1c5471d4049831e0174024811b17720dcc29f400b8016038a035ceff078a0f1c1e0813724ba14ac2a08c1b0509019e57b914a80870ae4616402580ba009405d83f9032e010c1cc86cf00ce22ec12d890f20ba4ca450f8205011d019e02e802500861b3c1cc804f032e0fe4033825b04b20844035865101c620ac147406b80860e64012905d00ba1b3c9944067804a102c021c025017601740218a190aaa019c50d8685164a14a450f839f26524172021c025032e0fe402e806b073e019c1c9812d04b2417473082111066065c1fc805d048e06447b58ea50686395c2ea829122d6010c942406b804a065c1fc805d00ce0e4c45d841f057a06441cb83430b8e175410c811680cf3b94012c05d010600940798025073201bc02e8067063a1cec03f83fb21621574035921d0f3a1e7c3bf8edd242e27e451c80fd1082058451d406b8b4a013c0358117086a)) (q (ReplayFast.packedGroup 6 0x19945cb402d805a01543a081f0827f05b409f414382860b441658d6881db33d49554089898e24d2028c0890caa2d9c0b2807714962c9c0af8de90d5201446fc8c9d02ee13ac4b5918d09c62d72044c4fb025a2c9c525805100ee02245b386a91bd2057c0768177193903b65258f9d0f1638d426f80ed00da013c4b581e114f60fa498c40ed8ac63e743c5877f09be01445d58fab1fae14042228657097e2d72044c08904f201dc0c68a4a81132c9c52589df02aa15640b3819901da01b44428089123e13dc03b40ed825a014482e81971fae10141d681eb072e3c9c1278249033d02262ac8155110a022448f80ed0619059e593816700ee292c772806d0f260224076896a831b01b4302896b034214045ae41658aa22c9c34d8a4b02ce05945a2416789f6292c7728057164e04b403681bd009e015c0de806d037606744b5916316ce143c0db838317c201d40b3818d1c8106f602b89df00da3f2c32a8b66836f156c2d0805700a22d743928518834313940d0408381060e5a0dac003235d06ce2f685ef1c1506c60fb81fb003505be6bd82e31ac9054e52184e31489051e0a38253122a25ac0a98ea7216e064a0a9c959028e094c48a896b021223540c94147828e156c4b581971ff63cd44b1816f12b104264ac896b0d8a24540de810912d23d9c9a889ed1fde2532084c91512d6167c4ac81b104f2249c0a9894d10ea1a5c3e987d902121de41f884d11439054e0b7815312c506c648a896b12b2094c34a85510a161b142cf816f15f22d3476c896302961f4c3ee894d0b461c9c3c8839d0a3606c4216892721be422c05884790a0212ca0b7c63d0b3624548f387dd1e2e1c9c3be81b302de064c46a82530caa383c0da41b3922a1e544b4416fa3ce1f743be859b0c7a1b142b181b304a619540da816f129a24bc86b8934836b137c3d6842d093211ec27d89648367245431e855117c63b640a58ebd129906b62d0850f030e06bc5908e43129a13ac80b8b1f03422a0c0d68b268343167405f84970fd2052c3bb81a0835f16848f541ad830e122c19881350279069611c8d268347068c6ab823117c9068e11f823317b9067e0b586310c4a006a0cec85900ae235a0ccc55b0b4244d43438e8f0569064e0c989010dc6002c483419380ae23da03ec07d168105ee0bd89c0832300745c7418b98c631843358c5e831309dc01693b6830f05ec515418380fa2c8a0bfc0831fb2008a0bdc05702f604cc4fb417d9a1a3dec627417b880e3b9409e817987d610140bac01d19fd05ce2cb820e82d744f400d404f809e00a2061c1fb018505a621f805c81bb43f406e40638ac2018a0b3c54506d1038e60c80e282c700bc51e4161866a0eb20aeccdb10f230120adc07507a504ae09585888187181c061414f80ae04cc4bd83eb1e3a1d9478b921d131a1014185414792d2062c48a41439ab20b5c6c541419ae2370c1718d60818b03145eb404589da139c02284ed09ce2d5a09fc167004500760c1841b003904f65148057162504865a18057147d0136090804c801f003c0264139827a0132008c0110099017602e804c817302e4026413785164302098cfd3009904ae145909c824b0a2c81c411d85163a7208dc28b1ca90466158804c822f084c0264115854e0132089c2b70099043e155804c81fb0a8402640fb854a013207cc2a3009903ce13f804c81e3082402640e385920132070c20d0099037e10a804c81bb0afc02640d98632013206ac0d50099034e13e804c819f0cd41bd40c99a0e32a414d8cda818718c4033400f801e034a060c00f03e502ee007811480bf003c02f40b9801e2712031c00f00c502de00783fe8167003c1ae409f801e4dea04bc00f1e85023e00783e28107003c3eb4075801e39e2037c00f127d019e00785de8047003c011404f8742007201eca9b00ae27f2010c38f044e344a00ec06b1ded005e02e8650801b005c00e800d112e008440a88450316447c434403b80ae20fa00ec01d00ae005c013882f1f12019c402401d801a155402b801703f607f441f87c1105e00743b28f17266e00a43f2401d80ae07f40fd87c11ec620ba006c00d0039009e0fc81fd003f10140cb8396801b014400b85dd03ee007c00685cb03fa00f401081730d4e02da010c01700cd007600b88d280370b0464a804c802f005c20e805d009a07ec0fb84d50bb2172c02e864c802f008400b800f0bba176400f800d0036172c20f8228802f07ec0fb805d009a43f464a85cb0bb2194c25680170bba44e400e4021802e017402685dd03f607dc0fe8417192a105489c8966803b1e2498a803b1bd9005e00b889300ba01342ec81fb0b9607f4454864d0c7e372a00bc05d009a07ec0fb8417082a1a2a00ac5c3227d003e007801502ea037a007c00f002a005c56086e4802f172401085d70c96003c00a8427003a005c028855b0f5a476c4278e1106c60ddc05c80b300ca0a2401388d9119a3b3c424402780ae4ae42f588308043005406f861d002f1b94007c00f0016017402685d70b92194c8bb801711ea215c4728645018620a200bc015084e01444358082801f017400a80df084e003c2eb801d0b92169400b802101b9005e00a85d70b92005a010c64d09f1005e2d2808e802b01bc027802700ae101c01080510bb6172435280df0bae10a4325872300ea23ac00a82ab056e) (ReplayFast.packedGroup 6 0xa9c578861b060207c48c281ec8083002c010812d0506069c1558147055a09dc7c181930212005c2008011031e0ae41d18e61031a04ac1e14021834e010400b833507664b7c20081c10af603cc05a92910736150c01085bf09f6198a05ac00b00820ecc2bd92df034e0a9c578861b0602338c8f588bc8083069c00580410326051c156828305560abc46a8afd04a501060058f470211002e02082cd00ae02d40c9800b04a624744b682bd044502d60d3813304f20b2a031c613240901060998ee50595002e0bc82cd00ae1f940cd850f00161b2c2d082d1080608bc11d8041002203cc19880b5067e0cf403142d180ae04cc48541799f1205e4165429d853a015c4ff41698d9a4b7c1d98335077215ec0b4929b01050a568c8901a814f261c02b8294802f005c0534051802e01420a9c01702a505ee00b817a8213005c0844147802e051a0d6c0170359067600b819c830f005c0c34161802e0582090c017024100f600b803c819b005c0664045802e011209ec0170279012600b804880ef005c03b406d802e01b205ec01701790b3e00b8364859b005c21242cb802e0eda164c01708fd0b1e00b88ee858b005c3c942c1802e28c215fc01715110af600b8a928577005c6f442b9802e1fd215bc01710290ace00b8b568563005c58f42af802e2562156c017124d0aae00b896a854f005c49a42a5802e2912151c01716bd0a8600b8b20853f005c4ec429d802e2a7214dc01716c10a6600b8b66852f005c5ae4295802e275a149c01713bd0a4600b8a36851f005c457428d802e2cf2145c01713950a2600b88b0850f005c5244285802e290a141c01712290a0600b898484ff005c525427d802e0eb213bc017129909d600b8a8e84e7005c5414271802e26620eec017168906e6196818984da02220b2c69f03b902ee00b8a3b00ae2cfa054c1972015025e22484fd0aca024470088db08de15d42be85810bea025a050c4fd089202ec2ae80872081017e90889050db6017c0548be0813f112471285610b46198432f86db00ce0284054901117c24ab4289806e80cf017c04f8513086e019a014c017005100de36f86dd006d01fe03f80dd0bfa192a01acf2700690306060800902c905761808088827f18f409b40e99dce426205ac0170169022600b86e5002e057402b813f1576405c5678ad3241218f43ee81370efa1e449278f9d15a2168497a808901d104fe00b815d00ae2b4c00b815d00ae405c567813f0b4206e40c481df1c8624d20dcc13f0b424a6c947808e827f005c0ae805715a206e400b815d00ae46f480b8f4703122c3c63f814b027e3f841b341b9a16e26a20aec01703722844506813313e6135c192815c837306e480b8a0e8373005c50b827103121b14245859b0c7a479c27181370fa609cc50985a10ab6269c0dc86ec84e7005c1388189142e479c3e9847b0b3616ac2858359211606e47ac89f284e309cc13889f284e7005c0998a0c84e3005c75380b58476058405a415d802e283417e81d281cb01540ae401d803a039202ec01d00b902be00e80ae84d70074437416f803a05ba133c01d19a1098600e8b9c84bb00745cd415b803a056a026c01d0099096e00e871e8033007400c4139803a04e2008c01d0021096600e82de84ab00743c2424d803a3242125c01d2595091e00e88ac848700741e7423f803a421a03fc01d00fd08ee00e85ea846f00741d84235803a3812098c01d026108be00e9070845700746974229803a4d6a071c01d01c5089e00e847c82d700740b540dd803a037210fc01d1de1087600e8e4c843700745d44219803a351210bc01d1ac9085600e8de6842700746f84211803a31ca107c01d1b3d083600e8dee841700746fb4209803a37f2100c01d1a11019600e80648037007400d41ff803a320a0fec01d1b9107e600e8ba683ef007462241f5803a2de20f9c01d1be507c600e8da283df00746ff41ed803a36a20f4c01d17d9079e00e8dd683bb007468541db803a36820ebc01d1809075600e8c9a83a7007466d41d1803a30c20e7c01d17d1073600e8c6e838f007463a41c5803a2fd20e0c01d079506fe00e8bbc837b007462641b7803a36320d8c01d18cd067e31f813683330074681418d88021daa0c4cac700ae282a0b3c01d19e1057611c8188827f02245064035803a183c01a8a9500c904de00e8d068257158c09f85a11d21029e00e815d014e04ac56b8886814f05749cf81910d9612bc053813682bb00740ae84cf033d057600e81670552133c0ae4167803a133c0c64137826e04ae26781670331010600e9071038a1b2c287812a8017246c0058193122a246c7728041076d069e00b86e48197007406541a1803a34120ccc01d1765032600e80c8828733d41a6414182860502062c0d904e100fe12e803e806300c4062416980de406a072cda10d1e369a057c5cb0bb2192c0d8406b8466357a02ec05d0cea02ba02ecdf30ce6368200bccf500d6066400b81a1034e3394052805d01ca04dc0b4863119ce199c2818ce0834333d40cc801700ba059e00e8166802f066467a805d003a221c00b84ab19b60a346548cc9057600746818a4f003a09340e7419999ea017400e8199033f30149d28cda8333007402e8cf5031a0aa40ae418d9a0e336c14e8c0482db405c7684167834e03220b2c2891c4244220afcb951722))) (q (q (ReplayFast.packedGroup 6 0x1ac43578e351dba05cc368863d0c720caa00cc0f5001f003414880bd00a20a44181800f02c6143c2ad8197080a02a400c8e41072a23c405d844509d60814077865d1f2e336402b861304a2233a00cc55b0a1e02a405d82050cba015c038843510ee04f2007c2910606013c01789510b2e1a54321813d017e0e6c2cb8695009e254409e8f570296013428b8019032e101401380bf20ba02ec07892b3066e081419380c100ae003c032404d8a2e006420280bf01e20e6c19388c104a2013205fc04f0ac202240508ff70c3614ec3ba8d89017610b427d8449015211b43068ba0809f013c01d8133017d013e02781d504f2048205fc00d052102f6099803a8173096c0ba4071860603bc03840ad821a0412050c10d15e1002e27e800a810f021c00540938126002a03dc07b00150246048800a813f13fc00540978252002a045c12f00150216042800a80fb0364005407980f2002a037c0d5001501b6093800a80cf166c830402d847200b2031c04700d9017e2f281b280af0a3402b8a38809f0a2c02b8982807710c413a4037853e015c4c4402f851e015c41e4029856e015c402401980760a2200bc227017100360d3800d00de022c02b8051002e0a74014829f0032013c01b4029801a01bc045829d07e2015c0738afd0545005e00b8051001a01bc02b81af005e235434a8028806f03a4005402984e203a4167800a802f014400680170e6a006607f8178802f186c031400d80de015c00b800d003209d41d9857b1c8500660148016801b01440458057003200dc00682a11f060a7a006c037002e014400681770d52017c11f802e80bf017c006c00d0141017e0bd805100ae42dc0c140378032013c00b4019801a005c037808b00ae0a7413a92df0cbe198404b805704e601440568270802f014403780570016027c01b801700be09d4139827102aa07fc096840102ee15045578019048e16842ad8103032a095202fc00d001601f402f92df00cd01f602b817b10a2405c158405f801603ac03780bd1f06160c0c881bd005e029c2ad805e80cf015c09e8f830515005e01b809f001601440378057031e005c13a813d01d602f4921807c802f00dc04f80510016158c0c7800d00de015c200812d002e004403384fb2486402c01786a9057605a42788bac8167482497b9020806f027c0378057006e031413a403782023d1c080800b013e01442cf8057051200dc14680bf09e218f488a870720c203fc1634037873a158c0c785a309ee120401b8395040e02cc2274101813e002c02b80c50516214480b828c818b0cd4200821f23d502f60dd8123125614cc817409f80de041c02b82bf037901be045806f013e3b9405d409f8116015c037809f0566069c2f3800b03be014205bc1970caa117c13780c5071a089430f409f811601bc02b80b70546069c2d180bd0a02343c14f85ad013e014205bc08b00de069c05e8aa9016e02ec400805080df04047ac4027832e009c2b084491dbe4aec05489490bea144c0378fd68203069c2bd91ea817b069c0808135032e015c9218561005e0aec0bb86a9015202f45c1413580ae022c1508101053e02b4028410184f2069a045c08b034d0136026816a81eb141c005408b80a2022c07a85e7020103d6028808b01ea0406102800a81eb0144045859d01ea141c23d865d09c618f43148ae10f021dfc18087730f66022424c867901262ec207ac50700a2022c24584bd00ae03d4271813504ea4b7c1608401002a48d470382e505d6360c80d8d668117405c028808b02d2002c2f3803d009e029c38d8ec3020105a634a855100ae05a401e81231d8a03a415880a71e8e0a320b4c05704f2029c46a817d0b5a0a32045c65d097a015c017850f0b4205a400584eb01de022c0cb82291c820a34222903b26ad022e25e802f02d2002c27585a10a1e19741648057020e00f4398808b26ae186c1468089080212241258075253642240be41698592015c2f3803d009e029c0be8afd051a4b7c1d98401002a07240b4406380c602220bec057014e02b415840ff8b42015c23286970359027e46a80ba80cf112427d85611c4a4c8c9088bc30cbe1984033408b860e1974101405d80ba04da03bc4a7259901b62548e6c80a3069c028800b0bce03fc02b8051058a002a028c0ff00a2015c2c281c280a305f403680ff00ae03ac0dd8051033a01dc27d808b052640cc80b86550e5a0a5c14c8eb50b29022e22484fb0ac2015c086808b1e8e3eac0ee85150afa072c83b809f052d05f607f805702fa070e80b829682fb03fc2b084f10b0a01dc05484fb03f103fe07f817d03b201b47ac8405032e069c2c081c303d61584785810483b303fc03b827f02fa002c18a84eb07de09fc0f08f9282fb069c13f91810bce01b207fc27f02fa002c0ec819701fd07668c0806c82fb075452f817d00da3d748f5417d84fe0c5408681d925720fbc075898f0ac61fec52984f102fa4804520417da5be10040be41d58b5e069a0c9cbf105aa304a095c12b1a2d06363d681a6830b158474341798d2a00ba022c0450092138c14d805714ad05b630d808882a70db40c2414781c617e4010412b83b619a4105410983aa1d6c10640f3854a054c2739017050d02d632a816c80830ba45fb402181c6498406e400b80160aac0a382ad0506008413b8f830326042496f86970082) (ReplayFast.packedGroup 6 0x43c0eb4005813600c2001c0250cda013c004809718a200240b480fb009e0094019823d0112021403c8097000e179408782a903f600ac01780230276071410883df0062051c39b8003038e1d2c00281f7028a014c0e6402b8012013c0128033047a179404b8169021e2fbc0188099015900260b4810f004a19b4019823d009e001c00480350016406c0df85e5079a00ac39e86fd011a01cc02a8bf2806b2efc63b8bf9036a0482004c169004a00cc11e82a901f6184c0558035011209b4603806100160024085404f809e184c238862b0129014e1a48332806700cc027c09302ba009201acf27031100ce315861300f600943368169021e0aa407d8613000e002c01a803320362f4c0278bbb05aa2f3a027cb11009e315416986df18ad013e02986fb0e0204340c940338cda352c5ed8c59183e00cc1208053254e043201ac169055203ec0dc8035196500960b480fb004a0aa4652402582d203ec027816901f600940ed806b0bca0aa40b480fb0c26001c06d81cf041e06d4018406b8bca05a407d806b0136049c0188345045a024413e81b680d705a407d80250362025c0ed40258cee0094035816901f618ac04a8cde80f70254238406b8ce204da012c6770ce2137c059806b00f600940928c6b018e047461a407b8092184c21684df08e201ac049814280d702cc309842d09be11c42f1866b0ce2000403580f901fa310c60e91a3184a08cc01c84f1018901ae02480b30ce219dc2f18001186a045469d84df004a184c216847100f6024c04491a100d502ce0b4810f0cee03ec2f181d1000301242498033085e396400040a98892033a04ac5fb029902365538030802b0144040863d01520c5409b8015017a056c059869703da079c0b1824f02dd00560548015075202040d3813306ea4b8413c8205053a025427d80ea8103023401e80510102005437b80b70179023604080e90029020600a81a704f2487c01e40298bf6128c0aa9076802b032c01481750c26069c095861b0ac20224028810301ee04bc0688011002a13ec2248475010202340bf40f78196053c02840cb82ea186c0448049034e04ac18a805102f202f44a882c307ba3d4412b875f0ec23b7407b92090296047c95e87ad056a001c34380ca82f305d430d8089034e0e6c1ee4113822600f20bac1a7062a05d404482c307ba09940d04175845a02a2095c0b900a100560958014820304ac0804173825609ea0b5c12b23ed03ae09580ea828f04ac0a340218256008203fc12b00fd01160958044815f04ac057403d825600f20b4c12b2745016e095805a82cb04ac9b8416382564a020b0c12b24bd057e095923482b704ac9274159825649520abc12b22990556095918882a704ac87a414d8256192a053c12b014d02fe09580be81cf01240cc40b982564e8c0cf40498256054c278814d11ba137c27980bf00920c54073857b0b16014434a899d0171054e09584f1029a237405e80510d5205920a6c12b09be13cc27886550091048e0478122801f0e74007413d819e069a081cb530205033e2b0846c801f033c007413982c2003a09ac15b001d005e00b800e825b053400740118022003a091c243001d044e2d6800e81df089c00740d3a0f2003a03ac075001d02e61d9800e816f3d1c00740ad875e3882051c3c9001d023e19a800e80ef0ee40074063811e003a023c565012211ba01fc1850c4100de1b5803e805f034c0074007834e03d427d850108a61174003802f0cae01440808133026e18f401e812d017100be22f800701de068200ac0a7040a00da003c5fb002a069c28084a30c96189c00385bb0b110026791800e800f069c02380fb0226005407a80a109f6114c230845d016a001c12a919d03c600bc96180b6800f069c023811301ea13ec2308077000e00240568254802b069c07a84fb0a8e143c2c0801500ee001c00480ad03ca048c5c04015834e143c27d845f08c202d40af801500c6019412e821b2036179430a82610ffe07d2026c65d020d011e0d380f50a02117405a804d0bf6008402384432336028c2d089a6825b0fa477981970b02152a071c1a317a20694698404d816a04e4071801b008e0132068c6cb001d02d605a84df034e04b402880bd1cce10b428084fb01a203d2080c0bf040a041a068c101017e041c904863d01a1040618a83dd04ae0b0a05ac0b5034d0076080801d0cee19bc104412f8806003a096c0f10256069c0448ed10b4202d40a9845f24e9009e01381a68257405c0d341298802003a006c00d2355049e00691ac81e700340794031801a00c2066c00d0199048e0068156824300345724111801a2982063c00d018d04360068110800300340004107801a0a92082c00d14a9040e0068280820300740f9866d041503fe0cf805081df04dc332820081d7158422491f68033158400c40bb812602ea074cea7001d02a604480a10151039e2b085be81b303d40d340d5801a0a1a062c07d011103062fd846c817f003414240bd801a061a05dc0890153074c116815c80e304ac64f8ce70cea348202bd2df001d013e0878c00809b02948cd403b828a06ac1aa8de4805f08dc0e0800e80331124005846e801f069c00c800f004f03d432a40198032009c2b083ec804f013c0b1803b00a2165c34a800d052206042ac802f1d8e05641f783051ec63e2c722875f0ae2)) (q (ReplayFast.packedGroup 6 0x99404486130002014400488b300161b1409f8323023e4af49c5814b15b2029a005c005002a001c00188b304ca03d42b085d30256000400480d100160034007811706a6064407e8609007e016409a400fa4fa0054008800f22f2015c03186070cc6021c00c401181ea0dfc09c80911f4e011a006c5f5016a05cc3d7815300ca034c051837e8017001c459812b0012476c05a800c800f069c0958009000e00bc8ed4007800a014400480070c7a047c34a8b98800f000409b4005800200d2001c005034e000c00080510016001c02e826300fa005476f81008017000407f400580060004002800b02860322005c0010006001c0058136801b001c004808f06fe034402b812900960044077812d024601dc00b82950105002e005800100a2002431e8671017e07bc11586df042a1a5c1f583ef022602f2005c16d03e5001608d80b480070024001800500a2000c05f863d0002002428b81111a4500160118b50800700040048003000a002c00a8051017201f434a801b027e0142005c005001201440448695103d000e00080090006014400080b9001a037c05e81370c7a0384004851700161a7c8be8177002608d410981e903de066c8d080e5042d003600a805100120014005836b006e49ec05e82490d3e085c10981e9005a07ba005c0010012002c044861b0211002e12b8137049a19cc084400580020024001c051026e18f4011811e8003000c0008169023200e400f80510d2e02f407880890c360c440f84003803e0144088800102d202d40048022800300e400f816102d201440008657000a002c00385fb029a18ac0018219003a056434b80a10112195c2f6800d185601040368e6b176e08c4611400d824e003404e818b00da39ac07140038016000401c80028017002c0288027003d002e04481a7003e00e400491db00a2002c26f8695023e138c06784490209002e00f80210012476c066831101ea00840028039003e05a40048db501f60564005402180a2005400f80090085001601980bd0c360e6c04440038cae05a40038029009a005403e801c8003007c0288697000a17ec0aa800102b205a407d8039003e01443498021009201f4044861b1b0e35440018c40804305a42fd8155000e01447068d4f1b0a30fc30d809d005200c400a8100800b000417a801f00a200240108005002a13c4810859b0049002e01d8d4d00be002a010c001007200840b4807d01f60584238806d234a096436f8cc0804300040b4807d011203ec01c801f00a2022c010826b07120e1403b861b04cd008634b80bc8017360461e8d4d000702740064001807205a4005810f004217842fd804501ce000c0278001060a36d2000c471012602241888c33000236c2027c0bf009e07ca022c00900a2058400f8039001605a408780210bc217ec0228015008500963de8f170049011626f869702d2043c31b80030cf21ef478b8045060a02fc2cd8024808b30cc6dd8d39152a049c634403b843a11c410c803b069207f2005c00b0067014434b801e801700cc05e800b002a00e406c8052806700cc0b480bd0016001c2fd8155060a36e2019c0dd02d202f4005803909be015422180290066011202ac4df00a7005405d8470809f13b407980a901a9002e00581550bf6007c004805100870444011d1db034d002e02880bf0b3603740588039003e05a431b800b09e2008c3b9849d026210b423c847b020e112426e815708e615740884023817e13c43da90648017014405f859b0072010c01184490016128c09e4043817e05a431b810701e611ec09887730f6a19f41cd815c8073007c0288165004f1a5c1cd80bc804b04442db91db01a9008e0059076803f007c0118089004a17c412f826500410096012801500460224028802704c6040476f81a6804f00940048b48804b008c044801f02d2002403e8025000601fc06e862504920502012c00903dd008e11681650012207a00fc1a7003e15840b4810f02b20584004802317f6055422484fb0181008e0a083891afd007e00f87c32051007e76e86370da6014200dc30502a234f401c8db280131a3400f861300a21ae43e18edd004a002412f81470162008c00d86370da5008e00284f10c7a019a00dc025003e002412f80c90036009c354401b804a007c004825f028e01bc00d80a504d202bc346861300a21ae43e18edd06de0d5c0d385f30d1a03d42b080430d42016c0b58efb0a92113401180750291010e06180708013007c3468008804b1a3400f826500130024013900c803f009400f80430736007a021c15b2102496c07f807d00ba069c43d809f0cc500d6028802b827e02fa012c01f00a2069c1cd86a9002a06bc080401f804a022400f802b04d500ce43b802f800e1952015c36d21de399c0c686a8804b0e24012839d070a010c35440258d1a0144044861b0d721f0c76e801f04fa0db40d380250ab6016c13583891df6015c03b81230b7a05c480d4025803e022413e836d04d6022430d838b04363a2a004c08905fe002200fc02504fa0d5c034868d00a2022430d86b90f861f243e58edd0e8a3a6400f863d0b361b4409b86c50bf204a40af401f8c3602fc05383110ab20914110801f01ae00f2012c1ab03520e743548447034d00260288089000a186c35c863d09e21eda002c081017d000e0b480330bca009411e8003000a) (ReplayFast.packedGroup 1 0x59c00080510056001400180070002014409b863d116603b413c8133007900160028003000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29028 : (runProg 6 (evenMask 217) (s29028,get4 s29028 0) p29028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6255 := (m.poolC false [15, 27] [46] 0 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6277 := (m.poolC false [15, 53] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 57] [40] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 53] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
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
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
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
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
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
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h16 h23 h28 h30 h56 h60 h64 h78 h80 h87 h91 h100 h120 h124 h126 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u36 := (R u100 Z1837 100)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u123 := (R u127 (R u107 (R u91 Z3044 91) 107) 127)
  have good : Claims4 f s29028 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4032,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z894,(R Z5067 u78 78),Z894,Z894⟩,⟨(R u127 (R u91 Z1611 91) 127),(R (R Z6920 u16 16) u80 80),(R u127 (R u91 Z1611 91) 127),(R u127 (R u91 Z1611 91) 127)⟩,⟨(R u113 Z2557 113),(R Z7791 u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u100 Z177 100),Z4328,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R Z1089 u87 87),Z5236,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u109 Z1918 109),(R (R (R Z7178 u16 16) u28 28) u80 80),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R (R u56 Z2866 56) u64 64)⟩,⟨⟨Z344,Z4741,Z344,Z344⟩,⟨(R u56 (R u23 Z1208 23) 56),Z5481,(R u56 (R u23 Z1208 23) 56),(R u56 (R u23 Z1208 23) 56)⟩,⟨(R u100 Z2086 100),(R (R (R Z7363 u16 16) u30 30) u80 80),(R u100 Z2086 100),(R u100 Z2086 100)⟩,Z3373⟩,⟨⟨(R u43 Z519 43),(R Z4908 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1359,(R (R Z6106 u16 16) u80 80),Z1359,Z1359⟩,⟨(R u109 Z2324 109),Z7618,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4098,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z936,(R Z5095 u78 78),Z936,Z936⟩,⟨(R Z1672 u80 80),Z6947,(R Z1672 u80 80),(R Z1672 u80 80)⟩,(R (R Z2676 u120 120) u124 124)⟩,⟨⟨(R u65 Z221 65),Z4447,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1122,(R Z5275 u126 126),Z1122,Z1122⟩,⟨Z1969,(R (R Z7293 u16 16) u80 80),Z1969,Z1969⟩,Z2982⟩,⟨⟨Z380,Z4769,Z380,Z380⟩,⟨(R (R Z1250 u87 87) u120 120),Z5610,(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z2197,(R (R Z7392 u16 16) u80 80),Z2197,Z2197⟩,Z3452⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4935 u126 126),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u91 Z1445 91),Z6486,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u109 Z2356 109),(R Z7654 u30 30),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4148 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1008,(R (R Z5146 u78 78) u126 126),Z1008,Z1008⟩,⟨Z1775,Z7028,Z1775,Z1775⟩,(R u56 Z2750 56)⟩,⟨⟨Z263,Z4536,Z263,Z263⟩,⟨Z1143,Z5346,Z1143,Z1143⟩,⟨Z2018,(R (R Z7317 u16 16) u80 80),Z2018,Z2018⟩,Z3105⟩,⟨⟨(R u65 Z434 65),Z4805,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1296 91),Z5711,(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨(R u107 Z2228 107),(R (R Z7444 u28 28) u30 30),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3498⟩,⟨⟨(R u109 Z657 109),Z4981,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1497,(R (R Z6764 u16 16) u80 80),Z1497,Z1497⟩,⟨(R u49 Z2505 49),Z7683,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4202,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1031,Z5193,Z1031,Z1031⟩,⟨(R u100 Z1876 100),Z7102,(R u100 Z1876 100),(R u100 Z1876 100)⟩,(R u127 Z2830 127)⟩,⟨⟨Z296,Z4627,Z296,Z296⟩,⟨(R u23 Z1160 23),Z5433,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2051,(R (R Z7337 u16 16) u80 80),Z2051,Z2051⟩,(R u127 (R (R Z3263 u111 111) u123 123) 127)⟩,⟨⟨Z483,(R Z4857 u126 126),Z483,Z483⟩,⟨Z1342,Z5769,Z1342,Z1342⟩,⟨(R u107 (R u100 Z2273 100) 107),Z7510,(R u107 (R u100 Z2273 100) 107),(R u107 (R u100 Z2273 100) 107)⟩,Z3616⟩,⟨⟨(R Z749 u16 16),Z5029,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1568 u78 78) u126 126),(R Z6796 u28 28),(R (R Z1568 u78 78) u126 126),(R (R Z1568 u78 78) u126 126)⟩,⟨Z2522,(R Z7759 u28 28),Z2522,Z2522⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4062,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z920,(R Z5075 u78 78),Z920,Z920⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R Z6925 u16 16) u80 80),(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2604 113),Z7815,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z181,Z4350,Z181,Z181⟩,⟨(R Z1094 u87 87),Z5241,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1939,(R (R Z7186 u16 16) u80 80),Z1939,Z1939⟩,(R u113 Z2937 113)⟩,⟨⟨(R Z351 u87 87),(R Z4749 u126 126),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u56 Z1214 56),Z5488,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R Z2099 u120 120),(R (R (R Z7367 u16 16) u30 30) u80 80),(R Z2099 u120 120),(R Z2099 u120 120)⟩,Z3395⟩,⟨⟨(R u107 Z542 107),(R Z4914 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u91 Z1391 91),(R (R (R Z6254 u16 16) u28 28) u80 80),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R u109 Z2328 109) u111 111),Z7628,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4115 u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u91 Z982 91),(R Z5116 u78 78),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6962 u30 30),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2713 113)⟩,⟨⟨(R u65 Z231 65),(R Z4462 u126 126),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1128,Z5298,Z1128,Z1128⟩,⟨Z1982,(R (R (R Z7298 u16 16) u30 30) u80 80),Z1982,Z1982⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨Z386,Z4776,Z386,Z386⟩,⟨Z1254,Z5625,Z1254,Z1254⟩,⟨Z2204,Z7399,Z2204,Z2204⟩,Z3458⟩,⟨⟨Z599,Z4942,Z599,Z599⟩,⟨Z1453,(R Z6582 u30 30),Z1453,Z1453⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7658 u30 30),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4152 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1017,(R Z5152 u78 78),Z1017,Z1017⟩,⟨(R u107 (R u100 Z1815 100) 107),(R (R Z7056 u16 16) u80 80),(R u107 (R u100 Z1815 100) 107),(R u107 (R u100 Z1815 100) 107)⟩,Z2779⟩,⟨⟨Z270,(R Z4548 u126 126),Z270,Z270⟩,⟨Z1147,Z5367,Z1147,Z1147⟩,⟨Z2028,(R (R (R Z7323 u16 16) u30 30) u80 80),Z2028,Z2028⟩,(R u127 (R u109 Z3145 109) 127)⟩,⟨⟨Z455,(R Z4811 u126 126),Z455,Z455⟩,⟨Z1316,Z5726,Z1316,Z1316⟩,⟨(R u107 Z2239 107),(R Z7459 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3536⟩,⟨⟨(R u109 Z664 109),(R Z4989 u126 126),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1503,(R (R (R Z6769 u16 16) u28 28) u80 80),Z1503,Z1503⟩,⟨(R u113 Z2509 113),(R Z7700 u30 30),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3862⟩⟩,⟨⟨⟨Z141,Z4214,Z141,Z141⟩,⟨Z1035,Z5200,Z1035,Z1035⟩,⟨(R u100 Z1882 100),Z7113,(R u100 Z1882 100),(R u100 Z1882 100)⟩,(R u56 Z2844 56)⟩,⟨⟨Z300,Z4652,Z300,Z300⟩,⟨(R u23 Z1164 23),(R Z5441 u126 126),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2058,(R (R Z7341 u16 16) u80 80),Z2058,Z2058⟩,Z3319⟩,⟨⟨Z495,Z4863,Z495,Z495⟩,⟨Z1346,(R Z5781 u126 126),Z1346,Z1346⟩,⟨(R u45 Z2300 45),Z7564,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3620⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z5037,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1572,(R Z6820 u30 30),Z1572,Z1572⟩,⟨(R u49 Z2529 49),(R Z7772 u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4071,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z924,(R Z5081 u78 78),Z924,Z924⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R Z6929 u16 16) u80 80),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,(R u113 Z2617 113)⟩,⟨⟨(R u100 Z185 100),Z4425,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1099,Z5260,Z1099,Z1099⟩,⟨Z1955,(R Z7229 u30 30),Z1955,Z1955⟩,(R u60 Z2949 60)⟩,⟨⟨Z356,(R Z4755 u78 78),Z356,Z356⟩,⟨(R u56 Z1219 56),(R Z5501 u126 126),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7373 u16 16) u80 80),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3412⟩,⟨⟨(R u107 Z551 107),Z4921,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R u91 Z1409 91) u123 123),(R (R Z6274 u16 16) u80 80),(R (R u91 Z1409 91) u123 123),(R (R u91 Z1409 91) u123 123)⟩,⟨(R u45 Z2332 45),(R Z7645 u28 28),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4124 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z992,(R Z5121 u78 78),Z992,Z992⟩,⟨(R Z1755 u36 36),(R Z6973 u30 30),(R Z1755 u36 36),(R Z1755 u36 36)⟩,(R u113 Z2720 113)⟩,⟨⟨Z247,Z4514,Z247,Z247⟩,⟨Z1134,Z5316,Z1134,Z1134⟩,⟨Z1990,(R (R Z7303 u16 16) u80 80),Z1990,Z1990⟩,(R u60 (R u43 Z3007 43) 60)⟩,⟨⟨(R Z400 u80 80),Z4786,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1278 u27 27),Z5632,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u43 Z2213 43),Z7418,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3464⟩,⟨⟨(R Z614 u80 80),Z4953,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1477,Z6717,Z1477,Z1477⟩,⟨(R Z2456 u64 64),Z7668,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3823⟩⟩,⟨⟨⟨Z88,(R Z4166 u78 78),Z88,Z88⟩,⟨Z1021,(R Z5167 u78 78),Z1021,Z1021⟩,⟨(R u107 Z1828 107),(R (R Z7065 u16 16) u80 80),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R (R Z2784 u120 120) u126 126)⟩,⟨⟨Z277,Z4568,Z277,Z277⟩,⟨(R u23 Z1152 23),Z5376,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2038,(R (R Z7327 u16 16) u80 80),Z2038,Z2038⟩,(R Z3179 u64 64)⟩,⟨⟨Z466,Z4831,Z466,Z466⟩,⟨Z1334,Z5738,Z1334,Z1334⟩,⟨(R u60 (R u43 Z2245 43) 60),Z7480,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3566⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z5006,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1516,Z6780,Z1516,Z1516⟩,⟨(R u113 Z2513 113),(R (R Z7735 u28 28) u30 30),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3868⟩⟩,⟨⟨⟨Z162,Z4236,Z162,Z162⟩,⟨Z1041,Z5209,Z1041,Z1041⟩,⟨(R u100 Z1886 100),(R Z7137 u30 30),(R u100 Z1886 100),(R u100 Z1886 100)⟩,(R u56 Z2852 56)⟩,⟨⟨(R u23 Z314 23),Z4676,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R u23 Z1171 23),Z5458,(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨(R u56 Z2065 56),(R (R (R (R Z7353 u16 16) u28 28) u30 30) u80 80),(R u56 Z2065 56),(R u56 Z2065 56)⟩,Z3326⟩,⟨⟨Z505,(R Z4881 u126 126),Z505,Z505⟩,⟨Z1350,(R Z5826 u126 126),Z1350,Z1350⟩,⟨(R u45 Z2311 45),Z7576,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3639⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5049 u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u23 Z1586 23),Z6886,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u113 Z2549 113),(R Z7780 u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4089,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z931,(R Z5089 u78 78),Z931,Z931⟩,⟨Z1662,(R Z6937 u30 30),Z1662,Z1662⟩,(R u60 (R u56 Z2639 56) 60)⟩,⟨⟨Z194,Z4432,Z194,Z194⟩,⟨Z1107,(R Z5266 u126 126),Z1107,Z1107⟩,⟨Z1964,(R Z7259 u30 30),Z1964,Z1964⟩,(R u60 Z2960 60)⟩,⟨⟨Z372,(R Z4762 u78 78),Z372,Z372⟩,⟨Z1239,Z5602,Z1239,Z1239⟩,⟨Z2175,(R (R Z7386 u16 16) u80 80),Z2175,Z2175⟩,Z3433⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z4927,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R u91 Z1440 91),(R (R Z6286 u16 16) u80 80),(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u45 Z2336 45),(R Z7649 u28 28),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4138 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z999,(R Z5140 u78 78),Z999,Z999⟩,⟨(R u100 Z1770 100),(R Z7003 u30 30),(R u100 Z1770 100),(R u100 Z1770 100)⟩,(R u56 Z2736 56)⟩,⟨⟨Z257,Z4529,Z257,Z257⟩,⟨Z1138,(R Z5325 u126 126),Z1138,Z1138⟩,⟨Z1994,(R (R Z7308 u16 16) u80 80),Z1994,Z1994⟩,(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩,⟨⟨(R Z405 u80 80),(R Z4797 u126 126),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u91 Z1284 91),(R Z5641 u126 126),(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨(R u43 Z2222 43),Z7429,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3491⟩,⟨⟨Z618,Z4960,Z618,Z618⟩,⟨(R Z1490 u30 30),(R (R Z6732 u16 16) u80 80),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7675,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4182 u78 78) u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1027,(R (R Z5176 u78 78) u126 126),Z1027,Z1027⟩,⟨(R u100 Z1869 100),Z7079,(R u100 Z1869 100),(R u100 Z1869 100)⟩,(R u56 (R u23 Z2791 23) 56)⟩,⟨⟨Z289,(R Z4584 u126 126),Z289,Z289⟩,⟨(R u23 Z1156 23),Z5403,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R Z2046 u111 111),(R (R (R Z7333 u16 16) u28 28) u80 80),(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z474,Z4849,Z474,Z474⟩,⟨Z1338,Z5762,Z1338,Z1338⟩,⟨(R u60 (R u43 Z2252 43) 60),Z7499,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3596⟩,⟨⟨Z724,Z5014,Z724,Z724⟩,⟨Z1547,Z6788,Z1547,Z1547⟩,⟨(R u113 Z2517 113),(R Z7743 u28 28),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3876⟩⟩,⟨⟨⟨Z173,Z4296,Z173,Z173⟩,⟨(R u23 Z1057 23),Z5215,(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨Z1890,Z7160,Z1890,Z1890⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨Z330,Z4734,Z330,Z330⟩,⟨(R u23 Z1204 23),Z5466,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z2079,(R (R (R Z7357 u16 16) u28 28) u80 80),Z2079,Z2079⟩,Z3351⟩,⟨⟨(R Z510 u78 78),(R Z4896 u126 126),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1354,(R Z5994 u30 30),Z1354,Z1354⟩,⟨(R u109 Z2316 109),(R Z7601 u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3672⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5062 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u91 Z1604 91),Z6898,(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u113 Z2553 113),(R Z7785 u30 30),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4044 u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z905,(R Z5068 u78 78),Z905,Z905⟩,⟨(R u127 Z1614 127),(R (R (R Z6922 u16 16) u28 28) u80 80),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u113 Z2558 113),(R Z7792 u30 30),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z178,Z4340,Z178,Z178⟩,⟨(R Z1090 u87 87),Z5237,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u109 Z1924 109),(R (R (R Z7179 u16 16) u30 30) u80 80),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u49 Z2902 49)⟩,⟨⟨(R Z347 u87 87),Z4743,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1209 23),Z5482,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R u100 Z2088 100),(R (R (R Z7364 u16 16) u30 30) u80 80),(R u100 Z2088 100),(R u100 Z2088 100)⟩,Z3375⟩,⟨⟨(R u43 Z521 43),(R Z4910 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u91 Z1387 91),Z6226,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u109 Z2325 109),Z7619,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4100,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z960 u27 27),(R Z5096 u78 78),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6954,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2688 49)⟩,⟨⟨(R u65 Z225 65),Z4448,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1124,Z5286,Z1124,Z1124⟩,⟨Z1975,(R (R Z7294 u16 16) u80 80),Z1975,Z1975⟩,Z2992⟩,⟨⟨Z382,Z4771,Z382,Z382⟩,⟨(R (R Z1251 u87 87) u120 120),Z5611,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2201,(R (R Z7393 u16 16) u80 80),Z2201,Z2201⟩,Z3454⟩,⟨⟨(R Z589 u28 28),Z4937,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u91 Z1447 91),Z6487,(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u109 Z2357 109),(R Z7655 u30 30),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4149 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1011 u28 28),(R Z5149 u78 78),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1782,Z7031,Z1782,Z1782⟩,Z2752⟩,⟨⟨Z267,(R Z4545 u126 126),Z267,Z267⟩,⟨Z1144,Z5347,Z1144,Z1144⟩,⟨Z2020,(R (R Z7320 u16 16) u80 80),Z2020,Z2020⟩,(R u45 Z3113 45)⟩,⟨⟨(R u65 Z437 65),Z4806,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1305,Z5712,Z1305,Z1305⟩,⟨(R u107 Z2230 107),(R Z7455 u30 30),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3510⟩,⟨⟨(R u109 Z659 109),Z4983,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1498,(R (R Z6765 u16 16) u80 80),Z1498,Z1498⟩,⟨(R u113 Z2506 113),Z7685,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4204,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1032,Z5195,Z1032,Z1032⟩,⟨(R u100 Z1877 100),Z7104,(R u100 Z1877 100),(R u100 Z1877 100)⟩,(R (R Z2836 u87 87) u120 120)⟩,⟨⟨(R Z297 u78 78),Z4628,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u23 Z1161 23),Z5435,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u56 Z2052 56),(R (R Z7338 u16 16) u80 80),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R u128 (R u127 Z3300 127) 128)⟩,⟨⟨Z484,Z4860,Z484,Z484⟩,⟨Z1343,(R Z5772 u126 126),Z1343,Z1343⟩,⟨(R u107 Z2275 107),(R Z7531 u30 30),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3617⟩,⟨⟨Z764,Z5030,Z764,Z764⟩,⟨(R (R Z1569 u78 78) u126 126),Z6801,(R (R Z1569 u78 78) u126 126),(R (R Z1569 u78 78) u126 126)⟩,⟨(R u49 Z2525 49),(R Z7761 u28 28),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4064,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z921,(R Z5077 u78 78),Z921,Z921⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R Z6926 u16 16) u80 80),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2605 113),Z7825,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u100 Z182 100),Z4352,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1095,Z5242,Z1095,Z1095⟩,⟨Z1943,(R Z7193 u30 30),Z1943,Z1943⟩,(R Z2942 u123 123)⟩,⟨⟨(R Z352 u87 87),(R Z4751 u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1215,(R Z5492 u126 126),Z1215,Z1215⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z7368 u16 16) u30 30) u80 80),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3399⟩,⟨⟨(R u107 Z545 107),(R Z4915 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u91 Z1394 91),(R (R (R Z6255 u16 16) u28 28) u80 80),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨Z2329,Z7630,Z2329,Z2329⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4116 u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z985 u87 87),(R Z5117 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6966,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2714 113)⟩,⟨⟨(R u65 Z232 65),(R Z4463 u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1131,(R Z5301 u126 126),Z1131,Z1131⟩,⟨Z1985,(R (R Z7299 u16 16) u80 80),Z1985,Z1985⟩,(R Z2996 u124 124)⟩,⟨⟨Z391,Z4778,Z391,Z391⟩,⟨Z1273,Z5626,Z1273,Z1273⟩,⟨Z2205,Z7406,Z2205,Z2205⟩,Z3460⟩,⟨⟨Z605,Z4946,Z605,Z605⟩,⟨Z1456,(R Z6594 u30 30),Z1456,Z1456⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7661,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4158 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1018,(R (R Z5155 u78 78) u126 126),Z1018,Z1018⟩,⟨(R u107 (R u100 Z1818 100) 107),(R (R (R Z7058 u16 16) u28 28) u80 80),(R u107 (R u100 Z1818 100) 107),(R u107 (R u100 Z1818 100) 107)⟩,(R (R Z2781 u120 120) u126 126)⟩,⟨⟨Z271,Z4558,Z271,Z271⟩,⟨(R u23 Z1149 23),Z5368,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2029,(R (R Z7324 u16 16) u80 80),Z2029,Z2029⟩,(R u127 (R u109 Z3147 109) 127)⟩,⟨⟨Z459,Z4827,Z459,Z459⟩,⟨Z1317,(R Z5730 u126 126),Z1317,Z1317⟩,⟨(R (R (R u107 Z2241 107) u111 111) u123 123),Z7471,(R (R (R u107 Z2241 107) u111 111) u123 123),(R (R (R u107 Z2241 107) u111 111) u123 123)⟩,Z3553⟩,⟨⟨(R Z665 u78 78),Z5002,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1513,(R (R (R Z6770 u16 16) u30 30) u80 80),Z1513,Z1513⟩,⟨(R u113 Z2510 113),(R Z7701 u30 30),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3863⟩⟩,⟨⟨⟨Z146,Z4216,Z146,Z146⟩,⟨Z1036,Z5202,Z1036,Z1036⟩,⟨(R u100 Z1883 100),Z7114,(R u100 Z1883 100),(R u100 Z1883 100)⟩,(R u56 Z2846 56)⟩,⟨⟨(R u23 Z308 23),Z4656,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1165 23),Z5454,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u56 Z2059 56),(R (R (R Z7343 u16 16) u28 28) u80 80),(R u56 Z2059 56),(R u56 Z2059 56)⟩,Z3321⟩,⟨⟨Z499,(R Z4866 u126 126),Z499,Z499⟩,⟨Z1347,Z5817,Z1347,Z1347⟩,⟨(R u45 Z2301 45),(R Z7568 u28 28),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3632⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R Z5040 u126 126),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R u23 Z1574 23),Z6824,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u49 Z2530 49),(R Z7773 u30 30),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4072,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z926,(R Z5082 u78 78),Z926,Z926⟩,⟨Z1653,Z6932,Z1653,Z1653⟩,Z2628⟩,⟨⟨(R u100 Z186 100),Z4426,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1101,Z5261,Z1101,Z1101⟩,⟨Z1956,(R Z7239 u30 30),Z1956,Z1956⟩,(R u60 Z2957 60)⟩,⟨⟨Z357,(R Z4757 u78 78),Z357,Z357⟩,⟨(R u56 Z1220 56),Z5598,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7374 u16 16) u80 80),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3417⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z4922,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R (R u91 Z1410 91) u123 123),(R (R Z6277 u16 16) u80 80),(R (R u91 Z1410 91) u123 123),(R (R u91 Z1410 91) u123 123)⟩,⟨(R u45 Z2333 45),(R Z7646 u28 28),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4128 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z993,(R Z5122 u78 78),Z993,Z993⟩,⟨Z1756,Z6977,Z1756,Z1756⟩,(R u113 Z2725 113)⟩,⟨⟨Z249,Z4516,Z249,Z249⟩,⟨Z1135,Z5317,Z1135,Z1135⟩,⟨Z1991,(R (R Z7304 u16 16) u80 80),Z1991,Z1991⟩,(R u60 Z3054 60)⟩,⟨⟨(R Z401 u80 80),Z4788,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1279,Z5633,Z1279,Z1279⟩,⟨(R u43 Z2214 43),Z7419,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3465⟩,⟨⟨Z615,Z4955,Z615,Z615⟩,⟨(R Z1487 u30 30),Z6719,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R Z2457 u16 16),Z7671,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4168 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1022,(R (R Z5170 u78 78) u126 126),Z1022,Z1022⟩,⟨(R u100 Z1864 100),(R (R Z7066 u16 16) u80 80),(R u100 Z1864 100),(R u100 Z1864 100)⟩,(R Z2785 u126 126)⟩,⟨⟨Z283,Z4570,Z283,Z283⟩,⟨(R u23 Z1153 23),(R Z5380 u126 126),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2041,(R (R Z7328 u16 16) u80 80),Z2041,Z2041⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z470,Z4832,Z470,Z470⟩,⟨Z1335,(R Z5741 u126 126),Z1335,Z1335⟩,⟨(R u43 Z2246 43),Z7484,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3589⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z5007,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1517,Z6781,Z1517,Z1517⟩,⟨(R u113 Z2514 113),(R (R Z7736 u28 28) u30 30),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3873⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4245 u126 126),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1042,Z5211,Z1042,Z1042⟩,⟨(R u100 Z1887 100),(R Z7138 u30 30),(R u100 Z1887 100),(R u100 Z1887 100)⟩,(R u56 Z2853 56)⟩,⟨⟨(R u23 Z317 23),(R Z4688 u126 126),(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R u23 Z1173 23),Z5459,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R u56 Z2069 56),(R (R (R Z7354 u16 16) u28 28) u80 80),(R u56 Z2069 56),(R u56 Z2069 56)⟩,Z3327⟩,⟨⟨(R Z506 u78 78),(R Z4887 u126 126),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1351,(R Z5830 u126 126),Z1351,Z1351⟩,⟨(R u45 Z2312 45),(R (R Z7588 u28 28) u30 30),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3641⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5057 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u91 Z1599 91),Z6887,(R u91 Z1599 91),(R u91 Z1599 91)⟩,⟨(R u113 Z2550 113),(R Z7782 u30 30),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4091,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z932,(R Z5091 u78 78),Z932,Z932⟩,⟨(R u128 Z1664 128),Z6939,(R u128 Z1664 128),(R u128 Z1664 128)⟩,(R u60 (R u56 Z2646 56) 60)⟩,⟨⟨(R u1 Z195 1),Z4444,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1108,Z5269,Z1108,Z1108⟩,⟨Z1965,(R Z7260 u30 30),Z1965,Z1965⟩,(R u60 Z2962 60)⟩,⟨⟨(R Z377 u16 16),(R Z4763 u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1241,Z5603,Z1241,Z1241⟩,⟨Z2176,(R (R Z7388 u16 16) u80 80),Z2176,Z2176⟩,Z3434⟩,⟨⟨Z565,Z4929,Z565,Z565⟩,⟨(R u91 Z1441 91),(R Z6314 u30 30),(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨(R u45 Z2337 45),(R Z7650 u28 28),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4140 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1001,(R Z5141 u78 78),Z1001,Z1001⟩,⟨(R u100 Z1771 100),(R Z7005 u30 30),(R u100 Z1771 100),(R u100 Z1771 100)⟩,(R u56 Z2745 56)⟩,⟨⟨Z258,Z4530,Z258,Z258⟩,⟨Z1140,Z5342,Z1140,Z1140⟩,⟨Z1995,(R (R (R Z7310 u16 16) u28 28) u80 80),Z1995,Z1995⟩,(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩,⟨⟨Z406,Z4800,Z406,Z406⟩,⟨Z1286,(R Z5645 u126 126),Z1286,Z1286⟩,⟨(R u43 Z2223 43),Z7430,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3493⟩,⟨⟨(R u45 Z622 45),Z4961,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1491 u30 30),Z6733,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u128 Z2475 128),Z7679,(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4184 u78 78) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1028,(R Z5178 u78 78),Z1028,Z1028⟩,⟨(R u100 Z1870 100),(R Z7086 u30 30),(R u100 Z1870 100),(R u100 Z1870 100)⟩,(R u56 (R u23 Z2794 23) 56)⟩,⟨⟨Z292,Z4624,Z292,Z292⟩,⟨(R u23 Z1157 23),(R Z5406 u126 126),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R Z2047 u111 111),(R (R (R Z7334 u16 16) u30 30) u80 80),(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R u128 (R u127 Z3239 127) 128)⟩,⟨⟨Z475,Z4851,Z475,Z475⟩,⟨Z1339,Z5763,Z1339,Z1339⟩,⟨(R u107 Z2269 107),(R Z7502 u28 28),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3613⟩,⟨⟨(R Z746 u16 16),Z5015,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1550,Z6790,Z1550,Z1550⟩,⟨(R u113 Z2518 113),(R Z7744 u28 28),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3877⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4308 u126 126),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1067,Z5216,Z1067,Z1067⟩,⟨(R u45 Z1892 45),Z7161,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R (R u56 Z2862 56) u64 64)⟩,⟨⟨Z331,Z4736,Z331,Z331⟩,⟨(R u56 (R u23 Z1205 23) 56),Z5467,(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,⟨(R u100 Z2080 100),(R (R (R Z7358 u16 16) u28 28) u80 80),(R u100 Z2080 100),(R u100 Z2080 100)⟩,Z3352⟩,⟨⟨(R Z511 u78 78),(R Z4904 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1355,Z5998,Z1355,Z1355⟩,⟨(R u109 Z2317 109),(R Z7603 u30 30),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3675⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5063 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u127 (R u91 Z1605 91) 127),(R (R Z6917 u16 16) u80 80),(R u127 (R u91 Z1605 91) 127),(R u127 (R u91 Z1605 91) 127)⟩,⟨(R u113 Z2554 113),(R Z7787 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4050 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z906,(R (R Z5071 u78 78) u126 126),Z906,Z906⟩,⟨(R u127 (R u91 Z1617 91) 127),(R (R (R Z6923 u16 16) u30 30) u80 80),(R u127 (R u91 Z1617 91) 127),(R u127 (R u91 Z1617 91) 127)⟩,⟨(R u49 Z2579 49),(R Z7794 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z179,Z4344,Z179,Z179⟩,⟨(R Z1091 u87 87),Z5239,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u109 Z1925 109),(R (R Z7182 u16 16) u80 80),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u113 Z2924 113)⟩,⟨⟨(R Z349 u87 87),Z4745,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u56 (R u23 Z1210 23) 56),Z5483,(R u56 (R u23 Z1210 23) 56),(R u56 (R u23 Z1210 23) 56)⟩,⟨Z2090,(R (R (R Z7365 u16 16) u30 30) u80 80),Z2090,Z2090⟩,Z3392⟩,⟨⟨(R u43 Z525 43),(R Z4911 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u91 Z1388 91),(R (R Z6234 u16 16) u80 80),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u109 Z2326 109),Z7620,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3684⟩⟩,⟨⟨⟨Z35,Z4104,Z35,Z35⟩,⟨(R u91 Z970 91),(R Z5097 u78 78),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6955,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u113 Z2708 113)⟩,⟨⟨(R u65 Z226 65),Z4452,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1125,(R Z5290 u126 126),Z1125,Z1125⟩,⟨Z1979,(R (R Z7295 u16 16) u80 80),Z1979,Z1979⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨Z383,Z4773,Z383,Z383⟩,⟨(R (R Z1252 u87 87) u120 120),Z5612,(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨Z2202,(R (R Z7395 u16 16) u80 80),Z2202,Z2202⟩,Z3455⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4939,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1450,(R Z6553 u28 28),Z1450,Z1450⟩,⟨(R u109 Z2360 109),(R Z7656 u30 30),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4150 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1014 u28 28),(R Z5150 u78 78),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1784,(R Z7044 u30 30),Z1784,Z1784⟩,Z2754⟩,⟨⟨Z268,(R Z4546 u126 126),Z268,Z268⟩,⟨Z1145,(R Z5350 u126 126),Z1145,Z1145⟩,⟨Z2021,(R (R Z7321 u16 16) u80 80),Z2021,Z2021⟩,(R u45 Z3115 45)⟩,⟨⟨(R u65 Z440 65),Z4807,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1307,(R Z5715 u126 126),Z1307,Z1307⟩,⟨(R u107 Z2232 107),(R Z7456 u30 30),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3512⟩,⟨⟨(R u109 Z660 109),Z4985,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1500,(R (R Z6766 u16 16) u80 80),Z1500,Z1500⟩,⟨(R u113 Z2507 113),(R (R Z7688 u28 28) u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4210,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1033,Z5197,Z1033,Z1033⟩,⟨(R u100 Z1879 100),(R Z7108 u28 28),(R u100 Z1879 100),(R u100 Z1879 100)⟩,(R u56 Z2841 56)⟩,⟨⟨(R Z298 u78 78),Z4632,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u23 Z1162 23),Z5437,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2053,(R (R Z7339 u16 16) u80 80),Z2053,Z2053⟩,(R u128 (R (R (R Z3316 u120 120) u124 124) u126 126) 128)⟩,⟨⟨Z488,Z4861,Z488,Z488⟩,⟨Z1344,Z5774,Z1344,Z1344⟩,⟨(R u107 (R u100 Z2277 100) 107),(R Z7537 u30 30),(R u107 (R u100 Z2277 100) 107),(R u107 (R u100 Z2277 100) 107)⟩,Z3618⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z5031,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R (R Z1570 u78 78) u126 126),Z6813,(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨(R u49 Z2526 49),(R Z7764 u28 28),(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R Z3978 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4069,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z922,(R Z5078 u78 78),Z922,Z922⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z6927 u16 16) u80 80),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2613 113),Z7834,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u100 Z183 100),(R Z4362 u126 126),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1096,(R Z5245 u126 126),Z1096,Z1096⟩,⟨Z1949,Z7200,Z1949,Z1949⟩,Z2946⟩,⟨⟨Z353,(R Z4752 u78 78),Z353,Z353⟩,⟨(R u56 Z1216 56),Z5494,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z7371 u16 16) u80 80),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z3401⟩,⟨⟨(R u107 Z547 107),(R Z4916 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u91 Z1397 91),(R (R (R Z6257 u16 16) u30 30) u80 80),(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨(R u45 Z2330 45),(R (R Z7643 u28 28) u30 30),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4121 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z989,(R Z5119 u78 78),Z989,Z989⟩,⟨Z1731,Z6967,Z1731,Z1731⟩,(R u113 Z2718 113)⟩,⟨⟨(R u65 Z233 65),(R Z4464 u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1132,(R Z5305 u126 126),Z1132,Z1132⟩,⟨Z1988,(R (R Z7300 u16 16) u80 80),Z1988,Z1988⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨Z395,(R Z4782 u126 126),Z395,Z395⟩,⟨(R Z1275 u27 27),Z5627,(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨Z2206,Z7411,Z2206,Z2206⟩,Z3462⟩,⟨⟨(R Z612 u80 80),Z4947,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1465 u124 124),Z6666,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7663,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4160 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1019,(R Z5165 u78 78),Z1019,Z1019⟩,⟨(R u107 (R u100 Z1819 100) 107),(R (R (R Z7059 u16 16) u30 30) u80 80),(R u107 (R u100 Z1819 100) 107),(R u107 (R u100 Z1819 100) 107)⟩,(R (R Z2782 u120 120) u126 126)⟩,⟨⟨Z273,Z4560,Z273,Z273⟩,⟨(R u23 Z1150 23),(R Z5371 u126 126),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2032,(R (R Z7325 u16 16) u80 80),Z2032,Z2032⟩,(R u109 Z3150 109)⟩,⟨⟨Z460,Z4828,Z460,Z460⟩,⟨Z1327,Z5732,Z1327,Z1327⟩,⟨Z2242,Z7474,Z2242,Z2242⟩,Z3560⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z5004,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1514,(R (R Z6774 u16 16) u80 80),Z1514,Z1514⟩,⟨(R u113 Z2511 113),(R Z7703 u30 30),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3864⟩⟩,⟨⟨⟨Z152,Z4228,Z152,Z152⟩,⟨Z1038,Z5203,Z1038,Z1038⟩,⟨(R u100 Z1884 100),Z7116,(R u100 Z1884 100),(R u100 Z1884 100)⟩,(R u56 Z2847 56)⟩,⟨⟨Z309,(R Z4668 u126 126),Z309,Z309⟩,⟨(R u23 Z1166 23),Z5456,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u56 Z2063 56),(R (R (R Z7344 u16 16) u30 30) u80 80),(R u56 Z2063 56),(R u56 Z2063 56)⟩,Z3323⟩,⟨⟨Z500,Z4877,Z500,Z500⟩,⟨Z1348,(R Z5821 u126 126),Z1348,Z1348⟩,⟨(R u45 Z2309 45),(R Z7569 u30 30),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3635⟩,⟨⟨(R Z776 u111 111),Z5042,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1575,(R Z6854 u30 30),Z1575,Z1575⟩,⟨(R u49 Z2531 49),(R Z7774 u30 30),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4082,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z927,(R Z5083 u78 78),Z927,Z927⟩,⟨(R u128 Z1658 128),Z6933,(R u128 Z1658 128),(R u128 Z1658 128)⟩,(R u60 (R u56 Z2633 56) 60)⟩,⟨⟨(R u100 Z187 100),Z4428,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1102,Z5262,Z1102,Z1102⟩,⟨Z1959,(R (R Z7248 u28 28) u30 30),Z1959,Z1959⟩,(R u60 Z2958 60)⟩,⟨⟨Z359,(R Z4758 u78 78),Z359,Z359⟩,⟨(R u56 Z1221 56),Z5600,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7375 u16 16) u80 80),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3418⟩,⟨⟨(R u107 Z556 107),Z4924,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R u91 Z1411 91) u123 123),(R (R Z6278 u16 16) u80 80),(R (R u91 Z1411 91) u123 123),(R (R u91 Z1411 91) u123 123)⟩,⟨(R u45 Z2334 45),(R Z7647 u28 28),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4130 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z995,(R (R Z5125 u78 78) u126 126),Z995,Z995⟩,⟨(R u100 Z1768 100),Z6978,(R u100 Z1768 100),(R u100 Z1768 100)⟩,(R u113 Z2726 113)⟩,⟨⟨Z255,Z4524,Z255,Z255⟩,⟨Z1136,Z5321,Z1136,Z1136⟩,⟨Z1992,(R (R Z7305 u16 16) u80 80),Z1992,Z1992⟩,(R u60 Z3066 60)⟩,⟨⟨Z402,Z4789,Z402,Z402⟩,⟨(R u91 Z1281 91),(R Z5636 u126 126),(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨(R u43 Z2216 43),Z7421,(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3467⟩,⟨⟨(R Z616 u80 80),Z4956,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1488 u30 30),Z6724,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7673,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4170 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1023,(R Z5172 u78 78),Z1023,Z1023⟩,⟨(R u100 Z1866 100),Z7068,(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R (R Z2786 u120 120) u126 126)⟩,⟨⟨Z285,Z4572,Z285,Z285⟩,⟨(R u23 Z1154 23),Z5391,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R Z2043 u111 111),(R (R Z7329 u16 16) u80 80),(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z471,Z4833,Z471,Z471⟩,⟨Z1336,(R Z5745 u126 126),Z1336,Z1336⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z7492 u30 30),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3591⟩,⟨⟨(R Z696 u30 30),(R Z5010 u126 126),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1518,(R Z6783 u28 28),Z1518,Z1518⟩,⟨(R u113 Z2515 113),(R (R Z7737 u28 28) u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3874⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4254,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u23 Z1044 23),Z5212,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨(R u100 Z1888 100),(R Z7143 u30 30),(R u100 Z1888 100),(R u100 Z1888 100)⟩,(R u56 Z2856 56)⟩,⟨⟨(R u23 Z320 23),(R Z4704 u126 126),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1201,(R Z5462 u126 126),Z1201,Z1201⟩,⟨(R u100 Z2076 100),(R (R (R Z7355 u16 16) u28 28) u80 80),(R u100 Z2076 100),(R u100 Z2076 100)⟩,Z3328⟩,⟨⟨(R Z507 u78 78),Z4889,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1352,Z5838,Z1352,Z1352⟩,⟨(R u109 Z2314 109),(R Z7597 u30 30),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3661⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5058 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1601,(R Z6892 u30 30),Z1601,Z1601⟩,⟨(R u113 Z2551 113),(R Z7783 u30 30),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4092,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z933,(R Z5092 u78 78),Z933,Z933⟩,⟨(R u128 Z1666 128),Z6942,(R u128 Z1666 128),(R u128 Z1666 128)⟩,(R u100 Z2664 100)⟩,⟨⟨(R u1 Z200 1),Z4445,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1111,Z5270,Z1111,Z1111⟩,⟨Z1966,(R Z7263 u30 30),Z1966,Z1966⟩,Z2963⟩,⟨⟨(R Z378 u16 16),(R (R Z4766 u78 78) u126 126),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1244,(R Z5606 u126 126),Z1244,Z1244⟩,⟨Z2177,(R (R Z7389 u16 16) u80 80),Z2177,Z2177⟩,Z3437⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4931,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u91 Z1442 91),(R Z6366 u30 30),(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u45 Z2338 45),(R Z7652 u30 30),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4145 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1002,(R Z5142 u78 78),Z1002,Z1002⟩,⟨(R u100 Z1772 100),Z7022,(R u100 Z1772 100),(R u100 Z1772 100)⟩,(R u56 Z2748 56)⟩,⟨⟨Z261,Z4531,Z261,Z261⟩,⟨Z1141,Z5344,Z1141,Z1141⟩,⟨Z1996,(R (R (R Z7311 u16 16) u30 30) u80 80),Z1996,Z1996⟩,(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩,⟨⟨(R u1 Z414 1),Z4802,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u91 Z1292 91),Z5709,(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨(R u43 Z2224 43),Z7432,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3495⟩,⟨⟨(R u45 Z628 45),(R Z4964 u126 126),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1494,(R Z6739 u30 30),Z1494,Z1494⟩,⟨(R u128 Z2478 128),Z7680,(R u128 Z2478 128),(R u128 Z2478 128)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4194,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1029,(R (R Z5181 u78 78) u126 126),Z1029,Z1029⟩,⟨(R u100 Z1874 100),(R Z7098 u30 30),(R u100 Z1874 100),(R u100 Z1874 100)⟩,(R u56 (R u23 Z2797 23) 56)⟩,⟨⟨(R Z294 u78 78),Z4625,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u23 Z1158 23),(R Z5410 u126 126),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R Z2048 u111 111),(R (R Z7335 u16 16) u80 80),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R u128 (R u127 Z3241 127) 128)⟩,⟨⟨Z477,Z4853,Z477,Z477⟩,⟨Z1340,(R Z5766 u126 126),Z1340,Z1340⟩,⟨(R u107 (R u100 Z2270 100) 107),Z7507,(R u107 (R u100 Z2270 100) 107),(R u107 (R u100 Z2270 100) 107)⟩,Z3614⟩,⟨⟨(R Z747 u16 16),Z5016,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1556,Z6793,Z1556,Z1556⟩,⟨(R u113 Z2519 113),(R Z7745 u28 28),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3878⟩⟩,⟨⟨⟨Z175,Z4325,Z175,Z175⟩,⟨Z1076,Z5217,Z1076,Z1076⟩,⟨(R u45 Z1899 45),(R (R Z7173 u16 16) u80 80),(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R (R u56 Z2864 56) u64 64)⟩,⟨⟨Z333,Z4738,Z333,Z333⟩,⟨(R u23 Z1206 23),Z5468,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u100 Z2082 100),(R (R (R Z7360 u16 16) u28 28) u80 80),(R u100 Z2082 100),(R u100 Z2082 100)⟩,Z3357⟩,⟨⟨Z512,(R Z4905 u78 78),Z512,Z512⟩,⟨Z1356,Z6085,Z1356,Z1356⟩,⟨(R u109 Z2322 109),Z7606,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3677⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5065 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u127 Z1608 127),(R (R Z6918 u16 16) u80 80),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u113 Z2555 113),(R Z7788 u30 30),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4052 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z908,(R Z5073 u78 78),Z908,Z908⟩,⟨Z1625,(R (R Z6924 u16 16) u80 80),Z1625,Z1625⟩,⟨(R u113 Z2602 113),Z7804,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u100 Z180 100),Z4348,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1093,Z5240,Z1093,Z1093⟩,⟨(R u109 Z1931 109),(R (R Z7184 u16 16) u80 80),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z350 u87 87),Z4746,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u56 (R u23 Z1211 23) 56),(R Z5486 u126 126),(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,⟨(R u100 Z2093 100),(R (R (R Z7366 u16 16) u30 30) u80 80),(R u100 Z2093 100),(R u100 Z2093 100)⟩,Z3393⟩,⟨⟨(R u43 Z530 43),(R Z4913 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u91 Z1389 91),(R (R (R Z6253 u16 16) u28 28) u80 80),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u109 Z2327 109),Z7624,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4113 u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z971 91),(R (R Z5100 u78 78) u126 126),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6959,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2712 113)⟩,⟨⟨(R u65 Z227 65),(R Z4461 u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1127,Z5292,Z1127,Z1127⟩,⟨Z1981,(R (R (R Z7297 u16 16) u28 28) u80 80),Z1981,Z1981⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z385,Z4774,Z385,Z385⟩,⟨(R Z1253 u120 120),(R Z5615 u126 126),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2203,Z7398,Z2203,Z2203⟩,Z3456⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4941,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1451,(R Z6578 u30 30),Z1451,Z1451⟩,⟨(R (R Z2381 u78 78) u126 126),(R Z7657 u30 30),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4151 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1016,(R Z5151 u78 78),Z1016,Z1016⟩,⟨(R u43 Z1801 43),(R (R Z7053 u16 16) u80 80),(R u43 Z1801 43),(R u43 Z1801 43)⟩,Z2770⟩,⟨⟨Z269,(R Z4547 u126 126),Z269,Z269⟩,⟨Z1146,Z5363,Z1146,Z1146⟩,⟨Z2022,(R (R (R Z7322 u16 16) u28 28) u80 80),Z2022,Z2022⟩,(R u127 (R u109 Z3143 109) 127)⟩,⟨⟨(R u65 Z449 65),Z4808,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1315,Z5725,Z1315,Z1315⟩,⟨(R u107 Z2234 107),(R Z7457 u30 30),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3521⟩,⟨⟨(R u109 Z663 109),Z4986,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1501,(R (R Z6767 u16 16) u80 80),Z1501,Z1501⟩,⟨(R u113 Z2508 113),(R Z7699 u30 30),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3861⟩⟩,⟨⟨⟨Z139,Z4212,Z139,Z139⟩,⟨Z1034,Z5198,Z1034,Z1034⟩,⟨(R u100 Z1880 100),(R Z7109 u30 30),(R u100 Z1880 100),(R u100 Z1880 100)⟩,(R u56 Z2843 56)⟩,⟨⟨(R Z299 u78 78),(R Z4644 u126 126),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u23 Z1163 23),Z5438,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u56 Z2057 56),(R (R Z7340 u16 16) u80 80),(R u56 Z2057 56),(R u56 Z2057 56)⟩,Z3317⟩,⟨⟨Z489,Z4862,Z489,Z489⟩,⟨Z1345,(R Z5777 u126 126),Z1345,Z1345⟩,⟨(R u45 Z2299 45),Z7553,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3619⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R Z5034 u126 126),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R (R Z1571 u78 78) u126 126),(R Z6819 u28 28),(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨(R u49 Z2528 49),(R Z7771 u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R Z3980 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4070,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z923,(R Z5080 u78 78),Z923,Z923⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z6928 u16 16) u80 80),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2614 113),Z7838,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z184,(R Z4364 u126 126),Z184,Z184⟩,⟨Z1098,Z5258,Z1098,Z1098⟩,⟨Z1953,(R Z7228 u28 28),Z1953,Z1953⟩,(R u60 Z2947 60)⟩,⟨⟨Z354,(R Z4753 u78 78),Z354,Z354⟩,⟨(R u56 Z1217 56),(R Z5497 u126 126),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7372 u16 16) u80 80),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3403⟩,⟨⟨(R u107 (R u91 Z548 91) 107),(R (R Z4919 u78 78) u126 126),(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨(R (R u91 Z1408 91) u123 123),(R (R (R Z6258 u16 16) u30 30) u80 80),(R (R u91 Z1408 91) u123 123),(R (R u91 Z1408 91) u123 123)⟩,⟨(R u45 Z2331 45),(R Z7644 u28 28),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4122 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z990,(R Z5120 u78 78),Z990,Z990⟩,⟨(R Z1754 u36 36),(R Z6972 u28 28),(R Z1754 u36 36),(R Z1754 u36 36)⟩,(R u113 Z2719 113)⟩,⟨⟨(R u65 Z239 65),Z4513,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1133,Z5314,Z1133,Z1133⟩,⟨Z1989,(R (R Z7302 u16 16) u80 80),Z1989,Z1989⟩,(R u60 (R u43 Z3002 43) 60)⟩,⟨⟨Z398,Z4784,Z398,Z398⟩,⟨(R Z1276 u27 27),(R Z5630 u126 126),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨(R u43 Z2212 43),(R Z7414 u30 30),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3463⟩,⟨⟨(R Z613 u80 80),(R Z4950 u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1466,(R (R Z6715 u16 16) u80 80),Z1466,Z1466⟩,⟨Z2435,Z7665,Z2435,Z2435⟩,Z3774⟩⟩,⟨⟨⟨Z87,(R Z4164 u78 78),Z87,Z87⟩,⟨Z1020,(R Z5166 u78 78),Z1020,Z1020⟩,⟨(R u107 Z1827 107),(R (R Z7060 u16 16) u80 80),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R Z2783 u120 120)⟩,⟨⟨Z276,Z4564,Z276,Z276⟩,⟨(R u23 Z1151 23),Z5374,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2035,(R (R Z7326 u16 16) u80 80),Z2035,Z2035⟩,(R u109 Z3151 109)⟩,⟨⟨Z463,Z4830,Z463,Z463⟩,⟨(R (R Z1333 u28 28) u30 30),(R Z5736 u126 126),(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨(R u43 Z2243 43),Z7476,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3561⟩,⟨⟨(R Z693 u16 16),Z5005,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1515,Z6779,Z1515,Z1515⟩,⟨(R u113 Z2512 113),(R (R Z7733 u28 28) u30 30),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3866⟩⟩,⟨⟨⟨Z158,Z4230,Z158,Z158⟩,⟨Z1039,(R Z5206 u126 126),Z1039,Z1039⟩,⟨(R u100 Z1885 100),(R Z7119 u30 30),(R u100 Z1885 100),(R u100 Z1885 100)⟩,(R u56 Z2850 56)⟩,⟨⟨(R u23 Z310 23),Z4674,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1168 23),Z5457,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2064,(R (R Z7349 u16 16) u80 80),Z2064,Z2064⟩,Z3325⟩,⟨⟨Z501,Z4878,Z501,Z501⟩,⟨Z1349,Z5823,Z1349,Z1349⟩,⟨(R u45 Z2310 45),Z7574,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3637⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5045 u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u23 Z1580 23),(R (R Z6885 u16 16) u80 80),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u49 Z2532 49),(R Z7777 u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4084,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z930,(R (R Z5086 u78 78) u126 126),Z930,Z930⟩,⟨(R u128 Z1660 128),Z6934,(R u128 Z1660 128),(R u128 Z1660 128)⟩,(R u60 Z2637 60)⟩,⟨⟨Z188,Z4430,Z188,Z188⟩,⟨Z1105,Z5263,Z1105,Z1105⟩,⟨Z1962,(R Z7255 u28 28),Z1962,Z1962⟩,(R u60 Z2959 60)⟩,⟨⟨Z365,(R Z4760 u78 78),Z365,Z365⟩,⟨Z1238,Z5601,Z1238,Z1238⟩,⟨Z2155,(R (R Z7384 u16 16) u80 80),Z2155,Z2155⟩,Z3432⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z4926,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R (R u91 Z1412 91) u123 123),(R (R Z6282 u16 16) u80 80),(R (R u91 Z1412 91) u123 123),(R (R u91 Z1412 91) u123 123)⟩,⟨(R u45 Z2335 45),(R Z7648 u28 28),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4132 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z996,(R Z5138 u78 78),Z996,Z996⟩,⟨(R u100 Z1769 100),(R Z6997 u28 28),(R u100 Z1769 100),(R u100 Z1769 100)⟩,Z2734⟩,⟨⟨Z256,Z4528,Z256,Z256⟩,⟨Z1137,Z5322,Z1137,Z1137⟩,⟨Z1993,(R (R Z7307 u16 16) u80 80),Z1993,Z1993⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R Z404 u80 80),Z4793,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u91 Z1283 91),Z5638,(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨(R u43 Z2218 43),(R Z7425 u30 30),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3488⟩,⟨⟨(R Z617 u80 80),Z4958,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1489 u30 30),Z6726,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7674,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4172 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1026,(R Z5173 u78 78),Z1026,Z1026⟩,⟨(R u100 Z1867 100),Z7074,(R u100 Z1867 100),(R u100 Z1867 100)⟩,Z2787⟩,⟨⟨Z286,(R Z4582 u126 126),Z286,Z286⟩,⟨(R u23 Z1155 23),(R Z5395 u126 126),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R Z2044 u111 111),(R (R Z7330 u16 16) u80 80),(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z472,(R Z4836 u126 126),Z472,Z472⟩,⟨Z1337,Z5761,Z1337,Z1337⟩,⟨(R u43 Z2249 43),Z7496,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3595⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z5013,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1546,Z6786,Z1546,Z1546⟩,⟨(R u113 Z2516 113),(R (R Z7739 u28 28) u30 30),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3875⟩⟩,⟨⟨⟨Z172,Z4292,Z172,Z172⟩,⟨(R u23 Z1045 23),Z5214,(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨(R u100 Z1889 100),Z7155,(R u100 Z1889 100),(R u100 Z1889 100)⟩,(R u56 Z2859 56)⟩,⟨⟨Z328,(R Z4733 u78 78),Z328,Z328⟩,⟨(R u23 Z1202 23),Z5465,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z2077,(R (R (R Z7356 u16 16) u28 28) u80 80),Z2077,Z2077⟩,Z3337⟩,⟨⟨(R Z508 u78 78),(R Z4892 u126 126),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1353,(R Z5855 u126 126),Z1353,Z1353⟩,⟨(R u109 Z2315 109),(R Z7600 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3671⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5060 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u127 Z1602 127),Z6896,(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u113 Z2552 113),(R Z7784 u30 30),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4096,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z934,(R Z5094 u78 78),Z934,Z934⟩,⟨(R u128 Z1669 128),Z6943,(R u128 Z1669 128),(R u128 Z1669 128)⟩,(R u100 Z2670 100)⟩,⟨⟨(R u1 Z213 1),Z4446,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1114,Z5271,Z1114,Z1114⟩,⟨Z1967,Z7270,Z1967,Z1967⟩,Z2965⟩,⟨⟨(R Z379 u16 16),Z4768,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R Z1249 u87 87) u120 120),Z5609,(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z2178,(R (R Z7390 u16 16) u80 80),Z2178,Z2178⟩,Z3451⟩,⟨⟨(R Z587 u16 16),Z4932,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u91 Z1444 91),Z6485,(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u45 Z2339 45),(R Z7653 u30 30),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4146 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1005,(R Z5143 u78 78),Z1005,Z1005⟩,⟨Z1774,Z7024,Z1774,Z1774⟩,(R u56 Z2749 56)⟩,⟨⟨Z262,Z4532,Z262,Z262⟩,⟨Z1142,Z5345,Z1142,Z1142⟩,⟨Z2017,(R (R Z7315 u16 16) u80 80),Z2017,Z2017⟩,(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩,⟨⟨Z429,Z4803,Z429,Z429⟩,⟨(R u91 Z1293 91),Z5710,(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R u107 Z2226 107),(R Z7435 u30 30),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3496⟩,⟨⟨(R u45 Z634 45),Z4980,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1495,Z6745,Z1495,Z1495⟩,⟨(R (R Z2483 u80 80) u111 111),Z7682,(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4196,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1030,(R (R Z5185 u78 78) u126 126),Z1030,Z1030⟩,⟨(R u100 Z1875 100),Z7101,(R u100 Z1875 100),(R u100 Z1875 100)⟩,(R u127 Z2827 127)⟩,⟨⟨(R Z295 u78 78),Z4626,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u23 Z1159 23),Z5432,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2049,(R (R Z7336 u16 16) u80 80),Z2049,Z2049⟩,(R u128 (R u127 Z3246 127) 128)⟩,⟨⟨Z478,Z4854,Z478,Z478⟩,⟨Z1341,Z5768,Z1341,Z1341⟩,⟨(R u107 Z2272 107),Z7508,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3615⟩,⟨⟨(R Z748 u16 16),(R Z5019 u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1567 u126 126),Z6794,(R Z1567 u126 126),(R Z1567 u126 126)⟩,⟨(R u113 Z2521 113),(R Z7746 u28 28),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4327,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1077,(R Z5220 u126 126),Z1077,Z1077⟩,⟨Z1913,(R (R Z7175 u16 16) u80 80),Z1913,Z1913⟩,(R (R u56 Z2865 56) u64 64)⟩,⟨⟨Z335,Z4740,Z335,Z335⟩,⟨(R u23 Z1207 23),(R Z5471 u126 126),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2084,(R (R (R Z7362 u16 16) u30 30) u80 80),Z2084,Z2084⟩,Z3359⟩,⟨⟨(R u43 Z516 43),(R Z4906 u78 78),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1358,Z6086,Z1358,Z1358⟩,⟨(R u109 Z2323 109),Z7610,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3680⟩,⟨⟨Z883,(R Z5066 u78 78),Z883,Z883⟩,⟨(R u91 Z1610 91),(R (R Z6919 u16 16) u80 80),(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u113 Z2556 113),(R Z7789 u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z4028⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29028 ok29028)
