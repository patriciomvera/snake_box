import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s10704 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 62129722662989) (lf 1144008871808335916) (lf 77978150488493595035746308)) (node (lf 57727649128485) (lf 1024123) (lf 1144052852273938496) (lf 57727649128485)) (node (lf 3825655861) (lf 3408207) (lf 12617924658) (lf 3825655861)) (node (lf 103367511432038938879508502) (lf 819754091852234782) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 4899282953) (lf 16040935654) (lf 98961147297844) (lf 4899282953)) (node (lf 59926672416811) (lf 139104597409980) (lf 1044926379994693640) (lf 59926672416811)) (node (lf 1116994424628740264) (lf 3482023) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 778271) (lf 5235015710) (lf 778271) (lf 778271))) (node (node (lf 450583) (lf 16712114419) (lf 1135006070466281524) (lf 450583)) (node (lf 4362477609) (lf 3473689) (lf 846766899831537684) (lf 4362477609)) (node (lf 21475369008) (lf 3473791) (lf 21475369008) (lf 21475369008)) (node (lf 16443547845) (lf 139646433361950) (lf 16443547845) (lf 16443547845))) (node (node (lf 99517413531813) (lf 16712130743) (lf 7516782656) (lf 99517413531813)) (node (lf 134702591025301) (lf 3408183) (lf 12617826342) (lf 134702591025301)) (node (lf 12249124504285601153092) (lf 136352529055822) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 136904835915945) (lf 1134999473396121640) (lf 136904835915945) (lf 136904835915945)))) (node (node (node (lf 1335429) (lf 139104127590573) (lf 94565516820524) (lf 1335429)) (node (lf 57727649128457) (lf 16980599019) (lf 1144052852273938508) (lf 57727649128457)) (node (lf 4362543157) (lf 3539279) (lf 1556668) (lf 4362543157)) (node (lf 991321) (lf 1116991671687872542) (lf 991321) (lf 991321))) (node (node (lf 5301854223) (lf 62129856946225) (lf 1135006070465888308) (lf 5301854223)) (node (lf 26941055082509) (lf 1720444884563640414) (lf 12348489736) (lf 26941055082509)) (node (lf 21073182762) (lf 3424633) (lf 21073182762) (lf 21073182762)) (node (lf 1876163) (lf 139646432968734) (lf 1876163) (lf 1876163))) (node (node (lf 1261056277933637640) (lf 16712114405) (lf 100060658925622) (lf 1261056277933637640)) (node (lf 62126769446953) (lf 3391773) (lf 8560036937906308562980) (lf 62126769446953)) (node (lf 1630403) (lf 136352529055774) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 6715389554328785485864) (lf 16577798375) (lf 16577798375))) (node (node (lf 819747502366670982) (lf 13872496543863466164280) (lf 136347495530560) (lf 819747502366670982)) (node (lf 134702322458773) (lf 3375425) (lf 8781695107665167712298) (lf 134702322458773)) (node (lf 12322920488879339945998) (lf 774711497837576222) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 136355080093864) (lf 9150395803058917769260) (lf 136355080093864) (lf 136355080093864)))) (node (node (node (lf 1597579) (lf 138554371768492) (lf 1144008871808729132) (lf 1597579)) (node (lf 127555698237606) (lf 14020088513050675347548) (lf 129754989428819) (lf 127555698237606)) (node (lf 4362543145) (lf 3490139) (lf 15570813032) (lf 4362543145)) (node (lf 12765696389844770111562) (lf 100060390408222) (lf 12765696389844770111562) (lf 12765696389844770111562))) (node (node (lf 1220629) (lf 13577312605488510992432) (lf 98963563315252) (lf 1220629)) (node (lf 103365704237220) (lf 140204511772862) (lf 103365501861900) (lf 103365704237220)) (node (lf 16912982188) (lf 3375485) (lf 16912982188) (lf 16912982188)) (node (lf 8929278100447367282850) (lf 139646433034270) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 19059671052) (lf 9298276040563618513076) (lf 1144014369366474806) (lf 19059671052)) (node (lf 1089971177462849698) (lf 3522845) (lf 11006246948) (lf 1089971177462849698)) (node (lf 125357547602052) (lf 1135006070465789987) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040911015) (lf 9371720700947792756776) (lf 16040911015) (lf 16040911015))) (node (node (lf 26940786663461) (lf 136905641238713) (lf 136347495546944) (lf 26940786663461)) (node (lf 105015777091735) (lf 3547567) (lf 127556100358192) (lf 105015777091735)) (node (lf 1605780) (lf 94562295316510) (lf 1605780) (lf 1605780)) (node (lf 16846266603) (lf 9150404810258172526636) (lf 16846266603) (lf 16846266603)))) (node (node (node (lf 13221666949) (lf 8523751535) (lf 9150404814656219037748) (lf 13221666949)) (node (lf 128654337392778) (lf 1711436585663037532) (lf 90163174998024) (lf 128654337392778)) (node (lf 136901614297269) (lf 3309923) (lf 136901614297269) (lf 136901614297269)) (node (lf 761933) (lf 1135007169977434142) (lf 761933) (lf 761933))) (node (node (lf 12147925125) (lf 1126035163149394098) (lf 98963563331636) (lf 12147925125)) (node (lf 3288686607) (lf 3547567) (lf 12616859662) (lf 3288686607)) (node (lf 2080959) (lf 3539325) (lf 2080959) (lf 2080959)) (node (lf 15638241445) (lf 139646433067038) (lf 15638241445) (lf 15638241445))) (node (node (lf 1351843) (lf 8523800631) (lf 1116992771199991862) (lf 1351843)) (node (lf 64324987297813) (lf 3473695) (lf 1098981674178215972) (lf 64324987297813)) (node (lf 99135754527523827993837576) (lf 13086867520) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 66528037642313) (lf 92364077531176) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 57727649128487) (lf 136905708339384) (lf 138546787516480) (lf 57727649128487)) (node (lf 135802505322663) (lf 3375437) (lf 15570108464) (lf 135802505322663)) (node (lf 680007) (lf 94565516541982) (lf 680007) (lf 680007)) (node (lf 16040943819) (lf 94563235004460) (lf 16040943819) (lf 16040943819))))) (node (node (node (node (lf 1106053) (lf 68727060930637) (lf 94565516771372) (lf 1106053)) (node (lf 31338833158153) (lf 1040507) (lf 138546787237964) (lf 31338833158153)) (node (lf 4362543159) (lf 3440975) (lf 1044938479991849016) (lf 4362543159)) (node (lf 16510402710) (lf 98960341893150) (lf 16510402710) (lf 16510402710))) (node (node (lf 1006739467) (lf 17047609578) (lf 98961281515572) (lf 1006739467)) (node (lf 24741897609229) (lf 2089087) (lf 127550328537096) (lf 24741897609229)) (node (lf 136351858475188) (lf 3506545) (lf 136351858475188) (lf 136351858475188)) (node (lf 106994141370981130044981282) (lf 7516717086) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 3691241495) (lf 139104933028069) (lf 1144013269855240244) (lf 3691241495)) (node (lf 7583703081) (lf 3490073) (lf 846774596413046804) (lf 7583703081)) (node (lf 175926222979120) (lf 3506559) (lf 175926222979120) (lf 175926222979120)) (node (lf 16443547813) (lf 1135043453861691422) (lf 16443547813) (lf 16443547813))) (node (node (lf 8412526040113757855906) (lf 17114783975) (lf 136347495497792) (lf 8412526040113757855906)) (node (lf 103915996881045) (lf 3359035) (lf 103365501911082) (lf 103915996881045)) (node (lf 12249124504285601153036) (lf 138551552344142) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 136904835899561) (lf 1144006672785080360) (lf 136904835899561) (lf 136904835899561)))) (node (node (node (lf 1597573) (lf 138554371817700) (lf 1144008871808450604) (lf 1597573)) (node (lf 128105521160357) (lf 17114816755) (lf 1135043453861691504) (lf 128105521160357)) (node (lf 66524816023605) (lf 3424599) (lf 15570796648) (lf 66524816023605)) (node (lf 1007709) (lf 1135006070465789982) (lf 1007709) (lf 1007709))) (node (node (lf 10403094675) (lf 62129856913457) (lf 1144013269854847028) (lf 10403094675)) (node (lf 59926672416805) (lf 14093884496544902529118) (lf 1540104) (lf 59926672416805)) (node (lf 139100905971885) (lf 3449251) (lf 139100905971885) (lf 139100905971885)) (node (lf 1925351) (lf 5100863518) (lf 1925351) (lf 1925351))) (node (node (lf 1261056277933621256) (lf 16712114357) (lf 100060793143350) (lf 1261056277933621256)) (node (lf 1466419) (lf 3440925) (lf 846770199440212004) (lf 1466419)) (node (lf 1663171) (lf 774711505823563816) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 774711499179786280) (lf 15638257863) (lf 15638257863))) (node (node (lf 1035927981128999074) (lf 13872496543863466033208) (lf 138546787221568) (lf 1035927981128999074)) (node (lf 1499191) (lf 3408193) (lf 12348489776) (lf 1499191)) (node (lf 12322920488879339913230) (lf 92363272028190) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 136355080077480) (lf 9371756731943835041836) (lf 136355080077480) (lf 136355080077480)))) (node (node (node (lf 1335443) (lf 1957999) (lf 9372062976718496792620) (lf 1335443)) (node (lf 127555698237604) (lf 1711436586065756268) (lf 1540179) (lf 127555698237604)) (node (lf 8120705081) (lf 3539291) (lf 130857722298476) (lf 8120705081)) (node (lf 2056347) (lf 100060658843678) (lf 2056347) (lf 2056347))) (node (node (lf 172051) (lf 13577312605488510992432) (lf 1116991671688069172) (lf 172051)) (node (lf 129754989961386) (lf 140204243271870) (lf 12616859660) (lf 129754989961386)) (node (lf 138551150149804) (lf 3391869) (lf 138551150149804) (lf 138551150149804)) (node (lf 15906709733) (lf 7516815390) (lf 15906709733) (lf 15906709733))) (node (node (lf 157236471259158) (lf 2023543) (lf 100063074910262) (lf 157236471259158)) (node (lf 29140480991253) (lf 3359007) (lf 846774597486788644) (lf 29140480991253)) (node (lf 5302198343) (lf 1135006070465912884) (lf 5302198343) (lf 5302198343)) (node (lf 16577781927) (lf 810740296198815784) (lf 16577781927) (lf 16577781927))) (node (node (lf 22542605918217) (lf 136905708437736) (lf 138546787237952) (lf 22542605918217)) (node (lf 101717107859607) (lf 3424585) (lf 129755123646512) (lf 101717107859607)) (node (lf 1998996) (lf 94562832187422) (lf 1998996) (lf 1998996)) (node (lf 15906726091) (lf 9371765739143089799212) (lf 15906726091) (lf 15906726091)))) (node (node (node (lf 13221798021) (lf 7584211023) (lf 9297978767246163886132) (lf 13221798021)) (node (lf 1417261) (lf 139105000128748) (lf 1044925280483049480) (lf 1417261)) (node (lf 136901614297257) (lf 3375473) (lf 136901614297257) (lf 136901614297257)) (node (lf 1024093) (lf 1144014369366392862) (lf 1024093) (lf 1024093))) (node (node (lf 98966046916740) (lf 2007157) (lf 1116991671688085556) (lf 98966046916740)) (node (lf 7449485355) (lf 3375385) (lf 1540110) (lf 7449485355)) (node (lf 175926222979120) (lf 3359103) (lf 175926222979120) (lf 175926222979120)) (node (lf 16443613413) (lf 7516831774) (lf 16443613413) (lf 16443613413))) (node (node (lf 1368227) (lf 16712130803) (lf 1135007169977909302) (lf 1368227)) (node (lf 11363716797751741530132) (lf 3490079) (lf 12617809956) (lf 11363716797751741530132)) (node (lf 12101532535098123534344) (lf 13087146048) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 66528037642281) (lf 92364211748904) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 57727112241161) (lf 136905574121656) (lf 139646433361984) (lf 57727112241161)) (node (lf 9076653868811560468630) (lf 3391821) (lf 15972810800) (lf 9076653868811560468630)) (node (lf 974919) (lf 1116987273641295902) (lf 974919) (lf 974919)) (node (lf 16040943787) (lf 94565516705836) (lf 16040943787) (lf 16040943787))))) (node (node (node (node (lf 1138821) (lf 62129722466349) (lf 1144008871808401452) (lf 1138821)) (node (lf 57727112224777) (lf 17114833147) (lf 136347495825484) (lf 57727112224777)) (node (lf 3825655849) (lf 3457359) (lf 12617973816) (lf 3825655849)) (node (lf 8120901705) (lf 98960878764062) (lf 8120901705) (lf 8120901705))) (node (node (lf 5167751181) (lf 17047609574) (lf 98963563216948) (lf 5167751181)) (node (lf 59926403964965) (lf 1720444884832141406) (lf 393224) (lf 59926403964965)) (node (lf 136351858458792) (lf 3375481) (lf 136351858458792) (lf 136351858458792)) (node (lf 1892581) (lf 136347495432222) (lf 1892581) (lf 1892581))) (node (node (lf 1261038683465875464) (lf 16980582645) (lf 9372080995515052818484) (lf 1261038683465875464)) (node (lf 7583834161) (lf 3522841) (lf 1098981673104474132) (lf 7583834161)) (node (lf 175926222979120) (lf 3539327) (lf 175926222979120) (lf 175926222979120)) (node (lf 15369543845) (lf 1144050653250650142) (lf 15369543845) (lf 15369543845))) (node (node (lf 8412526037914533249156) (lf 17114783927) (lf 138546787188800) (lf 8412526037914533249156)) (node (lf 134702859460773) (lf 3391803) (lf 1062952877561839658) (lf 134702859460773)) (node (lf 12322920488879339946054) (lf 139651063988302) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 136355080093924) (lf 810742495222071340) (lf 136355080093924) (lf 136355080093924)))) (node (node (node (lf 1204359) (lf 130307833233580) (lf 1116987273641852972) (lf 1204359)) (node (lf 101166412513444) (lf 17114816747) (lf 1144052852273938544) (lf 101166412513444)) (node (lf 3825639465) (lf 3359067) (lf 15839232108) (lf 3825639465)) (node (lf 1007699) (lf 1144013269854748702) (lf 1007699) (lf 1007699))) (node (node (lf 12013707411) (lf 62129722695729) (lf 98963563282484) (lf 12013707411)) (node (lf 59926672416781) (lf 140204578824383) (lf 15838576648) (lf 59926672416781)) (node (lf 12685050028) (lf 3473785) (lf 12685050028) (lf 12685050028)) (node (lf 1892547) (lf 7516782622) (lf 1892547) (lf 1892547))) (node (node (lf 10403070090) (lf 16980549861) (lf 100063074844726) (lf 10403070090)) (node (lf 3691421747) (lf 3473693) (lf 103365099257892) (lf 3691421747)) (node (lf 1613893) (lf 878296496611885096) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 774711502401011752) (lf 15638257831) (lf 15638257831))) (node (node (lf 1035920284480454790) (lf 13872496543862660726840) (lf 139646433067072) (lf 1035920284480454790)) (node (lf 11437512781245968695318) (lf 3440961) (lf 129754989428784) (lf 11437512781245968695318)) (node (lf 942163) (lf 1144006672784883742) (lf 942163) (lf 942163)) (node (lf 7449960491) (lf 819749694476828716) (lf 7449960491) (lf 7449960491)))) (node (node (node (lf 1597587) (lf 62129856897103) (lf 819754092523339828) (lf 1597587)) (node (lf 368683) (lf 1711436586065756252) (lf 15570108499) (lf 368683)) (node (lf 8120639529) (lf 3318163) (lf 8120639529) (lf 8120639529)) (node (lf 16778870938) (lf 100060793061406) (lf 16778870938) (lf 16778870938))) (node (node (lf 172037) (lf 1657386792662138928) (lf 1135006070465986612) (lf 172037)) (node (lf 1062952877763674276) (lf 3293443) (lf 129754989428748) (lf 1062952877763674276)) (node (lf 1564854) (lf 3416479) (lf 1564854) (lf 1564854)) (node (lf 16443580645) (lf 136347495530526) (lf 16443580645) (lf 16443580645))) (node (node (lf 157236471259150) (lf 8523817079) (lf 100063074943030) (lf 157236471259150)) (node (lf 64324987412517) (lf 3408159) (lf 101166076067876) (lf 64324987412517)) (node (lf 126457193447558) (lf 107214598160438) (lf 126457193447558) (lf 126457193447558)) (node (lf 15503777959) (lf 810740299420041256) (lf 15503777959) (lf 15503777959))) (node (node (lf 57727112241189) (lf 136905708437688) (lf 139646433083456) (lf 57727112241189)) (node (lf 135802102669479) (lf 3457353) (lf 130854635290672) (lf 135802102669479)) (node (lf 974937) (lf 94563100622878) (lf 974937) (lf 974937)) (node (lf 15906726059) (lf 94562832351276) (lf 15906726059) (lf 15906726059)))) (node (node (node (lf 11208417415) (lf 8523735119) (lf 9371765743541136310324) (lf 11208417415)) (node (lf 26941055131685) (lf 139105000128700) (lf 11006148616) (lf 26941055131685)) (node (lf 136901614280873) (lf 3441009) (lf 136901614280873) (lf 136901614280873)) (node (lf 778319) (lf 4832362526) (lf 778319) (lf 778319))) (node (node (lf 1237015) (lf 68727597867061) (lf 1135006070466002996) (lf 1237015)) (node (lf 2886000655) (lf 3408153) (lf 1071984262045827086) (lf 2886000655)) (node (lf 175926222979120) (lf 3383707) (lf 175926222979120) (lf 175926222979120)) (node (lf 15906676933) (lf 136347495825438) (lf 15906676933) (lf 15906676933))) (node (node (lf 1400995) (lf 17114800375) (lf 1144014369366868022) (lf 1400995)) (node (lf 103916265447573) (lf 3522847) (lf 103365233475622) (lf 103916265447573)) (node (lf 5302231115) (lf 136352529055808) (lf 5302231115) (lf 5302231115)) (node (lf 62129453998121) (lf 92366493450280) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 31339370061861) (lf 2056315) (lf 1135043453861691456) (lf 31339370061861)) (node (lf 1515577) (lf 3457357) (lf 8560118010396182773810) (lf 1515577)) (node (lf 581655) (lf 1135001672419213342) (lf 581655) (lf 581655)) (node (lf 16846250155) (lf 1116987273641459756) (lf 16846250155) (lf 16846250155))))) (node (node (node (node (lf 1204357) (lf 139104127639725) (lf 1144008871808434220) (lf 1204357)) (node (lf 31339370061833) (lf 16980599027) (lf 1144050653250650188) (lf 31339370061833)) (node (lf 8120639543) (lf 3490127) (lf 127555697705016) (lf 8120639543)) (node (lf 729161) (lf 98963563118622) (lf 729161) (lf 729161))) (node (node (lf 43432789794823) (lf 62129856946281) (lf 1116991671687970868) (lf 43432789794823)) (node (lf 59926403964941) (lf 1720444884832075870) (lf 1044936275599491080) (lf 59926403964941)) (node (lf 21073182770) (lf 3408249) (lf 21073182770) (lf 21073182770)) (node (lf 1925349) (lf 138546787123230) (lf 1925349) (lf 1925349))) (node (node (lf 1261056277933637652) (lf 139104933028021) (lf 100060390490166) (lf 1261056277933637652)) (node (lf 62126769446957) (lf 3375389) (lf 747687701318516772) (lf 62126769446957)) (node (lf 1614019) (lf 13086867486) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 1144052852273938462) (lf 16040927463) (lf 16040927463))) (node (node (lf 8412526040113556504708) (lf 2039929) (lf 7516815424) (lf 8412526040113556504708)) (node (lf 134702859460757) (lf 3506491) (lf 12617859114) (lf 134702859460757)) (node (lf 12322848423038629232654) (lf 1135043458626453624) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 128108541542568) (lf 810742498443296812) (lf 128108541542568) (lf 128108541542568)))) (node (node (node (lf 1204363) (lf 138554371817644) (lf 1135001672419770412) (lf 1204363)) (node (lf 127554691580068) (lf 2072701) (lf 12617146382) (lf 127554691580068)) (node (lf 8120639541) (lf 3391835) (lf 15973449838) (lf 8120639541)) (node (lf 1007691) (lf 100059853537310) (lf 1007691) (lf 1007691))) (node (node (lf 801725406134829203) (lf 1657386792662171752) (lf 1135006070465953844) (lf 801725406134829203)) (node (lf 59926403915789) (lf 140204511772910) (lf 103365099159564) (lf 59926403915789)) (node (lf 16912982196) (lf 3506553) (lf 16912982196) (lf 16912982196)) (node (lf 1925315) (lf 138546787188766) (lf 1925315) (lf 1925315))) (node (node (lf 19059671060) (lf 16980549813) (lf 1116992771199598646) (lf 19059671060)) (node (lf 819754100241744018) (lf 3490077) (lf 1044925280483147812) (lf 819754100241744018)) (node (lf 55530505183301) (lf 107214463942708) (lf 55530505183301) (lf 55530505183301)) (node (lf 16040911047) (lf 9150359772062875484200) (lf 16040911047) (lf 16040911047))) (node (node (lf 1035927981061849222) (lf 13872496542763149099064) (lf 7516831808) (lf 1035927981061849222)) (node (lf 105015777091751) (lf 3473729) (lf 1540144) (lf 105015777091751)) (node (lf 1999044) (lf 819749693805658142) (lf 1999044) (lf 1999044)) (node (lf 16040960235) (lf 819749695013699628) (lf 16040960235) (lf 16040960235)))) (node (node (node (lf 11074183301) (lf 69826572574799) (lf 819754095744565300) (lf 11074183301)) (node (lf 128654404575394) (lf 1711436586065690716) (lf 747687700647411720) (lf 128654404575394)) (node (lf 101717107974313) (lf 3514795) (lf 101717107974313) (lf 101717107974313)) (node (lf 8389369933) (lf 100063074762782) (lf 8389369933) (lf 8389369933))) (node (node (lf 434197) (lf 16443662515) (lf 1144013269854945332) (lf 434197)) (node (lf 129754989961380) (lf 3514795) (lf 1540108) (lf 129754989961380)) (node (lf 17047216310) (lf 3506557) (lf 17047216310) (lf 17047216310)) (node (lf 15638241477) (lf 138546787221534) (lf 15638241477) (lf 15638241477))) (node (node (lf 1288081172555022350) (lf 8121147447) (lf 1144014369366573110) (lf 1288081172555022350)) (node (lf 64324987412501) (lf 3440927) (lf 1062952877159186468) (lf 64324987412501)) (node (lf 12101532535098123534404) (lf 13086818368) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1908841) (lf 92363809095720) (lf 1908841) (lf 1908841))) (node (node (lf 26940786663433) (lf 1121531563521933496) (lf 136347495825472) (lf 26940786663433)) (node (lf 105015642742935) (lf 3539273) (lf 1071984262045827120) (lf 105015642742935)) (node (lf 729111) (lf 94563234840606) (lf 729111) (lf 729111)) (node (lf 16846282987) (lf 94563100786732) (lf 16846282987) (lf 16846282987)))) (node (node (node (lf 13356032135) (lf 139654017663206) (lf 98960878862388) (lf 13356032135)) (node (lf 26941055131661) (lf 139105000063164) (lf 91262686642184) (lf 26941055131661)) (node (lf 101717040857256) (lf 3457393) (lf 101717040857256) (lf 101717040857256)) (node (lf 1040479) (lf 5100797982) (lf 1040479) (lf 1040479))) (node (node (lf 253975) (lf 139104933028083) (lf 1116991671688364084) (lf 253975)) (node (lf 7449403407) (lf 3424537) (lf 15838576654) (lf 7449403407)) (node (lf 21475369016) (lf 3408255) (lf 21475369016) (lf 21475369016)) (node (lf 15906676901) (lf 138546787516446) (lf 15906676901) (lf 15906676901))) (node (node (lf 1466531) (lf 16712130791) (lf 5100863552) (lf 1466531)) (node (lf 134702859493557) (lf 3391797) (lf 1044926379994775590) (lf 134702859493557)) (node (lf 128656485138570) (lf 139648916504640) (lf 128656485138570) (lf 128656485138570)) (node (lf 66527500509225) (lf 1116985074618204200) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 26940786647049) (lf 8523849851) (lf 1144050653250650176) (lf 26940786647049)) (node (lf 35737953558581) (lf 3359055) (lf 1098981675117740082) (lf 35737953558581)) (node (lf 974871) (lf 1144008871808172062) (lf 974871) (lf 974871)) (node (lf 1941613) (lf 1135001672419377196) (lf 1941613) (lf 1941613))))))
set_option maxRecDepth 524288 in
private def p10704 : Prog := (q (q (ReplayFast.packedGroup 6 0xc401b824102e50b0610b8164820b0fd40678021020a0ffc16083fa8483092c1f241f7848207da0eac1a103a909460cd83d080ef066c162405d80ba0942038c07700e101560d0805482cf06740b340578342015a153c19f054d0aae0cf82aa82d706740b54165833a05920b4c19d02d10b2618b82c8859f0c5c16742f586420bf20c0c32b03010bce195832885530cd415442e3866a0bea16fc33505bd0b0e19e82c285a70cf417141a38632068a0c8c31303210b26188819085870c340c842a9861e06420c0c30b0301095e12a856880df067c154405f84ae145a016c05f0059019e02c806680cb0164032406380b2018a02dc05b00dd01ae02d806a80d3016c034415f8296057a0a8c14702a105560a481548133017404c409780ba025a068c05f01a1094e129804685830fdc0d382030959098e1318530808b077c022425380820fb20acc19b0a8901260cd804e808b00840c48115008a05fc0bd804905820b0c190831705ea0cbc0ac826f0487053411d816e8463080c2864177864a04f619e82d30a31044601f8368808b062408a81df022209b40be832d065e0c8418b82f505860564022814d026300c40b841118312045401081df0092149413640c9827a0a140bb825d055e084c08280cf02220bcc064813b05de0c8418f823102620836121829f03de0832118c2730536075c0ff823282ef04140678111027a05dc06481450ada0bbc190831f05da0cac194837b019e0324088828503b60624136826f04a608ec1578213046207fc14d4177819e041408882f2827b033c0828111020a033c0bb813d0822032409d82e9067a0b4c16483eb048e0fcc28c837e85930bac19a82c907a20664203413d833e0a0c09e82f386f20f3c2014177822205dc2098411057f03240ed8189028a0bb41958329057e09b4137817f0476011c144c03102e505de088828302ee1034064813b0a3e0bb40bf8175065615e415f83e9008e00c42b3413d819204f4174833d067614ea143c289050e06c2178c32b05e50b4617882d0879f061c010803f00920a96290853682ef067c1418564821b0cf40cf82a4820b05dc082828504ba0abc122829b04e606cc24d4105819e0fd40bb8401020a06641fb4105804204141f6824707ca0f440868037059614ac0224105830e041402083cf05760cf419d85148a6b0a0c293424784c2091c08c827485cb09642be857b0a6a0b922bec2830a8105de06783fd02ee0dc2193c19f050609541368327064915ee14185488af300dc2b981448aef15dc09d45638342158a2bbc04f062b14bc1754177831205dc160832105ea06242bb83f507f200840adc15302b50ad612e82748003000418a82b485ff00fc0234177807e04541e7404b867a0bfa022c04b02ee01122bbc1db07f515d60c5804e8ae7011c29582ec8ae30c8418f456f83b609b21e7c04900420fd21e5c24502e50da6140825500a5033e1e580cf079e0da4199c1130ad90a561358295066515b601f8529827e14a429b456b833600dc1e8854f008d15a61418053833e014a29fc19f0506044c2b2451f833e14fa193c33d054b0cec1524295866a0c9a11ec281047a0a52029c51f00a5155e13285568acf093c0b9456584aa14fa2b1c0530a52050a2b0c2c9066a0bac09f455f838e05022aec113027d0b8619a82c9009d03b6076812705c2156e19a82e48ab30d04182c3210609155e14282b08aab093c14e43cd83420f322a4c19f0549150606681268a7b06140ec826c8a4f067c29d4515850615021e8c037009d0f3613f85270a290f260cf8219018a0504174833d05a60cec029817f05510b7617882dc817702ec0a040cf8796033c1e883cd0792040c1a543cd8a920f3413082748a570cac15f45278a3a15021e6c3cb01fa033c1e8819f06d200fc2958052869b0cd4199829686970a0c159c53d0a81071e293833a819f0f2c1e6834d0696152412e827304ea071c09a80c5023204b4277402d805a033a0e3c2b105660a3414581c702de06dc0d84553820601040238551809e153e29782bc83ab00fc0ea80528a9b00fc29b454b85a60cf417481408a0303342804549879604c41e68547818a13ba2a2c281052914ce0cd85328a870cf419d4541833e0964152453f854a14f619d833d05d204fa29dc219054d14e619a83328a6f068402941318262091c0964535866a0cfa299c19f04fe0b14199833505aa0cfc029817f054914c60e382ae83ef09240fb81b085b70c5c16d452f866a0b22296c5190a5704fc294c2d30a4f0cf417442c584fe0a520eac04f05a60cf416341d384ba092c13a41218226062402440f583aa074c0c1401f80b6048407a818303aa007a090c05b00d6048412f82c48a4b0cbc18b82c284a307d404b406d8382094200fc01f00d90b160ea81828573012415c82c48a47007c0c1449b838e079a108c0590036071403241f383e207cc0ca420f828e006c0e28150834f083c0d38210870b0cf41694307836e079215bc1bd0535087e02b818105ae0cac18541eb870a0e240ec838683d307ac0d281e880e301e4038849a83f3087c0fbc1f903ee0652112c2b7060d088e11281ab04451486169833d0575147e152851d85b60c5c1a1451b836a079228cc1a10a29082610382090361145e0c4810704d5106620c844f0202109a20cc1090206106228ac04300a5) (q (ReplayFast.packedGroup 6 0x87c0d8828703e5015e02b817d02d50fae12783f4817b137425c80bd09c50ee6139806300e1052e0088015009a052a1cbc03f0ad503b60ba80ec853706641fb41f383e60a6a1a6c55501ba159a192c3b903120c941b8834d09110dc605582eb0ab90d3601880370ace10da1a1c0ab05d50cae1e5824503820a6c00c832882ef0cac0188177006e159c20b432b872e00fc29b82d50a5e1154159c199009d05de22d832b089a0e5c01f817708ba097422981870386105c084856a8387092c0b781c305f905de0cd817703aa04241598416865711642268333072d0c460898504856700c4125817283cf072c0f341438a56050a0e1c1b704e5005e0e180168557149c28e8536844f13c427a822709e50a7610c821d081105de13f851f02fe14a204bc09702ee0aba00fc0ff0a59007600f801c82f7012c2a1813302f60aaa0e4c19b07ed049e1408126831b03fc09f408f8342054c014818d011d035e13f80d680df044c03741b386220f42079c0c50281036614e827b04ea072414340d782060aca06ac1b304f5007e079801e81a7034c26084d901ae134a069c0d30986035426240d381b2034c27f423782060d0a116c203033609fc160834d060108ae115822d0a250566015804c821b08dc06840b5814602d4067401781d2005a040c081065502be13f8371028205fc08640ab833614bc29c804905b61512054c2c70662012416d8158810302ac04080a9096902ae05780ab09650cae26b83eb010103d607a832a83fb0a1414e409783fa025a1fbc03703a90fd6142829a843f00ac01d40bb854e02ec094418d831a087a1f9c109027d0cee084856c8083010419d425980860962086c10d05d10fb613f80ff056506fe05981bf01610fae05684ae852f09fc14b425984b2014a11ec23d08410c4e01f8312852700fc1b84181807e0a4a009c009002600ea0b2c2c1042e05740a9830302ca06340c043d3821e04541e943e987ca04fa0f2c26303ca146c14d4121804204821f2c2eb0a5e15d2191c037054906f60de81bb02dd0a460a980290645090e024854f05fd077e0ec81df07b905160cc802500a1031e063814482c305841218290879f03141b8c54b0a6d0c9608982a4862703142b1406d82e201b40b9418f832e063a188c2d1061108160ec818505e608140bd853c85cf076c0ec83d6853f04d4158426f80e2033a083c10f020e1052102c2f305e209bc121815682870bb40a140698226062412a806882c708140b1426b84ca0aba12bc257085507960d981e48357076411a4169805205a202bc02900ae0c440b441a982ba012c161817982f204ca035c1a5035501960d481ad03c9005e00b806480d309ac1978324803b01a4035801d01e9068e0b981a302e1082e049808d039a146a0dfc1bf00c907d60fa820a835706ac105429983860192134c285053d025604a812880df031412a821900dd05a610d8168838f080c0e34121807e15342908120832b05740a98194829305240c1420182d2089411a414f8402053c0b0422f84d205d4137419584aa0a0c10b816480ff080c0ec815d02a608ba03ac197032901ce02082e680cf03a4033407180ea01cc03884c900fe1282039c0750946133c03984de80c3018404942938226011a0f8c313041607c415741c78526062c14c406f8286071c0374369841e024a189c1ef04150706122816e814f06cc0dd82728113085c16082590625020625984cd015e13b203dc0b7012d01e60de81c1054101d603a808100f2022424b407580f6021403a849e814b0294277407b80f61262052c4db015212da051c0a3014e12c405284ae814f029c1b440a3896a135c05184e480c7070c0314369815e132a15bc24d056e05ba0bbc1fb012d01ee03d84c68037005c00d817080bf05dc02f40478312011a19bc16f066e05ca104c209053d0cde00c803a811f08740a9815d02c9016e02d808e82d305740b442c182ba054c160419584060a0414b415f82be0652164c2c9066d02761b4809d06e2138a04ec09d015212c21b8c0a309650da626684cb013e12ba033c0170386019a152c03f0549072e0e581c903050cf60da833c86870104023426d83120bcc295826d02fe011a19dc1010ad50b9e01b833a859f0b3c173425384aa094a162c25905890cf60d982a086770404023414b8296065219ac03f04b215a2197c3850a990cb603f84ea865306f40a8416b855e084c194816a865705540c1432986120b7402a432380ae0b6410d830502d50c860a98132863f0a1418cc25d055d0b5e12c82d6862f08ec0ac4313860a0d04037416582ca156415541e383c60542188c30505b10c3e007803a861b09542a442db84760a22117c165045e0896112832285af09fc2a441a383820542082c10507fa062416d810f07ca0dc41fa83fb07f207640a981a30a9a0b5c1788157029a093c0b742db820a0ff40c4837107f200fc0d182db054b0a9402342db806200dc0b9824f07c9068e1fd83f707fe069c1018029097d000600081a284a7153416d8343058909060db8150838b006c0e28066826705740b24105820a09041b883f707ea0fec0c382530616092c12283ff034e04cc118430b84f605bc0b981e305f5094e082811b04a60fb409e82ba85fb05bc0b9803902a1094e08280fd0236094a0c7c161031e0a5a17dc01902a10b1610c806e8483) (ReplayFast.packedGroup 6 0x2d4018839b018a02c40c383b0805b0e441ca822d0725005e1258173007205bc12080ec802707040a383cb048a097418f828507ea00bc13981ef04c600b400b8013036102ee06b83c0815309fc05580bb0151034e1a180f28083061c020403d807a0f940c640cb84960bf401380ca81a300dc08480cf87d2147c09f817f02ea15ca065c261023209da064c3d102121582063c33502ed030613f82c705a2030205dc2d30a860bac05d40c18a860ce408082a6816b031405a83e5028102fe1688339038d02f606b8380816b086406440b18206050c11b40a783ba08d202bc02900ad02860848322813f05740cc8219033e14d414180a080eb027c03a40a3818e0c540a2406183ae045c030405580aa05a2010c03f079d0046008802105720bda050c33f06820aa41828178813f0cc410d80e6813b097405381f0804b00940b1409983b20c9a03fc08500fd01c605b8099016100560388015016e02660de81f4802b069c00a4095830a03a2043c0f701f203d2042c20f0141020e10b827f032e080c0ae817b05f20cc40b04011830e0084008407f8036059414c817280fb086c03f4071813a02c4067406d818202f2035c0cf0956136c042850a80b313bc02c84e680c7018c26a84d1010e1272031c063095201f4252406381060cb202cc09f096d010e01b804280a30a0c04a855b067e0c3201ac035043e057a024c25d00020ac201ec541035e063201dc001044500ce0b782fb02e5005e11f8238801f066c0ea4003802e034a000c00f000600cc12e8285025e0004017842500a21082001c033000209441688339041a003c0198001006e012401d803d000607241c7403d81fa003c0008251058e0e1401e856b030e15341ce404981960122028c1f1046100ee01d828b01d60344142812f0a0100ee019800f04ba0a140978001033600bc142827d070610940f884210846068428c820302ba0b742488190806b00141874033850a00040cd800f051600cc212806d0062013c168833900ea1082019c285001e0004097827d0336094416382d1067200d40198471025a0e8201ac23d08d100ce0ce815d09260b0a017c027049209ca013c1b7036a05ba000c001001e0a141d3803f08ca0fdc23c81990522120a011c0370312043c152401d8332039c16383d0801f02fc0078001850a09f41c5844103420d4c1a8842f0a9a0b5416c852f0ab60b8c1828129086a10f40cc815d0642054c10a804f00a20aa40b3814f03da00cc01a802302da009c000400f817e0a14097827d0a8e0e1c21c8431034215340cd802902ba0b5424782a88007046c12e8285025e0a2c1468193003a03bc0a48183001e00bc001803b00b2034c0384003800600140aa8099039601ac05983b8805f00bc001800502aa02640e5806b016609cc03180b4805f00ec0d1400f801a003c003802f02aa02640b281cb00d606fc051826e803b007407d404980920b3c09340d3842205c202cc2710396034c02c81a8817f08940d6813501fa0a1405f41ad850a06b2112c285025e042428241e1807e0a420d7c2d305d106b60978508817f04bc284850501de0ab4270850f017e12ea080c229020106a60dc81b082cb083c00b816e82b704d413581388203066c14b409784ca025a076c25d04e503a60cf816481cf06740d440e182260f4a05cc25f03c209e2021c0cd008604041fb82a5031603b2050c16f01d205c200ac081019d00460ee815a801704c4008814700160054050817102de00ec07080e7062102860a3800b002a02840b8816f049e00ea050c36701560b542a6834880ef0a040ce815d0591019627384ef0142143202ac30905ba00a402a401186b608940988077035e00440d680650132088410d84e909ee02e425e406782e2019c0b7422582620d740ec83568447097414f420d862e0ad20a5c021094d04c60a3800b002a05c40b7824b007501de1a3807706ca04c41b08359067615b41a780fd03a504c61a3818906b2044c0a583630262090a0c0c55105fd052e03b814b06c901de1ac820d05760d1c03b83610262060203bc07706c60d641a3833b066a0d3c1238354829309840a4420d865e0d1a03bc147001600540b8803b028e05bc11d820d04960d8403b825503120a52106c359028e0424089834f06c2092c0b7414b850a052a098c147026106ae10d8474825b0624087839681ff03fc1a540c9818a0b7a044c30b025a022410681ab020a032411183f107de061c1e5825b006203f4152422382260c4a106c12d02ee02240d5c1050267040c2b6408986e604b41b7830b01120dfc142813306560dea099c379050a0dbc082810304ce07640f28507069a048a044c37906ea02241bb412d8616088c099812d050a09ac11281aa83cb0a140f241ab820a0de406280f305de15c41b98213035504ce0968105080a10441928133081504b6096841304c2032408d824504e904b6082812d06f60f9c149412d850a09ac123812d041a07f2111c1050a7e0c2c08282a307ce0a7411184fa87cf0314206824706f20cec1f3437d821214a2112c333020904ce0a980c5043606ac11281328617041420780c5020a0a4c1be42c9859201d216fc55f054d023e01f808e84b709141854159843e00140ac40f58a4603d20f9c0090026068a0bec2df057905ae0e08245079609ec13a8147036e0064009825f04b6))) (q (ReplayFast.packedGroup 6 0x10541c1805f084d0076000800304ca09ac109801d007606641fb804f00820e8201dc00308d20e7c0c4804d064500760008003084a10841c180570845006600184690892062401b8073019a016a007c12f001b009c0078061001a0046001847708d20154238400f801a009c030800307490036013800f04ce003400c80510006005c02281e90076004400e82e700c6125403b83da803b099c0f4846107ba077c00e401180d2119403583e1031200fc08a8010807700ec22f40518006006400683a304ce013c02281d906d607a400ec1150295004e00e80128073093c0374027800a00e4125800d05fa009c13d40398072000c234847f08c600c423883a505820c2416e854c807301d4002803902560a3c0284039807201d6002800300320034031804507c5014602880888073001403a8003003200340318039008b082c022407584aa000c235846508f201ac033803f012901be15b803280db000c23e406b800611ca034c00308f1019e00183a680c300340e9405b82fa036a029c19b050201d2027c00307390136210810f08d101260838418804300840d54047818e0e8a022c16f012602340e68306807b076406684fc807701141ec403982220daa018c00308ed00be0dd80d4805b07ec03d402b80060f7200fc1b90935006607280e302e5005e0018199033611aa004c09b002e0292003c003020900160028009000e000c00c801f00560074214402b84fe000c00f803f0556109200fc0370032000c00e81c908f200fc155818b03a9006601f8003005600dc01f800303aa15340c582dd00a60d1412a82a7043211da004c007000a000c215800908fe006400e84808033000c0e4842a801300dc01f8003021e011c15e852f009e06642364007800a007c0018019005a001c0188037079610a2003c003001205dc223844b0892066400382c0805b000c1e681c90829006601f8003003200ae12b84268033000c01b80190012113c0c482a4803f0014001842b00861142004c259027a0b1c2ba40058012000c002801f0752000c00e83a507460e740c3802a803b098400e402b81fa0262010c219043a11ba00fc0030752000c1d1816b073a0e941cf81950741006608784188013000c1d383a9073e0e8c04183a0800b000c1c783a905ca0e0a001c009000a01bc00480050312044c01080030ace00c4147800f064a06642a9856d009e00b4051839b05960db404480610031001601c80090312044c01080030ace00c400782a50781000e01c8005003e00ec010800300560794017403b8012044c001856d03d500be06284f8805700bc004401f800a00240c481130042000c218842d070e00ac221828503ca10e42a68121054a0b641ea8031060a05c41908369042609ac09140058012001401d803d06660eaa002c037000a034400f4005801206240108285000a05dc135821301420ecc1d683bb033201060d98320803f00240c481130782007c192403d8332032201dc0090216081417683f2807314fc004402f86660e32015c009031201a411d828905490086004802b0012034c1998021075d00b608982be805700ac19983be80570dc400440218012044c0ec801905da03ca00cc2f304da0b6c1174017838a019a006c0dd01be05ca004c009000600341e1802109150036001800d090a00841da400d801a00562a680ab05a9003600183bd018a066c0a082eb0a5e14e402782db038d00260048003001a159c018800f078a121c0cc81d4801f093c0b7856700720ca41f5400d80060034062800f071210cc02a843a801f042401b800e801b000c006843e801f000c09d82e905d60e14297854d05660ed2006c003090a0a6c1de40098006002405a83c90062159c01b83888013000c24283bd033207540188567006e10fa003c2e10601001601b803c8007003400b8019005608ec1258245000e00240248005000604bc0388015010e025c0364009888600dc00440078a66001a004c00f0919001e19d8440800b046c12581310092000400280b902b607cc0d1815903ed00160038009000a046c1258049000202e40ad804d03ed007e0cc81808033003401080178032098400b83bf003b0f2c0e0802f05f5005e00c801704960e1c0848037003a033c1e0401d870e098400082af04260eec140801d0765005e00c801701520f0200bc261002e0ad4076802f0092046c07881e68033006400f802b048a0e2c0848037018a15dc0cc83b6805709840178032803f091c1258017078e05cc01880b4803301ac147812f0a8d0036015806b003e09141e581c102d60cdc00c811f001a05440f1820f034a016a00fc02d02ee00ec020801f0881010628c82dd068a0b5c0e48442805b00ec016803f00820df420d40418a320b741a2801f058a1112016c133005a08ec299841d08ae02fc128402d82e605bc018814d0336013c16682d1005a0bd419c84570406063a016c0c1015d00ae016824507960704035816b066e0064009811f00560ca40a881e3034a07e409b804102ee0e1c17283c08083089c1158510805b02c401683bf02ee0e1c02083ac805b02c4016803b017500b605e802d073102ee05d83c6817b02f407f838a817b0fb405e40bb871a0e6c02083b08163005c05883bf017605da035c24b02e600e40b78241010a0ca413d811d01ba02dc040806a8163005c12581730062) (q (ReplayFast.packedGroup 5 0x4400280030846008c0194005800a004c0048011005a006c03e8030800b0024008802d0016007c0028007006207fc10d80c303b608cc18d804b0642006a002c00b003e0024008802d000a003406181db046a080418e802905e6006412a800e801700c40058021002e099414280070aae01540ad822104c607440e7818301e2024200bc02d04360024008801b02a60c840ec818506060bc40ab814d02de0814127810f002d0026016815d03320084015821b00360c84180804b05c60c6c0128041003e00bc11680130012091c0f9402f804200b4015801b0002086c190804b0636010400f819902ba0c04171802500060d7c0048053002500b6017802d009100ae0008004804304d400e401780061084215809f08450036010800480170034005401380d601a400b80130006027c2354017800600ac00b402180060082019c003074100c600280350002009c01880330046093c022403580660054034403380060e8a017c00308cd00460018011074900b60f0801b80060e7400d801508c9006e016841f006e00f422f801b033206240878181009d00b6127804d006500ae042802c803f000c1ee80030056007c01e83de803f007c001825306d500ae00183d900060f8400f800307ae0f6c116802a803f01fc016800307c600041ef803b03d20a1401c812501c2007a006c057001a0162016c00d008d007e00685028017003400f4009801a046c004833d0015002608d8008803f13bc00f80ad001a143200fc00d096d005e000806d0852019c0878189006e005c0c0400b801a02e4017823f001500261308278800f00341344001807e027400f800d04960004004805b00860c6400381fb0069007e12e801f0632070c000401f801a009c04e804301da003415a8027013a014400f800d004e0274016405181160204028405b801a05c40d1820f0102001a00dc00308c5001e00d800680af026c02e4055840e001a028c0b7000d002e0058006809b003403c824d02dd011e0528071000d00f60068245038201e40194005807a000c23d8005009a11e41238046809b032c0bb83cd074500f6018803d000611ea01ec18904aa000c1d1846708c2023c237400b801600f2024c003073d01160018424805f002c150802f01b1010e03280b3000d010606180a6807f0914013403d850e082200dc01b016d003e0c4800e80770b9c0ef8460801300340044027801a07f200ec00d0a11006600183a88027000c240400f822a15ba006c027001a003c009800f004e0034000800303ca0adc019823b003a0124091810d007600640cc803d089e010c1d2403d8006062401b81810746013c01e838e8077) (ReplayFast.packedGroup 0 0x204e400e40018002004c002801500650006013824f0002))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10704 : (runProg 5 (evenMask 217) (s10704,get4 s10704 0) p10704).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h23 h29 h30 h31 h64 h72 h76 h78 h87 h88 h93 h106 h112 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u112 (R u107 (R u106 Z2269 106) 107) 112)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u112 (R u109 (R u106 Z2356 106) 109) 112)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u104 := (R (R u112 (R (R (R Z2482 u108 108) u110 110) u111 111) 112) u128 128)
  have u80 := (R (R u112 (R (R (R Z2484 u108 108) u110 110) u111 111) 112) u128 128)
  have u49 := Z2488
  have u113 := Z2489
  have u71 := (R u104 (R u80 (R u72 Z388 72) 80) 104)
  have u70 := (R u104 (R u80 (R u72 Z394 72) 80) 104)
  have u68 := (R u104 (R u80 (R u72 Z397 72) 80) 104)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u79 := (R u112 (R u80 (R u72 Z812 72) 80) 112)
  have u96 := (R u112 (R u80 (R u72 Z823 72) 80) 112)
  have u40 := (R u104 Z2049 104)
  have u103 := (R u112 (R u104 (R u72 Z2084 72) 104) 112)
  have u102 := (R u112 (R u104 (R u72 Z2090 72) 104) 112)
  have u100 := (R u112 (R u104 (R u72 Z2093 72) 104) 112)
  have u120 := (R u112 (R u104 (R u72 Z2095 72) 104) 112)
  have u105 := (R u109 (R u107 (R u106 Z2129 106) 107) 109)
  have good : Claims4 f s10704 := ⟨⟨⟨⟨⟨(R u1 Z18 1),Z2746,(R Z5472 u96 96),(R u1 Z18 1)⟩,⟨Z1002,(R u45 (R u29 Z3115 29) 45),(R Z5788 u96 96),Z1002⟩,⟨(R u12 Z1416 12),Z3682,(R (R (R Z7704 u30 30) u64 64) u128 128),(R u12 Z1416 12)⟩,⟨(R u43 Z2225 43),(R Z5235 u79 79),(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨(R u12 Z161 12),(R (R (R Z2836 u87 87) u103 103) u120 120),(R (R Z5609 u96 96) u102 102),(R u12 Z161 12)⟩,⟨Z1099,(R (R Z3210 u110 110) u128 128),(R Z6801 u68 68),Z1099⟩,⟨(R Z1461 u96 96),Z3830,(R Z1461 u96 96),(R Z1461 u96 96)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R Z5270 u79 79) u96 96) u103 103),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),(R u106 Z2975 106),(R Z5648 u120 120),(R u43 (R u12 Z522 12) 43)⟩,⟨(R u23 Z1206 23),Z3436,(R Z7193 u30 30),(R u23 Z1206 23)⟩,⟨(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),Z3884,(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64)⟩,⟨(R u113 Z2556 113),(R (R Z5309 u79 79) u120 120),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z920,(R u107 Z3035 107),(R (R (R Z5757 u96 96) u100 100) u120 120),Z920⟩,⟨Z1349,Z3574,(R (R (R Z7538 u30 30) u64 64) u128 128),Z1349⟩,⟨(R Z1964 u40 40),(R Z4664 u103 103),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨Z2663,(R Z5380 u96 96),Z2663,Z2663⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z2778,(R (R Z5490 u103 103) u120 120),(R u65 Z22 65)⟩,⟨Z1008,(R u109 Z3139 109),(R Z5837 u102 102),Z1008⟩,⟨(R u12 Z1425 12),Z3688,(R (R (R (R Z7775 u30 30) u31 31) u64 64) u128 128),(R u12 Z1425 12)⟩,⟨(R u43 (R u12 Z2252 12) 43),(R Z5244 u79 79),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩⟩,⟨⟨(R u23 Z320 23),Z2844,(R Z5615 u96 96),(R u23 Z320 23)⟩,⟨Z1107,(R (R Z3236 u31 31) u64 64),(R (R (R Z6847 u64 64) u68 68) u128 128),Z1107⟩,⟨(R (R (R u29 (R Z1490 u13 13) 29) u30 30) u31 31),Z3860,(R (R (R u29 (R Z1490 u13 13) 29) u30 30) u31 31),(R (R (R u29 (R Z1490 u13 13) 29) u30 30) u31 31)⟩,⟨(R u113 Z2509 113),(R (R Z5276 u79 79) u96 96),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R u106 Z2986 106),(R (R Z5664 u96 96) u102 102),(R (R u12 Z590 12) u16 16)⟩,⟨Z1219,Z3452,Z7406,Z1219⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z4244 u79 79),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2603 113),Z5315,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z983 u87 87),(R Z3074 u64 64),(R (R Z5765 u96 96) u102 102),(R Z983 u87 87)⟩,⟨Z1353,Z3614,Z7624,Z1353⟩,⟨(R Z2020 u40 40),(R Z5193 u79 79),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨(R (R Z2679 u100 100) u120 120),Z5440,(R (R Z2679 u100 100) u120 120),(R (R Z2679 u100 100) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z2786 u102 102) u120 120),(R Z5505 u120 120),(R u65 Z30 65)⟩,⟨(R (R Z1040 u68 68) u88 88),(R Z3179 u64 64),(R Z6585 u30 30),(R (R Z1040 u68 68) u88 88)⟩,⟨(R u12 Z1430 12),Z3739,(R (R (R Z7811 u31 31) u64 64) u128 128),(R u12 Z1430 12)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z5249 u79 79) u100 100),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩⟩,⟨⟨Z459,(R Z2862 u64 64),(R (R Z5628 u102 102) u120 120),Z459⟩,⟨(R (R Z1142 u70 70) u88 88),(R (R Z3260 u111 111) u128 128),(R (R Z6962 u30 30) u70 70),(R (R Z1142 u70 70) u88 88)⟩,⟨(R (R (R Z1569 u78 78) u93 93) u96 96),Z3873,(R (R (R Z1569 u78 78) u93 93) u96 96),(R (R (R Z1569 u78 78) u93 93) u96 96)⟩,⟨(R u113 Z2521 113),(R (R Z5284 u79 79) u100 100),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),Z2994,(R Z5671 u96 96),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30)⟩,⟨(R Z1302 u93 93),Z3458,(R (R (R Z7433 u64 64) u88 88) u128 128),(R Z1302 u93 93)⟩,⟨(R (R Z1780 u100 100) u102 102),Z4461,(R (R Z1780 u100 100) u102 102),(R (R Z1780 u100 100) u102 102)⟩,⟨(R u113 Z2614 113),Z5326,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z990,Z3093,(R (R Z5771 u96 96) u103 103),Z990⟩,⟨Z1392,Z3620,(R (R Z7662 u31 31) u88 88),Z1392⟩,⟨(R (R (R u106 (R Z2203 u105 105) 106) u108 108) u110 110),(R (R Z5212 u79 79) u96 96),(R (R (R u106 (R Z2203 u105 105) 106) u108 108) u110 110),(R (R (R u106 (R Z2203 u105 105) 106) u108 108) u110 110)⟩,⟨(R u113 Z2712 113),Z5451,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u23 Z2796 23),Z5595,(R u65 Z70 65)⟩,⟨(R (R Z1094 u87 87) u93 93),(R (R Z3184 u30 30) u64 64),(R (R Z6781 u68 68) u88 88),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1443,Z3773,Z1443,Z1443⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z5256 u79 79),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨(R u106 Z505 106),(R Z2942 u105 105),(R (R Z5634 u103 103) u120 120),(R u106 Z505 106)⟩,⟨(R u23 Z1151 23),Z3339,(R (R (R Z7109 u30 30) u71 71) u88 88),(R u23 Z1151 23)⟩,⟨(R (R (R (R Z1622 u79 79) u87 87) u93 93) u96 96),Z3879,(R (R (R (R Z1622 u79 79) u87 87) u93 93) u96 96),(R (R (R (R Z1622 u79 79) u87 87) u93 93) u96 96)⟩,⟨(R u113 Z2552 113),(R (R Z5291 u79 79) u102 102),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R u43 Z3018 43),(R Z5702 u120 120),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1327,Z3464,(R Z7459 u30 30),Z1327⟩,⟨Z1861,(R (R Z4564 u96 96) u103 103),Z1861,Z1861⟩,⟨Z2645,(R (R Z5374 u96 96) u102 102),Z2645,Z2645⟩⟩,⟨⟨Z996,(R (R Z3103 u108 108) u128 128),(R (R Z5784 u96 96) u120 120),Z996⟩,⟨Z1404,Z3671,(R (R (R Z7681 u64 64) u88 88) u128 128),Z1404⟩,⟨(R u43 Z2216 43),(R (R Z5218 u79 79) u120 120),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u113 Z2719 113),(R (R Z5466 u96 96) u103 103),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2748,(R (R Z5477 u100 100) u120 120),(R u65 Z19 65)⟩,⟨Z1003,(R u45 (R u29 Z3121 29) 45),(R (R Z5821 u102 102) u103 103),Z1003⟩,⟨(R u12 Z1419 12),Z3683,(R Z7736 u30 30),(R u12 Z1419 12)⟩,⟨(R (R (R u107 (R Z2241 u105 105) 107) u108 108) u111 111),(R (R Z5237 u79 79) u96 96),(R (R (R u107 (R Z2241 u105 105) 107) u108 108) u111 111),(R (R (R u107 (R Z2241 u105 105) 107) u108 108) u111 111)⟩⟩,⟨⟨(R u1 Z195 1),(R (R (R Z2837 u87 87) u103 103) u120 120),(R (R Z5610 u96 96) u103 103),(R u1 Z195 1)⟩,⟨Z1101,Z3211,(R (R Z6824 u68 68) u88 88),Z1101⟩,⟨(R (R Z1462 u76 76) u96 96),Z3831,(R (R Z1462 u76 76) u96 96),(R (R Z1462 u76 76) u96 96)⟩,⟨(R u49 Z2505 49),(R (R (R Z5273 u79 79) u96 96) u120 120),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u43 Z531 43),Z2983,(R Z5649 u120 120),(R u43 Z531 43)⟩,⟨(R u23 Z1208 23),Z3437,(R Z7239 u30 30),(R u23 Z1208 23)⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),Z3885,(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩,⟨(R u113 Z2557 113),(R Z5310 u79 79),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z931,(R u107 Z3042 107),(R (R Z5758 u96 96) u100 100),Z931⟩,⟨Z1350,Z3589,(R (R Z7569 u30 30) u88 88),Z1350⟩,⟨(R Z1967 u40 40),(R Z4668 u103 103),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨Z2669,(R Z5381 u96 96),Z2669,Z2669⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z2781 u102 102) u120 120),(R Z5493 u103 103),(R u65 Z23 65)⟩,⟨Z1030,(R u109 Z3143 109),(R Z5869 u120 120),Z1030⟩,⟨Z1426,Z3719,(R (R (R Z7790 u30 30) u64 64) u128 128),Z1426⟩,⟨(R u45 Z2300 45),(R Z5245 u79 79),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u65 Z437 65),Z2847,(R Z5616 u96 96),(R u65 Z437 65)⟩,⟨Z1108,(R Z3237 u31 31),(R (R (R (R Z6855 u30 30) u64 64) u68 68) u128 128),Z1108⟩,⟨Z1563,Z3861,Z1563,Z1563⟩,⟨(R u113 Z2511 113),(R (R (R Z5277 u79 79) u100 100) u102 102),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R u106 Z2988 106),(R (R Z5665 u96 96) u103 103),(R (R u12 Z591 12) u16 16)⟩,⟨Z1254,Z3454,(R Z7414 u30 30),Z1254⟩,⟨(R u113 (R u65 Z1723 65) 113),Z4254,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2604 113),(R Z5317 u96 96),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z984 u87 87),(R Z3075 u64 64),(R (R Z5766 u96 96) u102 102),(R Z984 u87 87)⟩,⟨Z1360,Z3615,(R (R (R Z7651 u64 64) u88 88) u128 128),Z1360⟩,⟨(R Z2021 u40 40),(R (R Z5198 u79 79) u96 96),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨(R (R Z2680 u100 100) u120 120),Z5442,(R (R Z2680 u100 100) u120 120),(R (R Z2680 u100 100) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2787,Z5507,(R u65 Z31 65)⟩,⟨(R (R Z1041 u68 68) u88 88),(R (R Z3180 u30 30) u64 64),(R (R (R Z6597 u30 30) u64 64) u128 128),(R (R Z1041 u68 68) u88 88)⟩,⟨(R u12 Z1432 12),Z3741,(R (R Z7850 u64 64) u128 128),(R u12 Z1432 12)⟩,⟨(R u109 Z2327 109),(R (R Z5250 u79 79) u102 102),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R Z2863 u40 40),(R Z5629 u102 102),(R u14 (R u12 Z460 12) 14)⟩,⟨(R (R Z1145 u70 70) u88 88),(R (R Z3262 u111 111) u128 128),(R (R (R Z6973 u30 30) u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨(R (R Z1571 u78 78) u96 96),Z3874,(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u113 Z2549 113),(R (R (R Z5288 u79 79) u102 102) u120 120),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u31 31),Z2999,(R (R Z5676 u100 100) u120 120),(R (R (R Z747 u13 13) u16 16) u31 31)⟩,⟨Z1315,Z3460,(R Z7435 u30 30),Z1315⟩,⟨(R u43 Z1789 43),Z4463,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2616 113),(R Z5342 u96 96),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z992,(R (R Z3099 u108 108) u128 128),(R (R Z5772 u96 96) u103 103),Z992⟩,⟨Z1394,Z3654,(R (R Z7663 u31 31) u88 88),Z1394⟩,⟨(R (R (R u106 (R Z2204 u105 105) 106) u108 108) u110 110),(R (R Z5213 u79 79) u100 100),(R (R (R u106 (R Z2204 u105 105) 106) u108 108) u110 110),(R (R (R u106 (R Z2204 u105 105) 106) u108 108) u110 110)⟩,⟨(R u113 Z2713 113),Z5453,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u23 Z2797 23),Z5596,(R u65 Z71 65)⟩,⟨Z1095,(R (R Z3205 u110 110) u128 128),(R Z6788 u68 68),Z1095⟩,⟨Z1448,Z3826,Z1448,Z1448⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z5257 u79 79),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z2946,(R Z5635 u103 103),(R (R Z506 u76 76) u78 78)⟩,⟨(R u23 Z1152 23),Z3432,(R (R (R (R Z7144 u30 30) u64 64) u71 71) u128 128),(R u23 Z1152 23)⟩,⟨(R (R (R Z1646 u16 16) u30 30) u31 31),Z3880,(R (R (R Z1646 u16 16) u30 30) u31 31),(R (R (R Z1646 u16 16) u30 30) u31 31)⟩,⟨(R u113 Z2553 113),(R (R (R Z5294 u79 79) u103 103) u120 120),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R u107 Z3028 107),(R Z5703 u120 120),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1330 u30 30),Z3465,(R (R (R Z7460 u30 30) u64 64) u128 128),(R Z1330 u30 30)⟩,⟨(R Z1862 u40 40),(R (R Z4576 u96 96) u120 120),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2646,(R (R Z5375 u96 96) u103 103),Z2646,Z2646⟩⟩,⟨⟨Z999,(R (R Z3104 u108 108) u128 128),(R (R Z5785 u96 96) u120 120),Z999⟩,⟨Z1412,Z3672,(R (R (R Z7686 u64 64) u88 88) u128 128),Z1412⟩,⟨(R u43 Z2222 43),(R Z5219 u79 79),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2720 113),(R (R Z5469 u96 96) u120 120),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2750,(R Z5480 u100 100),(R u65 Z20 65)⟩,⟨Z1005,(R u109 Z3134 109),(R (R Z5832 u102 102) u120 120),Z1005⟩,⟨(R u12 Z1421 12),Z3684,(R (R (R Z7740 u30 30) u64 64) u128 128),(R u12 Z1421 12)⟩,⟨(R u43 Z2250 43),(R (R Z5238 u79 79) u100 100),(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨(R u14 Z267 14),(R (R (R Z2838 u87 87) u103 103) u120 120),(R (R Z5613 u96 96) u120 120),(R u14 Z267 14)⟩,⟨Z1102,(R (R Z3234 u31 31) u64 64),(R (R (R (R Z6828 u64 64) u68 68) u88 88) u128 128),Z1102⟩,⟨(R (R Z1465 u76 76) u96 96),Z3858,(R (R Z1465 u76 76) u96 96),(R (R Z1465 u76 76) u96 96)⟩,⟨(R u113 Z2506 113),(R (R Z5274 u79 79) u96 96),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R u106 Z2984 106),Z5652,(R (R u12 Z586 12) u16 16)⟩,⟨(R u23 Z1210 23),Z3439,(R Z7263 u30 30),(R u23 Z1210 23)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z3886,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2558 113),(R Z5311 u79 79),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z933,(R u107 Z3044 107),(R (R Z5759 u96 96) u100 100),Z933⟩,⟨Z1351,Z3591,(R Z7601 u30 30),Z1351⟩,⟨(R Z2017 u40 40),(R Z4672 u103 103),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨(R (R Z2675 u100 100) u120 120),(R Z5433 u96 96),(R (R Z2675 u100 100) u120 120),(R (R Z2675 u100 100) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z2783 u102 102) u120 120),(R Z5503 u120 120),(R u65 Z25 65)⟩,⟨(R (R Z1036 u68 68) u88 88),(R u109 Z3145 109),(R Z5871 u120 120),(R (R Z1036 u68 68) u88 88)⟩,⟨(R u12 Z1427 12),Z3733,(R (R (R Z7793 u30 30) u64 64) u128 128),(R u12 Z1427 12)⟩,⟨(R u45 Z2307 45),(R Z5246 u79 79),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R u65 Z440 65),Z2853,(R (R Z5621 u100 100) u120 120),(R u65 Z440 65)⟩,⟨Z1111,Z3252,(R (R (R Z6880 u64 64) u68 68) u128 128),Z1111⟩,⟨(R (R (R Z1566 u78 78) u93 93) u96 96),Z3862,(R (R (R Z1566 u78 78) u93 93) u96 96),(R (R (R Z1566 u78 78) u93 93) u96 96)⟩,⟨(R u113 Z2513 113),(R (R (R Z5281 u79 79) u100 100) u120 120),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R (R Z665 u78 78) u79 79) u93 93),(R u106 Z2989 106),(R (R Z5668 u96 96) u120 120),(R (R (R Z665 u78 78) u79 79) u93 93)⟩,⟨(R u29 Z1255 29),Z3455,(R (R Z7425 u30 30) u88 88),(R u29 Z1255 29)⟩,⟨Z1731,Z4256,Z1731,Z1731⟩,⟨(R u113 Z2605 113),(R Z5323 u120 120),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z985 u87 87),(R Z3077 u64 64),(R (R Z5767 u96 96) u102 102),(R Z985 u87 87)⟩,⟨(R Z1383 u31 31),Z3616,(R (R Z7656 u30 30) u88 88),(R Z1383 u31 31)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5207 u79 79),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u49 Z2694 49),(R Z5444 u96 96),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2793,(R Z5588 u96 96),(R u65 Z32 65)⟩,⟨(R u29 (R u23 Z1044 23) 29),(R (R Z3181 u30 30) u64 64),(R (R Z6685 u64 64) u128 128),(R u29 (R u23 Z1044 23) 29)⟩,⟨(R u12 Z1433 12),Z3756,(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R (R (R u109 (R Z2328 u105 105) 109) u110 110) u111 111),(R (R Z5251 u79 79) u103 103),(R (R (R u109 (R Z2328 u105 105) 109) u110 110) u111 111),(R (R (R u109 (R Z2328 u105 105) 109) u110 110) u111 111)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),(R (R Z2865 u40 40) u64 64),(R Z5630 u102 102),(R u14 (R u12 Z470 12) 14)⟩,⟨(R Z1146 u70 70),Z3325,(R (R Z7005 u30 30) u70 70),(R Z1146 u70 70)⟩,⟨(R (R (R (R Z1619 u79 79) u87 87) u93 93) u96 96),Z3875,(R (R (R (R Z1619 u79 79) u87 87) u93 93) u96 96),(R (R (R (R Z1619 u79 79) u87 87) u93 93) u96 96)⟩,⟨(R u113 Z2550 113),(R (R Z5289 u79 79) u102 102),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u31 31),(R u43 Z3005 43),(R (R Z5683 u102 102) u120 120),(R (R (R Z748 u13 13) u16 16) u31 31)⟩,⟨Z1316,Z3462,(R (R Z7452 u64 64) u128 128),Z1316⟩,⟨(R (R Z1833 u100 100) u103 103),(R Z4488 u103 103),(R (R Z1833 u100 100) u103 103),(R (R Z1833 u100 100) u103 103)⟩,⟨(R u113 Z2617 113),(R Z5348 u120 120),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z993,(R (R Z3101 u108 108) u128 128),(R (R Z5773 u96 96) u103 103),Z993⟩,⟨Z1395,Z3656,(R (R Z7664 u31 31) u88 88),Z1395⟩,⟨(R u43 Z2213 43),(R (R Z5214 u79 79) u102 102),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2714 113),(R (R Z5464 u96 96) u100 100),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u23 Z2807 23),Z5597,(R u65 Z128 65)⟩,⟨Z1096,(R (R Z3207 u110 110) u128 128),(R (R (R Z6792 u64 64) u68 68) u128 128),Z1096⟩,⟨Z1454,Z3828,Z1454,Z1454⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z5268 u79 79) u96 96) u100 100),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z512,Z2959,(R Z5636 u103 103),Z512⟩,⟨(R u23 Z1160 23),Z3433,(R Z7164 u71 71),(R u23 Z1160 23)⟩,⟨(R (R (R Z1647 u30 30) u31 31) u64 64),Z3881,(R (R (R Z1647 u30 30) u31 31) u64 64),(R (R (R Z1647 u30 30) u31 31) u64 64)⟩,⟨(R u113 Z2554 113),(R (R Z5307 u79 79) u120 120),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R u107 Z3031 107),(R Z5704 u120 120),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1345,Z3467,(R (R Z7503 u30 30) u88 88),Z1345⟩,⟨(R u45 Z1892 45),(R Z4580 u96 96),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2647,(R (R Z5378 u96 96) u120 120),Z2647,Z2647⟩⟩,⟨⟨Z1000,Z3105,(R Z5786 u96 96),Z1000⟩,⟨Z1413,Z3675,Z7692,Z1413⟩,⟨(R u43 Z2223 43),(R Z5220 u79 79),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2725 113),(R Z5470 u96 96),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2769,(R Z5487 u102 102),(R u65 Z21 65)⟩,⟨Z1006,(R u109 Z3137 109),(R Z5836 u102 102),Z1006⟩,⟨(R u12 Z1423 12),Z3686,(R (R Z7762 u64 64) u128 128),(R u12 Z1423 12)⟩,⟨(R u43 (R u12 Z2251 12) 43),(R (R Z5243 u79 79) u120 120),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩⟩,⟨⟨Z318,Z2841,(R Z5614 u96 96),Z318⟩,⟨Z1105,(R (R Z3235 u31 31) u64 64),(R Z6843 u68 68),Z1105⟩,⟨(R (R (R u29 (R Z1489 u13 13) 29) u30 30) u31 31),Z3859,(R (R (R u29 (R Z1489 u13 13) 29) u30 30) u31 31),(R (R (R u29 (R Z1489 u13 13) 29) u30 30) u31 31)⟩,⟨(R u113 Z2507 113),(R (R Z5275 u79 79) u96 96),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z2985,(R (R Z5663 u96 96) u100 100),(R (R u12 Z588 12) u16 16)⟩,⟨Z1216,Z3451,(R Z7399 u88 88),Z1216⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z4228 u79 79) u103 103),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2602 113),(R Z5312 u79 79),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z934,Z3052,(R (R (R Z5764 u96 96) u102 102) u120 120),Z934⟩,⟨Z1352,Z3595,(R (R (R Z7604 u30 30) u64 64) u128 128),Z1352⟩,⟨(R Z2018 u40 40),Z4724,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨(R (R Z2677 u100 100) u120 120),(R Z5439 u120 120),(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z2784 u102 102) u120 120),(R Z5504 u120 120),(R u65 Z28 65)⟩,⟨(R (R Z1038 u68 68) u88 88),Z3158,(R (R Z6133 u30 30) u71 71),(R (R Z1038 u68 68) u88 88)⟩,⟨(R u12 Z1429 12),Z3735,(R (R (R Z7795 u30 30) u64 64) u128 128),(R u12 Z1429 12)⟩,⟨(R u45 Z2309 45),(R (R Z5248 u79 79) u96 96),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R Z455 u105 105),(R (R Z2861 u40 40) u64 64),(R Z5623 u100 100),(R Z455 u105 105)⟩,⟨Z1114,(R (R Z3258 u111 111) u128 128),(R (R Z6937 u30 30) u70 70),Z1114⟩,⟨(R (R (R Z1568 u78 78) u93 93) u96 96),Z3863,(R (R (R Z1568 u78 78) u93 93) u96 96),(R (R (R Z1568 u78 78) u93 93) u96 96)⟩,⟨(R u113 Z2516 113),(R (R Z5283 u79 79) u100 100),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R u106 Z2991 106),(R Z5669 u96 96),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30)⟩,⟨(R Z1301 u93 93),Z3456,(R Z7429 u88 88),(R Z1301 u93 93)⟩,⟨Z1743,(R Z4444 u103 103),Z1743,Z1743⟩,⟨(R u113 Z2613 113),Z5324,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z988 u87 87),(R Z3078 u64 64),(R (R (R Z5770 u96 96) u103 103) u120 120),(R Z988 u87 87)⟩,⟨Z1391,Z3617,(R (R (R (R Z7659 u30 30) u64 64) u88 88) u128 128),Z1391⟩,⟨(R (R (R u106 (R Z2202 u105 105) 106) u108 108) u110 110),(R Z5210 u79 79),(R (R (R u106 (R Z2202 u105 105) 106) u108 108) u110 110),(R (R (R u106 (R Z2202 u105 105) 106) u108 108) u110 110)⟩,⟨(R u113 Z2708 113),(R Z5445 u100 100),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2795,(R Z5594 u120 120),(R u65 Z69 65)⟩,⟨(R (R Z1090 u87 87) u93 93),(R (R Z3182 u30 30) u64 64),(R Z6779 u68 68),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1441,Z3763,Z1441,Z1441⟩,⟨(R u45 Z2337 45),(R (R Z5254 u79 79) u120 120),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),(R u113 Z2928 113),(R Z5631 u102 102),(R u14 (R u12 Z471 12) 14)⟩,⟨(R (R Z1147 u70 70) u88 88),Z3337,(R (R (R (R Z7008 u30 30) u64 64) u70 70) u128 128),(R (R Z1147 u70 70) u88 88)⟩,⟨(R (R (R Z1621 u79 79) u93 93) u96 96),Z3878,(R (R (R Z1621 u79 79) u93 93) u96 96),(R (R (R Z1621 u79 79) u93 93) u96 96)⟩,⟨(R u113 Z2551 113),(R (R Z5290 u79 79) u102 102),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z749 u16 16) u31 31),(R u43 Z3009 43),(R Z5686 u102 102),(R (R Z749 u16 16) u31 31)⟩,⟨Z1317,Z3463,(R Z7457 u30 30),Z1317⟩,⟨(R Z1858 u40 40),(R (R Z4556 u96 96) u100 100),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2628,(R (R Z5373 u96 96) u100 100),Z2628,Z2628⟩⟩,⟨⟨Z995,(R Z3102 u108 108),(R (R Z5783 u96 96) u120 120),Z995⟩,⟨Z1403,Z3660,(R Z7679 u88 88),Z1403⟩,⟨(R u43 Z2214 43),(R (R Z5215 u79 79) u103 103),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2718 113),(R (R Z5465 u96 96) u102 102),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z2834 u103 103) u120 120),(R (R Z5608 u96 96) u100 100),(R u65 Z130 65)⟩,⟨Z1098,(R (R Z3208 u110 110) u128 128),(R (R Z6794 u68 68) u88 88),Z1098⟩,⟨(R (R Z1460 u76 76) u96 96),Z3829,(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R (R Z5269 u79 79) u96 96) u102 102),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z2973,(R Z5647 u120 120),(R u43 (R u12 Z519 12) 43)⟩,⟨(R u23 Z1167 23),Z3434,(R (R (R Z7169 u64 64) u71 71) u128 128),(R u23 Z1167 23)⟩,⟨(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64),Z3882,(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64)⟩,⟨(R u113 Z2555 113),(R (R Z5308 u79 79) u120 120),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R u107 Z3033 107),(R (R (R Z5753 u96 96) u100 100) u102 102),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1346,Z3564,(R Z7507 u88 88),Z1346⟩,⟨(R (R Z1939 u102 102) u103 103),(R Z4586 u96 96),(R (R Z1939 u102 102) u103 103),(R (R Z1939 u102 102) u103 103)⟩,⟨Z2648,(R Z5379 u96 96),Z2648,Z2648⟩⟩,⟨⟨Z1001,(R u45 Z3108 45),(R Z5787 u96 96),Z1001⟩,⟨Z1414,Z3680,(R Z7703 u30 30),Z1414⟩,⟨(R u43 Z2224 43),(R Z5221 u79 79),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2734,(R Z5471 u96 96),Z2734,Z2734⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10704 ok10704)
