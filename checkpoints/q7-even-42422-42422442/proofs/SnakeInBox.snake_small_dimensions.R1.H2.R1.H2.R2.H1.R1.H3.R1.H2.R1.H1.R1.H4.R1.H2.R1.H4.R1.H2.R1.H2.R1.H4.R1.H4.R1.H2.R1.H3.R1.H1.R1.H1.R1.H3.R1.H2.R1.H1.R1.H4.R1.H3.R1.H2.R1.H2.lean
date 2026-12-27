import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s30022 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1053936882281627786) (lf 8855446048566051340318) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15772262603) (lf 7010528434717234380808) (lf 15772262603) (lf 15772262603)) (node (lf 9150666052578913616040) (lf 129753781469226) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 109962438189188) (lf 3441021) (lf 109962438189188) (lf 109962438189188)) (node (lf 401449) (lf 7600878308063751618604) (lf 401449) (lf 401449)) (node (lf 62128917192781) (lf 1062952875548573708) (lf 62128917192781) (lf 62128917192781)) (lf 62129856946225)) (node (node (lf 172051) (lf 1116999921515298860) (lf 172051) (lf 172051)) (node (lf 7010591510958326464662) (lf 9298276004821570879540) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711950553) (lf 801730904363253796) (lf 16711950553) (lf 16711950553)) (lf 17114783987)) (node (node (lf 125905692598437) (lf 1135030259721961539) (lf 125905692598437) (lf 125905692598437)) (node (lf 1614019) (lf 9298239990318203011150) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 846770199440212004) (lf 1990851) (lf 1990851)) (lf 3227907))) (node (node (node (lf 872488965) (lf 3490127) (lf 872488965) (lf 872488965)) (node (lf 97318390292645) (lf 8855211866882985787432) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939109294114897932) (lf 130851011411976) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727060930661) (lf 104465416306736) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 106501) (lf 810734797835231262) (lf 106501) (lf 106501)) (node (lf 1089971177462849698) (lf 9150503889449974857772) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 132506252353737) (lf 8707610878401625505806) (lf 132506252353737) (lf 132506252353737)) (lf 132507057660081)) (node (node (lf 819742003734659206) (lf 927848737702264884) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1116994424628740264) (lf 9298086854736732602422) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 2056347) (lf 792727003643379754) (lf 2056347) (lf 2056347)) (lf 1121531563521802424)) (node (node (lf 819747502366670982) (lf 7527028273677414498334) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8412634141899923931268) (lf 855758701561626632) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676933) (lf 1044936279626416164) (lf 15906676933) (lf 15906676933)) (lf 3424537))) (node (node (node (lf 11074183301) (lf 3162467) (lf 11074183301) (lf 11074183301)) (node (lf 130304812884109) (lf 9297978760649094119464) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707854109071898132620) (lf 936836692819181580) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057627309) (lf 104465550524466) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5301854223) (lf 878296496611885096) (lf 5301854223) (lf 5301854223)) (node (lf 134702859460787) (lf 9372080991117006307372) (lf 134702859460787) (lf 134702859460787)) (node (lf 729159) (lf 8781713106670514438158) (lf 729159) (lf 729159)) (lf 66528306159669)) (node (node (lf 1288081172555022350) (lf 927848737836482614) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 8523341879) (lf 8855365006862502707272) (lf 8523341879) (lf 8523341879)) (node (lf 778319) (lf 1098975076840013872) (lf 778319) (lf 778319)) (lf 2072701)) (node (node (lf 10920940892388331929608) (lf 9371720695450234617886) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 57729796874311) (lf 1827004) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781927) (lf 8707655927592038826022) (lf 16577781927) (lf 16577781927)) (lf 3227941))) (node (node (node (lf 1122313) (lf 3506545) (lf 1122313) (lf 1122313)) (node (lf 7449485327) (lf 9298239969427482083368) (lf 7449485327) (lf 7449485327)) (node (lf 8781650092566125297806) (lf 8707628891700623392780) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523735119) (lf 1071971073140834384) (lf 8523735119) (lf 8523735119))) (node (node (lf 5436219405) (lf 819749701120606252) (lf 5436219405) (lf 5436219405)) (node (lf 9002839869819446395028) (lf 8855355988668131672116) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1826967) (lf 8707628896098669903892) (lf 1826967) (lf 1826967)) (lf 16980549861)) (node (node (lf 15033704606) (lf 1117004870861127756) (lf 15033704606) (lf 15033704606)) (node (lf 12819308721) (lf 9298086866831360507980) (lf 12819308721) (lf 12819308721)) (node (lf 1013431976714764448) (lf 1044939577892864062) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 1139544861982818492)) (node (node (lf 128104447385737) (lf 9297978755151535980574) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107668971721) (lf 765699906710355976) (lf 128107668971721) (lf 128107668971721)) (node (lf 132506789404841) (lf 8707655929791062081578) (lf 132506789404841) (lf 132506789404841)) (lf 3522871)))) (node (node (node (node (lf 1335429) (lf 3490121) (lf 1335429) (lf 1335429)) (node (lf 26941055131685) (lf 9150666011339979096094) (lf 26941055131685) (lf 26941055131685)) (node (lf 8634004080183119200394) (lf 7010555456314998652936) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040960235) (lf 855785096081817648) (lf 16040960235) (lf 16040960235))) (node (node (lf 9597722763) (lf 3383707) (lf 9597722763) (lf 9597722763)) (node (lf 7583703081) (lf 9297978762848117375020) (lf 7583703081) (lf 7583703081)) (node (lf 6510223433) (lf 8781505939988143390732) (lf 6510223433) (lf 6510223433)) (lf 62129722695729)) (node (node (lf 98966046916740) (lf 1135014320024813612) (lf 98966046916740) (lf 98966046916740)) (node (lf 9076653869361651826838) (lf 8265042165009354391606) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778315) (lf 936838893184614436) (lf 778315) (lf 778315)) (lf 16577781943)) (node (node (lf 125906229502117) (lf 1117024662070427760) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953832472922519257092) (lf 9372081009808703979598) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7047258181) (lf 6567833613938326896676) (lf 7047258181) (lf 7047258181)) (lf 3350935))) (node (node (node (lf 1409392645) (lf 3490135) (lf 1409392645) (lf 1409392645)) (node (lf 95119232770189) (lf 6715425583125804515368) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886871749) (lf 846754804666581004) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792233005) (lf 129754184122416) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5167751181) (lf 878301993499017246) (lf 5167751181) (lf 5167751181)) (node (lf 1482805) (lf 9150512896649229615148) (lf 1482805) (lf 1482805)) (node (lf 1080987069898670280) (lf 846773496498749454) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 1085498367650955440)) (node (node (lf 153937533648904) (lf 1008913530995081268) (lf 153937533648904) (lf 153937533648904)) (node (lf 172631513350194) (lf 9371954895824997842998) (lf 172631513350194) (lf 172631513350194)) (node (lf 8389402717) (lf 855777398426681386) (lf 8389402717) (lf 8389402717)) (lf 2056315)) (node (node (lf 1035927981061849222) (lf 9150341752166807830558) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5302181895) (lf 122606553661476) (lf 5302181895) (lf 5302181895)) (node (lf 15369543845) (lf 1062952877159186468) (lf 15369543845) (lf 15369543845)) (lf 3375389))) (node (node (node (lf 2617319431) (lf 3178857) (lf 2617319431) (lf 2617319431)) (node (lf 8707709976289488486540) (lf 9298059825442386935848) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 61028197556239) (lf 6493992581253686394892) (lf 61028197556239) (lf 61028197556239)) (node (lf 9298240007368016167116) (lf 1540280) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 927828394254614662) (lf 900827139132686376) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 103916265447573) (lf 8264961099116549947444) (lf 103916265447573) (lf 103916265447573)) (node (lf 974931) (lf 792721505279934484) (lf 974931) (lf 974931)) (lf 66528306044981)) (node (node (lf 88521357615247) (lf 1135007172595253302) (lf 88521357615247) (lf 88521357615247)) (node (lf 4228309023) (lf 8855446071655795523656) (lf 4228309023) (lf 4228309023)) (node (lf 1827023) (lf 855781796473192498) (lf 1827023) (lf 1827023)) (lf 14020088513050675347548)) (node (node (lf 128104447402149) (lf 7600869293167915466782) (lf 128104447402149) (lf 128104447402149)) (node (lf 99135754527527676485877828) (lf 5239505895649074839560) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66528037642343) (lf 8560090982201348735014) (lf 66528037642343) (lf 66528037642343)) (lf 3424553))) (node (node (node (lf 73733) (lf 3375481) (lf 73733) (lf 73733)) (node (lf 7449600043) (lf 9372080988917983051816) (lf 7449600043) (lf 7449600043)) (node (lf 44535523156041) (lf 7010555458514021908492) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507192058063) (lf 15570796648) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1225023082331226124) (lf 918828887084204067) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 34638307680295) (lf 8265069185507607035956) (lf 34638307680295) (lf 34638307680295)) (node (lf 1108007568620961942) (lf 846774596413046804) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 9298276040563618513076)) (node (node (lf 417827) (lf 1008919579315667022) (lf 417827) (lf 417827)) (node (lf 12685090977) (lf 9371954907919625748556) (lf 12685090977) (lf 12685090977)) (node (lf 1892581) (lf 1044949473497514064) (lf 1892581) (lf 1892581)) (lf 14093884494345342271550)) (node (node (lf 128105521160329) (lf 8855337962174994251806) (lf 128105521160329) (lf 128105521160329)) (node (lf 7969930299079227113608) (lf 6125057697579801018376) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132506789388489) (lf 8560090984400371990570) (lf 132506789388489) (lf 132506789388489)) (lf 3473723)))) (node (node (node (node (lf 1335431) (lf 3375437) (lf 1335431) (lf 1335431)) (node (lf 59926403964965) (lf 9372062969021915398174) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928820162629) (lf 97865662087176) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846282987) (lf 12349472816) (lf 16846282987) (lf 16846282987))) (node (node (lf 10403045515) (lf 3506559) (lf 10403045515) (lf 10403045515)) (node (lf 16174686377) (lf 8265042159511796252716) (lf 16174686377) (lf 16174686377)) (node (lf 123709085573325) (lf 129751768203276) (lf 123709085573325) (lf 123709085573325)) (lf 13577312604388730732592)) (node (node (lf 450583) (lf 1144021519279570988) (lf 450583) (lf 450583)) (node (lf 136901614297269) (lf 9371846809433940754486) (lf 136901614297269) (lf 136901614297269)) (node (lf 1827037) (lf 765703206855852070) (lf 1827037) (lf 1827037)) (lf 1693419988264583256)) (node (node (lf 8412526037914533249156) (lf 1144046259834699888) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13758963909) (lf 9298276029010826690656) (lf 13758963909) (lf 13758963909)) (node (lf 7315693605) (lf 8560081973902582349860) (lf 7315693605) (lf 7315693605)) (lf 3375377))) (node (node (node (lf 4630814725) (lf 3318163) (lf 4630814725) (lf 4630814725)) (node (lf 130303739125901) (lf 8264952085320225423400) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724033677) (lf 828743704692031500) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057873069) (lf 1062950679075455026) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 918828891447050372) (lf 1008895937332641822) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64324987297813) (lf 9150593961442522431532) (lf 64324987297813) (lf 64324987297813)) (node (lf 16443285653) (lf 96766553096206) (lf 16443285653) (lf 16443285653)) (lf 16577896691)) (node (node (lf 86871821664394) (lf 1116999922052169780) (lf 86871821664394) (lf 86871821664394)) (node (lf 12685058221) (lf 9298276005921082507318) (lf 12685058221) (lf 12685058221)) (node (lf 1024093) (lf 1098971778305130538) (lf 1024093) (lf 1024093)) (lf 1040507)) (node (node (lf 57727112241189) (lf 6715389548831227346974) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503794375) (lf 104464342736958) (lf 15503794375) (lf 15503794375)) (node (lf 7047274567) (lf 104464611000356) (lf 7047274567) (lf 7047274567)) (lf 3490077))) (node (node (node (lf 9597689991) (lf 3178861) (lf 9597689991) (lf 9597689991)) (node (lf 4228259883) (lf 9150503887250951602216) (lf 4228259883) (lf 4228259883)) (node (lf 100949364644900102929432590) (lf 8707601870102859120652) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9298226494919463764140) (lf 15839199340) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1006739465) (lf 1008898681950724136) (lf 1006739465) (lf 1006739465)) (node (lf 134702591025301) (lf 9371765743541136310324) (lf 134702591025301) (lf 134702591025301)) (node (lf 974871) (lf 6272631656766815633428) (lf 974871) (lf 974871)) (lf 16712114419)) (node (node (lf 105014032031895) (lf 1008916278633300040) (lf 105014032031895) (lf 105014032031895)) (node (lf 12819292319) (lf 9150666034429723279432) (lf 12819292319) (lf 12819292319)) (node (lf 12986944728738600517712) (lf 134152767930484) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 139104664527037)) (node (node (lf 101716168335497) (lf 9297969747952281223198) (lf 101716168335497) (lf 101716168335497)) (node (lf 99135754527527676485861384) (lf 7674476113383164837896) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66528037642313) (lf 855787294433984550) (lf 66528037642313) (lf 66528037642313)) (lf 3457327))) (node (node (node (lf 4899282953) (lf 3473785) (lf 4899282953) (lf 4899282953)) (node (lf 7449403407) (lf 7600869300864496861228) (lf 7449403407) (lf 7449403407)) (node (lf 53331750412361) (lf 96766418878476) (lf 53331750412361) (lf 53331750412361)) (node (lf 1144046262788374758) (lf 16376103028) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10109185075051545919507) (lf 927848737165393964) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 11437512780695877238806) (lf 9371873829932193398836) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 794713) (lf 1098979474081218580) (lf 794713) (lf 794713)) (lf 8121147447)) (node (node (lf 1466531) (lf 1144027568137027662) (lf 1466531) (lf 1466531)) (node (lf 104466222612656) (lf 9298276018015710412876) (lf 104466222612656) (lf 104466222612656)) (node (lf 1876131) (lf 15973220462) (lf 1876131) (lf 1876131)) (lf 140204578824383)) (node (node (lf 8560118009301034123400) (lf 7600977379558972555294) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560262142083443753096) (lf 6272640657369000624136) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136905372803241) (lf 1098979475557613610) (lf 136905372803241) (lf 136905372803241)) (lf 3547567)))) (node (node (node (node (lf 1597579) (lf 3359055) (lf 1597579) (lf 1597579)) (node (lf 59926672416781) (lf 7379472340983537303592) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344237589254090412032012) (lf 12617580552) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15772246187) (lf 1071960077219250224) (lf 15772246187) (lf 15772246187))) (node (node (lf 7453250302387237781643) (lf 756694358199435294) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3691405331) (lf 9371846803936382615596) (lf 3691405331) (lf 3691405331)) (node (lf 132506252353743) (lf 103364831592462) (lf 132506252353743) (lf 132506252353743)) (lf 132507192074449)) (node (node (lf 12282159251) (lf 900818892459933748) (lf 12282159251) (lf 12282159251)) (node (lf 12416622761) (lf 9371864823832450269238) (lf 12416622761) (lf 12416622761)) (node (lf 1827019) (lf 855775199403425830) (lf 1827019) (lf 1827019)) (lf 136905775456441)) (node (node (lf 6912663591) (lf 6346436652957855711262) (lf 6912663591) (lf 6912663591)) (node (lf 13490495621) (lf 9372063014101892137072) (lf 13490495621) (lf 13490495621)) (node (lf 16443580645) (lf 846774597486788644) (lf 16443580645) (lf 16443580645)) (lf 3522833))) (node (node (node (lf 13221568645) (lf 3473761) (lf 13221568645) (lf 13221568645)) (node (lf 130304007577741) (lf 7379517376979811090472) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306960629901) (lf 792721504743063564) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507057823949) (lf 1062952878098710578) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1171471) (lf 1134996726899245086) (lf 1171471) (lf 1171471)) (node (lf 103916265447603) (lf 9298239971626505338924) (lf 103916265447603) (lf 103916265447603)) (node (lf 134154915709076) (lf 855787292823371790) (lf 134154915709076) (lf 134154915709076)) (lf 16846315699)) (node (node (lf 19059671052) (lf 1144021519816441908) (lf 19059671052) (lf 19059671052)) (node (lf 138551150149804) (lf 9150503904843137646664) (lf 138551150149804) (lf 138551150149804)) (node (lf 1810637) (lf 103365905481776) (lf 1810637) (lf 1810637)) (lf 16980599019)) (node (node (lf 26940786647049) (lf 8264916051025648255006) (lf 26940786647049) (lf 26940786647049)) (node (lf 15503777927) (lf 1004399484933111844) (lf 15503777927) (lf 15503777927)) (node (lf 15638257863) (lf 846770199574429734) (lf 15638257863) (lf 15638257863)) (lf 3440927))) (node (node (node (lf 11208351879) (lf 3285391) (lf 11208351879) (lf 11208351879)) (node (lf 3288653839) (lf 8855446054063609479208) (lf 3288653839) (lf 3288653839)) (node (lf 131405532717199) (lf 6494019602851450667020) (lf 131405532717199) (lf 131405532717199)) (node (lf 8523751535) (lf 12752224318) (lf 8523751535) (lf 8523751535))) (node (node (lf 5435940873) (lf 1134999476013858856) (lf 5435940873) (lf 5435940873)) (node (lf 134702322458773) (lf 9150485879449511854132) (lf 134702322458773) (lf 134702322458773)) (node (lf 2023641) (lf 6567788569145960087572) (lf 2023641) (lf 2023641)) (lf 139104933028021)) (node (node (lf 8191210140627843104910) (lf 1135017070347386952) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 139650796011678) (lf 9372081006510169096264) (lf 139650796011678) (lf 139650796011678)) (node (lf 123709890896033) (lf 130854501482606) (lf 123709890896033) (lf 123709890896033)) (lf 1139548161054703804)) (node (node (lf 97318121808009) (lf 7600878300367170224158) (lf 97318121808009) (lf 97318121808009)) (node (lf 128107132035269) (lf 846754804398145544) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807751488355205487820840) (lf 6567833617236861780010) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3359031))) (node (node (node (lf 109960357789828) (lf 3219847) (lf 109960357789828) (lf 109960357789828)) (node (lf 1450033) (lf 9297969755648862617644) (lf 1450033) (lf 1450033)) (node (lf 6510223439) (lf 1044936278015803404) (lf 6510223439) (lf 6510223439)) (node (lf 1144045712696983758) (lf 130857453863016) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 12013723795) (lf 1008913530458210348) (lf 12013723795) (lf 12013723795)) (node (lf 105015642841255) (lf 9371954894725486215220) (lf 105015642841255) (lf 105015642841255)) (node (lf 1843417) (lf 104463537258516) (lf 1843417) (lf 1843417)) (lf 16712130803)) (node (node (lf 88255274414891845003001860) (lf 1117015860944044099) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 103366442483872) (lf 9150593980134220103758) (lf 103366442483872) (lf 103366442483872)) (node (lf 1892515) (lf 8560036937906308562980) (lf 1892515) (lf 1892515)) (lf 1148555359906676926)) (node (node (lf 352267) (lf 9371864810638310735902) (lf 352267) (lf 352267)) (node (lf 5167996939) (lf 7674593206973476683784) (lf 5167996939) (lf 5167996939)) (node (lf 9150666052579048063144) (lf 1071960076816597034) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3293509))))) (node (node (node (node (node (lf 1106053) (lf 3408201) (lf 1106053) (lf 1106053)) (node (lf 1053936882281627786) (lf 9150593953745941037086) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13758980235) (lf 7674611221371986198536) (lf 13758980235) (lf 13758980235)) (node (lf 7449976939) (lf 828760199782613040) (lf 7449976939) (lf 7449976939))) (node (node (lf 1138699) (lf 3506557) (lf 1138699) (lf 1138699)) (node (lf 925745) (lf 8264961094718503436332) (lf 925745) (lf 925745)) (node (lf 6510223437) (lf 12617613324) (lf 6510223437) (lf 6510223437)) (lf 62129856913489)) (node (node (lf 172037) (lf 1135001672419213347) (lf 172037) (lf 172037)) (node (lf 9076653869361651925158) (lf 9372062981116543303732) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711885001) (lf 101166076919844) (lf 16711885001) (lf 16711885001)) (lf 16577880247)) (node (node (lf 99517145063557) (lf 1135030264486920288) (lf 99517145063557) (lf 99517145063557)) (node (lf 1630403) (lf 9372026966613175435342) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 7010528450110397169700) (lf 1990819) (lf 1990819)) (lf 3252619))) (node (node (node (lf 1409359877) (lf 3539279) (lf 1409359877) (lf 1409359877)) (node (lf 103915728511147) (lf 9150359772062875484200) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912724082885) (lf 720654015100207116) (lf 114912724082885) (lf 114912724082885)) (node (lf 68727060930637) (lf 114361021104176) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 368653) (lf 810737553727979550) (lf 368653) (lf 368653)) (node (lf 8929043885775664726162) (lf 9298077842039919706156) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1008921229322191048) (lf 6494019603950962294798) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 1085498367919587504)) (node (node (lf 153933104447496) (lf 1008905279020367907) (lf 153933104447496) (lf 153933104447496)) (node (lf 4228276267) (lf 8855446061760190873654) (lf 4228276267) (lf 4228276267)) (node (lf 1126021967398912154) (lf 801734202898137130) (lf 1126021967398912154) (lf 1126021967398912154)) (lf 9187586568371679461560)) (node (node (lf 1035927981128999074) (lf 7600815249972386922526) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1630279) (lf 666609716234977292) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 1062950678135930916) (lf 15906676901) (lf 15906676901)) (lf 3473689))) (node (node (node (lf 13221666949) (lf 3228003) (lf 13221666949) (lf 13221666949)) (node (lf 6936768500368374268044) (lf 9371765736944066543656) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854107422429315212) (lf 1062937482385784844) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127590573) (lf 114361155321906) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 113810124955787) (lf 810740302842593320) (lf 113810124955787) (lf 113810124955787)) (node (lf 134702322573477) (lf 7379517383576880857140) (lf 134702322573477) (lf 134702322573477)) (node (lf 974937) (lf 130851414065166) (lf 974937) (lf 974937)) (lf 68727329415221)) (node (node (lf 1288081174635470870) (lf 1008906383028650038) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 516127) (lf 9150512912042392404040) (lf 516127) (lf 516127)) (node (lf 1040479) (lf 11812470832) (lf 1040479) (lf 1040479)) (lf 1711436586065756268)) (node (node (lf 97318121824421) (lf 6715425577628246376478) (lf 97318121824421) (lf 97318121824421)) (node (lf 57729259986953) (lf 1062972120357503038) (lf 57729259986953) (lf 57729259986953)) (node (lf 15503777959) (lf 96768163708966) (lf 15503777959) (lf 15503777959)) (lf 3309861))) (node (node (node (lf 73735) (lf 3178869) (lf 73735) (lf 73735)) (node (lf 4228210727) (lf 9372026945722454507560) (lf 4228210727) (lf 4228210727)) (node (lf 8781650092566125265038) (lf 93467883945996) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203907735787) (lf 13960183888) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5436219401) (lf 878301994438541356) (lf 5436219401) (lf 5436219401)) (node (lf 9002857884217955877012) (lf 9150503893848021368884) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2023623) (lf 828759098391920660) (lf 2023623) (lf 2023623)) (lf 139104664461493)) (node (node (lf 303139) (lf 1135019267223158860) (lf 303139) (lf 303139)) (node (lf 12819308705) (lf 8855446073854818779212) (lf 12819308705) (lf 12819308705)) (node (lf 1013431976714698912) (lf 1062953976402378814) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 14093884496544902529118)) (node (node (lf 101716705222793) (lf 9371765731446508404766) (lf 101716705222793) (lf 101716705222793)) (node (lf 128107132035209) (lf 792721504474628104) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835915977) (lf 96768432144426) (lf 136904835915977) (lf 136904835915977)) (lf 3359035)))) (node (node (node (node (lf 1597573) (lf 3539273) (lf 1597573) (lf 1597573)) (node (lf 26941055131661) (lf 9298239963929923944478) (lf 26941055131661) (lf 26941055131661)) (node (lf 1679437) (lf 7674638242969750470664) (lf 1679437) (lf 1679437)) (node (lf 16846266603) (lf 882806693846089776) (lf 16846266603) (lf 16846266603))) (node (node (lf 10403029131) (lf 3408255) (lf 10403029131) (lf 10403029131)) (node (lf 11879686313) (lf 9371765739143089799212) (lf 11879686313) (lf 11879686313)) (node (lf 7583965257) (lf 104463000387596) (lf 7583965257) (lf 7583965257)) (lf 62129722499121)) (node (node (lf 1237015) (lf 1144008871808172067) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 8855337975369133785142) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 680011) (lf 1062939682751217700) (lf 680011) (lf 680011)) (lf 9372063017957968363702)) (node (node (lf 6641602578041397330052) (lf 1135039058432458864) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681079912863791333380) (lf 9150666047623862812768) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258149) (lf 828759099465662500) (lf 7047258149) (lf 7047258149)) (lf 3514795))) (node (node (node (lf 2483134469) (lf 3359067) (lf 2483134469) (lf 2483134469)) (node (lf 130303739125925) (lf 7379508369780556333096) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886871693) (lf 7674485122781442850828) (lf 130305886871693) (lf 130305886871693)) (node (lf 110016382146554406048989228) (lf 130853695766576) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 112711552835717) (lf 900827138461597726) (lf 112711552835717) (lf 112711552835717)) (node (lf 29140480991253) (lf 9298086849239174463532) (lf 29140480991253) (lf 29140480991253)) (node (lf 1080987069898653896) (lf 7010555459613533536270) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 1085497268139327664)) (node (node (lf 153937533632520) (lf 1080962877555081268) (lf 153937533632520) (lf 153937533632520)) (node (lf 172631513350186) (lf 9150666024534118629430) (lf 172631513350186) (lf 172631513350186)) (node (lf 794717) (lf 882798996190953514) (lf 794717) (lf 794717)) (lf 8523849851)) (node (node (lf 1384489) (lf 9297915704756752678942) (lf 1384489) (lf 1384489)) (node (lf 6912794631) (lf 122606956314666) (lf 6912794631) (lf 6912794631)) (node (lf 9003074085041038983332) (lf 1098981674178215972) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3391773))) (node (node (node (lf 4764803079) (lf 3211625) (lf 4764803079) (lf 4764803079)) (node (lf 8707709974640019669132) (lf 9371846801737359360040) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644900102929465414) (lf 828752500785184780) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9298240007368016167084) (lf 882809992917844030) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 113259295359110) (lf 918841537642201128) (lf 113259295359110) (lf 113259295359110)) (node (lf 134702859493557) (lf 8855256909476329340980) (lf 134702859493557) (lf 134702859493557)) (node (lf 679959) (lf 101165808386068) (lf 679959) (lf 679959)) (lf 68727329300533)) (node (node (lf 88521357582479) (lf 1135014320695902262) (lf 88521357582479) (lf 88521357582479)) (node (lf 8523341879) (lf 9150593976835685220424) (lf 8523341879) (lf 8523341879)) (node (lf 2089183) (lf 11946688562) (lf 2089183) (lf 2089183)) (lf 1711436585663037532)) (node (node (lf 101716705222823) (lf 8264952079822667284510) (lf 101716705222823) (lf 101716705222823)) (node (lf 99135164195684672269221896) (lf 720652915320127496) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66527500755017) (lf 855785095410728998) (lf 66527500755017) (lf 66527500755017)) (lf 3457321))) (node (node (node (lf 335881) (lf 3408249) (lf 335881) (lf 335881)) (node (lf 7449436175) (lf 6715425585324827770924) (lf 7449436175) (lf 7449436175)) (node (lf 53331750412365) (lf 7674638245168773726220) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203907735759) (lf 1071986466303623276) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1225023082331226120) (lf 918828892922937388) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 11437260579116744491030) (lf 8855364995867386429492) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1777753) (lf 97866467393556) (lf 1777753) (lf 1777753)) (lf 2023543)) (node (node (lf 1351843) (lf 1117005970372755534) (lf 1351843) (lf 1351843)) (node (lf 12685025441) (lf 9150666036628746534988) (lf 12685025441) (lf 12685025441)) (node (lf 1925349) (lf 13959954512) (lf 1925349) (lf 1925349)) (lf 115457101795695841518534718)) (node (node (lf 6789194545579406164104) (lf 9150485867354883948574) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8560226109437932765320) (lf 6493992579054663139336) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789388457) (lf 8707664936990316838954) (lf 132506789388457) (lf 132506789388457)) (lf 3506491)))) (node (node (node (node (lf 1597575) (lf 3391821) (lf 1597575) (lf 1597575)) (node (lf 59926403964941) (lf 9372080983420424912926) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928820162573) (lf 12349145096) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943819) (lf 855787295105073200) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476787339) (lf 3539327) (lf 11476787339) (lf 11476787339)) (node (lf 131953275011240) (lf 8855337969871575646252) (lf 131953275011240) (lf 131953275011240)) (node (lf 132505178595533) (lf 130851279847436) (lf 132505178595533) (lf 132505178595533)) (lf 132507192107241)) (node (node (lf 3691241495) (lf 819754099167117364) (lf 3691241495) (lf 3691241495)) (node (lf 12416639145) (lf 8855355989767643299894) (lf 12416639145) (lf 12416639145)) (node (lf 1810635) (lf 792724804620124198) (lf 1810635) (lf 1810635)) (lf 13872496543863466164312)) (node (node (lf 8412526040113556504708) (lf 1135043458626453624) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840344261) (lf 9372063005305799114848) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564549) (lf 8707655926492527198244) (lf 7852564549) (lf 7852564549)) (lf 3408145))) (node (node (node (lf 9463472261) (lf 3375457) (lf 9463472261) (lf 9463472261)) (node (lf 103915728511141) (lf 9150395800859894513704) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306155323533) (lf 81373255860236) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127639725) (lf 1098979476094484530) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 112161729912970) (lf 1008913529518686238) (lf 112161729912970) (lf 112161729912970)) (node (lf 1387137825643986964) (lf 9298167914032467279916) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 134155184308420) (lf 103366442205198) (lf 134155184308420) (lf 134155184308420)) (lf 16846332147)) (node (node (lf 19059081228) (lf 1135006073083625524) (lf 19059081228) (lf 19059081228)) (node (lf 16980091061) (lf 9372062982216054931510) (lf 16980091061) (lf 16980091061)) (node (lf 1843421) (lf 11409817642) (lf 1843421) (lf 1843421)) (lf 1007723)) (node (node (lf 26940786663433) (lf 7379472335485979164702) (lf 26940786663433) (lf 26940786663433)) (node (lf 13490512007) (lf 104464342835262) (lf 13490512007) (lf 13490512007)) (node (lf 7047274535) (lf 114360215797796) (lf 7047274535) (lf 7047274535)) (lf 3522845))) (node (node (node (lf 10134560903) (lf 3195245) (lf 10134560903) (lf 10134560903)) (node (lf 3288686607) (lf 9298077839840896450600) (lf 3288686607) (lf 3288686607)) (node (lf 131405666967755) (lf 90169349013516) (lf 131405666967755) (lf 131405666967755)) (node (lf 9298240007367613317292) (lf 16376070260) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 3288457229) (lf 1008913530189774888) (lf 3288457229) (lf 3288457229)) (node (lf 103915996881045) (lf 7527172400960118521908) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038938879508502) (lf 828752501322055700) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16980549875)) (node (node (lf 105014032031887) (lf 1008916280780783688) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325175) (lf 9298239987019668127816) (lf 17114325175) (lf 17114325175)) (node (lf 12986944728738600517712) (lf 1507488) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 139104664395965)) (node (node (lf 128105521160359) (lf 9371756724247253647390) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912455614661) (lf 76974940848136) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642281) (lf 12617826342) (lf 66528037642281) (lf 66528037642281)) (lf 3162419))) (node (node (node (lf 110512261111943) (lf 3506553) (lf 110512261111943) (lf 110512261111943)) (node (lf 7449600015) (lf 8264952087519248678956) (lf 7449600015) (lf 7449600015)) (node (lf 62127843434569) (lf 846774595876175884) (lf 62127843434569) (lf 62127843434569)) (node (lf 1080995317913796814) (lf 114361960628286) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10134659219) (lf 1008900880973791267) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503480342) (lf 8855446060660679245876) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8120901705) (lf 12349243412) (lf 8120901705) (lf 8120901705)) (lf 8523800691)) (node (node (lf 1351717) (lf 1080987068958376032) (lf 1351717) (lf 1351717)) (node (lf 104466222612640) (lf 9372062994310682837068) (lf 104466222612640) (lf 104466222612640)) (node (lf 1925351) (lf 6494001601647080685604) (lf 1925351) (lf 1925351)) (lf 140204310388927)) (node (node (lf 8560118009301034107016) (lf 8855355976573503766558) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1663051) (lf 6494001586253917896712) (lf 1663051) (lf 1663051)) (node (lf 132506789159081) (lf 12349423658) (lf 132506789159081) (lf 132506789159081)) (lf 3178821)))) (node (node (node (node (lf 1335443) (lf 3408207) (lf 1335443) (lf 1335443)) (node (lf 59926403915789) (lf 7527046293573482151976) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827885064449117683724) (lf 8781505937789120135176) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1941613) (lf 12617908272) (lf 1941613) (lf 1941613))) (node (node (lf 1155085) (lf 756691603313459230) (lf 1155085) (lf 1155085)) (node (lf 92487031301390908245950482) (lf 7600977387255553949740) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 123709085556937) (lf 855771899660582926) (lf 123709085556937) (lf 123709085556937)) (lf 132507191877809)) (node (node (lf 10671546503) (lf 900818886352986164) (lf 10671546503) (lf 10671546503)) (node (lf 16711622837) (lf 8265069186607118663734) (lf 16711622837) (lf 16711622837)) (node (lf 2056415) (lf 936839992696242214) (lf 2056415) (lf 2056415)) (lf 136904835801273)) (node (node (lf 88859811120682653817520134) (lf 6641584558137745408030) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15369609413) (lf 9372081028500401651824) (lf 15369609413) (lf 15369609413)) (node (lf 15638241477) (lf 7010564478907416199204) (lf 15638241477) (lf 15638241477)) (lf 3358995))) (node (node (node (lf 10000375941) (lf 3490145) (lf 10000375941) (lf 10000375941)) (node (lf 103915460010125) (lf 7527091329569755938856) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898132676) (lf 101165808320524) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057823917) (lf 1098981675117740082) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 253967) (lf 1135014319085289502) (lf 253967) (lf 253967)) (node (lf 101716973740197) (lf 9372026947921477763116) (lf 101716973740197) (lf 101716973740197)) (node (lf 134155184144532) (lf 936852086116188174) (lf 134155184144532) (lf 134155184144532)) (lf 1126035163149394098)) (node (node (lf 156136825323532) (lf 900819991971561526) (lf 156136825323532) (lf 156136825323532)) (node (lf 1564735) (lf 9298077857433082495048) (lf 1564735) (lf 1564735)) (node (lf 2072797) (lf 855780696961564720) (lf 2072797) (lf 2072797)) (lf 17114816755)) (node (node (lf 57727649128485) (lf 8855211861385427648542) (lf 57727649128485) (lf 57727649128485)) (node (lf 8486430125394151096454) (lf 104465953349694) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257831) (lf 828759099599880230) (lf 15638257831) (lf 15638257831)) (lf 3473695))) (node (node (node (lf 13355835527) (lf 3375473) (lf 13355835527) (lf 13355835527)) (node (lf 7449485351) (lf 9150593959243499175976) (lf 7449485351) (lf 7449485351)) (node (lf 131405532684431) (lf 828755799320117260) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584211023) (lf 13154877508) (lf 7584211023) (lf 7584211023))) (node (node (lf 5436219407) (lf 1135014319756378152) (lf 5436219407) (lf 5436219407)) (node (lf 6936804533563976614036) (lf 9298059832039456702516) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1777815) (lf 6494019607249497178132) (lf 1777815) (lf 1777815)) (lf 16712114405)) (node (node (lf 8191210140627843072142) (lf 927853686511222860) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819341497) (lf 8265069198701746569292) (lf 12819341497) (lf 12819341497)) (node (lf 123709622460577) (lf 1540256) (lf 123709622460577) (lf 123709622460577)) (lf 1139548161054572732)) (node (node (lf 128104984289445) (lf 8264961087021922041886) (lf 128104984289445) (lf 128104984289445)) (node (lf 114912455598217) (lf 7010402333927667777544) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807456308923179341512744) (lf 828759099868315690) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3408183))) (node (node (node (lf 900812293645844612) (lf 3375485) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3288703017) (lf 9371756731943835041836) (lf 3288703017) (lf 3288703017)) (node (lf 7583965263) (lf 1062950676525318156) (lf 7583965263) (lf 7583965263)) (node (lf 1974385) (lf 130857722298476) (lf 1974385) (lf 1974385))) (node (node (lf 12013756563) (lf 1116987273641295907) (lf 12013756563) (lf 12013756563)) (node (lf 100617327796375) (lf 9150666023434607001652) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777865) (lf 130851816718356) (lf 1777865) (lf 1777865)) (lf 17114800375)) (node (node (lf 88255274414894044026257412) (lf 1117015865977405536) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1597507) (lf 9298167932724164952142) (lf 1597507) (lf 1597507)) (node (lf 1990891) (lf 6494019616045590200356) (lf 1990891) (lf 1990891)) (lf 1148553160883421374)) (node (node (lf 876587) (lf 8855364983772758523934) (lf 876587) (lf 876587)) (node (lf 7181295691) (lf 8560036922513145774088) (lf 7181295691) (lf 7181295691)) (node (lf 8855486620552901755048) (lf 12617859114) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3342661))))) (node (node (node (node (node (lf 1138821) (lf 3424585) (lf 1138821) (lf 1138821)) (node (lf 128654337392778) (lf 9298167906335885885470) (lf 128654337392778) (lf 128654337392778)) (node (lf 15772278987) (lf 828759097586614280) (lf 15772278987) (lf 15772278987)) (node (lf 7315742795) (lf 8707664940288851722288) (lf 7315742795) (lf 7315742795))) (node (node (lf 2885787659) (lf 3539325) (lf 2885787659) (lf 2885787659)) (node (lf 3288703017) (lf 8855256905078282829868) (lf 3288703017) (lf 3288703017)) (node (lf 7583965261) (lf 8560145011103226118156) (lf 7583965261) (lf 7583965261)) (lf 62129856913457)) (node (node (lf 434197) (lf 1135001675037114412) (lf 434197) (lf 434197)) (node (lf 9076653869361651925142) (lf 9372080995515052818484) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761931) (lf 103365100175396) (lf 761931) (lf 761931)) (lf 17114783975)) (node (node (lf 125906229469349) (lf 1144037461594194016) (lf 125906229469349) (lf 125906229469349)) (node (lf 1663171) (lf 9298276019115222040654) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 8707628904894762926116) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3293443))) (node (node (node (lf 2483101701) (lf 3359063) (lf 2483101701) (lf 2483101701)) (node (lf 97318390292621) (lf 9297933724652820332584) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323595) (lf 6124958620587021942796) (lf 130306155323595) (lf 130306155323595)) (node (lf 68727060930605) (lf 127555160834096) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 630797) (lf 810734798842003486) (lf 630797) (lf 630797)) (node (lf 1089970077883973778) (lf 9371864818334892130348) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1080978823360118984) (lf 828755799454334990) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 8892402629997261095088)) (node (node (lf 1261056275651919880) (lf 1008905283517022260) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 8254808107) (lf 9150593966940080570422) (lf 8254808107) (lf 8254808107)) (node (lf 1810525) (lf 101166479573034) (lf 1810525) (lf 1810525)) (lf 1121531562716496056)) (node (node (lf 1035920284480454790) (lf 8264898036627138740254) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5302198343) (lf 122606285062156) (lf 5302198343) (lf 5302198343)) (node (lf 16443547845) (lf 1098979475154960420) (lf 16443547845) (lf 16443547845)) (lf 3490073))) (node (node (node (lf 13221798021) (lf 3309923) (lf 13221798021) (lf 13221798021)) (node (lf 8707709976289488486564) (lf 7527172394363048755240) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898083468) (lf 10738565132) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 130307497500845) (lf 104466222612542) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 113810124955783) (lf 819747502097350696) (lf 113810124955783) (lf 113810124955783)) (node (lf 134702322573461) (lf 7527091336166825705524) (lf 134702322573461) (lf 134702322573461)) (node (lf 729111) (lf 738678309751390228) (lf 729111) (lf 729111)) (lf 68727597867109)) (node (node (lf 1288081174635470862) (lf 1008913531129298998) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1040447) (lf 9298086864632337252424) (lf 1040447) (lf 1040447)) (node (lf 778271) (lf 101167016443954) (lf 778271) (lf 778271)) (lf 1711436586065756252)) (node (node (lf 101716168335525) (lf 7379508364282998194206) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259970569) (lf 13154017348) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266164902) (lf 828760199111524390) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3326245))) (node (node (node (lf 2751537159) (lf 3277173) (lf 2751537159) (lf 2751537159)) (node (lf 2886000655) (lf 9298275998224501112872) (lf 2886000655) (lf 2886000655)) (node (lf 8781650092016033906830) (lf 828759097855049740) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192090831) (lf 1062977068025610344) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1225005487863463944) (lf 900814494413422636) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 9002857885867424645268) (lf 9298077846437966217268) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1630359) (lf 846773496901402644) (lf 1630359) (lf 1630359)) (lf 16980549813)) (node (node (lf 319523) (lf 1135019269370642508) (lf 319523) (lf 319523)) (node (lf 12819243169) (lf 9150593979034708475980) (lf 12819243169) (lf 12819243169)) (node (lf 1013431976446263456) (lf 1071961175657136190) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 14093884496544902398014)) (node (node (lf 128105521225897) (lf 7600959365160463040542) (lf 128105521225897) (lf 128105521225897)) (node (lf 128107668906121) (lf 855771899257929736) (lf 128107668906121) (lf 128107668906121)) (node (lf 136904835915945) (lf 828760199379959850) (lf 136904835915945) (lf 136904835915945)) (lf 3391803)))) (node (node (node (node (lf 1138823) (lf 3162443) (lf 1138823) (lf 1138823)) (node (lf 59926672416811) (lf 9372026940224896368670) (lf 59926672416811) (lf 59926672416811)) (node (lf 59928820162635) (lf 8560081958509419560968) (lf 59928820162635) (lf 59928820162635)) (node (lf 15906726091) (lf 1044936280431722544) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476770955) (lf 3441023) (lf 11476770955) (lf 11476770955)) (node (lf 132503030833321) (lf 7527172396562072010796) (lf 132503030833321) (lf 132503030833321)) (node (lf 7584096337) (lf 114358605185036) (lf 7584096337) (lf 7584096337)) (lf 13577312605488510795824)) (node (node (lf 253975) (lf 1144008874291871788) (lf 253975) (lf 253975)) (node (lf 12416639157) (lf 9150485880549023481910) (lf 12416639157) (lf 12416639157)) (node (lf 1007691) (lf 1098968479770247204) (lf 1007691) (lf 1007691)) (lf 2039929)) (node (node (lf 8412526040113757855906) (lf 1135039060579942512) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11953940559313576148996) (lf 9298240000213807661152) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7852630117) (lf 846773497975144484) (lf 7852630117) (lf 7852630117)) (lf 3547567))) (node (node (node (lf 2483200005) (lf 3391835) (lf 2483200005) (lf 2483200005)) (node (lf 103915460059277) (lf 7527082322370501181480) (lf 103915460059277) (lf 103915460059277)) (node (lf 121510062301381) (lf 8781289767206029213708) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104396091627) (lf 103366442500146) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 94567463469188) (lf 918841536971112478) (lf 94567463469188) (lf 94567463469188)) (node (lf 64324987412517) (lf 9371873825534146887724) (lf 64324987412517) (lf 64324987412517)) (node (lf 680003) (lf 7674638246268285353998) (lf 680003) (lf 680003)) (lf 1990771)) (node (node (lf 10671579283) (lf 1080962874132160564) (lf 10671579283) (lf 10671579283)) (node (lf 172631513251882) (lf 9298239977124063477814) (lf 172631513251882) (lf 172631513251882)) (node (lf 8389369933) (lf 1044928582776586282) (lf 8389369933) (lf 8389369933)) (lf 8389615723)) (node (node (lf 26940786663461) (lf 9371702681051725103134) (lf 26940786663461) (lf 26940786663461)) (node (lf 98531217785703672605851654) (lf 96767761342512) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 12617809956) (lf 1892455) (lf 1892455)) (lf 3440925))) (node (node (node (lf 4765048839) (lf 3309929) (lf 4765048839) (lf 4765048839)) (node (lf 8707709976289488437388) (lf 8265060171711282511912) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100948774286038799349235726) (lf 846766899294666764) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8855504637150434525356) (lf 1062953978012991550) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 113260302033034) (lf 927848736896958504) (lf 113260302033034) (lf 113260302033034)) (node (lf 101716973625493) (lf 9150404814656219037748) (lf 101716973625493) (lf 101716973625493)) (node (lf 974919) (lf 103364831641620) (lf 974919) (lf 974919)) (lf 13724918087124272316468)) (node (node (lf 105014166282391) (lf 918844288233209928) (lf 105014166282391) (lf 105014166282391)) (node (lf 69823216672799) (lf 9298167929425630068808) (lf 69823216672799) (lf 69823216672799)) (node (lf 1826975) (lf 104465953980478) (lf 1826975) (lf 1826975)) (lf 139105067245757)) (node (node (lf 97318121824393) (lf 8855247890182446678046) (lf 97318121824393) (lf 97318121824393)) (node (lf 99135754527523827993837576) (lf 6493884492663606050824) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 66527500754985) (lf 1044936279760633894) (lf 66527500754985) (lf 66527500754985)) (lf 3457325))) (node (node (node (lf 598025) (lf 3424633) (lf 598025) (lf 598025)) (node (lf 4228177935) (lf 7379508371979579588652) (lf 4228177935) (lf 4228177935)) (node (lf 62127843434573) (lf 8560081960708442816524) (lf 62127843434573) (lf 62127843434573)) (node (lf 140203773485263) (lf 15839232108) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1225023082331209736) (lf 918828887084392492) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 11437512784544503578662) (lf 9150512901047276126260) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510288969) (lf 103366442254356) (lf 6510288969) (lf 6510288969)) (lf 8523817079)) (node (node (lf 1368227) (lf 1135020366734786638) (lf 1368227) (lf 1368227)) (node (lf 12416589985) (lf 9298239989218691383372) (lf 12416589985) (lf 12416589985)) (node (lf 1990885) (lf 15570567272) (lf 1990885) (lf 1990885)) (lf 140204578889967)) (node (node (lf 8560118009301034123428) (lf 9298059819944828796958) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8560262138234951729288) (lf 828752500516749320) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835899593) (lf 103366442434602) (lf 136904835899593) (lf 136904835899593)) (lf 3522875)))) (node (node (node (node (lf 1204363) (lf 3440973) (lf 1204363) (lf 1204363)) (node (lf 26941055082509) (lf 6641602578033813061672) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928551661581) (lf 855787292420718600) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943787) (lf 936852088397889584) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476885643) (lf 113262784528419) (lf 11476885643) (lf 11476885643)) (node (lf 1466419) (lf 9150485875051465343020) (lf 1466419) (lf 1466419)) (node (lf 123709085573321) (lf 765699907113009166) (lf 123709085573321) (lf 123709085573321)) (lf 132507192107217)) (node (node (lf 3691175943) (lf 878301994975412276) (lf 3691175943) (lf 3691175943)) (node (lf 16711622839) (lf 9150503894947532996662) (lf 16711622839) (lf 16711622839)) (node (lf 2056413) (lf 101166211137574) (lf 2056413) (lf 2056413)) (lf 1693419988264484952)) (node (node (lf 1368103) (lf 1144050657881211000) (lf 1368103) (lf 1368103)) (node (lf 112713432342661) (lf 9372081019704308629600) (lf 112713432342661) (lf 112713432342661)) (node (lf 6778560549) (lf 96768029491236) (lf 6778560549) (lf 6778560549)) (lf 3440913))) (node (node (node (lf 10000343173) (lf 3408225) (lf 10000343173) (lf 10000343173)) (node (lf 97318390243469) (lf 9297969753449839362088) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793800333) (lf 738678309214519308) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307900154029) (lf 12349489202) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 918828891447050372) (lf 1080971123556745246) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1387172460461703188) (lf 9371954890327439704108) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 120960776175764) (lf 1071957875914293262) (lf 120960776175764) (lf 120960776175764)) (lf 16443662515)) (node (node (lf 156136825323532) (lf 1135014320561684532) (lf 156136825323532) (lf 156136825323532)) (node (lf 16980091053) (lf 9372080996614564446262) (lf 16980091053) (lf 16980091053)) (node (lf 15101305037) (lf 801737501433020464) (lf 15101305037) (lf 15101305037)) (lf 17114833147)) (node (node (lf 57727649128487) (lf 7527046288075924013086) (lf 57727649128487) (lf 57727649128487)) (node (lf 15503843527) (lf 1310803) (lf 15503843527) (lf 15503843527)) (node (lf 16040927463) (lf 129753378816036) (lf 16040927463) (lf 16040927463)) (lf 3359007))) (node (node (node (lf 11208302727) (lf 3244397) (lf 11208302727) (lf 11208302727)) (node (lf 7449485355) (lf 9371864816135868874792) (lf 7449485355) (lf 7449485355)) (node (lf 131405666967751) (lf 7010510422517748121612) (lf 131405666967751) (lf 131405666967751)) (node (lf 1957999) (lf 936853188714823742) (lf 1957999) (lf 1957999))) (node (node (lf 5435940877) (lf 1116999921246863400) (lf 5435940877) (lf 5435940877)) (node (lf 134702859460773) (lf 8265042163909842763828) (lf 134702859460773) (lf 134702859460773)) (node (lf 1827033) (lf 846766899831537684) (lf 1827033) (lf 1827033)) (lf 139104664576181)) (node (node (lf 8191075032088930599054) (lf 1117002669690388552) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17114325151) (lf 9372026963314640552008) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457348696) (lf 104466222415934) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 139104127525053)) (node (node (lf 128104447402121) (lf 7379517371482252951582) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595147973) (lf 720654014831771656) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129453998121) (lf 104464745218086) (lf 62129453998121) (lf 62129453998121)) (lf 3391797))) (node (node (node (lf 110512261111941) (lf 3539321) (lf 110512261111941) (lf 110512261111941)) (node (lf 11142328842870677880846) (lf 8855247897879028072492) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 5436465225) (lf 103366442188812) (lf 5436465225) (lf 5436465225)) (node (lf 1144046262788374734) (lf 127556100358206) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 10403094675) (lf 1008900885470511148) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957927) (lf 9150593965840568942644) (lf 101717107957927) (lf 101717107957927)) (node (lf 729161) (lf 1098981673104474132) (lf 729161) (lf 729161)) (lf 8523800679)) (node (node (lf 29140078370853) (lf 1117015860944044067) (lf 29140078370853) (lf 29140078370853)) (node (lf 104466222547104) (lf 9372081008709192351820) (lf 104466222547104) (lf 104466222547104)) (node (lf 1990887) (lf 6567788577942053109796) (lf 1990887) (lf 1990887)) (lf 1148555360443678942)) (node (node (lf 1400875) (lf 9150503881753393463326) (lf 1400875) (lf 1400875)) (node (lf 5302231115) (lf 828753600028393480) (lf 5302231115) (lf 5302231115)) (node (lf 136904835670185) (lf 855787294702420010) (lf 136904835670185) (lf 136904835670185)) (lf 3195205)))) (node (node (node (node (lf 1597587) (lf 3440975) (lf 1597587) (lf 1597587)) (node (lf 11068262641749675245580) (lf 7600833269868454576168) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 100344827939109294114947084) (lf 104462731952136) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727060930667) (lf 8560145030894435418160) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 106507) (lf 774708756708950046) (lf 106507) (lf 106507)) (node (lf 133602945179827) (lf 8265060173910305767468) (lf 133602945179827) (lf 133602945179827)) (node (lf 132505178579145) (lf 10738581518) (lf 132505178579145) (lf 132505178579145)) (lf 132507057856721)) (node (node (lf 12282224791) (lf 918833290969448500) (lf 12282224791) (lf 12282224791)) (node (lf 136901614280873) (lf 8855364996966898057270) (lf 136901614280873) (lf 136901614280873)) (node (lf 2056395) (lf 1062940782262845478) (lf 2056395) (lf 2056395)) (lf 1121531563521933528)) (node (node (lf 100616656707719) (lf 6715371534432717832222) (lf 100616656707719) (lf 100616656707719)) (node (lf 13758931077) (lf 9372081032898448162936) (lf 13758931077) (lf 13758931077)) (node (lf 15638241445) (lf 8707664933691781955620) (lf 15638241445) (lf 15638241445)) (lf 3375385))) (node (node (node (lf 11074117765) (lf 3514795) (lf 11074117765) (lf 11074117765)) (node (lf 130304812884133) (lf 8264961092519480180776) (lf 130304812884133) (lf 130304812884133)) (node (lf 8117504253868195217548) (lf 103364831576076) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104396091597) (lf 12617924658) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5301854223) (lf 1144021518340046878) (lf 5301854223) (lf 5301854223)) (node (lf 103915996995749) (lf 9298276000423524368428) (lf 103915996995749) (lf 103915996995749)) (node (lf 729171) (lf 12617629710) (lf 729171) (lf 729171)) (lf 2007157)) (node (node (lf 156136825323532) (lf 918834390481076278) (lf 156136825323532) (lf 156136825323532)) (node (lf 516151) (lf 9371864833728054919240) (lf 516151) (lf 516151)) (node (lf 16980353229) (lf 1044931881311469616) (lf 16980353229) (lf 16980353229)) (lf 17114816747)) (node (node (lf 57727112224777) (lf 9150359766565317345310) (lf 57727112224777) (lf 57727112224777)) (node (lf 1646665) (lf 1507411) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 846773498109362214) (lf 16040911047) (lf 16040911047)) (lf 3490079))) (node (node (node (lf 11208417415) (lf 3457393) (lf 11208417415) (lf 11208417415)) (node (lf 4228259855) (lf 9298167911833444024360) (lf 4228259855) (lf 4228259855)) (node (lf 8781650092566125297862) (lf 846770197829599244) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826438324303) (lf 1044949475376562256) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3288440841) (lf 1144021519011135528) (lf 3288440841) (lf 3288440841)) (node (lf 9002857885867424759972) (lf 9371846808334429126708) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1827015) (lf 6567806583544469602324) (lf 1827015) (lf 1827015)) (lf 136905641205941)) (node (node (lf 8191210140077751713934) (lf 1008918479804039244) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819341489) (lf 8855365009061525962828) (lf 12819341489) (lf 12819341489)) (node (lf 1013431976714764496) (lf 882809991307231294) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 1139548160517701820)) (node (node (lf 101716168319113) (lf 8855256897381701435422) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107668906181) (lf 7674485120582419595272) (lf 128107668906181) (lf 128107668906181)) (node (lf 136905372803303) (lf 846773498377797674) (lf 136905372803303) (lf 136905372803303)) (lf 3424567))) (node (node (node (lf 900812293645844612) (lf 3391869) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 401453) (lf 7379517379178834346028) (lf 401453) (lf 401453)) (node (lf 53331750395977) (lf 12349177868) (lf 53331750395977) (lf 53331750395977)) (lf 62129856946281)) (node (node (lf 801725406134829203) (lf 1116987276527599660) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 105015642742935) (lf 9298239976024551850036) (lf 105015642742935) (lf 105015642742935)) (node (lf 2040025) (lf 765702107344224292) (lf 2040025) (lf 2040025)) (lf 16712130791)) (node (node (lf 99517413531813) (lf 1135030259721961507) (lf 99517413531813) (lf 99517413531813)) (node (lf 565315) (lf 9371954909019137376334) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 6567806592340562624548) (lf 1925315) (lf 1925315)) (lf 9408965512754617893054)) (node (node (lf 94569476931722) (lf 9150512888952648220702) (lf 94569476931722) (lf 94569476931722)) (node (lf 99740291179273090748661770) (lf 91268592222216) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9150634525732254580904) (lf 8707718980185845383210) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3162439))))) (node (node (node (node (node (lf 1204357) (lf 3457353) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 9371954882630858309662) (lf 1417261) (lf 1417261)) (node (lf 13893197963) (lf 846773496096096264) (lf 13893197963) (lf 13893197963)) (node (lf 7315742763) (lf 103366442483760) (lf 7315742763) (lf 7315742763))) (node (node (lf 5033517067) (lf 3359103) (lf 5033517067) (lf 5033517067)) (node (lf 7583703085) (lf 9150404810258172526636) (lf 7583703085) (lf 7583703085)) (node (lf 62128917192777) (lf 8707718963693170966540) (lf 62128917192777) (lf 62128917192777)) (lf 62129722695761)) (node (node (lf 12147925125) (lf 1135001672419401772) (lf 12147925125) (lf 12147925125)) (node (lf 9076626847213796245654) (lf 7600959378354602573878) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1007709) (lf 855774099891798052) (lf 1007709) (lf 1007709)) (lf 17114783927)) (node (node (lf 99517413499013) (lf 1144037463741677664) (lf 99517413499013) (lf 99517413499013)) (node (lf 1613893) (lf 9372062995410194464846) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 93469494558756) (lf 7315726437) (lf 7315726437)) (lf 3326211))) (node (node (node (lf 4630585349) (lf 3424599) (lf 4630585349) (lf 4630585349)) (node (lf 130304007577771) (lf 9371720700947792756776) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912724082829) (lf 6493893502061884063756) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129722466349) (lf 8781713125362212110384) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5167751181) (lf 819744752982736926) (lf 5167751181) (lf 5167751181)) (node (lf 1089971177395601554) (lf 8855364991469339918380) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1080987069898670284) (lf 846770197963816974) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 1085498367919390896)) (node (node (lf 153937533648916) (lf 1008905279020490804) (lf 153937533648916) (lf 153937533648916)) (node (lf 172627486720042) (lf 9298167919530025418806) (lf 172627486720042) (lf 172627486720042)) (node (lf 6510321741) (lf 103365502828586) (lf 6510321741) (lf 6510321741)) (lf 1121530463204868280)) (node (node (lf 8486322021408760414342) (lf 8855193846986918133790) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4899528711) (lf 1004407179904008204) (lf 4899528711) (lf 4899528711)) (node (lf 16443547813) (lf 12349374500) (lf 16443547813) (lf 16443547813)) (lf 3522841))) (node (node (node (lf 7231862348606289805445) (lf 3342691) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8707655931444491223180) (lf 8265042157312772997160) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1695823) (lf 6272631652368769122316) (lf 1695823) (lf 1695823)) (node (lf 139104127393965) (lf 130854501679214) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 86871016292486) (lf 878301994170105896) (lf 86871016292486) (lf 86871016292486)) (node (lf 103916265447589) (lf 7600878312461798129716) (lf 103916265447589) (lf 103916265447589)) (node (lf 680007) (lf 765699907515662356) (lf 680007) (lf 680007)) (lf 68727597867061)) (node (node (lf 10551960982613777367054) (lf 1116999922186387510) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8523341855) (lf 9371873840927309676616) (lf 8523341855) (lf 8523341855)) (node (lf 1843423) (lf 103366039699506) (lf 1843423) (lf 1843423)) (lf 1711436586065690716)) (node (node (lf 92919941079177) (lf 7527082316872943042590) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874249) (lf 15838576723) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908841) (lf 846774597621006374) (lf 1908841) (lf 1908841)) (lf 3162407))) (node (node (node (lf 4899020807) (lf 3252619) (lf 4899020807) (lf 4899020807)) (node (lf 4228210703) (lf 9372062974519473537064) (lf 4228210703) (lf 4228210703)) (node (lf 1712209) (lf 846773496364531724) (lf 1712209) (lf 1712209)) (node (lf 140203907735783) (lf 1071984267280367720) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1225023080049508360) (lf 900827139401121836) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 1499191) (lf 9371864822732938641460) (lf 1499191) (lf 1499191)) (node (lf 2023575) (lf 828760197903564820) (lf 2023575) (lf 2023575)) (lf 16443547829)) (node (node (lf 352291) (lf 1144026468625399884) (lf 352291) (lf 352291)) (node (lf 12685090993) (lf 9298167931624653324364) (lf 12685090993) (lf 12685090993)) (node (lf 106994141370981130044981282) (lf 12751994942) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 14093884496544365527102)) (node (node (lf 128104984289417) (lf 8265042151815214858270) (lf 128104984289417) (lf 128104984289417)) (node (lf 8560262142083443769540) (lf 10738532360) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136905372803301) (lf 846774597889441834) (lf 136905372803301) (lf 136905372803301)) (lf 3440955)))) (node (node (node (node (lf 1204359) (lf 3342667) (lf 1204359) (lf 1204359)) (node (lf 24741897609229) (lf 9298275992726942973982) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928551710733) (lf 96766150443016) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906726059) (lf 1062950678941237296) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624254603) (lf 3473791) (lf 13624254603) (lf 13624254603)) (node (lf 16174686381) (lf 7600959372857044434988) (lf 16174686381) (lf 16174686381)) (node (lf 114912858317001) (lf 8707908114877520871436) (lf 114912858317001) (lf 114912858317001)) (lf 13577312605488242360368)) (node (node (lf 188423) (lf 1144008871808360492) (lf 188423) (lf 188423)) (node (lf 101717107974313) (lf 9298059833138968330294) (lf 101717107974313) (lf 101717107974313)) (node (lf 12765696389844770111562) (lf 11007164452) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 13872496543863466164312)) (node (node (lf 8412490009117514285188) (lf 1144046257687216240) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11953940561512599404548) (lf 9372026976508780085344) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7315693637) (lf 7010555471708161441828) (lf 7315693637) (lf 7315693637)) (lf 3358983))) (node (node (node (lf 4630683653) (lf 3490139) (lf 4630683653) (lf 4630683653)) (node (lf 130304812884139) (lf 7600869298665473605672) (lf 130304812884139) (lf 130304812884139)) (node (lf 130306155323589) (lf 6272559594774731063308) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057873101) (lf 855785096216035378) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 112159649513604) (lf 927848736225869854) (lf 112159649513604) (lf 112159649513604)) (node (lf 64324987412501) (lf 8855446056262632734764) (lf 64324987412501) (lf 64324987412501)) (node (lf 679955) (lf 8707655914397899292686) (lf 679955) (lf 679955)) (lf 7852679219)) (node (node (lf 10671579275) (lf 1116991674574110772) (lf 10671579275) (lf 10671579275)) (node (lf 1414197357364789290) (lf 9372026953419035902006) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 761933) (lf 1062942981286101034) (lf 761933) (lf 761933)) (lf 1024123)) (node (node (lf 22542605918217) (lf 6641602572536254922782) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893181639) (lf 122607358967856) (lf 13893181639) (lf 13893181639)) (node (lf 7449944167) (lf 8707718976887310499876) (lf 7449944167) (lf 7449944167)) (lf 3473693))) (node (node (node (lf 79187223900077411688054791) (lf 3342697) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 3288686631) (lf 8855355982071061905448) (lf 3288686631) (lf 3288686631)) (node (lf 100949364644900102929465358) (lf 7010501415318493364236) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9298240007368015970476) (lf 12752191550) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 113260302033030) (lf 1008898681950502947) (lf 113260302033030) (lf 113260302033030)) (node (lf 134702591025317) (lf 9297978767246163886132) (lf 134702591025317) (lf 134702591025317)) (node (lf 581655) (lf 10738630676) (lf 581655) (lf 581655)) (lf 139104933028083)) (node (node (lf 105014166282383) (lf 927851487487967304) (lf 105014166282383) (lf 105014166282383)) (node (lf 8523341855) (lf 9371954905720602493000) (lf 8523341855) (lf 8523341855)) (node (lf 1843297) (lf 129754721419372) (lf 1843297) (lf 1843297)) (lf 139105067180221)) (node (node (lf 128104984289447) (lf 9150395795362336374814) (lf 128104984289447) (lf 128104984289447)) (node (lf 99135754527527676485877768) (lf 846753704886501384) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66528037642341) (lf 12349390886) (lf 66528037642341) (lf 66528037642341)) (lf 3359023))) (node (node (node (lf 4899282953) (lf 3449251) (lf 4899282953) (lf 4899282953)) (node (lf 7449600039) (lf 7527082324569524437036) (lf 7449600039) (lf 7449600039)) (node (lf 5436465229) (lf 8707655913298387664908) (lf 5436465229) (lf 5436465229)) (node (lf 140203773452495) (lf 15973449838) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 3422724115) (lf 918841537910636588) (lf 3422724115) (lf 3422724115)) (node (lf 11437512784544503578646) (lf 9298086853637220974644) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8120967257) (lf 1062950677062189076) (lf 8120967257) (lf 8120967257)) (lf 8121147495)) (node (node (lf 1400995) (lf 1135020368882270286) (lf 1400995) (lf 1400995)) (node (lf 855787295642878112) (lf 9372026965513663807564) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1876163) (lf 15839002732) (lf 1876163) (lf 1876163)) (lf 140204578889919)) (node (node (lf 8560081976655523119240) (lf 9371846796239801221150) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8560262142083443769480) (lf 8560027915313891016712) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136905372803273) (lf 1062950678538584106) (lf 136905372803273) (lf 136905372803273)) (lf 3350935)))) (node (node (node (node (lf 1335435) (lf 3457357) (lf 1335435) (lf 1335435)) (node (lf 59926672416805) (lf 6715389554328785485864) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827939109294114947140) (lf 1098981672299167752) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846250155) (lf 1062952877964492848) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624500363) (lf 756691601501478942) (lf 13624500363) (lf 13624500363)) (node (lf 3691421747) (lf 9298059827641410191404) (lf 3691421747) (lf 3691421747)) (node (lf 132505178595529) (lf 792721504877281294) (lf 132505178595529) (lf 132505178595529)) (lf 132507192107185)) (node (node (lf 10671546515) (lf 900818886352863267) (lf 10671546515) (lf 10671546515)) (node (lf 136901614297257) (lf 9298077847537477845046) (lf 136901614297257) (lf 136901614297257)) (node (lf 1810587) (lf 103365234393126) (lf 1810587) (lf 1810587)) (lf 1693419988130267224)) (node (node (lf 3691323431) (lf 1144052856904466556) (lf 3691323431) (lf 3691323431)) (node (lf 15369576645) (lf 9298276037806919712880) (lf 15369576645) (lf 15369576645)) (node (lf 15906709733) (lf 828760198977306660) (lf 15906709733) (lf 15906709733)) (lf 3457297))) (node (node (node (lf 11074084997) (lf 3440993) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577765) (lf 9371756729744811786280) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886822541) (lf 765699906978791436) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091621) (lf 855787295239290930) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 112161729912964) (lf 1116999920575774750) (lf 112161729912964) (lf 112161729912964)) (node (lf 1387172460461588500) (lf 9150666019036560490540) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 134155184308372) (lf 12349194254) (lf 134155184308372) (lf 134155184308372)) (lf 16577880243)) (node (node (lf 19059671060) (lf 1144013272338382900) (lf 19059671060) (lf 19059671060)) (node (lf 139100905971885) (lf 8855355999663247949896) (lf 139100905971885) (lf 139100905971885)) (node (lf 16980386013) (lf 101166882226224) (lf 16980386013) (lf 16980386013)) (lf 16980599027)) (node (node (lf 57727112241161) (lf 7600833264370896437278) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893165191) (lf 1826976) (lf 13893165191) (lf 13893165191)) (node (lf 16577798375) (lf 828755801064947750) (lf 16577798375) (lf 16577798375)) (lf 3408159))) (node (node (node (lf 13355786375) (lf 3342701) (lf 13355786375) (lf 13355786375)) (node (lf 4228259879) (lf 9298086847040151207976) (lf 4228259879) (lf 4228259879)) (node (lf 131405666967695) (lf 8781397853597086302220) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826572574799) (lf 1062953978281427006) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 3288457225) (lf 1134999473395925027) (lf 3288457225) (lf 3288457225)) (node (lf 134702859460757) (lf 8855337974269622157364) (lf 134702859460757) (lf 134702859460757)) (node (lf 1777863) (lf 90169885884436) (lf 1777863) (lf 1777863)) (lf 16980582645)) (node (node (lf 8191210140627843104918) (lf 1135017068199903304) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 140200551833759) (lf 9298276015816687157320) (lf 140200551833759) (lf 140200551833759)) (node (lf 1585320401457315920) (lf 129754989854828) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 1139548161054703836)) (node (node (lf 101716705222821) (lf 7527091324072197799966) (lf 101716705222821) (lf 101716705222821)) (node (lf 128107132035271) (lf 6493893499862860808200) (lf 128107132035271) (lf 128107132035271)) (node (lf 66527500509225) (lf 8781713119864653971494) (lf 66527500509225) (lf 66527500509225)) (lf 3424565))) (node (node (node (lf 92368171745412) (lf 3187075) (lf 92368171745412) (lf 92368171745412)) (node (lf 11142328850567661928462) (lf 9150395803058917769260) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 62128917192783) (lf 855785093665898508) (lf 62128917192783) (lf 62128917192783)) (node (lf 1144046262788341966) (lf 129757942218856) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 12013707411) (lf 1008900880973979692) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091751) (lf 9298167918430513791028) (lf 105015777091751) (lf 105015777091751)) (node (lf 991321) (lf 12617678868) (lf 991321) (lf 991321)) (lf 8523800631)) (node (node (lf 88255274378863047984037892) (lf 1117015863829921888) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 104465954111648) (lf 8855446074954330406990) (lf 104465954111648) (lf 104465954111648)) (node (lf 1892547) (lf 828753601907441700) (lf 1892547) (lf 1892547)) (lf 1148555360443547838)) (node (node (lf 368683) (lf 9298077834343338311710) (lf 368683) (lf 368683)) (node (lf 7181279307) (lf 7010510420318724866056) (lf 7181279307) (lf 7181279307)) (node (lf 9150666052579048063176) (lf 1062952877561839658) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3260741)))) (node (node (node (node (lf 7158066364012550996100) (lf 3457359) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068532859376786292748) (lf 8264916056523206393896) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 100344827939107644646129676) (lf 114358336749576) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68726792478797) (lf 8707718983484380266544) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 5167489035) (lf 878296495940796446) (lf 5167489035) (lf 5167489035)) (node (lf 819754100241744018) (lf 8855355984270085161004) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 132506252353741) (lf 846767998940528654) (lf 132506252353741) (lf 132506252353741)) (lf 132507057856689)) (node (node (lf 12282159239) (lf 918841538447507508) (lf 12282159239) (lf 12282159239)) (node (lf 16711622825) (lf 9150512902146787754038) (lf 16711622825) (lf 16711622825)) (node (lf 1663131) (lf 11141382182) (lf 1663131) (lf 1663131)) (lf 1121531563521933496)) (node (node (lf 127005875314855) (lf 7379454321087469649950) (lf 127005875314855) (lf 127005875314855)) (node (lf 15369543813) (lf 101164197240840) (lf 15369543813) (lf 15369543813)) (node (lf 16443613413) (lf 855785095276511268) (lf 16443613413) (lf 16443613413)) (lf 3408153))) (node (node (node (lf 13221601413) (lf 3539297) (lf 13221601413) (lf 13221601413)) (node (lf 130303739076749) (lf 9150404808059149271080) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707800064226900869260) (lf 855771899526365196) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104396091565) (lf 8560145031993947045938) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 647183) (lf 774711505823563816) (lf 647183) (lf 647183)) (node (lf 103915996995733) (lf 9372062976718496792620) (lf 103915996995733) (lf 103915996995733)) (node (lf 778329) (lf 7674701296663068655630) (lf 778329) (lf 778329)) (lf 68727597867123)) (node (node (lf 1302559) (lf 927841589735833654) (lf 1302559) (lf 1302559)) (node (lf 4228309023) (lf 8265069196502723313736) (lf 4228309023) (lf 4228309023)) (node (lf 794719) (lf 1062946279820984368) (lf 794719) (lf 794719)) (lf 1144052860663513322)) (node (node (lf 57727649128457) (lf 9297933719155262193694) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535120453701) (lf 1827000) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911015) (lf 8560081975002093977638) (lf 16040911015) (lf 16040911015)) (lf 3522847))) (node (node (node (lf 13356032135) (lf 3482023) (lf 13356032135) (lf 13356032135)) (node (lf 7449600049) (lf 9371954888128416448552) (lf 7449600049) (lf 7449600049)) (node (lf 8191291231262545068174) (lf 7010528436916257636364) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826438291535) (lf 1062963873886077008) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5435924489) (lf 810742501865848876) (lf 5435924489) (lf 5435924489)) (node (lf 9002857885867424759956) (lf 8265060178308352278580) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2023647) (lf 828755799856988180) (lf 2023647) (lf 2023647)) (lf 16712114357)) (node (node (lf 15100813471) (lf 1080976073842098252) (lf 15100813471) (lf 15100813471)) (node (lf 12819341473) (lf 9150512914241415659596) (lf 12819341473) (lf 12819341473)) (node (lf 8302034753247350751392) (lf 936853186835775550) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 9335178535360133824700)) (node (node (lf 128105521160357) (lf 9150404802561591132190) (lf 128105521160357) (lf 128105521160357)) (node (lf 128106595131529) (lf 846758102933078024) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789404873) (lf 7010555475006696325162) (lf 132506789404873) (lf 132506789404873)) (lf 3506487))) (node (node (node (lf 109962438189190) (lf 3416479) (lf 109962438189190) (lf 109962438189190)) (node (lf 7583703085) (lf 7527091331768779194412) (lf 7583703085) (lf 7583703085)) (node (lf 5436448841) (lf 936852085981970444) (lf 5436448841) (lf 5436448841)) (lf 62129856946257)) (node (node (lf 1220629) (lf 1116987273641484332) (lf 1220629) (lf 1220629)) (node (lf 135802505322663) (lf 9372026952319524274228) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101272265) (lf 792723705108496420) (lf 15101272265) (lf 15101272265)) (lf 16712130743)) (node (node (lf 95119098552453) (lf 1135030262339436640) (lf 95119098552453) (lf 95119098552453)) (node (lf 614467) (lf 9150666037728258162766) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 828755800930730020) (lf 1925283) (lf 1925283)) (lf 3162371)) (node (node (lf 128654404575394) (lf 9298086841542593069086) (lf 128654404575394) (lf 128654404575394)) (node (lf 13893214411) (lf 6494019600652427411464) (lf 13893214411) (lf 13893214411)) (node (lf 9150666052579047833768) (lf 114360618450986) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3293511))))))
set_option maxRecDepth 524288 in
private def p30022 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3ed62a5835502ae14843bb4f858a7e154c4198889021a0d0c7c24f8f9f1e1ed27d9c4570ce53eb639e873b0b0933367d686fb1ed222fc27e872106360c5450a8a17052e0cf47da8fb306c60d6c6664fb38a961ddc7d9873b05413ed618a8a17067a0c6c50a82970df622fc7da8fa106c63eca7dac6fb117e0c6c18a8a15142e0a5c19e8fa11f660d6c6a34fb38a961ddc71b873506713ec601d8109002a02d27d7c73b0d753eb637d8f691e5a3eae18d810514293ea61358e189f4f14e425b4fa5872212ca7d1c83d10753e8607b829e9f3f04dc79acf430f3d3a760868f350285020674e812680ff01fc00180809e9b14dc3ad45e78bce3d327cec5450176051a7cdc0b31f2702946414f77852e38f27bac06d07953da67ba8a271f261bec2a586bd1ed226640af8355143e1ddc29f87290e6a3ddc5124f958a8a3dce1a181429ed31b7c36b8a251eea289c39786fb0a963dcc45f88c1142a3e6c3bb85150d663e547b48a169f2b0b9c19f8f949f37151419d8353142e3a2414b87bd065220f43f54f99906a21fc43e8f978e5e1d127cac2a905420a5c71b4f939ee6356a7c8c6630cce16127c4c5431f113e3e44488329eab150c7aa4f8d8a9a0d447c5c11d02ad3e262aa883311123d563da88871ea93dd635e86d7144a1b7c7ba8a149f0f151c7b747e18fe21f827c2c7b502853e0e28185ef0e493e064198f7f9112221a7bec5ef0d553dee2a186f7069a1d927bcc34f02853dde294874510fa21fc41a8f709eeb14c439581051ebf04dc7af87b09ee71b5c36f83389ee313c42aa4f6f89fa3db629985609ed719643b34f69862a1bfc36884fd06a61c943bb877b0b6a14847a54f678e5e3d962a28113052e0cfc19487e510fe1edc0a14f538a8e3d4a7b1ceaf0e893d8643f887c9ebf20f444187449ebb02943118c429eb721fc4014f598a861cac79b876510fa3d5e43f888a9eab050c26887649ea714047a04f518b6a1dd27a7c7450aaa3abe757887c9e9b1bec2a585dd0b0a1cf433187749e971b6c75b85849e9320f43de4f478dfe1c827a2ceb1026d3d0e43f87aa9e8314dc2b04f3f89ce1c8279ec06101d53cee41d883d10e53ce62a586fb0eed3cde39587449e6b04dc799c7b51e6322243d44f2f8dbe3cb627e87209e570e941e54f29825e055a0bbc03102ed3c9e29c839109693c9604686528b83170c2e084e89e4718543384f218e0e1dda393c16d0b861c9a78fc03b01693c764398f1b907a1e9278cc5970bf108c62cc85f88407183c046823104053be62dd8ef89e2f10ac1214f158b7e19c205bc0950a4502ce0598005016d3c4e28184e8888b16fc30a844503513c4630781fe858b05c41624f0f8b4a1ba2786c5bb039e2f72764c4d709b23b22785c5b50ce10b1607b82c51da53c2629984b69e0f1bfc28185f50e453c1604982008ff320c43fc442b885610e42914f0380760422112c22504050e361be838c9e0305c42b9857b0352003c1534eff82e2003400a81a90aea0a9a77ec4fb09d11c9e02f81a68e3f1c7c26c87269df718243254ef980b206a277bc3530ce11dfe3bf80009deb185c2914ef382d6010416981929de313ec25b47d390ee1f4a777c1290f1b1e343d347618a3a11023acc7590a2a1d82432c05f09d121662da85f88fef1fdc42c8864847705ac01e823b03152f7602c81a490af05ac5ee47898f12215a3e3c8770f8d3bb60b580450b520642775c8510c55211e2b38789108d3ba61c1805b08b616f41dd4ee78c92182e305860d0a453b9608f83089db7070c0b58ee5031e15a42b58eda9dcb000c00281a50ae60802771c60f04013b861c080450b520e8276fc4fd09713b7629c843a9db70694222c00d040110fe2228513087d3b660b580450b52063a76bc8550f83219c3e04ed58c32025c1014ed38d6a0a925eec5a70d6a0a940038192908709945ee47838f06210c2b346538c2a0802120c2410c9f193c2b586529da31e44767c8890f6930062cd85f6819f16843ab40cd819a00340674bf780da2b625f8cbf717e22ffc12b8c0097ef3b3c5fb825117e53b3e131824f18113b360f881eb0b3a17da765c0930c1e0812764c5470ab61dd428e845c8c0318044cf89eb0ba627a2763c85f100d3b164e289cf0ba22732300c601135217444d346018baa175c50445ff8c0215a42ff4ec38a8e13e42744bef836a06b45f74ec18a8e14042b044638a92118a1eec08d044a02b21eac3dd07aa13a275fc6150ce52e9e5d384e89d7b185c1004ebb9d26057475cc12f003d0fc61d883b303510fae1f884d707d53ade30986110a453ad643787ac9d6714ac09a85531d631eac757c87f106920861fa84188edf152c274876f0a451e2e3c588209d5b13fc2a384951d52144c2ae4eab8a920ebc1ff848f08bd118e1d784629d530ebc753c547092a117a752c547093614d42ae4ea387fe10ea750c6b9054919de30a82048ceb19dc2b986749d3f04a474ec7b511121e7274dc5450e62051474cc7651d2f1ef441e88909d2b02541014e93822e04b40ae46438b3217da319c6330c861612748c29705dd3a3e14b82b49d1b24c449785849d171b94370891512261612732c4f70e2119fe341867f1cc93a2608981429d0f14fc24684f10aad3a16293853f09063a0e2788550811f022c04785229d0303dc1514e7f82c605da73ec03b015d) (q (ReplayFast.packedGroup 6 0x41360528bd2a09714fc7e99049906622244438f6b8e623daa820c6ff0db20c443904fcd9112221c7b5c3450a863daa7abc7311f991f9637b9041202e3d5c3f250478a5641163988f89868e3e24262904389862862820c73106823eaa620c0a518813fc62a187310dda1c547f88868a07f151c27c855ca07b1bc438a503b906a21fc3d581389e4315341ab8f20a02f1cc42a19016a03f1cc42a1901ea07312cc7d283970c9940de26887148fbb1ee443787dd142d40d61d283cea02314bc8084a1b89fa286a819c6fb0e4140c67e582f28f0b00044188784a05f14ac7e7c5451f9d194e0b78652a05b0434093502b80d604a2744c545069a3a22814c09b02693f9e2a28fe69f6f0ebc7db50279e861e4a812cec70f451e663f88798a047048c7e08794a0431e7440cc8891031406e01a80769dc700cc056412b82de3b8a091c12b098a048a3d3c7a70a82113c3f88822a01b0d2c50b485b9efe216a803c0ff1fa93ebe38e8faf0bcd3f5628381369e7f029423780e89e5300fc056485d90be2172778c4db1e7d3ad637e85dd0e393a660888fc6944f0e5c2594a258a761b947784a1b8dae3f5250bc19705e5118e24b84628fa3217c3e849998e5e22fe3768a1a86071c44181887c8f7b22fc7948a170f7a289c0af83531ee62664512810d0a6213e47ca87b511121ea443d9006944714c40828a219ef23cd409347bd917e3ca43de8a230dda057c4cc8a1f821a28763988a1b868e28662a18e98942b13dc80648c18a5e02943d08eb5026922fe7948a170f7a288c45f88c1143e14fc2778a1506be0da480d8a270a961c1c7b9877b0eee289432a85150e5214a47a785550d7a20cc41a888910fe206441587ab10fa401c3a384db09f604dc09c8309143203fc2df84bb1f5a0e6c50d8623081e11f4510850f0cd6131c2258a1ca03f15544198ff19112221c80b4a15942e1ef45118a1f2036289c1a98f73144a14a4277853f0aaa20d443f887d20122854186872f0f561c1c2a581371e9e03fc35e82e51db23fc425d501d8d8e3d3a80dca1f0f7a288c80cc4ef0a7e14ac2aa88331112221c3768731202f0d143b250158ba20f3a809c53b0ebd40460528134a01f0ffc29142e385ca0bd41714fdb8a7e14a43958fdaa01b049c78e87109e533ca47b6c54709f23db2181c87f10d50c0618084e70605402e3d8883d1105402639786c70e893da67b4870e9d333a640a14f738e0e3fb2794ca1f0f7a288c277853f0a56155441988890f6a3ca44cc810d1ee5401e50b870706a63fb4512872f0e8a04dc07f86bd0a9612dc7f8c5150eed3fb62a58ff09e531ef451184ef0a7e14ac2aa883510fe21f43d58a17117e23042a6811d06a2056c2888fed144a1cbc3a2813702721af436380ff142a0c3425b84bb09b20c2402c8f29073a029450d4fed942e3e3429087bd144613bc29f852b0aaa20d443f87ab1fda04da802c30d06e5400e22b80cc9f1703fc09b45118a2e14447c550018f5604da7acc6ed1eb13d3e29f84ef0a523d3a7ffc2ef1ffb0ca43ed8ffb90fe1f923ecc8890fb13fe614b8e2e9fef3dfc4344825911220942694ff58e021c142c24feb8d7a1c427efc547094213fc2ae4fb9911e207e42f881e942f285c7dc8ff513323fac50f84f90f7a288c7f58a1f022615143788fdf10de1ee47f34ff58f7a288c0af8a1f0a7e13bc2958555022220d441b8fc710fe21bc07f87ab0f4204a40368a1909f63c9c50d8ff3814a04e27f8c7350eed3fbe03681289fdb041450a8fe986663f96372853b0eb53f7e3de8a2309ee21b43d08711024e1af47ef4fb9942e3ee44cc8fed1fca13ac2a28fe89fdb3fac50f85470ac214d450d80b3014a31127dec545069a3ef27f5c5450f7a288c2778fe98a56155441988890f6a3f9e1a48e889d231bc47484fe389de14ac2aa4fb99f723f8c7f2c4f9143d3f8e50b84eb09b613643de8a230a563f847da8a269fc314fc378873106823f6e3b28f810aa93ee67dc8a2706aa285c19e8d669f73153450b8fdb143e3d04512872b1f7222244438fcc9f7315347a08a250a621ea443d8139026e1d1405280ff0d7a3ee27edc5430f7a288c277852b0aaa20cc44488870696150c3de8a230de21cc43b24fab852e0ca27bdc4f30ba21c522a8c4ed090e15427b7c5bb0bf53da626683ce999b14d424f855c8f7b333451385431ede3da47d58fdb143e140439086ff142e057c4cc834d1d121ef441e88910e623dea7efc0ff1e113de608281369edf3dbc7c38a1e9edf3dbc4cc810d199a289c2a1852b1ee220cc44487b51ef13f7603681249edf15347ed8f6e9f9b150c37b8fcc9fb714ac6668a270a863dc44198889110e3f6c7d58f691e593f6e6668a270a861bac37f8a170e623f327aac59d03193cc63958347026e3cc47aa4fd98a9a0d44794805102b53ca62a683511f1a3ca4096801e9f7b1cac7de8e889faf13b424485529fab14ec25b4fd38a563dc27e8c6590d1d3f3e7b8810d107e050c3dfc7f10f7d3f361a587649f9314843ad4fab9f560c5450b8111199a289c2a18fc906d20d8c7e38a1f02be26641a68e589f9721bc3ee4fc99f560c5450b8111199a289c2a18bb71f8e3dbe7b78a1e9f8f14ac2788f711f8b049c7e1c8371f8321bc3d04fbf8dfa1be42c24fbd9d2e3dea7ddc4d30f3a22244124fb99f4e286a7dbc66b08b9) (ReplayFast.packedGroup 6 0x207c3dd50e18e561d8a86fc12721bb134438850db8cae1d8a86cc039006610fa794c0891e51435e29b855c827b14bc09e50d5807602b2200c4010b09434e381829d0d75434628687628ccb3b3c74444058b0a1014332845ca0d713dc83548278c06161c2ed862b104e212a867c72b219b1bb43b14f1da16e3c7481e50cb806a01e2864c0150211194e0498652a18f1ee40a050c5899e04a2861c125070e430626783caa17f1cc485ec6ed0ec942ee3308768a0c31af48304eb59d6a417c3ad50b98746114285bc111025142d61d2844ca16717447b450b1850603aa857c59f0c952fbe08f8beea15b3d240a350ab821a1fc2854c74f0a45429e76787f0a14b20d42a948618f162182851c52b026d40561d29014a1431cac3b2509f9faa1d1284ec5a50741426e1ff845c8acb14042b250998e620cfc50c50978b7e06a284ac4bb1dc20b92849c785101942460a18f49112219643b4508f8e0e1dda7cacecf1f2940fe2cd83a09dcb067477247178a6640fa1e4c81307921c5c1c386bd0975423602285a903251c5e2e887168793201440985d10792133438a508b8e6a1dd283cd0790ee940361fa844a9fc71e7c7f0cf4310893f6629590869faf12cc25b810707413f1e02183a09f6f19643b14f858cb20d2c3b44f4b821a3e52798c3af07cd04f67a1813c9e2301f475dc035007212d2759c05709d13a7629c855c9d370e6c2594e8b8d7a03fc25c4bef8232007a50ec6d11e9505062a0814090fb14a443e4889823a3f6243fc5311e6121e629f8fc690ef151474e486f8a9a3aea436c53f1d65219e3698e8a90bf1bdc806485389e23e12427c4ef1fc121162988f7890830d1c74d483d892e3eda418c53f1fad05de2ca8176905f14c479b482d8a7e3f8a415c16d1e2120a60b78f10844b05bc112444582de11122abc1b317dd05162a28144871714fc2ab429b82d20a6a1bec37d07150e261be8388871f0df41c7417b82c605ea226c54108991d962a187648fe315140a041478a8a051a3b3c5430ecd1d8e2a187628ed7150c3b544518a821142225c5410895113e2a0844e82f3058c0bc47ed8fe21fb2287c83d0a1d1ff641e87fc8f6320f43d84809907a20223c0c8670f011fd643c87f4904f21e4429481790be205a3e6c85f0f991e5e42f87968f97217c3e544d390de134a3e4c86f0f91204e437886c8faf21bc3eb47ff90fe1ffa400c87f10251f5643f87d48fdf222440040f1911203c2027c889009d1f8e44487e28f9f22243e7479b8fde1e6a3c3c7ef0f0d203e3f7884e8ff71fbc3fd478f90621e3a2b3c8770acd0ff643b83fc875b21dc1d6477f90ee1dfa2b3c8410acd203642285668a1f20bc28748019056143a3ffc82d0a1d134e41384d28ffb20a426943fd901a0ff23cdc80f07f90eb63fe83ac8f1f1ffc1d6478790020eb2078c79b01e1013e3c7804e80031e1c00047818f0200020cdc6ed143905960b2819a8aa314fc2a8508982263e72843c4f10aa714fc2a94fa589f614e47d247698a861da2732c6f11cc941ee29d907a9ea3152c7a84fa182e23e8277cc16d1df13c160b78f049e0f0c5c7834bdd82da2f72792c16f1e493b2e0b78eca9da705c476948578586215a1f8c16d07e13af60b78ebc9d4305c4750467782de19da0c9c16b032506460b581909d2b05bc74a418d82d606320c7c16b031d062e0b5818a834f05b40d341a982da06a20fec16f03f9158e2a385628ac3151c2b0455f8a8e157a2aec5470ab906960b681a4834705b40d141a182da0682204c38508110e861c083a088bf152422f45658a8e15921ddc383077508160b7820483ff05bc0ff420182de0802230c54908c111762a4845c88cb1524232477d8a961df23bac54b0ee91de62a58778854b05c415242a782e20a9a151c17105450a7e0b8829e854305c41504e8182e23a020adc54d02b505562a6815482af15340ab41598a9a05623bbc54b0eed1dee2a5877aa10b1cd479c4f7386a63dca101c16f04053c360b68f0c9dab05bc76a4edb84423b6a752c4ff1d493a4e2a68e9282bb15340ae5083876213a2840c1111d0713c429f81291f863a0a83fc3ff088141f608882f2a0f71b845134f518e0a3d4283cc6e10da63e423d2c5d70f4918b63168ff4a0df15241d784e8a06f0d2c7ed4fd39ff61eda74cc53f1d313dc62988f968aab14c429f8f710aa90a26144868e9ee320d43d5c87f0f563d6e2988136999b151c666483b874a20841e58f5b10251e8629f8f71107620dc41e886f10e61e8481b48078a7e3f4a3d2c07109ee41bc26884cd02521e8c3d2885f107a201c43983cd0e2e0e1c35e84b2a0ef14cc7ef503789ee01c42eb9036a0eb21a43dac8890f6a3f9a839c53f0aa921f6277887ca0e31cbc7a74999821a2662837c4f70bae41bc38a84cf10e221cc42f883d100e1e941e68123070e03fc25a506f89ee01c42eb81291e3a1c52836c3451fb541ae376872b0a621b1c43ec71110d621fc43e8744a0d321ac38741438a8a04340a14f5582d63d52833c6d90e41419607f8122a0c71af4093906181fe12da82fc7390e6e1612402c86f100941767e18122a0b714ec3ab500190fe03fc80047b38fe21eca82ccf9f024540de81b8128a0af14dc7ef50558e2a21a4443c8890a86221c3b24f418a8e3d02829cf3b0e2941463d68fc10245413e44488871ead))) (q (q (ReplayFast.packedGroup 6 0x46a67fa877a8f1f00f48fe47858112032a20bc66b07fe1aa422e85e10bd6138c8b843f789124802025c50b07ea0fdc412880d00961e3a1e1c41d08420fdc8d4838c80cf11f429484f10a7e3a0c09380230786019c1e288250a1612bc20c84170c3e1e14406527b9eae2c120bcc17924f3176c93bc80f0f8949d62f986a8a4e7147421d5271812619da937caf30de23e1457c526d89b613941f6526b906e3f62934ce6524cf3cec4035265842e360a931c9c708d627228b0c5b122c149861b48e3c9fb71bdc7ed4117825a045c0ab525f8ff60df292ec72f246942b619f8113243a42b43ef525b802a08028dac10d2369496629e92578c8e1d7292ac835100d494e08891b4944304142958a20a4a3115c253524f806602ba926c46b24970fd4227524984fa386a923c245248b09340468204a1bf13dc86f52438a56213a920c6bd142948fe31f875ca44748749118fe6a47b0a0c710523b8a3a1de291cc52f1fe548de088810d138547be08891eea46b0a5c19f8ffd243948b639a922ca20344042b0923389b2136c7da51018a2e14541aa910124630d543bb522f820a333a8f2c53523c948b63ad835b1fd948ae311872f0e8d48a627b806d216d4876089921ca44f15ec32652258812148a911cf490fbd48868cf8146a43f1b1c838521d867e3a42844c5290605143e28788828103044c0409088a43707f490752198c521d1a181c6c70605485e31f824ca42b0cfc4e9520fa41e485c90a8ddca42f082410a8c5ca42b083c633520f9b1a483c6c052138412085c6fb52118422385a907c20b189948360798120a4170104904c5a70325481e19e83451665481631f8244a40704340408142a40301b4741510780da441a1f0c88d1ead0f5e1f083d709d116e62dc85b709d146ae2cc91aaa3ff39c471e82ad1b59221e4438552a3fb168c11f8192a3f715342a583589f8b3f1474251f98222049a8fbc71123eb3cec2a951f389ee204c7e0871509a2049a8f8c005040147be08689dea3db12642b15163811a458a8f5c0bd197947a6145824c8fc31f8444951e7822228528f2c49f0ac5325e27f856086070c0c8044785813e1e12611c53102712f566118bd501ba325a1f7c3af092e0fba87dc7bb014a11fc3cb90faa39b473441a46e38dc61d628f1c46b10a547860828126a3bf18f475151dd9f3e04928edc06b024947661a18876a3af0c5437f8f82910f221c41951d58f621faa8e9c06b0245474629e863d0875473e24180a510d947367a18f78a39701ac82c51c990663dfc80b51c78a0617bc1f351c58f0a1f0c73f51c3872618e421d51c18b7606a2848c34f212146fe7b88f610f6d46f644187b1108946ee14183431c4146e61a28e4ea36f14047a3c3151e8d439687289b4a36b041443c51b3867a393a7e6c7311f9a1ea28d8c03d015946be086819a9fa30a0c7e851ad8db21c7a8d5c5970eb1211e4238063000146a62b387f2a34f0d0c81751a59eb63ac67588806a3473f9c7678833100d46863ce8ecf22e5467e8718450a33b144c2ae519b86661b641b8918fa31e1d628ccc8131cc9465e0468200a32b199441951938fb21e728c8c49308c1463e34f871ea31b0e14291518b862646261488370a30f20fc3cc80eaa30b183c3285183874a460605f8450a2ff19ac22e517d9d9e44423dac7b50f39210637688409d2f3a5c3b45099821a1bdc84c517b850602ec07550378dee40da8bcc5b51f593c7603685d11e3945de18a91758eee1dec81987250e7a1cec2da85990b0945ce1a48f9ca2e33eb43ba516f867e20cc7679088a2db0a0c708516b80d607028b4c03d0325459e3768710a2cb1bb480b51638ad608028b0c7870001457e383866f22ad45762fa87249f6f1cac7db42f1906e3f0441987d90222049c09480ff00c20b7c0f88295032a0bc28adc83322b33b3c7a5515786a63eb43bb515583723842840c06b21011fee3fd87c48cdb19bc3368584a2a716841d048099012220a1ddc3bb09d1454639787eea29f1ea47678819224f449c3f84f3f9e7e1a0420e514d8aea1ba23f6c3290fda22128a5c8811ee1100e2018442a2933ac483951478d661ba28a2c0890159450e1d7845ca28320d484fcf431ec2427a89fc50d083944f64418fa3210d44ee33587748c5b18dc316513987ea1fba89bc0bd028944d61d2900ca26701640d45131816644be0528c7c9d47124c7514eeb8ace3baa302c6050fdd44b637d8724a257186c22150a18e6a35a637d87749a371bdc850479b8f360002684cd691a3606c46845129903e20e2893c4cf0899449632b912388a2133c3f85121875e129a88fc6090c99447602a81eca237138c232413d814a04f288cc35702ad445e068886ca22b17c438f511387223cc23d3c10d017a1e9c0935111868e050a887c03f074144362a181110dee1ff44488762a217112c7dc8762a2133aec0f95107821a02f409291059f82431a881c4d11d0544062738156a1ff17c418e871ea1fb20141e550fb8176039a87cc11d0e0e0d5c18250c589ea1af425d8387218a0f2a87bc51d0885289e27d86db144d43d604d8442a1e7043427b83f5017a1fc43dc87bb10263f0440f8127089a03fc2668feb9fd612da878c41d21df205c3d750ed8e56436e37690daa1d704340a0c0bd0281439631190e4a1d301e4873c00f021143960528c90a1c7) (ReplayFast.packedGroup 6 0x1ed45624811827e48dc29384ef20e63e5441947fd86260c640e58001027e48dc3c384ef100e20dc7e08fee8fbf0cec81747b589f63c9c07f8878864b204c7e08324833313ec7d28f270d7a03fc0cc40678b96019a3c3c78702863b3c419878b8396201c000478786320c7c189834915990f062f984fb2225072e18f8319062614cc27c8f6d02be1c5c0e58acd139e47bc3c38ea5092a0f045718aed070e02f425a87f101fe101a3c3c9cf15b22fdc27a91a102510f062338ea5092a2b8c57680a50a5e0fd420c80bd214e20420e5cf6d0e2e119c0af853309f20c6418983c101fe12d425b83870d7a1e1c4e1811109ee1e2c4e6851f138a3a9424a89c71392029429783f503951e2e2338fdf199a12644e289c70f1627223c3c53309f20f0407f84b7096a0e1c7b6815f06320c4c3c386bd20ea39923c3c71708ce13e429984f7246e1e1c5658fdf199a12645618ac5158e1e2e03680a50a5e20ea3c3c71708ce13e4299851f15863a9424a8ac521e62b1a28fc4f70ba201b409483d1a04a0f421e0cf6d0e2e057c18f831906260f0428f89c3246e0eb43ce879f1d9e3d0c3f89011017a2b142488ac68a3f19ec38b846702be16c408884f7075a1e7c3d18f431d8e40444e38ea50922271476289c900da40d21e0c71709f20f0428f85b1822613dc3da81268a3f2734666811109ee271c4608126880f04f43db43c19596270c27b92370932049c5638fc1017a431a1d6c4f7024d0e2627b8f1c864b13dc8318e6483cb143422541cb88323994409881483331bc48f341798b3e1ba207ec4f90a6602062598081096d02ae1b4856081070a8435c86b70eed0206021810880eb1bc427b8fe70f72020440980ff1fd5016e1a68e971d1101363888ff70ec5000618c83131592044418f8af50de213dc000835b06c60d840268ad509f6016c1418af30be6020c3ce8127025203fc030807507de2ba2041c33b1d9e1f647bf917305e60bbc4e5825b010501d605f84fb06763c9c9418adf07ea01d444887df05e60bbc12d928110461efc8b989cb01070d5457c83250ed501d605f8f490f1645cc22789cb0cc20d5457c405b80020d848fe404d80020d841b1835b06760c641898ac902220c7c57a86f109ee01b485b879d0f463b3c3ec8f7f0f2e45cc17982ef13960d5457c83250a861dac12d8271175a2f8c075882503d20f0469e400186320c4c5648111063e2bd437884f71932016c5d88bb300022b5403690b717ca1e740f181d103d2209469d8d191ac20e9412d825907822ba46b28c9b08ae357a000c05b19320c641898ac9063e2bd437884f712522494000804d1d72326c0ad839900ea49b45f281e501ae34ea026c05b06320c4c564831f15ea13dc3788c990002045c4948925009a2f940f181d100ea01cc69d8d19003e093c0498d28809b0ef464c805b17662ec418c83131592044418f8af50de213dc0d58069009a0bcc68c87df038a074c0e587fd1a0e358469d85b10b160a0c0bc404d8632018c034805b06262b2418f8af509ee1bc464c8001022e13ec1de8bb3176204444938199009a102c793839101fe04246ae8127000600141c4879d01961fcc4128447075901360ca806115be029461f80b301120a2c0578d3b007a0a0c071825b03de2bcc6af86991ac9000627d83bd17662ec408889271246272c05d917319361ee40668fc11f96134c223812702520bcc177804d01fe03bc03481991e4e1e1c0008083013a031c61f8003015d016e0b0836906da326418c831315920c7c57a854d00b6000c0558ad509f60e6403a80fd04fa0a0c5398af302fe17cc0f7926d0b8206a207ecc9906da3882055c1110de201b491484070f3a1e8c57987d90f2e0bcc709827d04b229cc0bf80c315be02ac320824c8187029423f80e680b72b240888af50de2030c233805b01fa2b5403692290f3a1e8c3ec879705e6101c579849315be0294076825901cd101e14185d1181207a470e40fd892e48f4579405b88ce2ba405f80fd080e032c007805900b6014408484590a3e2b5427d849d0be60fb456f80af070e14bc0528c55104231a412d881110324a0228fc54102221bc427b83a500da48a45d08fba880f005404480930212101c22cc4a924fe129a203c407014602945398adf0c820922203cc6918be09f412a8a7319121a5412440fd817e32e2061c929124a030c749810901fa2ba405f9283197d03f674980fd02ba21bc28f83b708bd03f6272811b08be101c00f40c58a3e0572061cac902222bd437884f7125224940a581491caa030c0628459003e4804446927d01fa03fc093879d0fb20bcc9378ad500f201b4604825b183549be1d7845d0a3a1de493a926ea4fb2b240888af50de20a5417787df1e3649f272acae9250a005472a528595d2032c0078e5582124a0c72a528188a2113c1d283f525014a0e237847525032b7c56a927f89f63c9a22cc6550a9a2b2408886f109ee24a449280c3018a116400f92010f5a223493e879d0fb20bbc14a80fd01fe3d6c57b853b0a461ca439a876b15f149f6564811109ee049c91480ff15aa03f427d906f0d6e0a82900c1111f823f2c09382ef01fe0a5407e4c9986320c4c19e8ac8864b1ca4397832515ee34e4693853b0eba09647658c98a3fb0d8c6a15079807600fc25a462d8e6a18b483c4eb9822e056c0ac811b1d71)) (q (ReplayFast.packedGroup 6 0xe8401c81f29fdb19843b34e4189ce1dd43bb85bf05fa06a2561c033158538fe2cc85b50c2a190c36885849c63368c1558e309bd313f429d86d70965372633483b508b936de29c83ff092618e46cdc39b087535f627684710aa52fce276838a91c3016440a47db8aa63e3c7ce46e198ce363410d8e16819f49140ff404d8dda0132058cfed0e021b8405880cf003a1f6c7b982a71c7902c63ed86e10e6a05c40b5816f1afa2fcc4708009002e02c46e484370eb92fce6cd86e11fda1c14842828b051e36dc5f94d9b82de1b840b58009002e366a6e4c009002e14f405a4dc78a76148a470cc731c6e3dcc19e88e09b3709141218647015d35f600d80090dc23fb426c87350a763f9408484b49aeb002400b80ac97e71b843ed816f02e205ac0b68dc717e635f46cd82631ae9371e7b988c5067a05c43ed8e4097e72fcc0b681710362371a5f9c16f02e205b46e44beb8b4216943ac4be997d606ec0da81bf17d12fae5f581bd03622fca6eccde91c352fae6ec8bea9bd336b410a8c829bcf19ac25186aa9b9337a46e482631c7d31ce6cc8de7041e31ca793cf271b5934f617280f7054d05260a48d3d18ba08446264d3d842634f20a4cc811b52083c6fb40cf8dc21cd43bc80cf0c1214ec3ae40cf9fda3fd439a8fed09b2033a048c1490122031a7f5c019001602d27ddc97b0ba2254a6aec5a3031d1f6e3ed86e11a131cd47f24c8586320a2c1b847db8a761f6a497c4831a1124761918dfa91c71e6441f4867814a03b23edc6e10e6a1de43ae86090fb605bc4718fec8fb71b847f687350ef21d7430488e31fda1cd43bc86e10eba182426c9085019e1f6c3ad8d5d0e0a3dcc00b816b1f76219c46f892f0c7e191c49580af123a090c052828b1e32230c2e9833d19093eee00b86e11fda1cd43bc875d0c12136406787db1aba3dcc7dd8647015e0a5c7c9893c9f770a5c4704fb589221572793cc83041e37ea726c5a7031936de8d585f89abb1cd43bc82071c3a1b844934d3d84363602652c03d03151b866ae86e11a7a0da47b9833301060cd439a87791c9e094470e8de505d236dc62a825d194931de726878f18ed238e26c87350a76033c4714d5d9a7a0dac1b48f730666020c19a87350ef238746ae484f811e4352370cd3d06d20dac4278e10819f14ec37080cf096535767018e090646376a427c283109d2fde7a18132909f1cd43bc8fed0e020cd413e884e91c7357400c8bf6909f1cd47b988e311c2213c5424a2189de04345104f1d9e864292762cd9518a608646da4eb9864634ca69ecd3d066a1cd43bc8e1d1d2f07dc6994e959daa1854744ce950a4539568fa87149c3b18540ff4d5d8a761cd47fa86e11aba1d5a6ecc1b71ae534f619a8f731fda13647a09085066634f46ec8a831bd629aa427c84f1f21381627785d320a641ca6f5c52b1d623de26eccdd906ce354a6ecc29706ee367600083209b2f0cf40cb8d189b1307640c54d65939e0a5c4ef4d5f95ea0a5c5924327a43a0cfc1934cbf997e357c70282091b39357e10682111b1132fe6f58dd9042e35f25fbc4d90fb632fc7fa801317ed339e7198ce70562365a6aec4d9010212cc2d08cbe9a7b3dcc19980831a9532fe00d801d1fe9326e2d1818c8fb700240058ff4864f1f6c7fd8326827714bc054813a98ab16fc8994bf78212007c1c084b4976313bc83947fd8ffa41ca493c1f71bf5213e29d86370dc21d5a3c3c44f0a0a154a22dc0ff24fd0f063bc877b0e0a3eb20e5c5270aa500060e58001100e20dc7e088351ec2116c278831f06320f040888879025203fc3c38bf709f63c9c57180a5176212e425a86bd0a763dc45804787839600042788807106e3f041e08111025201b443c80ff08b61e1c18c92690d7a315449384b909b6213a62ac4f1100e20dc7e08111025201b441a8f43138a066462a89c6924f072c00083c124d21af4088887901fe13c440388371f8204a422d8319124e136c7d38c9b0146029406e8a6f0516350a64dc1cb00020f0493486bd022221e407f892709b63e9c22d84f1100e20dc7e08bb10251326601f8ac297633114059803f051602bc6a1808901ae3272493c3190396000422d83c109e2201c41b8fc1022204a403692690d7a21e407f884f096e145c493815695870224057484f8a56136427d884f1f6a2b721e0c1cb0002201c41a8f430a560c7c18c8313159a0f045618ff315892b0e40388371f822014409852b09e232621e0c467091a120c244847915962b1456183c1158d116e0e58001063e0c64189836d17622b3464d8467091a120c244847915962b145618ac70be61aa427d839107ce116c7554c9b900e20dc7e08805102614ac2788c1b158a326629c8c9b193203fc1d6812309a201b43888ac30d7a3e9264dc4f1070e0e44561806d21823a0a64cc4f1096a12ec27d86bd15861c440369102991301b40614c1b814a201c41a8f43183531560528c1b8a5604e25f2c4f1091201b41c58fc3216d2ece35584570d452ec61b18369175b0cf472c4ba1808212ea493c35b1ab5248e0208045096921be2bb857d0ce520ee2b880090b06042437484b6902b06a438285bf0ef9204637691c88f171ff440344178926105a3c3c7870f151ff682788328f6b46548394787a2de1e1a316c75d0c5a1d6a3c3c787027e072c0008319062648dc3fe8ac31022) (ReplayFast.packedGroup 6 0x13bc8fb48618d1e218422850dd898a43729c9c8851ee13c3e25a8f0f096d4e468058138a71f350c5f381b91a1d453e05e83f5229e04e2411c7b310454e3642e87aea1e302948789238889b0fd4226538b82fa09329c4c70921054e1e24c8716a70b026c121538389fe12542ae53818c3210229bac46f10411136237844c883f4dd420f4f0989f23c227bac47f1ee94dfe07f9294a6fb13e483c909ca6f7208c3df87f0a3db3b440744ec98cd612648f68ec90ab94b862a292e0a6f3131c3ff52e187ea02f423792e10fe2131c3ff87b6a6ef01b45e95375870e1af495b53738be61a929b8c5970bed48662969218a6df1cd491f536d83ea090a9b5c3f510321fbc263900c8b0715c42c186e8a6d315ac31d8205048d4d9e31d85a7048d4d9601e9198a29b15a48a647ed8fda3e5a9b1c56f0b021ba29b0c1a9076a16fc232535f8b82069a385c5770b021c2c96d52b18b0215f41c292b0a6bb16e42fb535b83d63be40f94fbb8aee0e0c2be83851f754d66044935780a2031a9aac30906021c0c152535380da2f9a9a8c07f17cd4d3e166934d808206429a5c29503ea0cba9a4c3e30bfd05a60b38169065d4d1e0be82e49a7b34f416e53458112031a9a1c0f7054901ce88e807303e54d06905933f9dc24ada99ec1a1034601742e0509d89f23c2484e9294a6770f6c75d83a0a673025c10243b387663bf2913c56d244d4cde76a8522a66b05ac0b7824288430c4c0f9441b883614142105333868e0cfc59450958dca4252321c1f303d616ec321533182fa47a281fc3d9207d18362d0860d0c914cbe3078648a65b0a3c1bc532b89b2136c18253298ad615ec3745327817a1132992c6b30e7e15ac8a3532380a201da990c7e306514c7e1a9908ea63b0c04184811905494bae0f692eb03e54c6e383877aa633135429153178d6a4bc298ac59f0b4212ea989c56d0af61922925c0bf24954c4623581caa61f168c0c9528f8dda0d3c947530d8c360922985cecf1f394c260b98244a333169c0c84881a3322202177c6f110263f2c73282ef0d7a0a5416f5307876e1192982c3631ab54c0e39a875ca603091439c80cea5ff15241d78efca5fb0e94970511da23a07ca97dc28f06e14be61a98370910f0d1444352198e5e4862318c6310b094bde94c817d223b447403c4de79bce1a8a97ac35306e5107631480a70839448619d80b09f8b04447e243eb87da44841f552f38fc607dc19652f18b4e1ba2977c46108ca0ebc25552ed80da431284ac4b709f64252975c05503514ba624181caa5cf13dc094871500c2171c0f852e583ee0caa81cc4fb20714a3e9478764a5c7061417252e187ea02f43f890e3089944fe3a38507227d4b7e4e080bd155917862f085eb1f59395e187817d03d538e672b8df7064638e296ec2010ad6064a96dc38309d14b6664d818d0b4e1d5a96bc051006601ea96ac76925a73ee492552d185ca0b6c35a82a6a59f1bb4398865722154b3629587b4864f0a5c193522b8a5a48aa8f0c11123c14b2e27b902aa55b0c7c956529986324a62642c33119093e1637b8f84a4230824908519b8636466a964c4f7207942de27b90b681e312bc07843fd86fe0ff295cc33325713ed629a8fb49c83017472052c780a648326c4c0371b114b1604981fca2331404819483d823a44620bbc54b1079058e0b181769057089c41552c3844e20a2960cecf02854a5627c9294a203057c880520b85b2482a83dc4fb20f54afe14a832d03ea092415e8246a57b195c0f28766a55f0ca43f58ffb1e92222c95752bb8e0a1c047d68f910ef142c603690b0a5731b643ac52b789f214cc25952b586620de2959c5350ac14ac639f85229f7719c42324d79801615bc606c1d9031d2fee290875c97d33eec4b9455797d230342ab8d7903722fea957c3470eca13447ce52ad852217c40f852ab80d63a0a954c00b003202b2953c31f03214a961a39136a547124c8e8c381070a4742950c381070a14f431e8442a53f319463d820d18b536fe1c2838322fd364631f83370eb130365f48c0d1b2206bc6df51c787020e0c8e3529d89fa12d28e6d1cd1fb14a6e08e8308a53305f414581f2844b0234112529782fa0b7294ac53309694a4e05180a5136945d690680f3000604223a5c5010df645d23a1c7430a0e1d2a03ac33f00e94a463df889321754a3e2838fcea51b0184076528986864a22945c343068a2702944c54b0a9a0cf41a289e2a50f02ec942c0bf13fd4a0e0b782010afa007a6aec03d1ab92eae5d58ba8975f02340fe4bab975e08245d54bc38b3a2e9e01e818e89bb137426f84e109aa2f0c5d352818b76068a93ec6550d4949e62ce81e1006e063a922c1d524892f0e10d8bc2a4eb16fc0d3526f87c601ea936c5bb034d03be35780ef053549162dd8055034d48f61988bc0a43b16fc0d1520180b206828fec6030c5547d602a81a4a3cf01540d051ab8b7606928d0d0a7135a0d245215195868a26b28b9c0bf0176268a833c31b20cd3e26298872f1f1144ce0e6911380aa440e2df81a4a1e701240b250c78b5e176a853c341068e2672852c5490a961a4c33a46358c6a1612842c52b02690bb62df8bdc85d70bb426882eaa0eb009473f506380be016422f50538c1e089c78250259dae18aa7fbc5af0b1649e40154fb38c1216fc34a8fb2805700ac73f4ff39dc2)))) (q (q (q (ReplayFast.packedGroup 6 0x516639783288d9b1b341ae835b1c211b3672783671c41159e2b386cca8af3dc407f82950d7a0b82032c0652125515602f81a4a8a707d412354518de242223f6c72f0fd9513e3ad871f0e4216dc82f544d9cda36b41088dfa9afb13b41d28d7ca89714cc75d909c8dbb1b74a24c5970e3d44e623581cb227220ca98ac6fb0ef5443e98a84bb096e10dc27d910e8fef0e343fb86cca877081c0fe4d0d85560abc6864ed79aaa0c8c6934dab8fa60a6a393c727034e0174274417b9dae05ea6ccc3df287533d6006800500f5335667a8cd51b560abc6cc4cf5a89233a41568cf4a8930ac41558e3a993b350c64e80d31889511e006800500ed511634091fca8870f9403f429b8d5e0a6a561cc9915860fa2a20cd5b1ace0d746a1543f823a4344a1ec52102b950ee2cd85fc9fdf13d47f7535180da4d42a1cc35501612cde2978f09256e03fc1c38b3702653ae675c8d66a86f33cc1558e34a86b333c1558d4aa85f50bc1f584aaa86736b467b82ab1c7950c660c83c51cb550be2818501095550b60078015019550ae62a85bf019a21bc33a86731e4215ac7d64e7b8d0a1a2473d542981ea04c2a13c52f0a622d9a72ac4ef1ca9509658f8aed1ece2e12a11c33d1ffd3cee7428e7591c603a2387c6ed0de22b422a8c4ef0ba2154479d870e9bab38846ea81b5036606b473a8c1d1b62064601b859d032142a63aa90a8a8431ad41504f1d8a5a029478e8c22a69b0b649a64c4d81260812470c05100f2001406546e18dc231321e7c4c5099e0f3a40ac81511c2046c0ae404789f6011aa0fc8851e6d113e40c8f7f089d45de2988f431ec23d6c8bb8f96a7731ea443d8f5b1ee245de07f93b8a00b0d44802446186a61c1c27e917684ef065c13b43b788ba11841db80c6a83b4a74374541b859e46626d0cd8b1b4206d46bb4cd399a60abc6d246e1a8361b8410a8c80a837086c10b8c66989b36a462686e0a83317041dd4f4d8e6a3d32a0bc61703fd449e08288769e6320647679126891f123c79851398a82149c89c54158a761cd43ab53d981ea0422858c48b21614f4e24493d8a1a31c1c3be444f88a2113c26690d09e7f0fd423780bd0a5e02943f8937b0f6e1eec40087971e7d00860108587082a0df61e2837ca6730a7c150800f0aea06a2782c60f1e09422627790889f1f3f9c7c78a44a24714ac83945ed823e0c122f1c5ed0bc63eb2780c8191d9e448a260c7bb27a6207c26084509dff14a48434e9b906a3d8430cc52927cd183636d84fd1d3510a6214860c8a13186499c42f985f23bfc780820480971424025451f8916147a41dc01b107538fe0b78e3ea827044451151578e0e455a88dd11b0ef55046354842f0d454c9e266876a9f3314a47cc9394a26f13f436b8f469433044c50c50e3817a11e489b838b0a0a13040a290e3264d4dee05e937b089d5026332940897e712245f9513788f2421c89b8832a81f18e4355540d8be21c92626c2191899502e06a9086a81320cc84354078bc61c929ffc4b127fd4e76904939d032550160368a4aa57b0e141c08442995b1cac3a34c2b9856037465647698ed2133495e530787fe4c1a971c31925c5500e24690809e933d240a14a198dee2862a00c4fd1f4d4ffe8578442a7fb004c00c8383018e117a89bcecf226d4fee18d8370a7f302f456345df8bd2177a9fbc5292011177e2ef8584a7eb1c1c7d3839b09b64efc7d653f38cd64642946c09b25194fc6221843f07fe12a29f7c5291e6d4fb631e849d08754fae1ff84608ebf191c3af53e99d5e1d1a9f3c72f27cb18943a353e38c4a39b29e1c3ff092611021f3c5f307cd46461ff9190a01f1524807539b873a12d2920c0012311449605e9124890f49fc7d280ff24810f2627785d12786121c41b939b07914f863fa884aa24702f489150b380da42ca9efc625050e1a429eec3ff27b7123c8a153d980da03aa9eac4790a4e154c4198ecf10324f529ebc70706a61dea9eac3f5224f02f489353d38f763b3c40f88330f0d45fe1ff849322fd43f61ff81769afb11c487e8d7c97ef2fdc43553c7a2de154a8a4d3c711154216295914921094f463308468a79f16e42fc4a178de2285a9e6c009003604229a3c337268d4f2e07f8a24a79312dc25d84fb1dc14aee95d8776a78f3fec19553c5843634fa9e1c487071541563769054a78301040c5480d901a1fe41c753bf82e205b418553bd9e863f529ddc6e51e114ee635e8f08a76f02e475550138dca404a84ac53b2129285e0898349142d4ed62d0859f09651f7608983490fba3f9a9d9c343240509fe13f8e28a7633d6c9d7cf3520594eae29893aaa75b49fc1688fa4a75718a49cf93a9a0161d1a75cceb91a954e9e27b915b27294e9635e84b8a7470cfc4314eb19d62308a9d0c5730c9515fe2bf864a9f9f186c94f82130432376a74fc10d1d3e1fc2431c5291f9d159e2b38862a73f14bc0548138a3db47b40a2539d873612ea9cdc0ff23e5218632d8860a733028c09c513fa0f202ba023c3991d7641e449180469d933b2433584990a26145422e84e30ee944d63118531014a121409c90ef8f5e1ecc40b8885227d11a62349134966f0fd48778418948b13bc9ca45d7948a2cdc2eb8a4e948b174c2e88a448abf12442af539787364ada87ed0fd106d451e28e85151f4a0e448a3859f08754e562949072a3ef) (ReplayFast.packedGroup 6 0x1daa42c079290700340564f6f99ea02b276bc1cf1edd353e1088d329877081c72685a722d230eca3881d71a9e084c6924c3ba4d6075c61d4d579aae30f2606c03718193416693820f1a09351e76b8d469aaf355c1098d26a903520461b82091869520610a820b19f951f6a3b8c451a86082c6995477840e02caa39c2d5241151c6a38821904263482a38cd2f041634fa935cc391886083461b43cf879e3fba91fced9097148ee0888324a39314ac051926aa33b13fc24a919d228505163db8144a2f7140c37f831722b9434e2ca838d0ff71fec0b14d139a2633fc0d78be2a1773c3438f505180b2032a423c069108d1036206840f01d12e860228ba0a00f0cd491f4faf80da11d40734f4f891645ec05d87910f2a3b3c40283cf028d3a261d2847508a110761fa841c96571bec7d74b23832e230a3b2cfd50ec92c7639b90d2962709f485d4b0ba3922ec2286c34525c9107e3d787b3102e22143a387430a1a107a565c4fd0dbe0c6c8194a8581fe3dd24eeca85159627747448b2293bb27742448483100e2c2c58988351e8651cc93f900716552a164ee8467020a2c7409980df1e9e3f0441b8a849e9f04140914e8993ba2cb62338716963b27742338f43106a2a16403947093bb2a145968f4f165e2c747528b0b00da3db40af8e8913b92cbe2488716965b2a145978b1309f22cb43d487b31d9e22148288f4b13b9446e91d911a965b029429790111ef2308c07f8acb27762cb2828d47b1ee22cb27a7c4f51d4a2c2a753c0a50a6613e491c87ad1f82049407f944b26fa2f3a60bc107008d2a16591852b150a47345654a8596463f6441a8ea716263d0c5424b2b965e1b7c3728b2b1e9e2cb2542c52b165e04dc09c80ff0136028c93f8a8516160cc40368f75165641c459686470dca4cc403f8c169eeb1b7ca004f2b8a564732753d47716452cbe59789dd021a51f47538f2b164614ac7ec8833106a3b3c7a187f101a204e2795cea700da2c2ca3e8b2f13ba1af47958ea516253cae052852f021a4adc784838701fe04f480887b70f5e3cac3f88817163a02e420c83f31d513a9ea3e8b2f13ba043435e9051162614bc0529481256e3c241c380ff027a40443db88030f3e1ebc79587f1024a205c58e80b909ea10647ba8b0b07e63a9aa40d05116260294297947d164649ae81d8fd8a0a32cbc4ee947d021a1af47d28b0b09ea520409280ff1e124144591880524d5520659789dd1f2b04347ca879ca8ff14d4248843ca8fb1af4233947328e31c5c5914b2f8d7a2cbc591947128e712242419472a0a31af47d28539161601b48324b2f8d7a3c2407f905102661ea47bf815f22023e1c59791651655414635e8f0901fe02945898fa5161601b482886bd1e1203fc27c8f5b165a51ee0af8f40a8f3057c7c34f7587460ebc58584f51ee93cae3d788170f5a20149ba8b131f4a2c2c27a806d08ea3caa9bac52f014a4dd2832d065218951de29584f10aa620d4a3acf43247151ce5898fa5161551c629584f10aa620dc7e08805106a3d0c35e8137247203fc5898fa50a724bb458554679efe4ee29e8d3911e6d4f3e3989017270f0d144458ffb25c9453e052846f229d4d367a58f331845484e0fb8d26a177028c07646138c2610226e5c3452175367e6cf8dcb035a382264cc4311931465622b8674a0bb0d0c8ca501f8b3a4f3a7f2c5a726993abe0b8816d06010df62c4837c9d1302f474f443b8a720e4421d439f85820af415f84bb072e166c1cf911c84ef0a0413b489fa0ba41ca448c89f1372484c4038e8910663dfc1998fe50e521cd44e08891136244dc18689bd1d5e0dca44fc5a11eda26bca38889f020a27044d89137137a13dc376938727a2048c036901f13663a9405953d18f3e1e3443a87111ef61af44d98fa5027a26d29c3c4f91376415c9c38ccd136626dc4da806d02461e7440c93d0a03f01b403589b30f7a3a94189929318f93a26a3889c1113e26c489b89bd0dda13dc2d089b90a56407a44eced50c1e3a222d0c3330dca14ec9dd8717256e1d643ad81070b4210bc39c889c913f51c444889c0913b0e847ef864c91231f944d781110a76227c44e8f57111a22447d188071372519c27c8325137951c629d80b11ee61cd41af836313623f943ad89af0da60a5c1508e2ca8df174c14453a18db243fa909cdeb135d437e08286c721bd48462538fa509513d5604580ae9e27004400b80ca90c302fc4304e6b939a0a5c4ee4e67987203445f14e5d9cba33fa730c2131af5397e2b493a09cbb34841078c38848310cc1204da99d6e114c20445b7a82e38743ba43d58b6e16e41ea84fd0bfd36362fd85f90dfe3c4a33fcd8d0cfe397433e8e5e9b1b398473386871cd536066c09213242237726c0cd8d1b5208346c046e389fa14eca2741db83b63d5231bc6370dc548861d28475017a48820f1c03503c64c8a015c591043600aaa36c8191efe40342668762a8d70c5437f8304a8d30d2c727455f8a6a157a9f2c53127c94db6611832b01364db2a33c501063614dc19992b90db21b74a275219868614c439781430f6e3d0c7fd8f6118460cac10987469d5f0cec85e447d89da11f490c81cb9d5e072a836c4ef0dda41b2957c731068e4abaa32c1052349518e7d18806a8c314c48934f4986864b947a487eaa8bf0cd497d545d86a63962a2dc72f25c9)) (q (ReplayFast.packedGroup 6 0x2a26752849f153242c455d4a799ee644dc55f487189f251ea0f2c3a508e6195c0f290cc879f01b42e8848b1ef621c44398ec71e360f3a4dfca7514de3cfc53846d58daa2c720cdc31d0b420c747b6862d226e04340cd810d14ee04148be879d0f523f7480889099b8a2a52483c3332009193628086ff0be20c5c392431d863a2b041878ab3267a2af43768a1f281a26fa18ec30f15660c745449101137e4f5c1a18f4b0f76207c38b864d08ce051c6dd430f861e469c4df4905800a064a187c30f0a56201c41a8f431ef229e418e8a8912070c441cfc6ff1e5d0c3e40388331efe2af4187916515810c3e481831d151214ac40388351e863de453c830f06ae2af44848905120e2a5c55c924105220e7a54bc31d15120d5c383811d100e20fc3cc848d1546195432d943f155602e497f93d3152d2a8e18e8a89023a153441c885d1066206434785d1152e4bfc77e8aab07464602483c9030a56201c41a8f431ef209e418e8a8914f20c3c1ab8909120a0a0c55c839f2481240e18e8a89157a14ac40388351e863de453c87bd061a14ac3d08a97100e20dc7e088132596437435e8fa522610c76481831d137e468c5594903863a26fc088933d157a066c7f3833f15821ee432683f99f823fba18ec31d281a2aca18ec31d24a629e218ec3f9157a50345598807106e3f045d087bd063a20cc7bf84fd0dbe40cc9e343f9a81a2acc278853f0222241c48186f117ca2a5c0cc84fb1546149c74284831f8a20cc41a8e551d0647dc07f880100d2018c35e84b9070e02949ba81010832142c1fc9161104950360af8f6ca1eb186c87a53c79eae2b026ddcdbb15714de6280940ca67b3db40af89bf021a1c5c9e3933d152e41dc9bc533d89ea3f74883879f15563d0c248933ca26344c455153c781fe041453c90e38dbe3c223b4cf7f1032195c23d87688c9b04349858a9710664f1c5598e871d0a438c55c864d15454f1e54b810d20ee1c5c9bccea5157212549e38aa2a59f195c96790cc8a1f143c91552cfa59e4de4445541980021ef2a07c659219d4f1e79f8aaa917f043445f533da0222a8a620c47f188118b60af862d137d47b63b58f7f0f21467e1d28657017a467c0a04fdd89ea3f728efc3572635441605e810d220a3fba6e2cea51541051e08680bb1b8a051a8c7c923241146369ec8005285145e64dd89bd0ba226ca8abc14f0199453e4329418a2871c7c083903e9aaf02ec6ab50fd80124f3484e50e9803a002c084909ca15f428c7998f9ca07314f48ef4fd39fa651622eec6fd0bba1c927ffc2d51c993ff6088885e980b1f543cf4bf59fde2a425f6cc0517ea06b45f641df8a7637a436b8a1b0e3e3cb41c0859b00864f3426f86fd0df24f642c2905f03bd3dbe36c918e9dd315d43848eb5854a0c126e6c03521d1371676890b09b7719543359183155536262f587bc86fb14ac9e34027804e0df26abc283014a47b26a7c3532636199c8ab45e98bd2503a1cfc7071e420474182931b0672145439d839f1f2134c6009801d02424b6a696c353061134ae27e87249a4b1bec28185e30e49348e6e681bb1b7534861738197052e30ec6e24d118fe220cc262855299fb1bec98a91790eed331e1a19460992b13a4774815c9877152c99e4c3785ee48725f0c42f22a50e666f486d714360e643ac93d90c1640e25d0c4f111230444815484d9bd21b5c29d8beb1d690bae7fe82ea9097006400e813123191fd624b91428fe70d8c058478789064202326d0fd155518b60af88908b1f01c45ed44359c9a2e840c543c589e201ac1408479017e03ac3c88797103220e43c343b7893e1c5a1c6c52f229d0b1e0868a22854714ec39a862c8477130c7ff41df8c161d5a0edc3631ed907663048697215d075e30486970c9905961db80cc81df10c481f4023807a0b4c86480ac804307dc6938d25004634ac2c780211a9e33f430d8207058e30ec07781dd03ae077c5f08d211a5a076464a40ef9a620b1c2c783bd031608ec0c68003000e010401b8c370ad215b42ce8cc717c2105469681db0fe61f1c3e981651a620a8c0db8d11034e0b9c17a80ef1a450a8e7d28a2c83b700bc1c640239a4a353c67e8045040e16a40c982c71a4d00866a78cfd004600840eb8d2483b3212c3fa84348043008c6a78cfd0c36081c0108d2d03b62f0ca4540219a9e33f410380210082062c1698d26804307645f08d4f19fa081c76c8d2b078a186c663884d1aae30dc20a80210fe61f1c6c48007291239340c68d310ada34947b78165855e348c15182e705ea344402485b3036e05927b7cad30a722e82426c03d0316522469340239a9e33f430d820728e249ac01e8d271b12081c6a78cfd0c3651c4935803d1a42349ca398d310b1a07645f080231de616742d48d2d1a56213421ac027078a0e32011c2071a9e33f430d947124d600f469381d917c2331c0118d2b1dc210d4a44939c8047081c6a78cfd0c3651c4935803d1a42349ca398d310b1a008c426c7f9109a349464ac1ab038a077c6888d2d0b660f1434485da8047008c1038d4f19fa186ca38926b007a349ca398d310b1a0e341e28d2d03be34920eccd4f19fa186c103803703b251c4690926b1a4e3dbc0e38d1104b2451464a4f6f840e00dc6c4d489031507666a78cfd040e00dc30d8d8903b23dbca45cd5729130b1c692548780a6) (ReplayFast.packedGroup 6 0x1cc4277888692834a5490592b691670d5ca1f486f8e5e0e042989295256e03fc35e8f5e90871d147b0906887cf0e041c184ff09420f9a153c0bf1791069e1ab8f21023a50f20a8c151034e1bec2a584fd25b5069e0058013054e01e40a88067034e11e437d857d003215dc2b784db10de22cc39289410bf61a6410280cb034a23245fc884318052326036806b119125060a886fb10de22cc26d87250afa15dc2f886729167042c1538067034e11e418f852b25560fdc46442a782a21bec2a5850325b60a9c437c01d00264f5c3bd835502410a9e0a886fb0a96140c96d896910dd0a262818a74834f054437d870b00ce002c2c0801d00260a241aa92310a4222cc15389410a06069c03b8a75863e45720d3c503128a0e041c1857700260fb42fa88d3034e01ac5fe8c1d05d230424b4c5030702002c1c18f830bde0c7ca4383ec92831c2c0a886fb00ce0a241aa92310a4222cc4a2800b0032004c03c895300da032c05f833d17b522ce00c8013023a032c0ae42898df6152c0058577002622cc05e810d0fe21ee47e082890caa4f5c3bd8d31067613ac28181a9205601e44a9814711a64ab44b942899166043405e87f10f76217440f8941062a3a244a9850323ae45ec392897311a6171c23d8288928322cc08689451a620cfc281922112a521f639a854b0a7a212a1bdc0a320750546385837b0636019c0a8867980ce15f400c8577002602fc3308679019632d2388c0bd0e621c421bdc0670e1605441bd887c8e2311ec4a0437b801600744b4810906f611e484388351ec20e043888f9686f724a43f28845128a1ea476792a506f622ca43ec70b10fa019c385847914ea24d44b491cc82a3261c23c852b1fb2473441a89391e8604dc1c080ff02a12c2e005801d16162b2c0844c5f852e33aa585c6fb0a960e0427e84b50a2a1ddc91883531a6107860f08ce7055a334a4b8c833262125be20388ee92d7317c6c78d830416313a0a2c52707ea150405e814527aa12f43ff49698a5614c443e495b8a5e253e08692e092831efc44987bb103e195c1a3932708a11eae3d5888a92431cc43978996915f01ac60c48958a02333243ec3811bd2260a388c6bd1dbd1c2e1c0800b003a4a5495b847d8dbe04221bdc4fd1e5d054627e86df0971019e718896b08fa2504585896f0a62019c457833f1f1e25a46e2887680cf1534585896f0e5e38c44b5847d12821bc4388892107020444033887912d2440429984f9252a4adc4b892b10e160b5c168834102a23912033c4f7112a0e041bd80ff1b8a25a443e88070d7a1b1435f8833106a20dc25d84b91002204c7e0853909f61c544ad8067129d2c2e58589690a8e14dc67889711e7f4404684c735109533c6718896b161625a427b847d12820d046e29203281a22ba585c47d128238c44b58b0b248625c2585c711124223c61998d0888fb38c44b58cf112d214ac23e896f1ee625c4466c6ed161511f667889690a561c444908e3112d60e043978a4520e220d435e8f431ec23d6c611874701fe026c30d84b9097613ec29c894f12b61e8423e88cd11e23696198933099e31c444908381256e1b944b785311b8a3db40af91d9115d1c461c0800b0b02007415482a50e223cfc4b4471199e225042c08e310ade0aa46d286e91ee625c435e8e3112d613bc37692670e2136961548381001600746d28f7b8a7638ce08484ba9b4b38c44b58381256e25a490f896e99e30aa4718896b052e33c44b793630d8e36947194cf19c6225ac91188af287233c26d2ce3112d61bc41c092b712d242244b7853b096613649168cf18fca25c20f0cce719e20aac6d2419183c20642718c3811bd213f44b78e310dbe4adc25c896901fe4692797c6ff1e5d38c67bd8969070237a44b784fd1c613dee1c0800b003a3cfe08492949e5f153408e92da9c6314a449083810016007408493a5158137161c0937e880f101c7ce4dbb8a3613a262fcc5f042a083c6ef4c5f98d2082462f4bfb8a2e2fea6abc8e327a50b1e27b82c698b74ebc099423384663ffa5f0c53b096518c631d863097970104169818a9763140438e4b1d9cb610546414ac1900e04148a04abd86e20de40a7935695730774a0d4ab381a632f2555c48d23912a8e0698bca952f3194625820918b52a2607f91ce95031cc485e8f81176121364268a75870237a2536c8351e86308a426c4fd109926fe2788fda9213415470d81b51ba523067188cee8c5b07ac8e081f2873306a476643259b9e4ce471a413d827a1e7c091419b83360c747b6862d0b4213e41928a6b021a04141cc8a8709ee40b43ce879f1d9e3d0c0a0901115023ed453f4399937e0e62192c5a112120c941cc8a7524462ada192c7170b42044c23384f920ae333424c832514da29bc97e8a70864b14dc38b811320ae13e46668499137e0c9446049bf89f2333482b85a114361b5c0ef8fa126820da48ff49098b421c5c33d89090733168429b87170a8e286c6f486d703be010c1b4839917c21d62484c11309f226fc48484951f6a488c460ca95154204144608fee9213044c9118aa9220a3cfc48443258226041419287b90f5a05048088a9a937f19ec0898a77071229b47528495137d29e62428d568c5b18b47b6419b863a066c7b98a7910e2270438b810d01761fc43dc87bb1f821e5c96587bd06262a24059912f1549))) (q (q (ReplayFast.packedGroup 6 0x86462545938b261fda46ac91111aa3682488cd231aed23560d681b11c19063629e8338831706340c5856b23e122ae96288aa915b164483a441d88de1072455c159025e07f2443c8871bae0984650488784b60964660487d843221f412d8259185921f662b8261184921be6e08e2704e232ba42fca3114521e2c51b481d855635123b4c11d26a919fe0be85fa8cf327740cb8a608bf3345c69c825b1ab116066b18d2f04c63472266c117053e352211dc297067e044c89392030a0e08ea260c53927fd128e26c908a81d3028c07442d1a52a0b4495b41e5903a22340f242d989660b6425a447da6c638ca23bc381001600740849363097111a67328e8b23f1113e2768469103225c2225c28f27f50f9e2ea9034861f0e04005801d09fa14e4259847d054f14e494e4151869626fa09dc0a526ed019e2958479017a13047808d10809b019c0a8804d054e04ec4c4830f116e0f9c4bd84772872265432b87311d0e20cc40c8f7f28da113c3b48f570ec6258405c833b128e133429e811d0896057428291cd23921484498890106661b943af430f854e0544026813b1312019c1f3897b0a5611dc8439047106626547678f73061d0f9e5fe82a682770a9c026815100ce04ec1f3899522223b3c41984a30a1f2ff44bd44a389e23f64988846723a225821f3c13f10fa143c45a896112f614948f1413b809a054445b804d02a20a9ca1c89950e62019c2a0800b0afa160400e85770ade128c4a3835107ce241c2888f8d02123a342908105200e240495492a112c20fd4297813b01521ea45d187ee87cf0d440af897b0a5611e48e491cd12020f9c49844a382a2013403382a7287226543f289310946057c4bd852b08f2420446a83190cf1128e3f2893106821bdc08887311b96222c4468ffb1f964b9442f890111aa0a3c18c92b4861f3f9c4a342a782a201344c98067054e21bc4bd42a78e5e0e042788807106a221c4558960809b019c02684ef0a560c3c23b8553106620d47bf8f4309420a9c7bc852b070204dc07f853b116a12ec3728938854f019c02682a7061e14ac27784770aa620d47b0854f02a215f42bb856f0946192448893e727ee48ac477891f066222b41458673094e17e433f4911894614ac27784770aa620d47a18cb4894714ac27784770aa620d47a184a3026e14e422d8c02894714e439784a2916b152c4b744a18e62436a187c2a700ce013418788b5122250e4250899092230a9c033804d131a1cbc48888ab12bd244627783812622221c41a48ab8a72128e40384a310690c3e29584ef07020e148239123132220cc41a8ecf1e863d847f389dd1ee626343978c23110e1d1c04d88ab12bd0136026830e81931ea476790ea809b0a9c026886f17fa2632026c0c910de019c27b8381256e2ff435e89971242195c02640c990de019c1c0800b003a006400991010a1e22ec94a92b702120b5c06491ea91a74a5495b88cb81fe212e35e8c108a1f14dc2a38f3e861f0a9c4b9815100ce0c3c42589870e621bb486d888d17f2204c27b8be90e290c3e03382a7061e0e041c289830a72143c44187b118463d6c04d80ff08b210f2287c5310e5e0a9c3a289690d7a4842251c53107020e147a18f61027243d43a3430f8afa25cc2b7895d07ea11b4297830f130e212c4c186490c462f1c287430f8a821cc496742a7854e0c3c033838100160e1400c80130946257446580ad0c82234c4c1853d27da0cd43ac807912a601b4372800b003a0424494810517bd234e465809b070a308c3d7843b0f2e254c05f8fae91970e040058385002614e421e92bd093a190403c895311f201b40518bd289470c3c15380670016006420580a508de02bc25188cb17f2260a465c46f014a14bc1fa85410e5e308c87887a90f5a186c314936b0fde3f0447c865509960a3c35192cb0be6234a251c00b002601e4251895300da2f42425c54b28721cd429d884a894314ac25048ad8a5620d47a18f791ec20e042be801912ca247c397907118463d6c35e8747013603fc25c861b09f625343d088cb000222b41008fcf11dd22b6198938a910f3d847a1852b0e5e308c89c8747082a2f1226ac30d06e10c3e03388870a5613bc23c8553106a3d0c4198ecf070247248e690eb09aa0c3c8388f1d1eb61af407f84b90976136428a853912ce48c445644d58a761352187c997117624d4187835506620a3c64283e911b642044a544d5983a13546699439122224e4673c6e51b21334e68488bc92df50e468448ab8a7244aa443c52b00ce128623c888687cf0c34a2f42a787ce002c0098079076e006405784a100ce25bc7b6815f019222ac03680a5054d25be456894d02be4d4a250c13f07ce0edc2508019003a04c42a38381070a0e0c00984f9252a4adc29990e917fa0b4416b92b106e20d4c090876e89433db41db800b003202bc1c0857d0ade0a3c148836b0402063c086929517fa03fc3288149068625ba1f4c30d25f10f9e1c0800b0706004c27f83e709420fa25fcc00b09f60e045fc4cb5a472259260ec38100162fe600e853b17f212d2608c5311eb61ecc4428f9697f32fe42594c03879225625fec3810016007494a92b717f31b94084450f8e5e15041fa850e97b701b482c4a759bf6386c1068e6c92d314c43978381070a1d1c30d8edc87d301dc1f4443b893a190421d48878dda) (ReplayFast.packedGroup 6 0x115624a84551b76042c1d68fdd16ad11465b08ec9092a44045b68b3b09fe27da223c51509f2046c39a873b1afe05149da856900ce1db432a801f0e52152c223814b09620e8c1dd910108a10eee27c851d0a2a3a9422190790212003c07983ba88a305dc4fb43a38a5e2f143d48f7882ef0434780937b0f5214147bc414b8ad2145404084b3001e03cc1cb83ba828b145439a883b08ee1db439d86e91f5a02042de80f31b75046e38b84f9003e1dc439d87350e5214546ae8bb10db644040a581450236127c7c8896312b622e20a5c4950cda124487e411b8e6a007c28a8d5d2202052c223811a829704144c58a0b08c208ec4ee4145820a27fc4b6823b08c22c8208dc5151aba3db488087170ee21cf433990030af21d2c1b68369017e0a0c654406780de119c033811b0e2e1cd423d8b8c8237019c037873b0e6a2cb45c6898312fe2dec33684670a2a122c2428b4d16ce289c8a340c392fe260c082810d04763d2c59387b908c23f041d68b9080cf119c03787350cd6019c38b8b7a80cf11d4233806f165a11bc5f4873b0e6a147428a897f16ce019c5a6406f9bd6007a033d1c31f21007e39a85210a9601bc03389d122022bdc00f8707023a057405c811b0caa030c56d814515de11e47ec8833103211441d18efc828b1cd4037806713a2007c290910115ee04740ae811b01862b6c38392fe8187195405c8735126624d428a806d17e61224419883f239220643cc831d1d12030c0738aef15ca026c5d184570c8a41fa08dd3d7003f1cd48808af70a561cec28a8acf0222007c98a811b07ee3f0456d88371d0a421c572847927ba2bba08dcb01245214b40bb8ada803f1cd4567833d0e6a14848808af70a5624cc49a851d0e5205140ae8e9309b6139408d814b1fb220cc41a87e31e860cac09b8139247207d407f809b15ca026448f801e8297119c23c845f15dd051639a910115ee14ac354876d029605143e8836b1c89253e6ab8bf28fa31cd48808af70a561db4354814b028a1f441b84145959e04440008d9d07ee28d456d90810a0611e40a247d18e6a440457b852b0d520da472746a98e6a1484567811122022bdc499893502b231546aa8d1907ee353456d80011b3a0d9c51a85e31a7606d46b045df89c61dea033c73500ce2b6c2ef8af70a56122442945df8e6a019c56d85df220a2bba2efc73500ce2b6c7648afd09ff0d0c0a34277868629e2033c7350e5214540338ea509fe2b942ae852f129e1254577417781fe13ec78740678e6a2bdc295806f0a3a3d2c767883304ee19540338aef02ee2bf4246885284ef4c542ef4145a0de2bba037c735126624d428a833b06aa2744037835b06be3d2c3db8ecf1e8620cc91c8ae5028a2b6c64b8d2504ed177e4168b00828b2fcc57b91e5028e2bf2037c73500de2bf41aa89d10ee20cec7a580bb142e3b3c419814515b62fcc57b8ec915de033423a8da11975051639a8933126a1cec39e851d0e5214547ef87f50bbe2bdc57786a9028a1274572406f8e6a0d544e88353159e1dc419d8933126a3d2c53c87bb1d9e2b943e8883300de28d4000814715b634947528277960220b457b406f817609dc32d8aef27ba2b6c2ea806f1e9d285e39a833b0e520d544e88f4b0f6e3fec972831d1d9e20cc3dc8fcb06a62b3c49989350a2a0d941b0828b146a285c5808ec11a4a2bdc5f98ada9b43127c7648ae5071a2bba6c8c6fb0a02446467ec5990e49053637d873b0e7a14542a593cd09fa357479686db0b0a1c942dc8cfd029a45d26c2c2971479360e7ad91d528b135fe27c8f0e9aef46f47b84d5d803a002c1c0810925392ec625b84b317620e042cd93cd19f9356662a8dd28e8b14c439485151e863d8409b90610e89351677685a7283934e69a1830a9a5709541308ded189a32ca691cdbd04e2386268ec2ed26353456121920f0639344e14b8e2c82f716440bd862a845f08bc4144d11840e3872684c5bf034a33c6006867699d707b446a87bc99a74f842ed4cc18b1606c42d985da996b385c63382131bb931867e7929f041637ba628cfcf1c1d311e62382150432082c6c24c47988e31441048c60988f083410b8c46995f3b847f284b29943004c00c80c68ee7138c3b9845c87170e2c29493e8952f2a5c6508d8b041635fa650c215041e376a62bd4811cb903a614380e89897022422b9050988305b4a154c3589063c720b1c03102c514b627b91f8883b14b420e4c2d89ea441a3c3c5270f0d309601890d28b6f13e4a2545958e0e16da1c7c595071d2ec637d8bb083d307a4a214c038a56509a516c38514592fb67dd804c957300dc55c423f847e357204bc0972701183629c860c97d336fc0264bdfa5460132025c37f00952f4e1c093f489e713cc85942ef82220bba5e8c28b25ed2f1e23d9124978b15049b54073800601ca5d1d15f27ad2b0629c939c945b4ff402649bf8a664df24c6c2d3008204221c7c031071d26267dc8e8892e346fc7f34669a3f606a402e88648bcb1bf42f28d2a872b12747be4393a7ba19a41ff8eab0a7a18f481c8441072a0e4c8a2905f200d1f6e29587da92df120c79d4969806645124b3cfff247d058e2ca925f02c525862c88e7e81f70b0407d8ed292bf085c10c8c34929b2b0454e49319a2634540d98bec924328ac6208a2c923f14e49cd4911894a4acc25447f79b46)) (q (ReplayFast.packedGroup 6 0xe47c88fad0ef60d7c31681a10b8a24c434e8920889f1cec394851510ee050c07f87b709763d0c7fd81390656026c0fa824702d64f247768f910bc2504221dc28f0a6210ec227458f9386354c1af833d1171113e31d83430e52145443b814301fe1edc25d8f431ff616a409c832b0136514a21dc5690e761cd4978859925d6068c46a8a29133628cc7c78a308297030c060873506720a3c00f873b0e7a1ca428a854b1e1e03fc5138205084211443b6866b02961af49788f5b08761eb44e189cf1f8214b2210c5150e6a1cec787883b0e7a148428e854b1fea1ba47c88fad010212cc3bd800701e61dbc2dc83b128220e82061c73506720a3c39d80c10542007c39485150df61b6c6ae84fd0842030c00d816b02de020435e88a3087714c41a181430f6e3d0c7b081390e92026c30d82468187179c0614421998e1bec39d84210e4a179c2f88899114d108639d851506b602ac98a8f911162494c45340c39f2244b41ad931481831cd428a870706a603049df8eaf09b60c5441d40c1a7ae147449a87070e761cd428a8f910182136c22a80c31e1d0ece70d8cbd04b2374a061d3d70e76147449a8f910e0e030426d8455023219ac39a85150a96052c084810b25e200d406182910841030e9eb873b0a3a24d47c887070182136c22a866b0232042401d80c30a2a042c2a5814b0b4a1cd4978873d144e08149da80ff023e199c1a9801f034a4c7446983b308760a3c34d836d06ce05244dc89b5125e1ef221dd3d70cd6030439d851d126a3e4438384db08aa03fc28a810b0232042401a854b0296169401d8353023e199c0d2801f0e7a289c102873525e2234c1d9872926ce155c68c899b203a26921d9c343003e14c443b41778006439a060c51d126a208c21d80c1198e007a060c82327ae199c1a987070e761cd428a854b01820ecc27d8f0f26860c1418580010349030641193d70cd6199c00f83530e0e1cec39a85150a96288c1a987070e7a030414a83431fa63d2a060c305061600045ee81a523ea003410280c110c63ae41b4891d02ed03065748ad514620d0c060858e88774f5c33586670caa0d4c00f85310e761cd428a843b1392113c4e58fdf138a02fc744881b200235fa227c9cf0a6214548388a450d7a20d45778f4309f604dc4e280ff089e12ec5e989c690474f5c39d8f910e0e2ec221dc01f08764f5c33383530e0e1ca480e8822944713e46bf914f1a71208e3638531020a13dc422905914461eb426887d710261c4c15b82b5037a0a54182830b062606944d2805f1d8510ee9eb866b0caa007c28a89fd08763f7c4f580bf108a208c7444cfd820a472a21dc7350e7a0d4c9eb866b19fa34644fe851d14063cac238846b13d610ec4fa4d19867226f40ff918b03ee26a413d8ddc99fb27f414780cd067226f40ff80bf03ee329a175c33d032e0baa44ccd211131325e2468c96839712040e5922a9977510412a8d70992f14c48438745106913b635e84ed1f3132567f28d4497c70a8471e4bb18a2a1b6a59dc19f06112cb62808297020a21146c187ad06761f5c5d886bd1d1d2bbe3a29254944f00148644a17a5e24cfa4c5c7b3110a40224b6c5312472188c05290ee92b721143d68fc11026437a36dc4fd0db517e61b085f8926b0e0c0268ca10cd611922fccc3b0bf11b6e08586db0e3924ce9f485528bc70d4c18a8eaf0e161d2a1eac6fb0a2a152c58584fd1e5a12dc259871d01020c7c2f1810b01e60f542fd48bb8d12384245cce4f06d239621d1c3530e0e0e8c9eb47d1a7ae19ac354c3530e0e148408e83a302ba50b475041578a4214540ab811709b602022cdc355022e48cc0404455862a33f47a34451a76a042c3514447867a3522085c59b0b3212ca037c33f1661007e037801e80cf494c4f0401f888e007c08280670e6a042c502823b164e0d4c98a84511721053603f8be282173db403393d7088e007c082810b262a0d8c1af814d19ed042e9eb81050e6a1ca422a84f70d521dec3e8810d205a1e7476787f10172446c0a0810a8fa313dc082873d0e6a22e445d89e11fea0a5c8f0879f1e861f5491c82b513ee1af49cb46a98e7a0d8c1b2835f09cb391c6958e0688ab0414507823b1661114627b93b2888f440400f80671bd60d5439a9315172225fc4c181050e7a147428a93d70ef646a459384d9276a14b43cf8f431ef204cc601809b0736110a1ddc33d1f550e8e08e830b02ba0c1418982ec82ef498471a411b8a42145427e8f2d0e4a16d450e410b970a2c8491a89fe80cf01bc39a811b12fe260c00f87710e76019c23082a1164e0a5c19e8d491c5e0da471b40c38eda1cec39a851d0a2a152c7878145276a052c258844280cf046c39a806f1722007c082876d0ee21484394854b00ce2dec3358b8d018628140bb83a3021604741d68b270f3a0a5c19e93208747148497f8c9482ef136c27d815d169a02e403690232161019e08d873500de007c03381050ee219542908729074605dc5b38a050776136c27d815d169a02e40368e892042048a1ddc76d0ee2195439d87350a3a14542a58f0f028a4ed41cd8443013641e409981090f5203cc749881909d202e485c411b8eda007c39d87350a2a152c27c8717023635fc0a28569276a111c2288fb507360eea228c1050eda1cd4228852f1ef21eb47e08455170a13dc816910113fd) (ReplayFast.packedGroup 6 0x2d2c8588b8a829b519408285311ef2262c1f8414b8182007c28a854b029a0d54880814b0df64c546ae8461023613f4000921d15de2b24518833d1ba9052e0a682eb22020d5400f85310e76148428a814b15ea0e2c26d84fb02ba2b5405c8389091601b48588ac90f261e541d18f61100a3f049a190c51f2d0e2e8808af50e761cd429085151e1e1d1407f93430f3e14b41d18ac88297145439a814b029a0bac00f83550a621cec39e85210e52145464b848d09b613ac27d896d0aa60e2c0ae8835106e20fc30e862101723d0c7b088051f821e6409b81391f2e027407f8101077242c456c43b98d7a12ec35f92ed1236245c5698283073603ac2c285ad108d0bae8808039003e14c428a8af3100e20d441b8f431ec220147e081371f2e03fc57784fb15ae089e24492ec829b030401c814d044e0ee44e642278a2a1ca439a873b003e00e4060814d06a61dc4175822687730a0c6a1835f1c350bae00f8039067614c40a187b71ec23e5c35e83d4844f0cec29882eb0676050c3db8ffb06560cec65d822702c10bae6ce89cd05061b34703414d829a0562113cd7f01fe21da0a6c22701820d0c01c801f0a621cec39a8515139a0a0c1758313062a266c035905901fe35fc787816109f60532175c03922da2732113c227067a0d0c4e14227844e00047274227803e14c422781599172359a060c73b0e6a030419c836b06ce0d74111828b08420a8475c40c18182046619d836504f25102060c73b02320564060822707720db421082ea889f0d0c19e899d19fa270a210c73b0e0e4c749eb85bf034a003c08f8eb487731cec1b98d551a8e349c15082f504c6345a060c0c11ab507be29893911ee10306060873d06da1084112816107721cec39a85151afe4d0c0f743b98a020ee2210c159018205841b681190e761cf439a85150e2e156c1dc8d7f144e08141258c951dda4ada1dcc54b0df61d2c2f18d3082b3046401c82928233056408c80c1003e1cec39a836d02c2234c1c085a50e961ba208cc73d051607fc39d811905d70a840f74119818205641b681612232145438382eb060a136c08c808085d71cec39a8515268635fa0acc1590626354a0acc73d051607fc39d82a11a8d030606083550e761cf429085150a960bac37d93151aba118408d82a106da05646268d4685d70304175910106aa00e400f85310e761cf439a85210a3a14541b69233022e20f40ac81571e1e0a946ce8321189a1af497884b10dd2042414593b50076130471c8149163a2532175c0c11c9107be72c891d1c79030639a833906d6088c1aa873b022e0a9475c403983de0ee417580390fa203048808355003e04141f8925309e23cac4a383b1186a11e458a8db7163d0fc66af8b25067a360a0f7c3b9003e00e41aa91010fa21ca480e81050d8e21143d687d7056e05cc298905900c213dca0982eb01821cd428a814b076215a4210832100da0a442f08b09072e13ec0f783f107d9108680e86c70a623d6c3d687d710263f0427b852d075a0adc2688cfd02e61c4c51e85c705224baa1dcc2eb00721f44060910106aa007c1dc842101fe3d6c3d68f431f8220d42278a450a5a2b22227caf509e23f6461a847915c636dc57644219b3a1cec150873d0e6a148428a8f0f09b605746268df31c6a0c8c72743b9818200e41aa87350a2a052c1d8c73b0e7a3e448d442eb8e7600e43e882a101820d5439a85150ae205ac9e686e905d636748d9891285d733540f083690b35030601c910106aa007c39d8729262a1f4433582a101820bac9e688450f523d0c3f188350762250c49f84f11e564c44238893d24fe24ea1d8c10502de05b414b8fab19b2098c66e42eb8a2a1bec01c8355262a1cec335804d05d5030601c8355262a19ac02686fb0e76145406082eb8db63e42061d14500061e12060c03906aa4c5433387d10e6a05b40b58913067a030419c828f0186230c18f85f125d5030e19e8d9706d2367a060c16d24822c8c6e84039803e1cec28e8515018200e406186fb126a1b6c27e82eb246e0ee445183b087730d0c7ce87450f6d0ec62f38f91225a4c5418f83630bf10bae28a80c300721cec06082a1003e1ca466383b1052e2cb49298d13063e0bac4d243b189fa145437d86db0a3a24d439d82a10e6a229c2f38f911f5a2cac8969315063e0d844ce8c95187617142ab83b107723c4220ec4c52615030e01c873b01820a8400f87350a2a030c7ef8ec91afe1c5c24f842101fe289c50b80b31eb63af43d487ad1d9e3f0420e9237089e270c29689ce889f3f9c9fc87f0883b3d6c3d788170f5a3f04227841d052e14b463989bc883b26c44ec841d13ad113e7ad87a91d9e0b1c08681412849030e01c80c1003e1cec39a80c30876331c227810505420a5c9298d1319d226e45018321144e1b1c1488ebd1c761ba4978859f1b0110ee6ce8e4881870a3c01c80c1018636741b887710e7a1392061c0c10876007a01cc0c1003e1cd419c80c30072108421dccc70876113e4ef921f13b510ee394829724a6044450186f12845108628a873502960a3c39d8fdf09f235fc38b849f0842289c50b913f26d100e628a8735018600e40a5c01d00160e0423e4039818603046ce873506720a3c00f85310e7614540a584d709b213ec27c858f08761ba41a18877089e03fc887823d0c8212ec1d080030012))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23543b4833500452466199833506d21da446f89190e8a008c157491986660cd41b4876911be0dac48c811b123524661b4836b055e1d440828918855f337c6f882af1bc9246e46f88d49233338466d8219185d245e3b4836b06d20ccc671820d19de1e3c61849119c1208341058c76920b3bcc2b6934291bf07fc0fe856b120923566308c509187463c2594811866a0ccc1e983691022230c13e88d491870f4c1998345118523561b5835f1c4122c637f8ef1061120463a088108ed30f4c1b4833506661d0445887691023066c53d8a7303be201c4088a7691a308241068db4919f082410a8c62908f211c6ca46938c121a4c785444f889e233c10d8e60919f31241088c5891870d0c1c989d28fb71f6c6c748c18c7a02ca45ccad107264852458c36b06d20d7c4588df31172094470846b98d72416a458c369066a0ccc0fe81ff002a15ec1528a271145229e10b88c0914750dc6d3489b8a564e6244cc751221d225e10b8c7a90f30dac1b48e1090d3362c67182ab1c050e4e49b893902be2be48e4846708f21234241848915e22bfc573839315b9218e35e91b690bf411c4cd48479bc6083c6384827843631c2411d17d0f511aa63548c688fb7387c1088dde8fa3023478f47ab98a636541058d868ed30dac1b483351b4e38445df82090ed237cc3cac7550e9e22723b8c03502111dbe00a800701591db67298cf30562369a3b4ce51042e369a3afc75f1b5e08246fe475f841a49923a2c5a722d11cee76a872d816e07f2394c34511711c4e150829f0af6496a367cce119b6085c66846c7820a13dc62d46bb84f2038c06b8c2a8d53321c10b8c4e8d2309e47628217042a324224dc7170a6613e42a38ebb00f2126c9c183db252a289c9ec92248c0b35bc1b58e288947128c7a045f9821a13c43ed45ed84ee294a2f3c06d133d088e11183311ab5178e24691871d0d17862468e751d0d0fb618085bf07d9171624686908447088c1ae8d5a8b33148428b92568b1714f43af442191061ec409943ed8346069438385ec860716641f642238b160a2c13c8373066a088c2e283030b5a108482e86cc8843108484743038bc228fc1818117053e3ae22f0c373067a1b322e2c58b0516359c2c7859b0dfe16b482e84210eed16b608b811d02b61da47748bdc8b530d3c53345a580364c7a2cdc345067a290a2c7c6fb00361dda2c5c3671ab51396154800100fd130629c84fd096511f62c68eea82271eac7ab408582262694042899c85c314a491584812279021692984f1133602144d48acb206e26b2042c1110a521cbc44b889b0de229148388833106a20dc35f86c510f21f643f18f431ec2204c7e081010206308c3a392c9216e0cf419582f3010a181c024411388fa0b842608a5b0a620cfc089887685333feca2c411391a2233c3788531067e1cbc08989710d7e1b1496088690f3a1ea443d87471fce1edc3dc8ffb1f96516419582990c0e42dc964810318460bcc0428049809216cc84944c188fa0b84294833f022642bc7f380ff0f6e3b3c7a18f61106604e452285290e5e3dc48398eff0e8e1af427584131f4e294223ec2e1147a4e9c51f42e185c228f47c48a430df611f4514801b0eee0ceca30447d9f122b2c52142e1867e0b849d1847c85c30cfc397811309823f9c7b290af0f6e217c07f8ffb0636516414a84fd0dbe0b7c170833112cd130684c8a5e88fb51845658a3086071c34181847d09810c0e18184f90a6628a403a899a8607162c18182c713390c0e29886f109ee0c0a260c4c1146111f623e84e5243e162e4d59223148113964cd8a351f1e28a2260ca3d14ba49744d2447d935228cc51f8f6714c911c639686050e8d11862808fb4889f311c6c98de1041e31ba216cfc105de03fc29643f19b0a28c21eac35d01610f4e1af80b0877751c493543b98a62427a1d1d2b71f8e3c221c5c3691a8508f6028845704790bae33e91fc848f19f4413423d8126032a0abc58b037a39fa0a6c6cf0d75052e2528911085a108c98c41458042310c697820f1a15048629c907e8237168c11e8ef281831b9c25b40398a3a14546cd401fa8c6220a00dc73b0e6a145406093cd00361c1c1a993bf1d5e136c18a8f0e803703049e6816f02d600e400f85310e52046c4958913067a006c4928863100e228c419883506aa1f8c7a18f6128b604e47cb874711be026c35e861b02ae091c1b5824a8037006c008873b0e6a14542a591011146048427c87171afe4a5437d814709d20f4c48c411b81824f3400f946502e214540828c5f02d605c44a184f92866335c05594368183052c00f94650a2a05340608d5d08c1030600f814b0a6203048de90088183147400f814b029a331c1a987070236030401c85310e761cf439a8515140613e438b8d7f27ae400c0a28cfd0ad2042c4d4867306263ed47548ee5142e432c0f9414d8236052c00f85310e5205347bc87a907161f8c36383bb05d50e2e08285310f5a1ecc3eb88851d1e4024175ccc713bd05360a58039003e14c41ea86bd1ef21ecc9c9411b829600e400f85310a2a152c1aa910105d651940a686fb262a357408d83d5063e1af41c58cfd14790e2e0828297056a1f5c8a542eb820a44041aa85310a421c1c1d1811d23be0a54750815d0d5200747bc80b925fe11843d687af0fae1e5c1c5946505d50e2e36382b485d7) (ReplayFast.packedGroup 6 0x132311c3970971120631184808e731ce450d86d709fa02049e680f320be3efc2dc871c9abb07dc55a48cba4fe232c7d24d5781fe355635e94009a9b2e546bb8af89a33182c3254783a5ca47549cf478181460c7232fc5171f91134e7ab8a2887f711d41d290b51d1211341fd865e851b0a3468c43ab8932307a18bc317222904563c08783022a0eac269405b8dee016a6a4c7e513b932be65793989a5f0cdc94b45c19e9609dc3dd8b75103e34ba248c491213513a627485c128a934be2058fb51d4a2e245698d2f23062d626a3c7e515ed191670e82bd089d18d619b92588b9b3d0c7fd85cc8c4f191431a45eb8c4e18945b8430b8ad217ac97542b985720c2a6a2c70706ae4a6a69fcca91f523772691cd23195134ee0198cf5015d34e6122936504911b3e0fb86ce9a633d8c9ca4d2f88ce11ec74e8b608b9b3d842e64d2b9e863fec7b08d2a810b021452e448189021a32695c17d0b9b5164a2b8f5a80cb17340324d298cc211bc96990ce9a4f02fc7444cb581fe32d2405c79d0f3e3dfc7a18fd521b5079624581e5100a0f9e27b806d202901c61f380711dde202a692c1bf2079348638183049a3317c40be92ea9a2f09f462c42998532222a683c823184533fe1a48a7881cf1eec3cb80e699df029461191350f52413c4ee4ce9851e169419883e899c70d8c72c496f814a25ba253d2ef094d1b761a886dc99c322448c98ffc99bf02bc00180330c5933760b08d5a99b71af41714cd98f52335e3f1850c9313372c33080bf1311216e7e8885b219d33560828fdc99a316d43924cbb814631123a5c2df049203fc81444d586a213521d8c3b1257515e64318c10802314043a586fb1b2200442bc816d001205ac39285fb00f207aa65ac133195f409c0764c979c3632561b28e58990f1f8c6244c7b8e5e14c463bd3e520164e62639c31b0b1d31be39893871ed531a62e88861874a0a0c4304c61861a169262fc35117c30d1472c49338a521cbc499483d97c220f262ec37b1489316e06e8be6902307dc4084c5380da35f22e9c5d322d5314614792b4989f14f419a86472605312619e92e486eb0a3c19a83748cbf197c23e4c47803635a261fc2111c5130ee232804c98733d0c7b081390e8e026c9864c33a2de20b2618c49d26e530be2e3927d0ec5301696584d11c092f862908f208bd312742f4444b8662112a36ec333061a1b6477886dc977f320ca238ee297771bc49734bb188620932596c34b1cb11b7618686ff2082466c36c92b90e3e0dc418485030dba3b5a595c4892391241e23c91c8825b0c5408e83510dfe0c24a358f8d025a056c48383771da642ea591c0a304fa31c258ec287014631ba577c72f26d92ba6748919307592b660518c828ff72b643fd42ff849a090c9da932e85fb0bf417f914e95b33b8416c492392464422285d10b0a1644321f3c4f500e20f9a569c6590cb62e223fdc923195e46649e445838ae2160c1d1438f8ff60e3a511d29513bf10c438b41bd983236b40de8e688427320c73682131bf5227e278889e9317262c71a493f927e1ef24c5cda7055a394a4b8ccbd04a637e41308ca69243386c4908dfa92db25b46f18cb104ca370a4b6ccbd12cf094c6fd493f9b4e24fc9228e11035a373a4a6c7bd1b4e24fe8aa8c12927b0e0c1c2845d009924ee04682031d7a1d7249bd33313b60d0450349319262117249ac31f222924c63298ed508bd24be18d91ac8e6f1a9c2da86aa8da714ec39b86d30eb51b863708baf1b0124ae1a18345140d24861058c82923b14746e4905e841b32d4106891d0416320248ecdf7041b08641068c5c816b005400380b4923729cc53d9047135d24667d8910e9223378c10b8e00920b361c4688d9484770d1419e8b2883ff041411d400d83fa07fc00680150ae615ec0d282a506011f6e04692828ebf1d7c3ed485fa6563e9a3f3c02110221f9c69f4811804234ba3f3c2091a151cee42f8a3687a7008c19a833303ee0f4c1ea873b1a661d54482473b83ee0f4c01187350a960cd439d8d3287a707dc1e98023066a0ccc3f3881106ba34a441488df175e358c683821b187d2046011833506662044414890591be22e65d7887190e2257c6858215188521c667f93c5187120460fb80231a651f9e1a1834513a50f4e1e9835b0ed3008c6a943d380460cd43b488ab07a51da6199887128722be4275c52b06f6201a1e9c1f707a5113e623844e82ab07f4962809502a90fe637693ce87a70d1469443bf80460dda1c9c03724f2482438f402380460b9c19a83330ed242340b983d306d20d7c6f4894110ae13ac27d83f90fce2c0c57c8add14f61bc429f8111072622e44e98bbb1c963f9c2fc87b9077e134a3f3c297020a478460282b287f30ccc19a876900460dac1b4835f0fca215c27d908d128237a4408873106821e2c56a811112220cac1fc87e690af14ec846918f17c120463f28a77248629ca011c33506661da4846836906be1d0440880230336215c9058ef3120a2f8483d932b14fa2a0c2448f2a90af0cd43a08023033620441998769211a0dac1b488571506384448b81051e561d140708c3290af0cd41998769211a0da41af853b122e12d442b932a8047204419a83330ed242340118857120a245e29d84ba80472464011836b06d2041448b820b19c5008e199833506d21da446f836b0236)) (q (ReplayFast.packedGroup 6 0x1ac1f84035879e0adc1b4831f06b648bc08b8fa1131a04246a58035271e0fc215bc3cf020a0adc70883ef05061c8a1f7c84b22290ade67982b702ee406c1f8806b18250f3e13c83c307160f361b58d52878739241d2c36d1ab50ade6798fa11c69048e298810502462e3c89a8b691a9a3d6c46586bd0f5a2d3c26088051f8213d4036848b218504f68608fdc8247353435e893519f9048609d8105024204f418e8b9112fa26045ca8b8d09ee1bb41e782b718062d9c052848502661eb43d788131f8247cc40b916723a614b409185c90b9e1b0452e8b2700d20a2c18988bb07850ade5a684f7063a04142058fa50722066435e8b2722ce21ac4398f430faa3c6c09982b723a6048c52e816301ba0a2c1898e0a827b256c5c5913516ca232c4ad8531020a2f6c5a54121820a048418e8b91172a0a3c376813d169a13ec1d28b67014a04cc3d487ad10323f048f983ad0246171c267806107de2dec05f844c874b3e941c88641093a121c35e843f21ba026c5fb413d8dda13dc4c0897d020a01b4091879d0f3e1e8c3c68f7f1e863b1c43a8fd50266459c38a87630136028405286c10d92171c2e5865516ce14e432093c30d4a2dec23383a50cba20341e54121820a14c44ad8ab117260a3c395812111962d9405281330f521eb43d98f7f1f8222143a3861b027a2de424b86a70d5619542f9876314b6134426191da827b041405281330f5211bc330946c8243256c0828b4b00da048409e8b648243256c5a5872b0a862ac4147897912ea14c433d81050c8204845bc8f5b18221ea43d687b30d8620647e088851fba1d1c26584d107f61fbc2248cfa824314e403684f509260484751809b070e04cc3d487ad1efe20147e08fdd099e134461783cc82770fd4a3c813b13a2274c3958501091e273489a89c71d4a118474e89c51392119c27a806d0a16270c37f8315236e1c9435e85c7105e202481a448fa0ee2714036876482770fd4a3c813b1426041428085791416123c75289f7014a121409987a90b2627fc24a83af1d5a2b0c64645939032121432b924a891f15e45058a13020a27b4247806d08c230844ff4579912a41dc247c9f7014a376c4f6413b87ea51e409d848f0af214cc9c18ea5020a36d489a89f11bba304443189d68af304142c984610af21f9467789d68b2704143f28c110d7a46dc4ee89d51bae2762247c7170932225408285790fca276459b89d68277041409d8a0d226a27e475289ef09ea3044a0986bd236e278a09dc533112a3f7c4fc89ef0b6e164c09d43f5a81a0fd44e889d3139e1bb4395853109ee14cc27c8ddf1fbe273489a89c71f4a0e4493f86bd01fe0ee4421888b0b8e43b424789c89bbf13e44e789c500da1d944e6913503ca271c7da89c88ecb13e46668de1138d0fd6a0681051bbe283c50986ed0a661d946f28fdf14163a949c189f707ea27fa6f2c4f913da0f3c03687a5141626ac1898ccd0b6e304a3b2ca0f09f214cc376810513c248ec1a587649bbf5034299895b1422377c7ef8a09226a3a944fa4ddf89f227ac0368de51412375c6ef4de589f233344fa8de18b6e164c8264ddfa26a27f47da89f488e711cc285c4f50dee142a6eec6f70cae33ea6edc5b70b264dda6ebc1050cae33ec2688fe31fb933ee39587631fc2222a285c657074a142a610c6570cea33ec6e68c209bab3d5c91d888c8ecb1eb444687649b9f1f944ed481b90362ad26cbcb931b2e2bd25f1c6d317c53726330846f017e4b526acc547077a17446d38e689a8f064460c4b3b8a623d621abc70916750cde83d84fb27120cda15cc11d06ae1c1c15c4d2d83020c2a654ce6f1ab232f2634c195206126fe79993989137351c593481b95061f94539480b980e0344654412f825e0572399c8351e86226a0fdc73303f60caa3e8c72b27c90ae615c8d448ccf11ec634460195c20e34575446d8bfe18047344337a0be0cda1fac6ed07ea195c236880b075a133c806910b277a206a2dbcdcd0b6d164e27c853320f202bc51389be805f00bc2c942eb8b0e0baa1c5c3670715115637f8454845b1c1c6964157845a1f42012c02502ad0b0e161931681df00fc07746638cce198c335804d0b0937162058ea688d313dc2344dc188f6467a371c6d70dc536fe1de935089e7122c2794bd186322f4255ec093157936a62898da89b7b06ac6ea42478b5e091a5eac53127312a8e5ea8e6701ae2a8a6ddc53309f20934122808d227d36d64f98b3713f536be047913e85af49fc16b8fa4966f029459b441f8c52107a202c4e30e0610126d3c10b26b9368e846894085830afc1608f089b431b9c9cb40ed80da11d407642cb85920b2a2fbc10b0bed247e083891e85970b2c7844b3783de11bc59b4d9f81fe4eea20fc5310152107c9cf4d9ba2ee1eda6cbc7e51649349e3308d269b2b40bc5074d9393fa0e944f54c3b87060e1461d4a1d8dca4d1a19bc3370c66404a183d18d1439067608f819d060d1fb629887ec8e3b101c5ba414d9bd20e0450d86d70a7613f437d90a10e6a505436d871d0c123d447d0814d279a1612697c3371a5e162c0b8905e99fb2be467e8a5e9b231f7c2c74d8b9bd6271a59bc6bd166d361ea168e929b0b37ac5824d778d36398a235c46b1aee4932391c9dd0fca2bca188c6ff06221c8a6c0d3b51dcd35de89490869ae309946fd4d6188be) (ReplayFast.packedGroup 6 0x842c0443f85aa0b4c9e442e9a4e6213c21f413d80da13d44028fc102790a667ab83410531056629893d0806b03dc01a82e9040e05640518c8301661344267927e89a32b540368c19098700cca424159840e056410380a31906288c05942e9806a03dc0828cf7040e056651390d515b104b6019911c81ef00d407b83d30a0903de2828023006a03dc7b691371aa60c4c1ad8105040e0e2c2688ccf022e2f2c6878175042a26943638a5a81ef00d42618105040e141429d812d09fa286c36b81df10ae020418f80f301ed04b60828d9709ee1da41ad8159025a4ccc90141598046045c26840f782ee0d6c1b4815909a22edc68780f726be05d46a58d1f05d228f2282c13f00691346667838b131a0424687803b042a3112267ca2721a9130e27c813f00463d02236c20707a60ce2226cc971ab50d2e1a5848e869f208c5ea42f3869e4a44952413f840e0ce209dc0bd01d21e443c98f311e8614149cc4035806a04ec09f82f314e611b42268a7688db066c7de8a6b021a46dc35e882f10f6220c76787b1028248e4538846114dd11361798a731332066a179c10508da0bcc54191af10fe130c55842f3899e066a09fc10d027e2ad453d819b020a21143d487ad0a663b3c7e090ab1fba4b7c9c18a98827700d42a2813b089a13442888af5143e1cc484c911122fa132456487b70f5221ec89b8af70a62308c43f882f0e8e1ffc20786bd05e5144601a91af0275134609184d10af204fc28891370a8515e6398834722221edc3df8ffb11263e1c195876706d60d7c12a8e208a8704fc8be80bb0f5232f491c80cd08c22b92268c12309a20cd41a7848e8a230d141ac8e5889a346bc580444d806a134409d43cd81a2320a09dc03502762be41e68b05066a13e409f80bb215632f43db80cd1e863ed491c8ae6879b13e429880bb21561edc7a19475026e2b9c07f8ccd24fe2bfc27f8adc827700d409d83cd089a2e546638034879b00d409d8105027e2e4c4ad892b0a8504ee082810d0a22331c09d91370a0217041a18b9b112a1c7209dc105027e0f3419a8f6d19ee289c0bb8579018e04ec65e4579820a04fc0a18c970f6e3d0c0638ab302650f3627c8533173a15e42e580ab079a384209dc25d027515e65ce85cb0275144666385110af2113619a844c8b9713dc36380d30b27037474f457983fe2cd22a1d203091e13dc19a8b9c8a230414086813f06b214449038f950759144627c8533091e02ac72744d1820a0d3c08688772406141c82144cf869e5182261d13706391276141828114b1123e72493051cb111b622486650f523f52226d13703be286c6f486d7063e3e8477691fe88930d3450c443ba2b24ee2091d17d27710486388865702822f1c268881f111e438201ac0350242048c4e58af914e60cd462f83350a9a24a429d8e491b3a37a436b8beb0e721d6a091c0350242048c4dc8a07066a04b489b8a0309ee392418989a50e6210ec4958e588877392419d836105ee2422096cdcf140d048e01a812102462ad421d835117c20d44011812d1f1a1444558852109ee112418987bd25b20d147f886cd037636c2224c351237110ee01a81211036048e091843b06260cd41a88e59068a297c140813a88770cd47244401868a0fee1418c9682770f0c70d4123866a048c09d8d5a87eb094c65e413b866a39241b18be082470cd40828b2919ee1b4c7408f7682431d040cd8335024213e4a3d89d3024644dc4e786ed09f251ec7b68345202e325c44582831e86273491c8ccd138d048e27c947b1eda0cd409189c303be0d046714123866a10ea090c74103360cd40828cf7024244dc6f486d703be3e840218beb254e47fa090c74103360cd427c947b020a33dc0bb8a270da6048409184f928f60cd40828cf70a6e0f0c7248e1b0626406c60c813b227e0fbe06e8c8282773334752846c82470cd47b684f928f6041467b8177144e1b4c29b8e81241a38f46b286ed1c920d8c1908e59024604ec89f8f9313ad04ee6b284f90a6e33347528e6b1ab22752091ce491c7a04441748a151ba61af40e291fe824333dc72481210626406c45789ac824333dc7408f7713c5011e9cb8400806b04ec01a8af713962be409081230a62011c62f43178502386a023c00106d20d442888a31124a24a40358dbf20b22f9c56a80ff008e2222091c00114622b2418b8ac90222048c59643178676346c3f08ffc82471bdc0008a3106ce0d6c1a08f571b7a31a444641219c9204841a8811d15ee2be4395812307de51ac14a83450fda0ca435e8ffb11163dac18b8af287df2be457b835115ea1bb41a290171676222c35e8f431ff63d6c91c945901fe2b7c14a885e824729cc0918a3106a20d141408e2082432bdc0908a7315f22b241f7946915910fbe39585310676346c445888d1ff63f2c1958ffd03ea28c41458c3882432b240908af885e70b1456f41218e563d5c44583411ff60cac4468fcb0dee044409042c581fe5002090c2f3049e1b3201ac13b024200d45028b95058a0c5444d42c5972a226c37f8351023a0c1414a81050e620fbc1a283291ff6222c7b58b8d19f20b1488a43ef91360d4439485ac82470d44145836b0b5900d6090813b006a281c0918dce879f0d146c142b7a4e239ba01ac035024713f4082884b1e8d00d60918105006a392418f8cf702ee3e8480d8e3d1832))) (q (q (ReplayFast.packedGroup 6 0x7cc03d831318aa32f2110c1d50d321fe460c41e9835607341458c1903c6102c7cd41b5878637ec01287651c3506ce2ce8033250106b6111816384d2325a016cdfb004a058c1768cbd1c9230dc01641639bf639bc6ad8269192901f635892f080bb25c469f403f80b2053c9a240338b7646ac02f805c8057000ca4140259ba6009470d807d004a1d8c70d40259ba639b4012827902c639a40c88dfb005619f47379271197a09b4226402b83560a2c0198c83052209e40158dad007e0884737826f089900fe65e82711c3a39ba015c21b00561c8c55787c5077a122405287891cc6356c17584a9192e39bc22b86c68067161c79280b307ba39bc205803f00661ca20c8c5af1ba5009e01380b282c700941458dd303ce30642d78dfb02c6320c068879082c73c9440b8e6e80f7259c70d403d8a76185c3ae4037844a1512017c03d0ede04245604025878639b46e98e1b005e39a40da802502c600dc0c887bd035a320c12481b304b232f411e807b1cde0ef420a82468367386c64180e11cc506b670d8e69036a1ef439b816283230f0c6e9802f1cd2009470d8e6d02c600dc1038a750432063c8b18c8282c7386c0da8e6d1b5a085c3de824500fb096412d82b71979009670d81b50b66009403e87bd04b639bc38c81b5036501f670d8e6d040e29d410c8c8322c62e9a012cc191cda386c34480250ff100be1e18dd303d2386c73685fd005e1ef40d6807d1832058c0c8831b0452092455e876884530c6c1b883790f7a08a4404896c82c701f460c8e6d1c3617f40f4802f0f7a36b412681631cc60f8c0778d3b1cb6102c39c41638bfa176c1de83df02c6396a03ec1e91c3639b403e83ef0bfa00bc0d9c7370f7901f67368e1b0bfa00bc03e87bc835b39b470d85fd005e2f042ff83bd035a30649a483df07ca398c72d868b0822058c5278dad21b2521c80f41ad9cda386c2fe802f0f7a01f426b825b1cdd01f670d824504b6035c73780e3197a16d43618e62805f06b40d985cb1b5a306472482a90b3a2ae49a782bb1ce233dc71e86af0bb21c3403e83bd07be00bc72d45d98bfe0f7c3e141e99c3639b433d81e90e1a1a9473486ab0d4616cc2c381b504b2176465e88490f8e1c6c11e878c8e37386c0da85b31832009487982e70af237ec40683ee8d4b386c73685ef0bfa01f43de87fb1832202c35287198f260922352ce1b0bb74b5c3b4407d978206b40d98dad1832392401b871b0e3201f40298eb283d3386c73681e91cd21aac35181b50bb6203c3528c8304321ef43f08248901f386c0da8e6d1b5a085c3de87e10489176e33d81e91cd21aac2d98e1b036a009460c83ef007a386c12c8cbd0e6e4512012cc191cda161c70d8dad042e00943de87c5049a035c4078cbd0bb63264a1841e99c3607a43fd8c191016096465e8e6d1c3617f434c8e630b6a366472d881f006e4c8a40fc7bd1cda36b41268163077a4b5a405ce6d1c3617f43de86a707c6096465e807b25ae00dc12647fb84b639bc34c87f981c6398a39bc2290f1917f61038219042e320c5e18dac83d3386c0d681b30b9636b460c8e49059a00dc2ce8ab903d21cdc6cc85fd0f870f9425c41e997820f8c2fe81e9290e16e233acbb322ad16f676a86751e46194c2de47618a2a1d823e0c51521ed017602e8d8c8c23184433845bd8b7a117a3c2c3ff20c509961328785193e098c653478584da099c6dc4265997237441328df48e2b068c0d085690006063a368d4170ef11a0e27c87fa8a8b202c63344918da23cb204bc0970a8908d624882348b23152c0f5862d1c82219226bc59d10b111162ca84448923038c06e8c7e825b04b40f944318922135c7da4045807a01142214235979e038460f4225844a2f3c0698bd8844b035c06e8c2883c7164481288ac83630d441b840519bf600b61338e58804f009c6d68235044a37ec0168c192266374c1328714805b009c6d68235007a00b46e982251bf609948a28cbc805b070c1768cbd01b235dc1494027844a37ec303840b0422009c60c91331ba606c48998dd3044a37ec10886070b0e099465e80510f0a115c73186870c5621543e08961005a33dc0f18e48804f161c20580250f861f143fc8789004e18ac72d86870862398a2d7cd5b06ca098c72c42258c2a08922c4c5af1832102c21984371cc6396ca1886830b12334c013465d90561972394cc190e52396a40dd3dd00fd205e13887908e2b25a465e46a58d4a386c38a8dd3049e37ec406c2291e491a9670d8e6f0d4a00dc02a81c700ed01ee028807a9013053c9ac47399b5a00c47368e1b042e164439c8dd3035a25843e28789288a39bc3c687e1847a1da239cc05503aa1ce23c9c25924e232f23c8d2c519791ca6a18802727c21ca23c6c24f1bf51d8e3b18dfa847308e4059476984b232f23b2c3f505da14162828e1a8ec7093c6e94739806649ba0b1c41102c51ca633e90c68e4706c4660927700551c762d182371819088611086528e2b071c889471184c239ba364c26b1cdd105620984151cc60f6c72d46c784da32f2361c4571d7d170603585c08d8333c484b46a584b6374a30bc6171899199612a8dfa8bcf01ac2f3465d84d637ea2e5c1b5035a06cc7348d471b5917060368a468b03083c6414579849e094c12a8ca88a8b02dc1024543861a3922288c5091de9141612a8e6e89a3) (ReplayFast.packedGroup 6 0x31c41208604824304840869105028226fc549412193d226ec036827d039901c67b680230e2e127c02b91011d4a01c45a289ff09fe2e02038cf6d06be008c1b583690e2e127c23384f909ee015c880804d0a6a3a942a38121003620ec3bb8779263e1c1438086551afe03fc5138dcd2852148c1f980470f4e4bc432189ed141627844d5811100e104867b6802306d60da438b849f1d4a0cc40dd8121033603fc0518a231e12319416a8643050a0a1c53041218336028c09987a90f5a1ebc76788050f2e048423d83e701d202f44f64121a1d6282a02bc0570193008c7b6405780ae03245c38b851eda057c09189fc8193015c7528717093e3db40af854f037e03dc198812114222afc0648bd4824304840918a08837f2d5c5078b97173a04346e041ad850e03b202bc54f00ae0ccc07b405780ae153c07b8f6d06d60da40af8717093e119c7528331037606fc0ea8b47170606b455641d583aa01b4607899913f60a1c4db41ad8ba206b20eac99913c906fe5c491af13fd067e19880f680af153c1db8057220a11d47b6815f033e07941f38a1310063d0c01a8bd5066227020cfcf6d02be2834505906b0e562734198819e80af0edc752854f1eda057c0ea80f71eda057c19881bf00ae31ec54c41bf837e2d620eacb5316aa26644f441d3850e07320e8c6ed1311073e8ef81a718820ae202bd4670941014e75d927f00f2014c02b8ec2839b028c65741c59d7601fc03c911d00a6369a0dfd1af13d9048609081bd8fa2220c3d88bd4824326f40908aa8837701fc2a384f91b42247c03c805326ba447416a82d31e1106d67e68f5a836704f43d641ad97aa4e349ef419f8dda22fc9e789ba83231cc48a4416d83d6067c2fb4163a56e07cc0f583d90b76300206fc06d13d5035e378907c81130b2415f830480b31cac28540518ae615d439f404181b603845e4403d81be309a019cc19004a0164019803d0d2e1a84148869f051e39bc7318e6900a21ef40449053008237ec6d6820f0322320a044c0d9197901460198025007a1a7c147829100b206f464d85430e2900f6019827900b2009401e92c31bf601441768f0d008239bc0de81ad052501460128033258637ec65e86c9007a016401286091a1206cc028403d806609e402c8c19004a00f48298dfb011239bc0b18d5a81130a2c01286091f6631540dd81cd1cc63dcc38380df03b2192c3bb8c830036022486a92e2807b32f402c8033004a00f432e8e6e807b32f401980590516306401286090b7e06ec33984451bf600f40e7878504ce51740d4403d804a07441e64033806639bc0e9803c806700cc70d8c19004a1a543fc403d983232f406b8e1a8067386c02c8c19004a00cc73481bf02da00f41768e6f01ba038c6418e630b1208fc05981b5193236b410383bd184a396a0b6ce1b183200cc73481bf00b2009401e816d1cde1a140ea8e63078e09546fd8f05038a080c1038dad1fee320a0eac02500b200f40b68e6f1c3630640198e69037e03746418589193206d427d83ea82db315418981cd06e100f670d8cbd0e22386c65e8059004a18242df825d04a619c40b68e58806701640198e6f007a074e70d80251d96199201ece6f007a32f2019ce1b1782009401981d306e21a4c1a986c10af237ea0b6cdfb06a61b02019c597006605b20e8c433047106462c480b280b301640e8802520a606446fd41d180b2374c70d8025049e3b2c6fd41cf9cc6306405980df190501666e983b3197a00949618d708083070c5ee85c30ae6168c11b818f000a0bb402c80410c961944350909b019501060e1823719361c5418685a3031e0104149863d2129073630485bf0ce20d4c62a41c584563c120ddc6091e2906e67c1812c82db49b400985bb1e32165c2fd850302da18248528fbf0e4d06d621984aa836716fc77b921c82631dbc09840cf87060e146b0407b851201e202ac235180e319c06f8e14807f11743b983b522e100c62cf9448804f341461e40258062009401381c51c91009e01280271a12009401880271cde00fc65e8bdd0ae6313201fcedb007b098470d4031804e0f0c0188615019d00c601883c31c36009c0128e6f00aa47a412f82611cb232f417c8059007e0de418f83130632000401e81a9229a47fa02ac3c3004e386c73782610f2100c66d68e6d0786386c10b8027004a342473780310f7a093412f82611cb232f4900803f05ee0de2018ce6d1b5a386c10b8d091cde180c34081b90376392460c8e69248a16ec18a82f51b32396c01880551cc61a9c208823123fe05ea02ac3e300fd00b610d8c82804f39b45e0802500aa19ec01680271c361a2473481c9036500b602a867b1bf639b40128dad0422009c70d82450d161a243408e631cd239bc01681d306e201ec65e8ef906a64652016c7bd0372392460c9245062a4d22013c0550cf639b4012802d039e07347348c190cfa1a1c7378e630516009c64180d1197a115c6204055804a06d402a81c3038e071470d8c1906f20dc403d8cbd007e0fba02ac1b51cda37ec30380251b5a08440f48e1b048a0884557852b04aa39bc0ea822300aa07441b8909703620d4c4dd9045157507566fd81ab1cda084430381d303aa0de41b88c1900f6078c65e80a5007e320a110c0251cda37ec30381b51b5a08440f48e1b0a0a088411181d106f20dc433a83f48447)) (q (ReplayFast.packedGroup 6 0x419201cc2d706620c7400880390c36397c9b880ab09e2123449940ab95622a442e882831c4900e6298853905ae0cc40088039100e20d47a18f610156240447e8a9518463d6c7b8806d013603fc35e93f1096e0e1c1cd84d91afa0f049188aa90cde3eb2055c48d0155032683284f281570cc44038837102620d47a184f10a720b5c83889331eb61af41e480c901fe12ec47388e514fa0e6c5d181ce80730b5c198801111ea2ac447c8a9107122a0c9eb81cf1e42069c5d184570071015e0558057002213ac5c640ab850e21e202bc0570c3614c439793a92731015e02380ab002205841b5836900ae00440b080df1716472424482d716a1037e04d853101be042e5368a4481bf0b5c1988d75002225cc5a493990f5a3f0491489dd27ae073c79082b9034e2e8c625803880af015c4ee85310e5e4e6464387a8815718941b5827e81333a6c40340478662004404c8047002202640598cbb15422a7454f8a45091a41c441a8d6b0d7a3d0c2558f5b09f603fc25c83db01be354a04cc0990639011e0088c030662011c5b18b6b18ba2a7a023c01102c20d7c1b58369066202cc0558aa1153a13bc522848d126620dc40980c914fe4f5c0e781a708ae16540238e2304a237fa064c8bb259102ae1b583310c9e02cc3128b1c81332d9c5558b6c80af0cc49eb864521f1004600880570132163c1af8f6c813302ac008c0570022151c04c85370e6a0cd401183d5033e128c74a947c8133015c88080c90022151c38b8f6d09f214cc1af809900361ddc3bc84e30e0235fc513810b08a650a4291410b944e1294309852301ea02043b884b106061ba204cc09900220cc40598f6d06d244ba04cc011066202cc064864f0a6610fc7b6836b06d213e438b80572202151c0858099092a071403885ff02462dac5508b3914a2028c2f585d5191d048e06480110bae004419880b31eda0da40648123153e028c63c412380220cc40598f6d06d6048c0cd80a3050e31b2091c533002210fc1988f6d06d60da438b80c902462532085c64f13ee27cc4da862504fd0266064801106621c5c233809916d62d7c09d8aa08133015c0648f6d06d20d7c19882c1002202cc2998717094a305c04c80c900220cc43278533087e3db41af836b02162a7c4ee80a3067e1aa2085c3311eda0dac38b84670a6613e406480110216048c03a8a7e8217066c09d8b60813301349eb931f0e0e3abc18283010a3a14845f78e1d18820262074cf350a59032609f805701d2006c98f80c9033e3b2402680110a8e042a09fc0e900ae140437d858f035a311a085cf6d09f214cc83b8daf0b6e160c1b4836b06be0ec42b4856d021635fc50b81f3144e068c9b48cea81d30324198819b00ae44047648011059602cc63e93b91d9e02944da90eb15350326064813f0666015c10380110e2e3db427c8533087e02cc1b5835f01d106b61af835b0aca1a64392419f8e820cd40cd416387da4f5a0a0ce1d0da103a607487790da2114439e8651089d03a634a8e1d089d038658b87e515c9037e1c58c5b188902ae36f80ab01bd015e2a7805701ed037e36f80e080af015c36f80df01c31404008853305963f5c085871e81bf015c055c71705964adc1ec871e80e3190c0b140578a9e03dc0388f6d06be008c1b5815f0e2e14cc0088331087e02cc02b8d9b0156037c1c69135083e2adc24c8aa881bf107c4de40ab96e644444fa40578a6613e45078b9d0f02066c1a3805680e3153c07b8f6d06d2057c0088331016644bc0598c7d01464a4c8d78aa480af25ac35493b52309011e6458e7301c23882008c535008e14042b0835f015622547528fb5009a0dac008854f00e200d402b806d09ea14d4280856100460dac0af80ab0aba119c7da8895066203a406f810d0dbe4adc162871f070e3f742e383d081bf037c4db812313fd037e06f8123138226c4395847281bf284c0cd89e10cae1bdc398834123da037a074c06d09ea277408880e90dbe0b1461691dd0a622e02074ca0b0a622a148ee4071808e14d4280856106be02ac44a8ea51f6a01341b5801100e1037e05181ac80af14d4280856100460dac0af855d1f6a2254752854f00e2015c0cf846701be043409080e9160e2d147de8b4681d302f40a08ed101d1048654c8a7d1f7a0c7206fc9b3024627b202bc9e916a62d544ee8057069a14c4162887680e3153c481803480af27a45a98b41017a42ac3db86df1e86211456b4047965e011c02b91010a6a3a9438b8f6d08ce0da4011835f00e214c4090801b263e1ddc3bc91ef0dd61c0432a8d7f01fe373406f81370f521eb47808fc11fba2d0a06fd1ef13d627f406f8d9309ea3f742a0879d173e2092090d1011eda008c03885310e2e127c2338ea5066210ec50480df03a626f2038c717093e3a945cb8b5709fe283a023cf6d06be008c1b583690e2e127c27c80572202013429a8ea50a8e01c409081bb003620ec3bb8779263e1c1438085f71afe289c0bb8dcd2852148c02392f10c8649d42ab8a2f058e268a0ddcf6d00460dac38b849f22023a9419881bb02462a3c27f89b683772a9c90c89fa824301c47b6835f00461c5c02b91010a6a151c090801b0eee1c046bf8a272852148c21188d2824314c47b6802306d61c5c24f846722023a941988121024606ec0868d9b028106ee8bc88611365048e05182870c4a) (ReplayFast.packedGroup 6 0x1b7c01f8a9d058a06d2061c0c3021600e45cd8331063a05441fc8b9682a300e4061810b17360c6c3c5839f13b9042e061833115560c72061c331039605ec0a88529208a240c0618a090216078a061c15102f6072c1988903018641b455b40c382a20d4408e817b066214a42789395106a3d84656815b06d6030c758415b82b64b1401041cb82f613c4824939482f700e40bd81cb0662079a0e5c03902f60cc455d810b173105ee0bd890302a105ee01c833109e2072c9ca88351ec2186455f8aa505ae14e41e48a9882a305ec0a881e483d31e2c4ee415183d205444ee41e982a231bc19884f10dbe15540e582c514fd0796198803903ca079e55d872f09e24eac7cc85551aae2dba0f2c3310072026629484f10132201c0e58f99106a2a9435e8f43058a04da0f1d0471375076682389bc83ab14a49cc8ab683a72aac54541cfa8061ef20bdc17b039e02644ee41cf89e24e543978c87106505ee01c817b06622a2c8368a8682f700e419884f10e5e14a40e29395106620d47bf8f431ec23d5c3a38abf1576243c48586211d6204dc35f80a1020205ea0e2cf99063900e65658038837f14a469841bb89fa13a20d6c285181d068e36f84fd0621067e1af835d0fcd05ee19e8833106e1f643f188131f8207ec19581f9009105067cf852c80934b2485b804901ad04fe1bf84ad22a104ee9768a7c81d303a47ad413991023dc2091d15b1d0d04569f48a4481bf0b5416982bd10bd011e29c8046818708641c58e1081133d24500404787361b9c25984bb057e4caa01cc3310072102c05980a5188a0dac1af8c71191605041288c62807f004401f84f1186900fe89a8aae80730cc401f831d0a6200e400880df008e2ac4403872f106a3d0c7b08c231eb63dc43a3809b01fe1af430d82d70a7212ec9e18a95070e314c55440478112011c1ad8d52808f030c026804702e205bc75c40898112201c41a8f4300220d7c0b080c3009a14e48388f5b0d7a03fc7d384bb09b2136c1cd877707621484789815c81130b5c198801111ea23e4548806d0112011c6df8be706ba105c26188e119390226198801111f223d429c836906d60d7c1d8863907361b9c25984bb09b2136c1698089061624fc2d540df866200fc18e8531007219ec1548011154223b44748a9d09ee291429f90710e5e20cc41a88370d7a1b1435f8f431ec2308c7ad8747013a028407f81010c36037c5da847108fa18ac0bd86ef10a2215468787d3022a0af414d8d4a81bf004454e88eb11de0dac1af83b100ae2a346f387a11b11015e27d8622808f14e41d886e7073612ec1648d52807f00e4198804700ae048c06f82d72392119c23c848917d22d0c4aa83ff0cd600fc9f940df86620b5c595810b01be25644ab83ff0cd64fcc249803f818600fc96286391021048e1af80c305ae048c59589071685048e061810b1656037e4838b44818719ac2ef917e80af0cc40598cbb066202cc1b58b22808f028c01c8011008e015c0618b9112f625dc3978c230f521ebc3f1879705ae037c6a78c491649037e29c8011169601b419886391b6e1b9c1cd8be716f212ec26180ed05a6257c62140c380ae0044061897f13060b5c5a6812301be0ec2091c5391b6e1b9c1cd8b7b096644149198a0481bf0d741ad827d1a6d030e00880a305ae030c61187a90f5a3b3c7e0922901be0cec1a983550286276a06fc01101460b5c0618c230f5a3f04914812308ce11d406f82911b7d037e1bb80df061a19ac58d41238146308c3d988850f5a3f04402872f00da14e4298833120ca1d240a080208187028c4a989510e5e308c3d48ecf0fc6030c6a78c491611030e29c8db70dce0e6c59f84b321d648cc4f3405781460cc4008836b06be058402b8b9112f625dc3978c2307621ea43d785e90c721f8c3cb8b4b00da31245928b1327ae3c840d384670cd6030c3b0405780220d7c1b580a30662015c4bf8983076217a45a6806d024614946db86e7073604e45bd405780220d7c1b580a3066214c416b812300ad04e625d827d08ea32d2091c06d01464e643d687af1f821e5c9148b1308ce037c70e81f704fa31642618bfe81bf2fa435393d70ef618e431789431fe9015e4a98951076236dc0a08b3f03ee09f405f8ca301863162023c0a3066202cc622833101660dac1af81f70282345a01cc3310022011c01c8057063a037c55b8aaf148a41c441a88371e8620147e082d70a723d6c54980ff044d037e29883310022037c29f84f1091a3a1c4198835106e3d0c402812311fe23ec397893318463d6c30d861d01360274050810105ae14e454a93f100da0e1c6be83cb098e0e9c3cd87ee82470cc406f8e87106e20d47a1848d0a620b5c29c80c920e23d6c35e80ff1f4e48cc42989b281bf0cc40088ab105ae2a442e8838915060d4c18680de8193122c0368813100a3f0406440df80da35b46df8be703ce0dda02bc039008e015c00883310146037c5c691c90a5611e4244813917022d4c09187ae81bf028c198853101be042c8e4939908f212243d78b7f16a2048e3e693dd1c3a07dc13e8021043d042e051810a81bf14c40088b8b27321ea43d682d71d9e3f045a4922913ba20f47a58a0080af00e4143838b1aa500e6023833100220da41b5835f02c2015c18e82d70a7200e455b8a93155e02ae5229071091201b441b88051f82)))) (q (q (q (ReplayFast.packedGroup 6 0xc640be828b01be055432d8cb10346003c5c341d3900e20d47a1852b03a24e6455f41d1900e20e442e892f2572171c30d82830b8906c6403883f0f3200e436e830d06a204740d882791556123455f8c8514ce01ac075886701722dcc2cc815c801f09ac138800f1bc6370c2849360839f14ac40388371f823014246883f0f3220d47a180390dca14ec06481cf06320a2c0be8a1d02aa34f407f8bed0ada15d429690111a5e2c620e7ca43149613ec91d41cd891a201c41b852b00720aa40e9833d239210b400081ce839714ac40388371f82301446e853b038a032452541c58daa0cda0d7c30d100e20dc2788aab0dca14ec0648a991f4a00e45528a892129037e24680de834705f418c803925a203fc436901101362dcc3238da481bf0a0c085403f807e09e406f81a3173603940f441a381be00fc13c84eb01ca27742789037157609e407289dd09e240dc40388350502068a06fc283007d030e44580999e863fec7b0872b0072030ca2c403f8132037c01f8b9a81db0c6c01c80ff0dbe0b9201fc4f10a5600fc40388331efe03b48b28b9681db201c4198f7f0fc620d4295853f06a20474a3582950e620d1480b832f0ece3fb4264826b0caa2e043ff896f129e0fcc5b693db16a5037e04c84eb09e2201c41a88371f82037c55d80ed13ba22440d1ca63063232140be833b0b99037e27880df007240140adc345192d037e81b89dc81873cdc656832b052a1af430d81f50e9502662758099063a00e44038837107e20e43cc885d02b612340618319190a0a2c0be833b021605540d18cb1166a09c4135842d1b86378c5ce82f90dbe0b72061c0c31482037c59a415b900e20dc7e088331efe14ac1a8815b190a3dac5ce8c0514d1068e24688071072217441f879910663dfc01c86591f0a037c520828b02fa042a06fc807107221742468fd110663dfc7c28659107e1e6403583c50baa178c4338b21161e02e406f415b8636153401c8351023a1bfc18488070dbe20cc41f88391efe1e6442e8f6b091a06ec783828b02fa3b945ac82e30216432c4a7806d04e6302204cc4eb0072201c4198835106e20e47bf885d013203b40ad81a3063200e40d7833b038a10b46958abe838b34ac54541af807232145d68a8a8347201c41c885d106e3f043e481731486299c85b806180c200ca0b9c48d174201ac59985e328de09c42e9415b89e21cac32c9037219e1d9c2408a8706762c542468c851fa228fc2ea806b078a2c342f193b7163d03b601c85428133026418d86df1de215341a880ed1161026636f852b209612340ad9403100e20d47b086df09e23ac404c8555245624cc04d82c50c36369452a415b900e20d47b084f10aaa48ac1628b1882ab02e479e935a82171a3c34685c70c3607cc946824c81db1b7c27886ff0072155407f81a30376072417140e58072135206fceab162d030e295880710663dfc7c2940314d101268028039866600e2023c731018500fe3fe89dc8073011c008803900922e543988331063a00fc1a281f70a1a1fa43f58ffb0f9a1ec444580a304fa087c30d8783273204cc5b3852501fe3dd416b8b91169a1bb40e8876b16f619549e184931d463ca49f540498092011c01f803906620c7429580a327321ea43d78f430f9e1e5c3e6883510622d6406f8b9d09de154c974846708f22dd45c483ff27ba3aac1d789310caa02e40fb827d04ea039410e821f032a05cc0d7802114d20da41b585f303d9037e01c8047009214ac198831d27323d0c41a883116b200fc8eb815a8093011c198852b063a1cc408540478092004401c80df008e281c39783311e922ad2023c0df002200e40248331156a14c49cc87af0f9a1e5c3d487e301461cbc4c28987007e357413e8c4928b60cb410f8b2906760a54314830d023a0c145b4870905ae011c5a7806d01da07345be8467080901260aa80df007e0cc433d8011055205a447988f715621bb4298872b068a405c59d888b111a1afc3628f431ff63d844098fc11f9648e4611813728b207ec3a3862b013a02840808851009236aa0b4c5310e56042a0aac0df007e05540b441ad92062a0a0aac34f02a905a600883310636240c54186df1eae044438f888d0bde3f045fa415581be00fc008831b02aa058436f90ff0e3e36fc2f789e682ab240c18d80110dbe43fc38f81550bde0dac1af946900fe28f42e081ac82ab0c6c1038ef102a90546656858d068a405c0fd90bf02d21bcc37a856681bf0544198803901be07144e0928b205d071629490450f16201c4d888331efe240c8b281d881bf0544198803901be13c440381c50aaa20dc07f88051f82306c55282d70a72089c54c40df82a20cc401f81cb03ca054401f81cb06a241b4198830d1836201c1a28aa1106a037c2e641e5a0da078e3c58a8683970cc418d86df21fe1c7c3de85ef00d601fc60941bd83fa05120aac1551d2d06d67628691104e18120bdc847119e1eaa0adc31b2732472436f87ad091243fc38f8fc10bde2c445d08a4a825f4b1409781fc82a313c4294837b2729030e4038cd7106500fe00880c3007e0cc418e8b8d007231bc5ca403f807e00e400880c30a622e3c1988ab50e5e31da01fc72b01860044198803f155e14c4085ccd9273100fe19880c30022042c6378ab1007e2a7416b8539152203244468f6a82170cc40618011037a) (ReplayFast.packedGroup 6 0x290437b810314a63a148e7883301fe03b47bf81870312372c3b584fd0dbe12e452b865508c60e82081c28f0c820e545248bf3106620647bf8d270ed6295c32a919080af13c402b806b19c20a0401f8b21162e124c755807f161e1224605409d801e011c01b844b051e406440388331efe299439883450502015c0358767170a00fc604865510362dc2023c037008e0c34081809d063a1ef4a1c8a8b09e2201c7e188908207011c186831b013a40640f14101966233845324047806e003c01c8047020209e480c809d063a0744a1c86e50eb201ac31e803f1549040601c854f02021ef406fc2811c21030e1aa8370808f011c1aa8037001e00e4061809d063a24344268abe8187011c1a88037001e027418e87bd03f2201c41987d901be3ff45434047806e003c023809d063a02c48cd8abe813b00e42a78100808f003c01b809d0186011a080c0a3177e00ca023c04703c6087c18e40c3801e00dc04e80391d5e13ac18e81d103f21b7437289010eb2015c7f486a1123a2aa201fce8511c600fa04ec03906e1015685b92c900aa06dc6e140578cc20f1201bc03900ae0d5401b830d055200042a780618066479c6e98e5904ae028202bc037061a0aa400080390142123c140859a80ab349485b404f852200e40be82451b4a023461885f3249e4a62025c17d03d2079c07f829d0c6240a46d24037801e19ec01b403f8906219a01bc4f10a5614fc3978c351f32201c2aa8eb10d7a20cc41a80ff02060404051809d03da1f8c09f8f61052a1d1ca2c832d0b1a059c303862b10a21dfc133810f00c6098c02784c707520ff409840318e5e030c85e400f801e0d54058803f00620aa401b831b00020c345cb89dd06aa02c45308679067a035c8c98ba0806f00c40078355016214ac01b8807106a3d0c9cc8c85063900c601f803900620c344ee833d091d00c6018800f06aa321401bc039007e003c1aa8bad01d62772018c03f001e0aa429584f1100e20d441b8f431f8200c4000830d046a22444ee4031900e20d47a18355016201540ea8837006208e44ee40318096201c41a8f4306aa02c402a81d51a8a201c41a8f6109e200e42a7872f1d6215547b88031022a026c07f86bd0c3600da02ac6df0461012e01c835505260dc201fc00f06aa02c411b806100aa1234154852b0a9e000418684f11fb220cc41a8837107e20044098fc10f3200fc0888ba10252049c1fb8a6511b6235c46c80ff14924b24378926909f649fc2e785c90d7a48ec2348a5300ae144c1c380a50832106c410804b0d12103452b86ad017219b497740558506003c1aa80b100c2069c02a828b027600e40be8e87107e1e6441c885d09e212340aa810b1d26195411480ff0cb604940e78b21239e2c5c7559307219618b2092c4f100aa003c1aa8e87106e3f041458061046e12340588b3102220cf40929117195504ee1aa8e871072217441f879902fa0a2c01c813a834f018411b848d001e0d54058852b034e3f6441b8fc1007e2e8411c8a64834f03ac007413b85061234085865521a222cc39e80b9189a4e142f040eb86aa351468e81a680c3018401c828301430e9470d4061891a3bfc41f8799106a3d847a188330fc6015401c852b0a9e308c7ad8f710e5e1d1c04d80ff0d7a186c0f68295257e5164196827904ce018407540559d0e20dc7e08805106a3d847a18833001e2b2c2468355016200e4295854f15560c7489a872f18463d6c7b887470136028404e80ff0d7a186c30e8101047e30143de8319043207a401b8055039e29fc4658539027501566068032806f1c1c08e8d4506ae070c0e38055006e116422b92ff0efa12ac5e987c0847f13c429f852b027e153c47d8aa1119614e454a93f100da0e1c6be83cb098e0e9c3cd8130839f201c27886f124d21af40e7423d82222eea11cc33d039508de565800e846b4e643de4231900e20d47a184f10a564e6418e8c351eb60b1454f41cf906e204c96485c7039d003e2a7800e826314c48a841158a520452045c08b026108ae01c8d3c845300e4968422780223922112c5330d05088e01c846c81ef00e407b422180720fa210fc0391edd087628c8da8843300e4971421780724fea108c011265907ee37c8490831b00e40c641f9807218da0f6c03905bd07a601c82e483cf00e416e41e580720b6a0ecc0390671074e0088f4c83a30a443de41cf80720bc20e6c0111b89072e01c842c838b00e417741b18a4e11aa05fc0bf1a5106be2998d7e8347004470d403f966230145204031807215547cc80ff19b5003e01f800f006105ce01c8647260218d206fc6d900721b4c29d84fd183a34f40b5944e8063201c41b8fc101be2774018878b17322f9429693cb16a900c64ee803906364ae4018878b131e264437140df8a9a1b741868351023a3abc06f8c8502e6298c0d18b9881bf201c41a8f430a56037c9cc8aba81bf1b7440388331efe1f8c06f41a3932214ac3d081c516a905ce186880710663dfc8b2880710663dfc3f18731068a405c3b38fed0dd619545bf8305052a0cbc12a826b129e25bc5a893dd16d5037e39883450a1a42fc55b400f807e003c82580df02e60a0c0e741738a9a0c341a8811d1d5e32140e540df801e412c0d781cc801f201c41c885d107e1e6441b8fc10f9220d47a184f10072412c0d881d303a20a0c246817314ce)) (q (ReplayFast.packedGroup 6 0x3c0818a12803f02ac00f9047183603149d18b18818b306c82384fd018a475c7a384ed1679031660d904702462dba00fc13b003e003c29584f11bd6031209dc0390636392209acdeb001e271c17089cc825b14ac39593ef02b206fc43d8883098a3b3c7d1940b0fe104060868cd48157469c05c806b017214e400788cb020204b490f80ab138904b60078deb139d049e481812680df003c037412986a6163a093d23d09fa183436f831b1f4a1c7c0fd8ef10b7219fc115410f919a284a085c30d03d901be0378d94820701ac3c5890313c1007e27e8f470d7a007c7b8410189e215546ab8f9881972a1c3da8abe818b270c3fe89d28187065c4d540b98072153c0078cdc80f73de45674067801e019c4e8406b801e37ac4e840578aee15f4338893c80ab05c40b581e680970e2c050403f84f20d9c05040378dfa420a007cdeb100e20dc7e088351e86003c01b83550b1e006c295803f263e3674025918906e20a3c9cc87bd174229aa025c00f006e0d54a1c858f003600fc98f8d9d24621de4335804b0caa1c0427384d9100e20dc7e0881309e214ac0ec8f45051e03fc023851702ba205405c8f1300ae01ac3318be508d2015411e83971455012e6c3870109ce136429c8047010205dc5138109096205e40659079018a110a01fc00f006e0d542c79439007e012c2788afd13ba2bec61a81110de22f94570848715ad012e295800f006e0d542c78807007e3d1407f801b0a9e1234025943906aa48c43bc808309ce011c28b815d24a249c47218dff064639ca025c52b001e00dc1aa858f1e8a03fca1c801b0a7248c4023c4d90e023c3a01fc00f0b4a00de6f58807106a3d0c03d803f09e2003c29580470096367401b81010a564e64540810b0676517a025c129100e20dc7e088351e8613c42959399021e042c4898335109900de4038837106a3d0c2958b03006e2f940258adc808f14ac00784f100f613ac0858127100e20cc7bf88371f82030c145852b100e20cc7bf88371f82030c6ce8813106a3d0c3ec8047160600dc19e823d032a035a061c0c309a6040a093c03f001e01ec09381298002077a093c52b100e20dc7e0810f15a2412c4ee410f89e21ff45d08a36809713ec025410b94d61ff453d407b9bd600fc1a8807b021e042a092c92712763762087c00123160a441df410b801e00fc89b807b023a0d442a6810b066a18fc147875917f634e40ae86170a12371a085c807106a3d0c295810b273229ea085c80710663dfc399916514ed01ee01f9137023a0d44007854d021600041ab8eaf0002201c41a8f43106e13c4295804715fe24e45818283273229ec19a828b021e04d48e7809b15ce14f432391e904920604284905f0886162c1c3807b15ba12c493f410f9272201c41b80ff0a76032456e84fb24fe41ec573905f014a36bc632410b807e44dc40388371f82003c295804702072bfc5818c05146d011e40388331efe3dac40388331efe011a001d1150be20a4497585a703260e4c00181a9255904063fe8acc81872e844ee8c05159901ee244813c807f003c01f807b1b0a003c40388351e8620cc7bf87e309e237ac29587fd27321cc41a28acf063a2a043b38351023a0a3c580946b1c420a5412a832e80f700fc007807b1bd6201c41a8f611e8613c42958c350aaa4e646118f7115ce03fc53d809b0d7a14e446584bb0c824f0c56e838718a62bc203dcdeb0e56201c41a8f6110663dfc3f1852b0a7e04fc03d403f9bd6201c41a8f6110663dfc3f1800f0a5600fc57e892d15fe1cac03dc1511ee100fe40388351ec220dc278800f007e412c5828b03186a3dc457386bd0a723e940648adc807f003c8258807106a3d842788b05186a00fc2aa407383760c22035cac503622b1a02bcaed03622b8a025c53b2475011e8b28afa807f3dc407f8d5515cd00de7bc8ad0801f003c01f8291063200e402b817d006e485c90280e5011a05cc66f4037807e015c01c800f05220c640618037008e012c59a804f00d5012e0238057001e00fc01b804b009f05f41488319007217c4146929900e615cc37e807b037200141028d148097201c4198f7f22ca1e2c598404780ae00e4007803f05220c64061803706a2047475783570896011c0808997173a18c46d28291007205f4122808d100e20dc4028813106a3d0c2788997063214ac02586770d7a013c0968b590b8e12240368f688203003c01f8351023a015c01b880710661f8c7bf8319008e112c1ab817d052200e48b287311d5e264c1a290170c621bac122934b0609015e01c800f007e0a4418c80c300ae4e840728101020649240e78abe82074924545410180720c64148837106764e843c582910a562a049248a8680af00dc02b406b839e2e7202bc4eb0639011e14e8d20807f003c0238ce700ae003c023828f006e14ac01f833b06a20d545348b350222065c5d0878707ee1e745ba8b590fb219041ca80d7173900fe14781010896040c085803f14d2236c46c83b0807f14ac0358281007e065c5d090810f46119c3e581c10b8e1aac3208b7512c625941d8410b9292252c1d88b34820714ac1108a69173a01ac14087a1007e227c5ac845b16e9040601c856b0312027631d924680af015c0238ce7001d015e0238037001e14ac04e833b06a213c454081010636015c0a78c5080af13c4147873100ae) (ReplayFast.packedGroup 6 0x40b8836b01bd05e600092fa82e71bf4281940682e30004724416f82c204ea02fd31f0e7a14749eb87070a9608b417691030b7e13a402f86730ab6117a018c0311351059e6cd814282bb42444d541599a363ef444689a90396266a0a0cf431ec23dc435e8f8b03d904f60e583e1172904ee0008d52827300040328a5d0062266452f413199ea4d5a091d1af172900c64d589ad0a6200c401a408580ca0212079c01106f103c6298803081af196442d40a181422e4204ec56b03020272050d223164d021e4958d6681032c940ff8a0280c32c9c0ff8a0480872b6c5ac87e5161d005e0328034800302042a780010632076c00b8037816200d200bc081006e000600080810022018400b853700860c3418d8a3f09ee021c52184f9277651ec07f899d214e480a043d439189e4dbc4ce8a3b04ee2772021c081002e153c01a87f31ea604f200bc0810022018400b8043061a166c24740438102037400bc061010200048808c61133a231c4628a4109f214cc7b6836306da31cc1908a3f09ee4ec407f80c1076246ec4ee4001810200441738017063e0c64000828b03b613e402180b128f61b4c15082971c6e0d0419f8a11022204141d681410f3a1e7c283852f0fc61f5419689f9056607d432393088087020400b80378e2e076c18c831f0a9e021c01a40178102004403080170a6e00dc18d80a109f21c5c9dd82d11eda51ec07f82cd06da040c06b8341008637544d440438286480c3db84f71e86010c52840d794ce16c44d640a1806e23c400b40378102005c1738011006d005e0408061002e037418d84f90a6602845328dd514d10286008834b0636035c53340178102018488080a10636005c4d589a901af03a407f8f090d7a04e200bc0a10636020400880611eda0d8c1b680d7002e299206bc081067e3db41b6836301420b441c087170a6613e40308fe70f723f2c7e087b71ff63d0c17380110a5a035c07f80c11e120b3c577810311b2294c1d88a790cf1028604080a118e60d8c7c340a185ce0c82043c4f90a6620ec23b80110a8e440400d87770ef2011c51394290a463adc10e84251fea109c0c091e8810301840408087014203c41898319128625140798b27066a0a8c01a40f386260c7c592895b000103c609d8a3c81430204032800f066a05840918374810f020403080a101e20cd404383190a764dbc01a408780c2020405080f1066a18fc3ac82e70dca021a078c0f1063e0c6400081050fca0a5c0798b9501d22e4a079c2e701e60d6c1b48083088d03ce71e8fa119ed03c61738085067a123c01c835b06d20fc426640a180ca0cd404082e7001e14ec9b7816106b20dd2040c081066a028418c80011bd600d4890848e8143020403080a101e20c3418d8a3f147a277427b882d001e20dc4ce853b1f82032481693cb147103c60438f73006a003c6f5873a8143020403082e7010e0c6c0508a5914b60e2452380f1134a50e452f8f57111a3f049e5852c81e346bc4788a5e81430444007852b09e20fdc74c907301fe20cc5128ecf1fce267a043c335006f00dc190408180c2081c032808106320c3418d8a5d14b228f452d8389226a291c9d68a4c81030194040831f062600040318b2700d3256c5924063820a0444050897512f22e446af85310e5e3d6ca0990590f521eb425f84bd00d2018c3f180f10fae04c41968e8f0566021c36591c48143044408283ad0f3e3d0c3ea8133014a0a5c07482b505662e345b386bd071e3e9428f8b4c810301945188a5d0a62211439787a90f661f8c442900914b60c541f88a3d06521f9419d8c7314bd010e6cf9010806f13f429d86d71bd2286c3698c1d0eb61d6404093cd008618cc28d864722a603cc01b406182b209e40308335014105660308335062d034e1128dba80c30184069815586da3db20a8c31b006904fe0c38005002213e4299891f015503762a7803481a7018414081a2802f0cfc7f38e130f6e3d0c7fd8c2315de03740698187182a4c8c65c4009802e00240b5816f266a02bc3208244827b1694190406180c2019409dc30d026b169401a406180c20a041c54061a60a0182091c33b091d01860d58060822b0cf4593410f821e28cc4cc8a36821f0b1c2d49460820710bc5d840c5801e296a061caf312b62e3205cca3112b62972055d13f05fd027e6508bec80f73d546c040738dfe01ca037c609049101ae53f8fbd154901960378065005201aa037c029001e019403789e100ce283c19e88071d3220cc41b80ff0fb2071406b8319018501be186803900ce003c0148065141e14ac2a7816125ea043a032c02900ce019404f85a500f620b4037407b8a5620cc41a8ecf1e863f9c03d409fa08e3612032c0650052019c0378067005202ac5b88039001e153c186816125ea120c5ce83470bf101968ad882c805302e439791a70156003c295853f018a13bc838921f022a29142aa86c50d7e271c30f8833106a3d0c6118029013e103c2098131095e1324265921f114a2284032899b00022ef2032ce8300ca3952062c00f234e019c0558c1b13e9019e00f8acb00364c7c0628067003e2b2c6c840c5803e02ac062872f1596006c6b486550df604d489d8103001e14ac6f5880724c627245e288328207003c6c540c59596163c19d84fd018a1af4819835b091d03167b88f99083a21ea00fd1a7003e))) (q (q (ReplayFast.packedGroup 6 0x46bc582407580020024145801700c20314008804700ea041467683710b4a289c0bb871700fe031c24c9285196501d600080090516005c03080c50022011c082810d06e2169419d8143080e1ee427c807f1f8233341d68b7080c3005c0238009051600040308acf160201d44e8815f042234dc1418afc80eb13e4299807480c30184008837106f20cec0af89e1141e04140888ae880c30044086837106763e743dc8fc1020a040420383ad16e23a945ab405f9f3a1ee47e081050202101c5ac8ea516e9005e00b85a5002e011c004805f006201940308af680bf011c000805f010a0d540418065164e04547fc408580ca0284502405f808e019457b404780120a2c000805f0022011c27c8533015605f438b8071199a02746dd869d124501c638b890302fa13e42a3813f00f63a946d0911d00e202149ae811f219502160f4927f0c86447403c811f26b901fe27c84770a6620ec38b80110a8e01fc0c0817f010a289c9ec8bef0176151c7528fb5017102160bf871709f206bc78485750af61c0c35982c3033a126c04285471d4a3ed417e8ecc80ff004403d807f02064a52062c01102be0d441b740bb9cfa36041248511040902e66e6935d017102160428495213902e617e81f080ff14cc27c807b00fe37340b681f28157011c02f854f0269011e02f80090516011c0be87170132041c04e807b024e025a04ec7170a6613e40be8011051633347ef8dbb0d3a2f4204bc1070002002414592b502be1c5c27c817d0022151c03d8ea51b42040c04b92b6813314cc27c817d00220a2c0008229252a03040038103207e4cec94c409782fa0a2c0008bd126ba4b1c321408182fa00040f2822924fe03e49ae8bd0808f017c0088009051600041bc837102be011c1ac806f80120a2c000801106f21c2c29985e50a02057c2a3801b0df644646b4937905121c9471f806f252a4f34183406f8e2e0044077806f010101f615094210d6e1c82023c05f00120a2c000801106f2057c1b8835900be00241458001003613e4299871700fa011c0d792950eea15b42ba857b010241dc66686991fe5020638b84f90ce63ed424a8ee100f501f629984f900360044004828b00020de40af8547144e05dc90694290a4601f404e8ec920ee33341d19329081101f638b85470102453499481a9093607ac1cc81f100fa0f5a040c53309f200442a38f09256e03f407a85230a1210a42118080810b14cc27c80110a8e06bc784857b0d664c4c04b80819b5e092203dc53309f2004403d8005015501fe008854724fe3e945139329264a50a41028f17248d01ee29980110a8e36ec03d82fe80bf017c03f80090516021401880e5002d01fe004805f00ca0204042803102fa000411d80ed00fd0216004808105160004039403186aa00c2040c16f00ca017c0048081006200d2040c06506aa00d2034c1611aa5017e02f800902fa0004642833b00fe03fc034407f9b06304414a86bd03cd01ce0b092b480d307940f486bd052a1fb2031c1cb0f71017e00b85a5002e002414580010036019402f8d2d00c605841aa92310ef2020c38086630dd205ac9e681e11249018e1bb833b06aa018c4e58af509ee02ec9a685931a6d018e29891270102041407489da80bf019400481ab040e017c031806880bf2b245798af502220e2489a86f115aa121c56f4031990a163a004c0010276037c03f803100be057c4d58073051e33a453491af00122992039ca6109fe292475285ec80bf037c018806514b900c602f828f000201cc004813b00e6057c03f805f19d2037c147801102f20cec2a7800102ce00c2039c07f00be33a414780df000202142a68351023a01cc0078a5f0002031405c834501e1021603f805f19d2037c04291d7002e019401c89a5017604c4019408580fe017c674828f01be019482e813914b5017e06f813b00fe021402f815f002241740b389a7080226b202fc15f00020d4c98f851500be058c9eb84db05f6157480180111cb21b1c6e9408580fe037c09d800102de003c07580f714be003c0ad407f81be04ec0ac807f1482019452e801102be05e44d5833b02223e743dd8797010a29a437b805b0caa02ec1798a57233a10c45248c8914a502164d580011d92033405d8cb6801341dc44a801100120624069407f82b20a3c06f813b00020214008815f02f20cec298815d00fe290c4ce814328c21edc04c8a2880ff056406f813b010a057c008817902ba0cec0008111021e225483b807f030e26b44d0899f0bce1bdc6e4847f0756268a0c3cfbd1f3a2954525940521f505760088ec9019a45cc65e408581be02140008195001e03dc7244131826232f2042c00100ca021451e83552365056606f81971482298409d815914d21bdc0c38a5d02be05720c3c52b001e1234a0489aa82b3037c0cb8a4114c204ec0ac8187067a0fea0acc0df032e2904530813b14ca1bc40ac815f135604441c48cff1492121c529415981be065c5208a6114ba003c24684ef06fa26aa087d1a1021e26a44d6895b02b1043e0888f9d1f7a043c3dc81cb14cd065e0cb8001044d065e06f813b02c2003c51e819701ee297c0adc49d02b5065e09d816106aa065c0c38bac832f04ec0b0811101be003c52c8a5b0de20e245238487226a29320cac0df0109062628085dd0e1607ec318418780720d7c2c740df8276) (ReplayFast.packedGroup 6 0x14ec02780390636419c95c8beb0cbe015426f860b1f7d013e0188049001e005c03f4049807e2b2c0a68066801300c400480490037006c56580308037005c01886fb003629cc2d29231150607fc4dc4009802e00c427e8de90012013c55a80350dbe12e425980ff063a005c029887f1371014e28b8017063a3e340898a82809f00c4024cde900c900260188017001205840078ab5035a00c436f84fd097203fc6f481130639002601a800f0092013c0048c1b136901260188de9006a003c18e8539054e130435e8048801300c46f4831d006a00fc60d812d001201aa024c0ff077220d477f8467009215241ff82e9087a186c04d84210e8501261dc88351dfe012423c89b6809314c41dc883520e613143db90a30fe21ecca0f92de802f012401880691d4a2254230871708ce3e1c0af819b0a9e0e1c00b803521c6240c07f805300fa26c44db89bb00b226ca029c5310e8204840d98136802f01a4018871708460e747c385330a02151c56586fb0b4a163c846801b0eea0d8c1b285230e4a005c9ec893f0cd2014c0f5406980621c5c7c385330a020124034908d01ba006c37d931f1e721b6c1b1836526761c942c8893e80d31c5c18d90e30dbe450a024c8d3033500c60188049006a01d418e80690062006c037931f00f62a1c7b38a7680df01240348075006201bc5398ab124ba0c7203ac069009200c43a0819b156229cc03a80b11ee60cec5418297215a0c9c12986cd17c501d60248031006901be2d28a8280d30124018803500d201bc5584069809201ec04240498062003c01f804900d226c44d7807501021f944e04081935e26c4058833b052e2f8c1ad86cd1c6a0c9412787131be501d601f800f1362514418e4069809200fc0188069144229aa034cc330093003c018807514ed00c6024806900622ac4007852b137a019447884f1019500c60348081009201a40488a8313721bc415480310fba5062048c09100ca003c4788c330f162702048c00f105a20cc7bf804913620194478928f151501a603d806880df44044de406980922a1c0cd93b91d9e3f9c0488f6c809301bc034809100f601244de409182be01ec4de406980d201be01f8ab100de021604089b880df00fc0378ab1007246bc55a8353010a0d0c22682531be902161a190ab10821edc55a8f431ff63d841a980b1063a3d6ca2c8f7101fe0a5435e810a80df01bc1a8811d025d01be01f89b903ea2ac470e8085156a0d4c0374085868e064485f4081801e0204539895b063a020ea1c80348103003c0418081061a024454e80b3010902464658fa50dca0c72042c039014a31d2040c0830072003c54181990101020e0078a9100da00e404184e51831020e01c8e4881033e6c54e407b80f63db4034853302be26cc7ef89bb03361d04752864f0166439203dc06900f6440427c85330f4a1ef40cd895b135e0c64113407b80d201eca0689c080f701a403d940d137601a427c8533033633342ae89b5093202fc4db407b80d2066c299807b01922234a07807d82be270203dc19b00f601f4059867b0e82193c7ae8aa480fb122c2e880d7033501ee0cd84f90a66157c3338aad0dda03244468fb680d310ec0cd400d844601a400680210fce342c6b1829100f900360348001175e21c41b38291001901a6000835d1172067a023c001118100fe0238069061a0c4c18a803f00f6012c000827b063900fe034830d0002153c7b9803f001e01fe6f5891a807f01a41868313007e14ec0008435024a37ac1114069801e153c034407d82ea417203dc00f146a26ac5108a6480eb46d44de407384f6363c6bd82631ae501c613e844c805f00bc059405f90e2017c3f3406fa82e4342031ced905b1018684688c280bf023486a405d9a1e35bc10d8c44809f306c55240478e820192021cb0315fe2b74387855080630d240318fe6802f1bf4668400180020cd40b840098d7a1302000c0170086240c021801700120a2c000803101e6057c6428acb06b100c603280430012005c0be804705160004593811101da00c45ca873106821bdc0278b8d0cb21dac4468fc11fba2d342fa817325d500c61458001006201ca021c017247a0024145804300ba321402f84f90a661c5c04e8fdf09323aec17e8e5680bf002402e801700860a2c000807080bb010c004801700ba1c5c04e8107013101760218009002e05f491e828b09f214cc04b807b027e030404040438086002400b8047051601945c880e5190a28141a981228087002400b80470516000495a8c8502c20cec0328355172204f45934017808e00241458001002e004403080f302be0dc419d804313a2017402f864d22f62bf40a38ada80bf274419d8143159e1efc449927a80bb005c03780608087005c000800905160184079815f0022011c021864d22f6041402e8a0b13da01b41418c071b9a339202ec047002e0004004828b00c203cc0af80430c9a00442d28105013e140422a86ff06e20cec2f28547021a050c02f87b70a6607ec7a18ffb0e624abc1958133052a07d404d819d266a09242c286271dce1824048805c8087005c000800905160184079815f0a020044023807d0086344c4f0404380120a2c00b8011000201841b8833b008e04347ce87b91f820414080840700de017c0708ea50085018600b804700120a2c0008061018a01d458089d10b4a)) (q (ReplayFast.packedGroup 6 0xd742678ca50012015c1e94017800200b4034818d0046005c01c8ca5287200241e9805d00ca019c08b829f099e22643af8cbf0d9e0aac02c4069800202ca033c35b005a00e4000805d00120f4c3b78001194a002414f84cf04fa21a2032c0010055017601c803f0105015e1b38057009100b60118001005a0d74455802d06ce008c01c835d00ae0004004805b07a601743a8898a80bb00b401180010012051402dc00100723b6411993c1122d00b60008039005a3b649e08e4d122d00b6011802d000200241178870805b008c0164059834201cc2cd4057822e16b414f400380060f02014c751005101562b8857e805b0004016405380021b840044035855200d2026cccb1aa20ac4681404999962074681401d86d6000400e8008805b315c00440218b0236b2009cdad005a39b2003c013000200e446f8043000200240108043000e35ba021c023009d004e0098031800200241e981d8802700c40098007007200040ec80b5054a3b4c35c4031800e00a2009c0070002002401880430026113a021c007006200e400080431f62228a021c00100120d9c1b487e68063005c0188367009100c602680011daa014c018805700aa010c0fe809503b21d4c291405589c2137c182805480af055ca1b4055800e0004004928909b900c60008ed500224b1470e92ef094e00c46d9405380860004003800906b60d740ec87530e9a014c02a8baf00021fdc004405580023b545dc872c80a7014c0ab80551c1e086c6324055842a225a029c8a710d1013600094168093001c000800906d221c2021c001000e076429d94170ead001e00088290002002432783d30ea2489c01c80071936010c2d280b107aa0a841ad80528087010c1b380010072001c64d864f004600243a887551232315a021c04d0092000432780230022021c00380010012193c3a8803919360f4c913835d00a64d0c3b64007809a0124000864f0ea21d5401c80110012001c1b3835b062602c40218919126e25aa003c0010c9e00241e98751244e00e402a82a52686001c987876c80ab0004327800907a61d440fb82af0236262a026c049000201343274053800200240f08fb1152d0136a1c80f68093000432780091bd60f4a021c11b279100c6021803108de11e45b1404388f612142468b5a80632ddc2418b5c803b34cc687820f1889006e00e89cd00365034579401d80362bcc299801d15ae4e0c7528600803b006c579871708ce13e40008009014604341de84f500da00745758fb5039a2b8200ec0bd01ce43aa00dc01b003a2bf400092190011007600789cd208e2bfc3ef80b08037003c4e64019800220a200bc001175d002e20580a70c52193c0598c808007005c007803f0062006c1c0801901fe245c35e800324d222a2001c00300620e0400c80ff122e1b9400b803f003613bc9668a211229000e0188381003203fc48b86e50d7a2fe400b852b001e00fc29d88b50016006c00188bd1442010a00cc017003613bc00080090146421200bc01b006214ec45a8bfd130e1bb400093cf0011002e0188bdf0016006405780170092007400080310072014c1c2804d0a921d346e380fb001615bc004819302f60164111401d802e00e4005801d0211014e0188381001600747bd4017802e01262be80190409005e005801900622f7c057803117be002c2b780010012248402b8291031e005a018c04900ca0004004857d0ade19447f580311306257431480a9192100c61c08011128200c2024c00100160064056804d07020e142be856f0a720122014c0010012014c1b5805c8037000c02d8993003600a44bd401b8002016c1c0800b0afa00642b78011128202b400d805480b7000c287853b000600fc007852b116a251c45b89952812016c23386551279015e2b781d70d4224f2029c001036a0022001c381001615f400c856f000202b458580030402015c385830f1bd219242558053052617d4a178d790002002c00c80ad001201a4029405986ce228a001c00100160064056804d070a15f41c18201000628b4650806708c9000e2be80010032080400580ad001215bc02c800300a60a440c780698062004e1b581448007000c35086971279000e2be80010032080400585770ade085c0c98013063e17c4001917b2239004e026800b0aee004c03b81a517e201a424b88c880d3471c46440598afa000400c8201001602b400485770ade004c1a881a900b2019c06791c7029e01e4956818f00d21a5c62b40698002014c1ae803080cf1a5434d805280b300040058019015a00240268549070a15bc009893d18761fd4249815300f24ab40c7805900ce0d74854844e80cf006490d86a1006101662be856f03b20156328803080a70004004800b0ade007c22780390325013e00081d880934af421e84930c9500c62be80190402005a00fc20d0492002200dc04d07020e14a3f401784960524004c031002e002400f88f5003603dc55a8049006a013c18e872b00a626e436f8449150621fc95780ff052a042a029c531003e005c00d803500922ad40298a831eae0a6444582950281014e00f801b006a012400480310dfe0d4408e83090dbe014c07684fd1db20724188405386a2012401886ff023a0c1414a801f002e006c1e78ab4809f0e045f586e28093007c00d81510061007e018804909fa00241c0801f0dae) (ReplayFast.packedGroup 6 0x210006004400040038002000c01a802300e20002001c0230006000400694768007002408c8003004600140008049005d000e0018022800b000400f802d0012153c2a381db00ba00942ac815f001e002c03c8007039200140498164801f007c35580130076005a006c9df00e100260008023002a0024013818503060a440e1806d001e008c015815f000200c40668b2f00320032007c0230056057c00485470002016403b94770a6a00f400e80230a6a000c0078547000201cc00d80510c2210c49438ad3198500160028028802b001400a4031800a0992017c0051241007e002801e805700141b94027800a0dc2012c00506f1006e00d8000804700140128021800201240008005124d006e00293e2802700b40498037009500460028060801b084c002c043000a34cc0068c450002082c01f400d802200e4000806b1e0651dc1b58369004600bc0188039001a1db44518439008100460008005007220443c78d5306ce0042006c005120a00344884011800a34cc68782091a850036002890511a230fa002c0050001001e0088e791cee1a04712400580920014016943b00ce013404a800705220032003c36b000e017c2018441201e0e440a54005809200e402780230a76004c03480050eae00ac51393c910e10016009804f00d2008c00288708027013c01180670072013c29d8871005a015c0228443011a011a008ce7b1c5219f43448e2a801314cc27c80130012435c0138019085e12d4513801b000201d400880651e4d004e000807500220edc00d80128013000403a80210022006c0048027800201d4029801b800201ac01394768013002400d40138032004a010c02100ea0002010c0330ad6000400880210002014e0088012805300a443e8d228053221c437400d801a013a013cf031445008603d944c8013183c7934003844e0024001801100a605541134003844e00641db805500424e5c001402180320edc000805503a614d411380110ac2158c26c84330042168c014877b1a22009a014c0010a960d8402e802880ab00641db82270b3e3db4001c0010fe60d8c02a8063000500ce2cf93970031008600d80630e7a1dd200bc0170ab22a8a00cc0190146000200cc06f0086000403480191242008402d806f06d61c7435087170065016e0008007003201bc034805b06ca248202dc00100fa016c00c806918c6324c1348c8a80430064037806900020084034801902f6000203ec5a3003201a4000817b0002168c00c806f00d200861b5802080df00040348cba80db151c299805c80c3004c033944c8013000427c853300ea0c6400440218042318a02ec02d009a02dca1d404b82ca126406640418b3e10dc03e403f8096354a00ac01500010026030800880532484014403d811e01b200bc03d183e005c03f8bd6807b00fc01e4017802e1aec60f40178d760102002c0050ea2005a002c05d000a50ec01c806f11aa0da41dd407f81b603545e6403f81b200fa01ecc2b01c600f203ec6b5283900fe35d8c2b01a231aa007c00b007e27748d1800b001e00fc4ee878b141901ee103919680c7081c77d4055840e0152030c20700c500261038060800300040044079840e16f2017c207005d01de103808a80eb081c6d14073840e3462038c207128101be103874480db081c8d8406b840e1dba033c207175d0196103812a80bf081c0c6405d840e51ca02dc207223d0166103914480af081c846404d840e505a024c2071051011e10392dc8077081c93c4037840e194a01ac2071db100b61038ed48057081c75e40298486002200dc2070c95005e10381d88017005c01a800b0036000400480a30022320c0598ea50986306400e806d16a5007600085a0801700040048741002e0044397801d001600a47a48a0c8053000400480a30a62341c4f981ef0d7a3e9478489e901fe2f6a00ec01700020024008801d067601c200ec017000200240af80111156484a00bc001002e00745c7800902d22e3200ec01d13ba00a400b8b8d0e5e0004004853100560c3487c829527324bcc3d4402b802e00744ee80c302522e2a014c017171a1cbc0008089001100760008009002e076419e8070802f005c19d80b1068a2e3a00bc0170072123a00bc0370036005c5c785a506aa27740ff8a00802f00dc00d87311a9200040048351011100560ee8319040e368c019400d8072008c0068015003a003400b802300720004004802d00522ea4680802b10e21e5462b402b80462ea4000800907a601a4045802b031a331468687510e9a4cdc3f3402d80020024389829f0ede315a014c00d0046000400483d3005a34d415682ab1a8233243a88028805b000400483d3001a005c0118215286a008c000800900521d3c3aa802b18ae2e9444e402b804600a43a78001001201a40458203175610aa014c00100be002200ec0390b4a00fc07b40158002002464d8ca503160eea006c01500b600341b3800100120f4c014898a802b005435a857b00b600341b38023000200241e98039009a289c100801c802b016c00683670046000400483d300720a949a18015009a1d440de400d807200046528367004600241e9876f001a00ec0268ed3009100360008293000200e465283d5002e008c0048047001a011c000876f00561f6c1ae8023001206842684017804600b40008039002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30022 : (runProg 6 (evenMask 217) (s30022,get4 s30022 0) p30022).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6263 := (m.poolC false [15, 30] [46] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [27, 30] [40] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h12 h14 h16 h23 h28 h29 h30 h64 h72 h76 h78 h87 h93 h96 h106 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u42 := (R u106 Z2155 106)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u105 := (R u109 (R u107 (R u106 Z2129 106) 107) 109)
  have good : Claims4 f s30022 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3651,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1091 u87 87),Z5303,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u109 Z1924 109),Z6810,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2680,(R (R Z7629 u64 64) u128 128),Z2680,Z2680⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3876,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u23 (R u8 Z1207 8) 23),Z5447,(R u23 (R u8 Z1207 8) 23),(R u23 (R u8 Z1207 8) 23)⟩,⟨Z2063,(R Z7005 u30 30),Z2063,Z2063⟩,Z2844⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4360,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨Z1407,Z5650,Z1407,Z1407⟩,⟨(R u107 Z2274 107),(R Z7296 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u107 Z3037 107)⟩,⟨⟨Z922,Z4703,Z922,Z922⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5848,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2518 113),(R Z7414 u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3686,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1122,Z5323,Z1122,Z1122⟩,⟨Z1969,(R (R Z6882 u64 64) u128 128),Z1969,Z1969⟩,⟨Z2745,(R (R Z7666 u64 64) u128 128),Z2745,Z2745⟩⟩,⟨⟨(R u14 (R u8 Z258 8) 14),Z4201,(R u14 (R u8 Z258 8) 14),(R u14 (R u8 Z258 8) 14)⟩,⟨(R Z1302 u93 93),Z5485,(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2092,Z7091,Z2092,Z2092⟩,Z2882⟩,⟨⟨(R Z559 u76 76),Z4444,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R Z1463 u76 76),Z5691,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u109 Z2327 109),(R Z7320 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3101 u128 128)⟩,⟨⟨(R Z983 u87 87),Z5200,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1780,Z5997,Z1780,Z1780⟩,⟨(R u113 Z2554 113),(R Z7448 u28 28),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3765,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1141,Z5361,Z1141,Z1141⟩,⟨Z1993,(R Z6926 u16 16),Z1993,Z1993⟩,⟨Z2776,(R (R Z7711 u64 64) u128 128),Z2776,Z2776⟩⟩,⟨⟨(R u23 Z320 23),Z4256,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1340,Z5508,Z1340,Z1340⟩,⟨(R u43 Z2212 43),Z7167,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2950⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4488,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 Z1585 29),Z5798,(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7341 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3158⟩,⟨⟨(R Z1014 u28 28),Z5221,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1843,(R (R (R Z6600 u30 30) u64 64) u128 128),Z1843,Z1843⟩,⟨(R u113 Z2616 113),Z7508,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3491⟩⟩,⟨⟨⟨Z141,Z3831,Z141,Z141⟩,⟨(R u23 Z1158 23),Z5413,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2046,Z6967,Z2046,Z2046⟩,⟨(R u23 Z2807 23),(R Z7784 u30 30),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u8 Z369 8),Z4322,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1357,Z5628,Z1357,Z1357⟩,⟨(R u107 Z2237 107),Z7223,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u106 Z2989 106)⟩,⟨⟨(R (R (R Z825 u72 72) u76 76) u78 78),Z4640,(R (R (R Z825 u72 72) u76 76) u78 78),(R (R (R Z825 u72 72) u76 76) u78 78)⟩,⟨(R u96 Z1656 96),Z5821,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R Z2484 u128 128),(R Z7372 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩,(R Z3210 u128 128)⟩,⟨⟨Z1031,Z5256,Z1031,Z1031⟩,⟨Z1880,(R Z6766 u16 16),Z1880,Z1880⟩,⟨Z2661,Z7574,Z2661,Z2661⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3658,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1096,Z5307,Z1096,Z1096⟩,⟨Z1939,Z6821,Z1939,Z1939⟩,⟨(R u113 Z2708 113),(R Z7644 u28 28),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3881,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u8 Z1220 8),Z5452,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u8 Z2067 8),Z7013,(R u8 Z2067 8),(R u8 Z2067 8)⟩,Z2853⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4364,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1411,Z5675,Z1411,Z1411⟩,⟨(R u45 Z2303 45),(R Z7301 u16 16),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u107 Z3045 107)⟩,⟨⟨Z927,Z4712,Z927,Z927⟩,⟨(R Z1753 u42 42),Z5852,(R Z1753 u42 42),(R Z1753 u42 42)⟩,⟨(R u49 Z2525 49),Z7423,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3722,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1127,Z5340,Z1127,Z1127⟩,⟨Z1975,(R Z6892 u30 30),Z1975,Z1975⟩,⟨Z2754,(R (R Z7684 u64 64) u128 128),Z2754,Z2754⟩⟩,⟨⟨(R u14 Z267 14),Z4208,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1307,Z5491,Z1307,Z1307⟩,⟨(R Z2100 u72 72),(R Z7109 u30 30),(R Z2100 u72 72),(R Z2100 u72 72)⟩,(R Z2891 u128 128)⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4452,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R (R u29 (R Z1489 u13 13) 29) u30 30),Z5701,(R (R u29 (R Z1489 u13 13) 29) u30 30),(R (R u29 (R Z1489 u13 13) 29) u30 30)⟩,⟨(R u45 Z2332 45),(R Z7324 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3105⟩,⟨⟨(R Z988 u87 87),Z5205,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u43 Z1802 43),(R Z6236 u16 16),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2558 113),(R Z7457 u30 30),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3793,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1145,Z5388,Z1145,Z1145⟩,⟨Z2012,Z6934,Z2012,Z2012⟩,⟨Z2781,(R (R (R (R Z7740 u28 28) u30 30) u64 64) u128 128),Z2781,Z2781⟩⟩,⟨⟨(R Z348 u72 72),Z4280,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1345,Z5593,Z1345,Z1345⟩,⟨(R u43 Z2217 43),(R Z7176 u16 16),(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z2961⟩,⟨⟨Z752,Z4506,Z752,Z752⟩,⟨(R u23 Z1589 23),Z5807,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7345 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z3183 u30 30)⟩,⟨⟨Z1019,Z5240,Z1019,Z1019⟩,⟨Z1858,Z6713,Z1858,Z1858⟩,⟨Z2633,Z7517,Z2633,Z2633⟩,Z3510⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3858,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨(R u23 Z1163 23),Z5417,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2050,Z6974,Z2050,Z2050⟩,⟨Z2819,(R (R (R Z7790 u30 30) u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4337,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1371,Z5633,Z1371,Z1371⟩,⟨(R u107 (R Z2241 u105 105) 107),(R Z7239 u30 30),(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,Z2994⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4656,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 Z1663 96),Z5831,(R u96 Z1663 96),(R u96 Z1663 96)⟩,⟨(R u113 Z2506 113),(R Z7383 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3236 u64 64)⟩,⟨⟨Z1035,Z5281,Z1035,Z1035⟩,⟨Z1885,Z6779,Z1885,Z1885⟩,⟨Z2666,Z7583,Z2666,Z2666⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3671,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1102,Z5311,Z1102,Z1102⟩,⟨Z1955,(R (R Z6838 u64 64) u128 128),Z1955,Z1955⟩,⟨(R u113 Z2718 113),(R (R (R Z7651 u28 28) u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3885,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1245 96),Z5476,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2077,(R (R Z7033 u64 64) u128 128),Z2077,Z2077⟩,(R Z2866 u64 64)⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z4368,(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨Z1443,Z5679,Z1443,Z1443⟩,⟨(R u109 Z2313 109),(R Z7307 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨Z933,Z4720,Z933,Z933⟩,⟨(R u106 Z1768 106),Z5866,(R u106 Z1768 106),(R u106 Z1768 106)⟩,⟨(R u49 Z2529 49),Z7429,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1131,Z5347,Z1131,Z1131⟩,⟨Z1982,(R Z6907 u28 28),Z1982,Z1982⟩,⟨Z2764,(R Z7693 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R Z296 u72 72),Z4234,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1327,Z5500,Z1327,Z1327⟩,⟨(R u106 Z2201 106),(R (R Z7117 u64 64) u128 128),(R u106 Z2201 106),(R u106 Z2201 106)⟩,(R u113 Z2921 113)⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4460,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u96 Z1556 96),Z5705,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z7330 u16 16),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z993,Z5210,Z993,Z993⟩,⟨(R u107 Z1818 107),(R Z6261 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2578 49),(R (R Z7467 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3810,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u23 Z1150 23),Z5394,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2021,Z6942,Z2021,Z2021⟩,⟨Z2785,(R (R (R Z7765 u28 28) u64 64) u128 128),Z2785,Z2785⟩⟩,⟨⟨(R u8 Z354 8),Z4295,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1349,Z5597,Z1349,Z1349⟩,⟨(R u43 Z2224 43),Z7189,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u106 Z2975 106)⟩,⟨⟨Z762,Z4602,Z762,Z762⟩,⟨(R u96 Z1604 96),Z5811,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R Z2456 u64 64),(R (R Z7360 u16 16) u28 28),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3202⟩,⟨⟨Z1023,Z5245,Z1023,Z1023⟩,⟨Z1863,Z6725,Z1863,Z1863⟩,⟨Z2645,(R Z7531 u30 30),Z2645,Z2645⟩,Z3540⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3862,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u23 Z1167 23),Z5436,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2054,(R (R Z6981 u64 64) u128 128),Z2054,Z2054⟩,⟨(R Z2835 u87 87),(R (R (R Z7796 u30 30) u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R Z429 u13 13),Z4344,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R Z1384 u28 28),Z5637,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u43 (R u12 Z2249 12) 43),(R Z7255 u28 28),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4672,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R u96 Z1673 96) u128 128),Z5835,(R (R u96 Z1673 96) u128 128),(R (R u96 Z1673 96) u128 128)⟩,⟨(R u113 Z2510 113),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3252⟩,⟨⟨Z1040,Z5285,Z1040,Z1040⟩,⟨Z1889,Z6793,Z1889,Z1889⟩,⟨Z2672,(R Z7595 u28 28),Z2672,Z2672⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3680,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1111,Z5318,Z1111,Z1111⟩,⟨Z1965,(R (R (R Z6855 u30 30) u64 64) u128 128),Z1965,Z1965⟩,⟨(R u113 Z2726 113),(R Z7657 u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z244,Z4190,Z244,Z244⟩,⟨(R u29 Z1266 29),Z5480,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2083,(R (R Z7059 u16 16) u30 30),Z2083,Z2083⟩,Z2872⟩,⟨⟨(R u107 Z554 107),Z4434,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u96 Z1450 96),Z5686,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u109 Z2319 109),(R Z7312 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3087⟩,⟨⟨(R u23 Z954 23),Z5193,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨(R u106 Z1772 106),Z5870,(R u106 Z1772 106),(R u106 Z1772 106)⟩,⟨(R u113 Z2550 113),(R Z7435 u30 30),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3761,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1137,Z5354,Z1137,Z1137⟩,⟨Z1989,(R Z6920 u16 16),Z1989,Z1989⟩,⟨Z2772,(R Z7701 u30 30),Z2772,Z2772⟩⟩,⟨⟨Z300,Z4246,Z300,Z300⟩,⟨Z1334,Z5504,Z1334,Z1334⟩,⟨(R u106 (R Z2205 u105 105) 106),(R Z7137 u30 30),(R u106 (R Z2205 u105 105) 106),(R u106 (R Z2205 u105 105) 106)⟩,(R u113 Z2937 113)⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),Z4468,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30)⟩,⟨(R (R Z1570 u78 78) u93 93),Z5793,(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R (R Z7334 u16 16) u30 30),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,(R u109 Z3139 109)⟩,⟨⟨Z1001,Z5217,Z1001,Z1001⟩,⟨(R u107 Z1830 107),Z6304,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2604 113),(R Z7492 u30 30),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u23 Z1154 23),Z5408,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2038,Z6959,Z2038,Z2038⟩,⟨(R u23 Z2796 23),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R u8 Z360 8),Z4306,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1353,Z5622,Z1353,Z1353⟩,⟨(R u107 Z2229 107),Z7204,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2985⟩,⟨⟨Z774,Z4616,Z774,Z774⟩,⟨(R (R Z1624 u87 87) u93 93),Z5816,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨Z2476,(R (R Z7367 u16 16) u30 30),Z2476,Z2476⟩,(R Z3206 u128 128)⟩,⟨⟨Z1027,Z5251,Z1027,Z1027⟩,⟨Z1875,(R Z6739 u30 30),Z1875,Z1875⟩,⟨Z2650,Z7567,Z2650,Z2650⟩,Z3572⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3868,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1201,Z5441,Z1201,Z1201⟩,⟨(R u8 Z2058 8),(R Z6996 u28 28),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R Z2839 u87 87),(R (R Z7847 u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u65 Z446 65),Z4352,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1397,Z5646,Z1397,Z1397⟩,⟨(R u107 (R u106 Z2269 106) 107),(R (R Z7271 u64 64) u128 128),(R u107 (R u106 Z2269 106) 107),(R u107 (R u106 Z2269 106) 107)⟩,(R u107 Z3028 107)⟩,⟨⟨Z907,Z4699,Z907,Z907⟩,⟨(R (R u96 Z1677 96) u128 128),Z5844,(R (R u96 Z1677 96) u128 128),(R (R u96 Z1677 96) u128 128)⟩,⟨(R u113 Z2514 113),Z7406,(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u29 (R u23 Z1056 23) 29),Z5291,(R u29 (R u23 Z1056 23) 29),(R u29 (R u23 Z1056 23) 29)⟩,⟨(R u45 Z1899 45),Z6800,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2676,(R Z7602 u30 30),Z2676,Z2676⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3653,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1093 u93 93),Z5304,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u109 Z1925 109),Z6812,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2682 49),(R Z7633 u28 28),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z194,Z3878,Z194,Z194⟩,⟨(R u23 (R u8 Z1211 8) 23),Z5449,(R u23 (R u8 Z1211 8) 23),(R u23 (R u8 Z1211 8) 23)⟩,⟨(R u8 Z2064 8),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u8 Z2064 8),(R u8 Z2064 8)⟩,Z2846⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4361,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨Z1408,Z5651,Z1408,Z1408⟩,⟨(R u107 Z2276 107),(R (R Z7297 u16 16) u28 28),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u107 Z3041 107)⟩,⟨⟨Z923,Z4704,Z923,Z923⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5849,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2519 113),Z7415,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3688,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1123,Z5324,Z1123,Z1123⟩,⟨Z1970,(R Z6885 u16 16),Z1970,Z1970⟩,⟨Z2748,(R (R Z7677 u64 64) u128 128),Z2748,Z2748⟩⟩,⟨⟨(R u14 (R u8 Z261 8) 14),Z4202,(R u14 (R u8 Z261 8) 14),(R u14 (R u8 Z261 8) 14)⟩,⟨Z1304,Z5486,Z1304,Z1304⟩,⟨(R Z2097 u72 72),Z7095,(R Z2097 u72 72),(R Z2097 u72 72)⟩,(R Z2888 u128 128)⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4449,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 Z1477 29),Z5698,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R Z2328 u105 105) 109),(R Z7321 u16 16),(R u109 (R Z2328 u105 105) 109),(R u109 (R Z2328 u105 105) 109)⟩,Z3102⟩,⟨⟨(R Z984 u87 87),Z5201,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1784,Z6033,Z1784,Z1784⟩,⟨(R u113 Z2555 113),(R Z7449 u28 28),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3769,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1142,Z5362,Z1142,Z1142⟩,⟨Z1994,(R Z6928 u16 16),Z1994,Z1994⟩,⟨Z2778,(R (R Z7722 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨Z341,Z4262,Z341,Z341⟩,⟨Z1342,Z5589,Z1342,Z1342⟩,⟨(R u43 Z2213 43),(R (R Z7171 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2953⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4494,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 (R u23 Z1586 23) 29),Z5799,(R u29 (R u23 Z1586 23) 29),(R u29 (R u23 Z1586 23) 29)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z1016,Z5235,Z1016,Z1016⟩,⟨Z1847,Z6616,Z1847,Z1847⟩,⟨(R u113 Z2617 113),(R (R Z7511 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3842,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨(R u23 Z1159 23),Z5414,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2047,(R (R Z6970 u64 64) u128 128),Z2047,Z2047⟩,⟨Z2815,(R (R (R Z7786 u30 30) u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u8 Z372 8),Z4324,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1358,Z5629,Z1358,Z1358⟩,⟨(R u107 Z2238 107),(R Z7228 u28 28),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2990⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4642,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1657 96),Z5828,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R Z2485 u128 128),(R Z7373 u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩,(R Z3232 u64 64)⟩,⟨⟨Z1032,Z5257,Z1032,Z1032⟩,⟨Z1882,(R Z6767 u16 16),Z1882,Z1882⟩,⟨Z2662,(R (R Z7577 u64 64) u128 128),Z2662,Z2662⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3660,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1098,Z5308,Z1098,Z1098⟩,⟨Z1943,Z6823,Z1943,Z1943⟩,⟨(R u113 Z2712 113),(R Z7645 u28 28),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3882,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1238 96),Z5453,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u8 Z2068 8),(R (R Z7015 u64 64) u128 128),(R u8 Z2068 8),(R u8 Z2068 8)⟩,Z2856⟩,⟨⟨Z512,Z4365,Z512,Z512⟩,⟨Z1412,Z5676,Z1412,Z1412⟩,⟨(R u45 Z2306 45),(R Z7303 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3047⟩,⟨⟨Z930,Z4714,Z930,Z930⟩,⟨Z1754,Z5863,Z1754,Z1754⟩,⟨(R u49 Z2526 49),(R Z7424 u28 28),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3733,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1128,Z5343,Z1128,Z1128⟩,⟨Z1979,Z6895,Z1979,Z1979⟩,⟨Z2757,(R (R Z7686 u64 64) u128 128),Z2757,Z2757⟩⟩,⟨⟨Z292,Z4220,Z292,Z292⟩,⟨Z1315,Z5492,Z1315,Z1315⟩,⟨(R Z2101 u72 72),Z7110,(R Z2101 u72 72),(R Z2101 u72 72)⟩,(R Z2892 u128 128)⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4454,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R (R u29 (R Z1490 u13 13) 29) u30 30),Z5702,(R (R u29 (R Z1490 u13 13) 29) u30 30),(R (R u29 (R Z1490 u13 13) 29) u30 30)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z7325 u16 16),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,(R u45 Z3108 45)⟩,⟨⟨Z989,Z5206,Z989,Z989⟩,⟨(R u43 Z1804 43),(R Z6244 u16 16),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨Z2574,(R Z7459 u30 30),Z2574,Z2574⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3794,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1146,Z5389,Z1146,Z1146⟩,⟨Z2017,(R Z6936 u28 28),Z2017,Z2017⟩,⟨Z2782,(R Z7741 u28 28),Z2782,Z2782⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4284,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1346,Z5594,Z1346,Z1346⟩,⟨(R u43 Z2218 43),(R (R Z7178 u16 16) u28 28),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z2964⟩,⟨⟨Z755,Z4508,Z755,Z755⟩,⟨(R u23 Z1590 23),Z5808,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z1020,Z5242,Z1020,Z1020⟩,⟨Z1859,(R Z6715 u16 16),Z1859,Z1859⟩,⟨Z2636,(R Z7523 u28 28),Z2636,Z2636⟩,Z3512⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3859,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨(R u23 Z1164 23),Z5431,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2051,Z6976,Z2051,Z2051⟩,⟨Z2821,(R Z7791 u30 30),Z2821,Z2821⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4338,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R Z1381 u28 28),Z5634,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2242,(R (R Z7247 u64 64) u128 128),Z2242,Z2242⟩,Z2999⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4664,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 Z1665 96),Z5832,(R u96 Z1665 96),(R u96 Z1665 96)⟩,⟨(R u113 Z2507 113),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3237⟩,⟨⟨Z1036,Z5282,Z1036,Z1036⟩,⟨Z1886,Z6781,Z1886,Z1886⟩,⟨Z2667,Z7584,Z2667,Z2667⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3672,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1105,Z5312,Z1105,Z1105⟩,⟨Z1959,(R (R (R Z6847 u28 28) u64 64) u128 128),Z1959,Z1959⟩,⟨(R u113 Z2719 113),(R Z7652 u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3886,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1250 u72 72) u87 87),Z5477,(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨Z2078,(R (R Z7035 u64 64) u128 128),Z2078,Z2078⟩,Z2867⟩,⟨⟨(R u43 Z531 43),Z4422,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u96 Z1444 96),Z5683,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u109 Z2315 109),(R Z7308 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3076 u28 28)⟩,⟨⟨Z934,Z4724,Z934,Z934⟩,⟨Z1769,Z5867,Z1769,Z1769⟩,⟨(R u49 Z2530 49),Z7430,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3758,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1132,Z5349,Z1132,Z1132⟩,⟨Z1985,(R (R Z6916 u64 64) u128 128),Z1985,Z1985⟩,⟨Z2769,(R Z7695 u28 28),Z2769,Z2769⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4236,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R (R Z1328 u28 28) u30 30),Z5501,(R (R Z1328 u28 28) u30 30),(R (R Z1328 u28 28) u30 30)⟩,⟨(R u106 (R Z2202 u105 105) 106),(R (R Z7128 u28 28) u30 30),(R u106 (R Z2202 u105 105) 106),(R u106 (R Z2202 u105 105) 106)⟩,(R u113 Z2924 113)⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),Z4462,(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨(R u96 Z1558 96),Z5706,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z995,Z5213,Z995,Z995⟩,⟨(R u107 Z1819 107),(R Z6263 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2579 49),(R (R Z7478 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3811,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u23 Z1151 23),Z5395,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2025,(R (R Z6945 u64 64) u128 128),Z2025,Z2025⟩,⟨Z2786,(R (R (R Z7768 u28 28) u64 64) u128 128),Z2786,Z2786⟩⟩,⟨⟨(R u8 Z356 8),Z4296,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1350,Z5617,Z1350,Z1350⟩,⟨(R u43 Z2225 43),(R Z7192 u28 28),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u106 Z2978 106)⟩,⟨⟨Z764,Z4604,Z764,Z764⟩,⟨(R u96 Z1605 96),Z5812,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R Z2457 u16 16),(R (R (R (R Z7361 u16 16) u28 28) u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3203⟩,⟨⟨Z1024,Z5246,Z1024,Z1024⟩,⟨Z1864,(R (R Z6730 u64 64) u128 128),Z1864,Z1864⟩,⟨Z2646,(R (R (R Z7538 u30 30) u64 64) u128 128),Z2646,Z2646⟩,Z3553⟩⟩,⟨⟨⟨Z177,Z3863,Z177,Z177⟩,⟨(R u23 Z1168 23),Z5438,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2055,(R Z6983 u30 30),Z2055,Z2055⟩,⟨(R Z2836 u87 87),(R (R Z7807 u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u65 Z434 65),Z4349,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1385 u28 28),Z5643,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2250 43),(R (R (R Z7256 u28 28) u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u43 Z3011 43)⟩,⟨⟨Z883,Z4696,Z883,Z883⟩,⟨(R (R u96 Z1674 96) u128 128),Z5836,(R (R u96 Z1674 96) u128 128),(R (R u96 Z1674 96) u128 128)⟩,⟨(R u113 Z2511 113),Z7399,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3255⟩,⟨⟨Z1041,Z5288,Z1041,Z1041⟩,⟨Z1890,Z6794,Z1890,Z1890⟩,⟨Z2673,(R (R (R Z7596 u28 28) u64 64) u128 128),Z2673,Z2673⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3682,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1114,Z5319,Z1114,Z1114⟩,⟨Z1966,Z6860,Z1966,Z1966⟩,⟨Z2734,(R (R (R Z7659 u30 30) u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨Z247,Z4191,Z247,Z247⟩,⟨Z1278,Z5481,Z1278,Z1278⟩,⟨Z2086,(R Z7060 u16 16),Z2086,Z2086⟩,Z2876⟩,⟨⟨(R u107 Z556 107),Z4435,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u96 Z1452 96),Z5688,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u109 Z2320 109),(R Z7314 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3098⟩,⟨⟨Z960,Z5195,Z960,Z960⟩,⟨(R u106 Z1774 106),Z5871,(R u106 Z1774 106),(R u106 Z1774 106)⟩,⟨(R u113 Z2551 113),Z7436,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3401⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3762,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1138,Z5355,Z1138,Z1138⟩,⟨Z1990,(R (R Z6922 u16 16) u28 28),Z1990,Z1990⟩,⟨Z2773,(R Z7703 u30 30),Z2773,Z2773⟩⟩,⟨⟨(R u23 (R u8 Z308 8) 23),Z4248,(R u23 (R u8 Z308 8) 23),(R u23 (R u8 Z308 8) 23)⟩,⟨Z1335,Z5505,Z1335,Z1335⟩,⟨(R u106 (R Z2206 u105 105) 106),(R Z7139 u30 30),(R u106 (R Z2206 u105 105) 106),(R u106 (R Z2206 u105 105) 106)⟩,(R Z2942 u105 105)⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u30 30),Z4478,(R (R u14 (R Z696 u13 13) 14) u30 30),(R (R u14 (R Z696 u13 13) 14) u30 30)⟩,⟨Z1572,Z5794,Z1572,Z1572⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z7335 u16 16),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,(R u109 Z3143 109)⟩,⟨⟨Z1002,Z5218,Z1002,Z1002⟩,⟨Z1833,(R Z6537 u28 28),Z1833,Z1833⟩,⟨(R u113 Z2605 113),(R Z7502 u28 28),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3826,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u23 Z1155 23),Z5409,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2041,(R Z6961 u28 28),Z2041,Z2041⟩,⟨(R u23 Z2797 23),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R u8 Z363 8),Z4308,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1354,Z5623,Z1354,Z1354⟩,⟨(R u107 Z2230 107),Z7215,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u106 Z2986 106)⟩,⟨⟨Z775,Z4624,Z775,Z775⟩,⟨(R u96 Z1652 96),Z5818,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2479,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z2479,Z2479⟩,(R Z3207 u128 128)⟩,⟨⟨Z1028,Z5253,Z1028,Z1028⟩,⟨Z1876,Z6740,Z1876,Z1876⟩,⟨Z2651,(R Z7568 u28 28),Z2651,Z2651⟩,Z3574⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3873,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u23 Z1202 23),Z5442,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨(R u8 Z2059 8),(R Z6997 u28 28),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2840,(R (R Z7850 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z449 65),Z4357,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1400,Z5647,Z1400,Z1400⟩,⟨(R u107 (R u106 Z2270 106) 107),(R (R Z7291 u64 64) u128 128),(R u107 (R u106 Z2270 106) 107),(R u107 (R u106 Z2270 106) 107)⟩,(R u107 Z3031 107)⟩,⟨⟨Z908,Z4700,Z908,Z908⟩,⟨Z1678,Z5845,Z1678,Z1678⟩,⟨(R u113 Z2515 113),Z7411,(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u29 (R u23 Z1057 23) 29),Z5294,(R u29 (R u23 Z1057 23) 29),(R u29 (R u23 Z1057 23) 29)⟩,⟨(R u45 Z1904 45),Z6801,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2677,(R (R (R Z7604 u30 30) u64 64) u128 128),Z2677,Z2677⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3654,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1094 u87 87) u93 93),Z5305,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u109 Z1930 109),(R Z6819 u28 28),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2687 49),Z7639,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3879,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u8 Z1213 8),Z5450,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u8 Z2065 8),Z7011,(R u8 Z2065 8),(R u8 Z2065 8)⟩,Z2847⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4362,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨Z1409,Z5652,Z1409,Z1409⟩,⟨(R u45 Z2299 45),(R (R Z7298 u16 16) u30 30),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u107 Z3042 107)⟩,⟨⟨Z924,Z4706,Z924,Z924⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5850,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2521 113),Z7419,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3716,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1124,Z5325,Z1124,Z1124⟩,⟨Z1972,Z6887,Z1972,Z1972⟩,⟨Z2749,(R (R Z7681 u64 64) u128 128),Z2749,Z2749⟩⟩,⟨⟨(R u14 (R u8 Z262 8) 14),Z4203,(R u14 (R u8 Z262 8) 14),(R u14 (R u8 Z262 8) 14)⟩,⟨(R Z1305 u93 93),Z5487,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R Z2098 u72 72),(R Z7097 u28 28),(R Z2098 u72 72),(R Z2098 u72 72)⟩,Z2889⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4450,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1484 29),Z5699,(R u29 Z1484 29),(R u29 Z1484 29)⟩,⟨Z2329,(R (R Z7322 u16 16) u28 28),Z2329,Z2329⟩,(R Z3103 u128 128)⟩,⟨⟨(R Z985 u87 87),Z5203,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u43 Z1789 43),(R Z6040 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2556 113),(R Z7451 u28 28),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3773,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1143,Z5382,Z1143,Z1143⟩,⟨Z1995,(R (R (R Z6931 u16 16) u64 64) u128 128),Z1995,Z1995⟩,⟨Z2779,(R (R Z7733 u28 28) u30 30),Z2779,Z2779⟩⟩,⟨⟨Z344,Z4266,Z344,Z344⟩,⟨Z1343,Z5590,Z1343,Z1343⟩,⟨(R u43 Z2214 43),(R Z7173 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2957⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4496,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 (R u23 Z1587 23) 29),Z5800,(R u29 (R u23 Z1587 23) 29),(R u29 (R u23 Z1587 23) 29)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7343 u16 16) u28 28),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z1017,Z5238,Z1017,Z1017⟩,⟨Z1853,(R (R Z6649 u64 64) u128 128),Z1853,Z1853⟩,⟨Z2626,(R Z7512 u28 28),Z2626,Z2626⟩,Z3496⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3847,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨(R u23 Z1160 23),Z5415,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2048,(R Z6972 u28 28),Z2048,Z2048⟩,⟨Z2816,(R Z7787 u30 30),Z2816,Z2816⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4334,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1359,Z5630,Z1359,Z1359⟩,⟨(R u107 Z2239 107),(R Z7229 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u106 Z2991 106)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4644,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1659 96),Z5829,(R u96 Z1659 96),(R u96 Z1659 96)⟩,⟨(R Z2486 u128 128),(R Z7374 u16 16),(R Z2486 u128 128),(R Z2486 u128 128)⟩,(R Z3234 u64 64)⟩,⟨⟨Z1033,Z5278,Z1033,Z1033⟩,⟨Z1883,(R Z6771 u16 16),Z1883,Z1883⟩,⟨Z2663,(R Z7578 u28 28),Z2663,Z2663⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3661,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1099,Z5309,Z1099,Z1099⟩,⟨Z1946,Z6824,Z1946,Z1946⟩,⟨(R u113 Z2713 113),(R Z7647 u28 28),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3883,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1240,Z5473,Z1240,Z1240⟩,⟨(R u8 Z2069 8),(R (R Z7026 u64 64) u128 128),(R u8 Z2069 8),(R u8 Z2069 8)⟩,(R Z2864 u64 64)⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z4366,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨(R u96 Z1440 96),Z5677,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u45 Z2309 45),(R Z7305 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3052⟩,⟨⟨Z931,Z4716,Z931,Z931⟩,⟨(R Z1755 u42 42),Z5864,(R Z1755 u42 42),(R Z1755 u42 42)⟩,⟨(R u49 Z2527 49),(R Z7425 u30 30),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3735,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1129,Z5344,Z1129,Z1129⟩,⟨Z1980,Z6898,Z1980,Z1980⟩,⟨Z2762,(R (R Z7688 u28 28) u30 30),Z2762,Z2762⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4224,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1316,Z5493,Z1316,Z1316⟩,⟨(R u45 (R u43 Z2113 43) 45),Z7112,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,Z2893⟩,⟨⟨(R u109 Z657 109),Z4455,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R u29 (R Z1491 u13 13) 29) u30 30),Z5703,(R (R u29 (R Z1491 u13 13) 29) u30 30),(R (R u29 (R Z1491 u13 13) 29) u30 30)⟩,⟨(R u45 Z2337 45),(R Z7327 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u45 Z3113 45)⟩,⟨⟨Z990,Z5207,Z990,Z990⟩,⟨Z1807,(R Z6245 u16 16),Z1807,Z1807⟩,⟨Z2575,(R (R (R Z7460 u30 30) u64 64) u128 128),Z2575,Z2575⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3799,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1147,Z5392,Z1147,Z1147⟩,⟨Z2018,(R Z6937 u30 30),Z2018,Z2018⟩,⟨Z2783,(R Z7744 u28 28),Z2783,Z2783⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z4288,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1347,Z5595,Z1347,Z1347⟩,⟨(R u43 Z2222 43),(R (R Z7179 u16 16) u30 30),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z2970 u42 42)⟩,⟨⟨Z756,Z4592,Z756,Z756⟩,⟨Z1591,Z5809,Z1591,Z1591⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7354 u16 16) u28 28),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3191⟩,⟨⟨Z1021,Z5243,Z1021,Z1021⟩,⟨Z1861,Z6719,Z1861,Z1861⟩,⟨Z2637,(R Z7526 u28 28),Z2637,Z2637⟩,Z3531⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3860,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u23 Z1165 23),Z5434,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2052,Z6977,Z2052,Z2052⟩,⟨Z2827,(R (R (R Z7793 u30 30) u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4339,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R Z1382 u28 28),Z5635,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u43 Z2247 43),(R (R Z7248 u28 28) u30 30),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4666,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u96 Z1668 96),Z5833,(R u96 Z1668 96),(R u96 Z1668 96)⟩,⟨(R u113 Z2508 113),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3248⟩,⟨⟨Z1037,Z5283,Z1037,Z1037⟩,⟨Z1887,(R Z6783 u28 28),Z1887,Z1887⟩,⟨Z2668,(R (R Z7588 u28 28) u30 30),Z2668,Z2668⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3674,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1107,Z5314,Z1107,Z1107⟩,⟨Z1962,(R Z6848 u30 30),Z1962,Z1962⟩,⟨(R u113 Z2720 113),(R Z7654 u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3946,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1254,Z5478,Z1254,Z1254⟩,⟨Z2080,(R Z7055 u16 16),Z2080,Z2080⟩,Z2869⟩,⟨⟨(R u43 Z532 43),Z4424,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u96 Z1446 96),Z5684,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u109 Z2316 109),(R (R Z7310 u16 16) u28 28),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨Z936,Z4728,Z936,Z936⟩,⟨Z1770,Z5868,Z1770,Z1770⟩,⟨(R u49 Z2532 49),(R (R Z7433 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3759,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1133,Z5350,Z1133,Z1133⟩,⟨Z1987,(R Z6917 u16 16),Z1987,Z1987⟩,⟨Z2770,(R (R (R Z7696 u28 28) u64 64) u128 128),Z2770,Z2770⟩⟩,⟨⟨(R Z298 u78 78),Z4240,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R Z1330 u28 28) u30 30),Z5502,(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u106 (R Z2203 u105 105) 106),(R Z7134 u28 28),(R u106 (R Z2203 u105 105) 106),(R u106 (R Z2203 u105 105) 106)⟩,(R u113 Z2928 113)⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4464,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u96 Z1560 96),Z5707,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u109 Z2357 109),(R Z7332 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u109 Z3134 109)⟩,⟨⟨Z996,Z5214,Z996,Z996⟩,⟨(R u107 Z1827 107),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2602 113),(R (R Z7485 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3813,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u23 Z1152 23),Z5396,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2028,Z6951,Z2028,Z2028⟩,⟨Z2787,(R Z7770 u30 30),Z2787,Z2787⟩⟩,⟨⟨(R u8 Z357 8),Z4304,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1351,Z5620,Z1351,Z1351⟩,⟨(R u107 Z2227 107),(R Z7193 u30 30),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2979⟩,⟨⟨Z772,Z4610,Z772,Z772⟩,⟨(R u96 Z1608 96),Z5813,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7362 u16 16) u30 30),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3204⟩,⟨⟨Z1025,Z5249,Z1025,Z1025⟩,⟨Z1866,(R Z6732 u16 16),Z1866,Z1866⟩,⟨Z2647,(R (R Z7545 u64 64) u128 128),Z2647,Z2647⟩,Z3564⟩⟩,⟨⟨⟨Z183,Z3864,Z183,Z183⟩,⟨(R u23 Z1171 23),Z5439,(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨(R u8 Z2056 8),(R (R Z6992 u28 28) u30 30),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R Z2837 u87 87),(R (R Z7811 u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u65 Z437 65),Z4350,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1388,Z5644,Z1388,Z1388⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z7263 u30 30),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,(R u43 Z3016 43)⟩,⟨⟨Z894,Z4697,Z894,Z894⟩,⟨(R (R u96 Z1675 96) u128 128),Z5837,(R (R u96 Z1675 96) u128 128),(R (R u96 Z1675 96) u128 128)⟩,⟨(R u113 Z2512 113),Z7400,(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3258 u128 128)⟩,⟨⟨Z1042,Z5289,Z1042,Z1042⟩,⟨(R u45 Z1892 45),(R Z6796 u28 28),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2674,(R Z7597 u30 30),Z2674,Z2674⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3683,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1116 u30 30),Z5320,(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨Z1967,(R (R Z6862 u64 64) u128 128),Z1967,Z1967⟩,⟨Z2736,Z7662,Z2736,Z2736⟩⟩,⟨⟨(R u14 (R u8 Z249 8) 14),Z4194,(R u14 (R u8 Z249 8) 14),(R u14 (R u8 Z249 8) 14)⟩,⟨Z1284,Z5483,Z1284,Z1284⟩,⟨Z2087,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2087,Z2087⟩,Z2878⟩,⟨⟨(R u107 Z557 107),Z4438,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1454,Z5689,Z1454,Z1454⟩,⟨(R u109 Z2325 109),(R Z7316 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3099 u128 128)⟩,⟨⟨Z970,Z5196,Z970,Z970⟩,⟨(R u106 Z1775 106),Z5872,(R u106 Z1775 106),(R u106 Z1775 106)⟩,⟨(R u113 Z2552 113),Z7440,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1139,Z5358,Z1139,Z1139⟩,⟨Z1991,(R (R Z6923 u16 16) u30 30),Z1991,Z1991⟩,⟨Z2774,(R (R (R Z7704 u30 30) u64 64) u128 128),Z2774,Z2774⟩⟩,⟨⟨(R u8 Z309 8),Z4252,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1338,Z5506,Z1338,Z1338⟩,⟨(R u43 Z2210 43),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z2946⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),Z4482,(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨(R u29 (R u23 Z1583 23) 29),Z5795,(R u29 (R u23 Z1583 23) 29),(R u29 (R u23 Z1583 23) 29)⟩,⟨(R u109 Z2363 109),(R Z7338 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u109 Z3145 109)⟩,⟨⟨Z1005,Z5219,Z1005,Z1005⟩,⟨Z1837,(R (R (R Z6565 u28 28) u64 64) u128 128),Z1837,Z1837⟩,⟨(R u113 Z2613 113),(R Z7503 u30 30),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3829,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u23 Z1156 23),Z5410,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2043,(R Z6962 u30 30),Z2043,Z2043⟩,⟨Z2801,(R Z7782 u30 30),Z2801,Z2801⟩⟩,⟨⟨(R u8 Z365 8),Z4312,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1355,Z5624,Z1355,Z1355⟩,⟨(R u107 Z2235 107),Z7216,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z2987⟩,⟨⟨Z776,Z4632,Z776,Z776⟩,⟨(R u96 Z1653 96),Z5819,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R Z2482 u128 128),(R Z7370 u16 16),(R Z2482 u128 128),(R Z2482 u128 128)⟩,(R Z3208 u128 128)⟩,⟨⟨Z1029,Z5254,Z1029,Z1029⟩,⟨Z1877,Z6742,Z1877,Z1877⟩,⟨Z2659,(R Z7569 u30 30),Z2659,Z2659⟩,Z3575⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3874,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u23 (R u8 Z1204 8) 23),Z5445,(R u23 (R u8 Z1204 8) 23),(R u23 (R u8 Z1204 8) 23)⟩,⟨Z2060,(R (R (R Z7000 u28 28) u64 64) u128 128),Z2060,Z2060⟩,Z2841⟩,⟨⟨(R Z455 u105 105),Z4358,(R Z455 u105 105),(R Z455 u105 105)⟩,⟨Z1403,Z5648,Z1403,Z1403⟩,⟨(R u107 (R u106 Z2271 106) 107),(R Z7294 u16 16),(R u107 (R u106 Z2271 106) 107),(R u107 (R u106 Z2271 106) 107)⟩,(R u107 Z3033 107)⟩,⟨⟨Z920,Z4701,Z920,Z920⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5846,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2516 113),Z7412,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3263⟩,⟨⟨(R (R Z1089 u87 87) u93 93),Z5295,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1913,(R (R Z6805 u64 64) u128 128),Z1913,Z1913⟩,⟨Z2678,Z7608,Z2678,Z2678⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3656,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1095,Z5306,Z1095,Z1095⟩,⟨(R u109 Z1931 109),(R Z6820 u30 30),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2688 49),(R (R Z7643 u28 28) u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3880,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u8 Z1217 8),Z5451,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2066,Z7012,Z2066,Z2066⟩,Z2852⟩,⟨⟨(R u106 Z505 106),Z4363,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1410,Z5673,Z1410,Z1410⟩,⟨(R u45 Z2300 45),(R Z7299 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u107 Z3044 107)⟩,⟨⟨Z926,Z4708,Z926,Z926⟩,⟨Z1731,Z5851,Z1731,Z1731⟩,⟨(R u49 Z2523 49),(R (R Z7422 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3719,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1125,Z5326,Z1125,Z1125⟩,⟨Z1973,Z6889,Z1973,Z1973⟩,⟨Z2750,Z7682,Z2750,Z2750⟩⟩,⟨⟨(R u8 Z263 8),Z4206,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R Z1306 u93 93),Z5490,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R Z2099 u72 72),(R Z7098 u30 30),(R Z2099 u72 72),(R Z2099 u72 72)⟩,(R Z2890 u128 128)⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4451,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R (R u29 (R Z1487 u13 13) 29) u30 30),Z5700,(R (R u29 (R Z1487 u13 13) 29) u30 30),(R (R u29 (R Z1487 u13 13) 29) u30 30)⟩,⟨(R u45 Z2331 45),(R (R Z7323 u16 16) u30 30),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3104 u128 128)⟩,⟨⟨Z986,Z5204,Z986,Z986⟩,⟨(R u43 Z1793 43),Z6072,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2557 113),(R (R (R Z7452 u28 28) u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3439⟩⟩,⟨⟨⟨Z87,Z3774,Z87,Z87⟩,⟨Z1144,Z5385,Z1144,Z1144⟩,⟨Z1996,Z6933,Z1996,Z1996⟩,⟨Z2780,(R (R Z7738 u28 28) u30 30),Z2780,Z2780⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z4268,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1344,Z5591,Z1344,Z1344⟩,⟨(R u43 Z2216 43),(R Z7175 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z2959⟩,⟨⟨(R Z749 u16 16),Z4504,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u29 Z1588 29),Z5801,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7344 u16 16) u30 30),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z1018,Z5239,Z1018,Z1018⟩,⟨Z1856,(R (R Z6697 u64 64) u128 128),Z1856,Z1856⟩,⟨Z2628,(R Z7513 u30 30),Z2628,Z2628⟩,Z3498⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3854,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R u23 Z1162 23),Z5416,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2049,(R Z6973 u30 30),Z2049,Z2049⟩,⟨Z2818,(R Z7788 u30 30),Z2818,Z2818⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4336,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1360,Z5631,Z1360,Z1360⟩,⟨(R u107 Z2240 107),(R Z7238 u28 28),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u106 Z2992 106)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4648,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u96 Z1662 96),Z5830,(R u96 Z1662 96),(R u96 Z1662 96)⟩,⟨(R u49 Z2505 49),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3235 u64 64)⟩,⟨⟨Z1034,Z5280,Z1034,Z1034⟩,⟨Z1884,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1884,Z1884⟩,⟨Z2665,(R Z7579 u30 30),Z2665,Z2665⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3670,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1101,Z5310,Z1101,Z1101⟩,⟨Z1953,(R (R Z6828 u64 64) u128 128),Z1953,Z1953⟩,⟨(R u113 Z2714 113),(R Z7648 u28 28),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3884,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1242 96),Z5474,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2076,Z7027,Z2076,Z2076⟩,(R Z2865 u64 64)⟩,⟨⟨(R u43 (R u12 Z521 12) 43),Z4367,(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨Z1441,Z5678,Z1441,Z1441⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,(R Z3073 u64 64)⟩,⟨⟨Z932,Z4718,Z932,Z932⟩,⟨(R Z1756 u42 42),Z5865,(R Z1756 u42 42),(R Z1756 u42 42)⟩,⟨(R u49 Z2528 49),Z7426,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3340⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3739,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1130,Z5345,Z1130,Z1130⟩,⟨Z1981,Z6904,Z1981,Z1981⟩,⟨Z2763,(R Z7689 u28 28),Z2763,Z2763⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4228,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1317,Z5499,Z1317,Z1317⟩,⟨(R u45 (R u43 Z2115 43) 45),Z7114,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u109 Z659 109),Z4458,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u29 (R Z1492 u13 13) 29),Z5704,(R u29 (R Z1492 u13 13) 29),(R u29 (R Z1492 u13 13) 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z7328 u16 16),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z992,Z5209,Z992,Z992⟩,⟨(R u107 Z1815 107),(R Z6248 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2576 49),Z7464,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3455⟩⟩,⟨⟨⟨Z113,Z3800,Z113,Z113⟩,⟨(R u23 Z1149 23),Z5393,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2020,Z6938,Z2020,Z2020⟩,⟨Z2784,(R (R (R Z7747 u28 28) u64 64) u128 128),Z2784,Z2784⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z4293,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1348,Z5596,Z1348,Z1348⟩,⟨(R u43 Z2223 43),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2973⟩,⟨⟨Z758,Z4596,Z758,Z758⟩,⟨(R u23 Z1592 23),Z5810,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨Z2435,(R (R Z7358 u16 16) u28 28),Z2435,Z2435⟩,Z3193⟩,⟨⟨Z1022,Z5244,Z1022,Z1022⟩,⟨Z1862,(R Z6722 u30 30),Z1862,Z1862⟩,⟨Z2639,(R (R (R Z7530 u28 28) u64 64) u128 128),Z2639,Z2639⟩,Z3536⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3861,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u23 Z1166 23),Z5435,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u8 Z2053 8),Z6978,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2830,(R (R (R Z7795 u30 30) u64 64) u128 128),Z2830,Z2830⟩⟩,⟨⟨(R u1 Z414 1),Z4340,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1383 u28 28),Z5636,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2248 43),(R Z7253 u28 28),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u43 Z3007 43)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4668,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u96 Z1672 96),Z5834,(R u96 Z1672 96),(R u96 Z1672 96)⟩,⟨(R u113 Z2509 113),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3250⟩,⟨⟨Z1038,Z5284,Z1038,Z1038⟩,⟨Z1888,Z6788,Z1888,Z1888⟩,⟨Z2671,(R Z7593 u28 28),Z2671,Z2671⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3675,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1108,Z5315,Z1108,Z1108⟩,⟨Z1964,(R Z6854 u30 30),Z1964,Z1964⟩,⟨(R u113 Z2725 113),(R Z7656 u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4189,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u29 Z1255 29),Z5479,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2081,(R Z7056 u16 16),Z2081,Z2081⟩,Z2870⟩,⟨⟨(R u107 Z551 107),Z4433,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1448,Z5685,Z1448,Z1448⟩,⟨(R u109 Z2317 109),(R (R Z7311 u16 16) u30 30),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨(R u23 Z941 23),Z4732,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u106 Z1771 106),Z5869,(R u106 Z1771 106),(R u106 Z1771 106)⟩,⟨(R u113 Z2549 113),(R Z7434 u28 28),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3760,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1134,Z5351,Z1134,Z1134⟩,⟨Z1988,(R Z6919 u16 16),Z1988,Z1988⟩,⟨Z2771,(R Z7697 u30 30),Z2771,Z2771⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z4244,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R (R Z1333 u28 28) u30 30),Z5503,(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨(R u106 (R Z2204 u105 105) 106),(R (R (R Z7136 u28 28) u64 64) u128 128),(R u106 (R Z2204 u105 105) 106),(R u106 (R Z2204 u105 105) 106)⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),Z4466,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30)⟩,⟨Z1563,Z5792,Z1563,Z1563⟩,⟨(R u109 Z2358 109),(R (R Z7333 u16 16) u28 28),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u109 Z3137 109)⟩,⟨⟨Z999,Z5215,Z999,Z999⟩,⟨(R u107 Z1828 107),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2603 113),(R Z7491 u28 28),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3817,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u23 Z1153 23),Z5401,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2032,Z6956,Z2032,Z2032⟩,⟨Z2795,(R Z7772 u30 30),Z2795,Z2795⟩⟩,⟨⟨(R u8 Z359 8),Z4305,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1352,Z5621,Z1352,Z1352⟩,⟨(R u107 Z2228 107),(R (R Z7201 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u106 Z2984 106)⟩,⟨⟨Z773,Z4614,Z773,Z773⟩,⟨Z1617,Z5814,Z1617,Z1617⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7366 u16 16) u30 30),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R Z3205 u128 128)⟩,⟨⟨Z1026,Z5250,Z1026,Z1026⟩,⟨Z1869,Z6736,Z1869,Z1869⟩,⟨Z2648,Z7561,Z2648,Z2648⟩,Z3566⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3866,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u23 Z1173 23),Z5440,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z2057,(R Z6993 u28 28),Z2057,Z2057⟩,⟨(R Z2838 u87 87),(R (R Z7845 u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u65 Z440 65),Z4351,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1391,Z5645,Z1391,Z1391⟩,⟨(R u43 (R u12 Z2252 12) 43),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,(R u43 Z3018 43)⟩,⟨⟨Z906,Z4698,Z906,Z906⟩,⟨(R (R u96 Z1676 96) u128 128),Z5843,(R (R u96 Z1676 96) u128 128),(R (R u96 Z1676 96) u128 128)⟩,⟨(R u113 Z2513 113),(R Z7401 u28 28),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u29 (R u23 Z1044 23) 29),Z5290,(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨(R u45 Z1898 45),Z6798,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2675,(R Z7601 u30 30),Z2675,Z2675⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3684,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1119 u30 30),Z5322,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z1968,(R (R Z6873 u64 64) u128 128),Z1968,Z1968⟩,⟨Z2742,Z7663,Z2742,Z2742⟩⟩,⟨⟨(R u14 Z256 14),Z4196,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R Z1301 u93 93),Z5484,(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2089,(R Z7086 u30 30),Z2089,Z2089⟩,Z2879⟩,⟨⟨(R u107 Z558 107),Z4440,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u96 Z1457 96),Z5690,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u109 Z2326 109),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3100 u128 128)⟩,⟨⟨Z971,Z5199,Z971,Z971⟩,⟨(R u106 Z1777 106),(R Z5989 u28 28),(R u106 Z1777 106),(R u106 Z1777 106)⟩,⟨(R u113 Z2553 113),(R Z7445 u28 28),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3764,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1140,Z5360,Z1140,Z1140⟩,⟨Z1992,(R Z6924 u16 16),Z1992,Z1992⟩,⟨Z2775,Z7707,Z2775,Z2775⟩⟩,⟨⟨(R u23 (R u8 Z310 8) 23),Z4254,(R u23 (R u8 Z310 8) 23),(R u23 (R u8 Z310 8) 23)⟩,⟨Z1339,Z5507,Z1339,Z1339⟩,⟨(R u43 Z2211 43),Z7146,(R u43 Z2211 43),(R u43 Z2211 43)⟩,Z2947⟩,⟨⟨Z724,Z4486,Z724,Z724⟩,⟨(R u29 Z1584 29),Z5797,(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7339 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z3153 u93 93)⟩,⟨⟨Z1008,Z5220,Z1008,Z1008⟩,⟨Z1838,(R (R (R Z6568 u28 28) u64 64) u128 128),Z1838,Z1838⟩,⟨(R u113 Z2614 113),Z7507,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u23 Z1157 23),Z5411,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2044,Z6963,Z2044,Z2044⟩,⟨Z2804,(R Z7783 u30 30),Z2804,Z2804⟩⟩,⟨⟨(R u8 Z366 8),Z4318,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1356,Z5627,Z1356,Z1356⟩,⟨(R u107 Z2236 107),(R Z7217 u28 28),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u106 Z2988 106)⟩,⟨⟨(R u96 Z813 96),Z4636,(R u96 Z813 96),(R u96 Z813 96)⟩,⟨(R u96 Z1654 96),Z5820,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2483,(R Z7371 u16 16),Z2483,Z2483⟩,Z3209⟩,⟨⟨Z1030,Z5255,Z1030,Z1030⟩,⟨Z1879,(R Z6755 u30 30),Z1879,Z1879⟩,⟨Z2660,Z7570,Z2660,Z2660⟩,Z3578⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z3875,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u23 Z1205 23),Z5446,(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨(R u8 Z2062 8),(R Z7003 u30 30),(R u8 Z2062 8),(R u8 Z2062 8)⟩,Z2843⟩,⟨⟨Z459,Z4359,Z459,Z459⟩,⟨Z1404,Z5649,Z1404,Z1404⟩,⟨(R u107 Z2273 107),(R Z7295 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u107 Z3035 107)⟩,⟨⟨Z921,Z4702,Z921,Z921⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5847,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2517 113),(R Z7413 u28 28),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3317⟩,⟨⟨(R (R Z1090 u87 87) u93 93),Z5296,(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨(R u109 Z1918 109),Z6806,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2679,(R (R Z7622 u64 64) u128 128),Z2679,Z2679⟩,Z3649⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30022 ok30022)
