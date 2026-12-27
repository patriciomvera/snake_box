import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s32969 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408183) (lf 6936723447322287325198) (lf 57349)) (node (lf 352291) (lf 1008900884195016720) (lf 352291) (lf 352291)) (node (lf 33539064438813) (lf 1008900885805629480) (lf 33539064438813) (lf 33539064438813)) (node (lf 1013431976714698912) (lf 116011631378500) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 84122371432583) (lf 3342697) (lf 91270202916902) (lf 84122371432583)) (node (lf 15637749925) (lf 7600815246673852039192) (lf 15637749925) (lf 15637749925)) (node (lf 99135754527527676485877828) (lf 1144026467081486380) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1908841) (lf 134155384815664) (lf 1908841) (lf 1908841))) (node (node (lf 26939175854093) (lf 100066497314844) (lf 8560136017098110894116) (lf 26939175854093)) (node (lf 26941189316623) (lf 954849988058529820) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781650092016033906830) (lf 1008918479199895610) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007157) (lf 6936642379230459625480) (lf 2007157) (lf 2007157))) (node (node (lf 1253401) (lf 123158725681224) (lf 9002857882564526833714) (lf 1253401)) (node (lf 11363716799950764785700) (lf 123159530078236) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 2023647) (lf 14965669900) (lf 2023647) (lf 2023647)) (node (lf 3260685) (lf 90170691190796) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1204363) (lf 3178821) (lf 1098956382189109262) (lf 1204363)) (node (lf 125905692598437) (lf 1008906381753237520) (lf 125905692598437) (lf 125905692598437)) (node (lf 34638307647519) (lf 7379517376979811090472) (lf 34638307647519) (lf 34638307647519)) (node (lf 1876163) (lf 950367284521107492) (lf 1876163) (lf 1876163))) (node (node (lf 7379454317793767399558) (lf 3424633) (lf 114359947362352) (lf 7379454317793767399558)) (node (lf 129204361732267) (lf 7822203197156533583896) (lf 129204361732267) (lf 129204361732267)) (node (lf 8560262138234951729288) (lf 1008908582789791790) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846282987) (lf 1044951124644003900) (lf 16846282987) (lf 16846282987))) (node (node (lf 87970662170760) (lf 900827138461597726) (lf 9002812839971183280166) (lf 87970662170760)) (node (lf 96218744414351) (lf 819749693805658140) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912724066449) (lf 139653010751560) (lf 114912724066449) (lf 114912724066449)) (node (lf 17114783975) (lf 7231862342004387381256) (lf 17114783975) (lf 17114783975))) (node (node (lf 119307817394313) (lf 6198790635077291409424) (lf 8707800054874742849596) (lf 119307817394313)) (node (lf 134702859460773) (lf 7822194193255813709854) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101272265) (lf 950362884998135822) (lf 15101272265) (lf 15101272265)) (node (lf 3490073) (lf 90164114522124) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10000343173) (lf 3359055) (lf 8707610881700160389140) (lf 10000343173)) (node (lf 88859811120685952419553314) (lf 139653010292752) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 125907840344261) (lf 1008919577503580200) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258149) (lf 122606687076390) (lf 7047258149) (lf 7047258149))) (node (node (lf 42334217805837) (lf 107212047613968) (lf 127554087092286) (lf 42334217805837)) (node (lf 33538124898341) (lf 1008906382290108440) (lf 33538124898341) (lf 33538124898341)) (node (lf 100344827939109294114947140) (lf 7600896326860307644468) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1648378493627318318) (lf 950373883738456132) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 46731190542357) (lf 123158389915688) (lf 1062942977795948586) (lf 46731190542357)) (node (lf 1369121227842879504) (lf 819754091852234780) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 102762974726248130400632900) (lf 122606285029384) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 958573) (lf 1044909887320358920) (lf 958573) (lf 958573))) (node (node (lf 10478020865789331144716) (lf 819734300642738192) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1499317) (lf 6863008537417445982238) (lf 1499317) (lf 1499317)) (node (lf 1810587) (lf 1004393986301149204) (lf 1810587) (lf 1810587)) (node (lf 3227941) (lf 1098971775351734284) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10134610055) (lf 3490135) (lf 1062930883168157716) (lf 10134610055)) (node (lf 22542605918217) (lf 6420178589958019465240) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893181639) (lf 1144013272941756460) (lf 13893181639) (lf 13893181639)) (node (lf 15369543845) (lf 122606955511850) (lf 15369543845) (lf 15369543845))) (node (node (lf 96217938927759) (lf 734173610880778264) (lf 765702100767555620) (lf 96217938927759)) (node (lf 90673421238059478307651596) (lf 1144026465739309080) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1695823) (lf 1144030865664933940) (lf 1695823) (lf 1695823)) (node (lf 16040927441) (lf 1099009165123027054) (lf 16040927441) (lf 16040927441))) (node (node (lf 7822230218758660702340) (lf 123157382455348) (lf 1098976173398310960) (lf 7822230218758660702340)) (node (lf 6863008549520194945170) (lf 918836583665713180) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 729111) (lf 950367282642059272) (lf 729111) (lf 729111)) (node (lf 3252619) (lf 8560226073697495678984) (lf 3252619) (lf 3252619))) (node (node (lf 999887088878043286) (lf 6346436645261274316816) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 94905178124558541550665770) (lf 7822338308443889827870) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6241755165) (lf 1098959680724262932) (lf 6241755165) (lf 6241755165)) (node (lf 3457327) (lf 1098981670956531724) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 155659) (lf 3391803) (lf 78069486714894) (lf 155659)) (node (lf 1400995) (lf 7822203192758487072784) (lf 1400995) (lf 1400995)) (node (lf 4094074925) (lf 7527055300772736909352) (lf 4094074925) (lf 4094074925)) (node (lf 942181) (lf 129757338665068) (lf 942181) (lf 942181))) (node (node (lf 84122371432581) (lf 3309933) (lf 1098969579281874982) (lf 84122371432581)) (node (lf 1400875) (lf 6420241640352802766872) (lf 1400875) (lf 1400875)) (node (lf 128106595147973) (lf 1008922876306948140) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257833) (lf 950367285460631602) (lf 15638257833) (lf 15638257833))) (node (node (lf 44533509398543) (lf 109964249595932) (lf 1098968476817014820) (lf 44533509398543)) (node (lf 61026184060943) (lf 783718697226534940) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535523123217) (lf 1144027567532654650) (lf 44535523123217) (lf 44535523123217)) (node (lf 7852433461) (lf 9002677715489687502856) (lf 7852433461) (lf 7852433461))) (node (node (lf 10330573011789929414664) (lf 123158994116684) (lf 8707908135768241799218) (lf 10330573011789929414664)) (node (lf 12148170917) (lf 6641584558137745408030) (lf 12148170917) (lf 12148170917)) (node (lf 2023575) (lf 127558314950668) (lf 2023575) (lf 2023575)) (node (lf 3375377) (lf 103364830920716) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1597587) (lf 3293509) (lf 87970862727188) (lf 1597587)) (node (lf 125906229502117) (lf 1008908580776525840) (lf 125906229502117) (lf 125906229502117)) (node (lf 565315) (lf 1008906383363850280) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 1062965521542905892) (lf 1892547) (lf 1892547))) (node (node (lf 2885787659) (lf 3539321) (lf 134151156957232) (lf 2885787659)) (node (lf 129205167055019) (lf 6862999526919656341528) (lf 129205167055019) (lf 129205167055019)) (node (lf 99740291179273090748661770) (lf 1008918478394589230) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15772246187) (lf 1071972722408276028) (lf 15772246187) (lf 15772246187))) (node (node (lf 114359947894920) (lf 123156242350110) (lf 8560136018197622521894) (lf 114359947894920)) (node (lf 96218677297294) (lf 927836086473162780) (lf 96218677297294) (lf 96218677297294)) (node (lf 15101206729) (lf 1008922878454431820) (lf 15101206729) (lf 15101206729)) (node (lf 958569) (lf 747672308155727880) (lf 958569) (lf 958569))) (node (node (lf 1269787) (lf 6862873421732043227152) (lf 9003056046445689634876) (lf 1269787)) (node (lf 1499191) (lf 7527055295275178770462) (lf 1499191) (lf 1499191)) (node (lf 778333) (lf 1044951121556996110) (lf 778333) (lf 778333)) (node (lf 3440925) (lf 1071946878649925644) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221666949) (lf 3490127) (lf 846758097833033748) (lf 13221666949)) (node (lf 100617059377319) (lf 783709901133414424) (lf 100617059377319) (lf 100617059377319)) (node (lf 117111747289221) (lf 139653010489384) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564549) (lf 1044957720237375526) (lf 7852564549) (lf 7852564549))) (node (node (lf 81000834017453136196747268) (lf 878301992559493136) (lf 1098986071956291652) (lf 81000834017453136196747268)) (node (lf 59927477723179) (lf 7600896311467144855576) (lf 59927477723179) (lf 59927477723179)) (node (lf 100344827939109294114897932) (lf 7527172400960118521908) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17114718439) (lf 1071972722945146948) (lf 17114718439) (lf 17114718439))) (node (node (lf 46732801187861) (lf 123156846370860) (lf 846770192595255338) (lf 46732801187861)) (node (lf 32439284441139) (lf 927840484519739420) (lf 32439284441139) (lf 32439284441139)) (node (lf 121510599237829) (lf 1004393985495842824) (lf 121510599237829) (lf 121510599237829)) (node (lf 14020074998952721350716) (lf 8707664918298619166728) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 85837127663780156267462668) (lf 927820693310242832) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1499289) (lf 1008906382692761630) (lf 1499289) (lf 1499289)) (node (lf 1728715) (lf 950357387842568212) (lf 1728715) (lf 1728715)) (node (lf 3162407) (lf 107756703318028) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13356032135) (lf 3440987) (lf 9002947938064399990804) (lf 13356032135)) (node (lf 57727112241161) (lf 7379409281792660979736) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893165191) (lf 1008906383632285740) (lf 13893165191) (lf 13893165191)) (node (lf 7047274535) (lf 1044957720505810986) (lf 7047274535) (lf 7047274535))) (node (node (lf 113810124955787) (lf 900827138058944536) (lf 90164114620452) (lf 113810124955787)) (node (lf 130304812884133) (lf 1008922874964770840) (lf 130304812884133) (lf 130304812884133)) (node (lf 100949364644900102929465358) (lf 1008916279908171830) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 130857723298000) (lf 747672307484426248) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 2080579607) (lf 123157517459510) (lf 1044938474622779440) (lf 2080579607)) (node (lf 8929061901273685835922) (lf 139650459451420) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 581655) (lf 1044957718224109576) (lf 581655) (lf 581655)) (node (lf 3326211) (lf 9003074032256896827400) (lf 3326211) (lf 3326211))) (node (node (lf 88521357598865) (lf 7527028265980833103888) (lf 88521357598865) (lf 88521357598865)) (node (lf 103916399583387) (lf 1144027565653606430) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832804045) (lf 116009618112550) (lf 14832804045) (lf 14832804045)) (node (lf 3309873) (lf 1099008059235991564) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1138821) (lf 3178813) (lf 7231970431693979353102) (lf 1138821)) (node (lf 55528894308389) (lf 7379508356586416799760) (lf 55528894308389) (lf 55528894308389)) (node (lf 12685107381) (lf 6862999535715749363752) (lf 12685107381) (lf 12685107381)) (node (lf 843843) (lf 950352990869733412) (lf 843843) (lf 843843))) (node (node (lf 92919001391241) (lf 3244399) (lf 882798996190953514) (lf 92919001391241)) (node (lf 58827831894059) (lf 7527046284777389129752) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912455598217) (lf 7527082325669036064814) (lf 114912455598217) (lf 114912455598217)) (node (lf 1049465172316979368) (lf 1071972721737187378) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 44533509398537) (lf 116561319460892) (lf 6936741474914936373286) (lf 44533509398537)) (node (lf 34637770743823) (lf 900812289282998300) (lf 34637770743823) (lf 34637770743823)) (node (lf 14027448525) (lf 7822338331533634011208) (lf 14027448525) (lf 14027448525)) (node (lf 134706416484532) (lf 87970057535496) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 88520954929289) (lf 139651802751054) (lf 1062952873400713276) (lf 88520954929289)) (node (lf 134702322573477) (lf 1008898686111252510) (lf 134702322573477) (lf 134702322573477)) (node (lf 729173) (lf 950349690858405902) (lf 729173) (lf 729173)) (node (lf 3178773) (lf 127554087092236) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483101701) (lf 3408201) (lf 1098966279941685268) (lf 2483101701)) (node (lf 8412526040113757855906) (lf 1144024266179149840) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1663171) (lf 1144016571208253480) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 950352991003951142) (lf 1990851) (lf 1990851))) (node (node (lf 11476885643) (lf 3391869) (lf 1098976176351641650) (lf 11476885643)) (node (lf 8633859947400709554314) (lf 7822230218754297856024) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8634004080183119200394) (lf 1144030865262280750) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13429720636300764741676) (lf 127557509644350) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10403094675) (lf 878300894658461736) (lf 1044926379994890278) (lf 10403094675)) (node (lf 130853629116558) (lf 810743593928343580) (lf 130853629116558) (lf 130853629116558)) (node (lf 8265082710607389065360) (lf 1144030867409764430) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1007675) (lf 8560036922513145774088) (lf 1007675) (lf 1007675))) (node (node (lf 10671579283) (lf 7822104113566684741648) (lf 1099008059235991614) (lf 10671579283)) (node (lf 11437512784544503578646) (lf 6715425577628246376478) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 679963) (lf 1071979316391034894) (lf 679963) (lf 679963)) (node (lf 3359007) (lf 91263626166284) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617319431) (lf 3391829) (lf 6936777493816350752788) (lf 2617319431)) (node (lf 127005338427527) (lf 900803493189877784) (lf 127005338427527) (lf 127005338427527)) (node (lf 8412634141899923931268) (lf 7600842279266732589100) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443580645) (lf 1098994318696153126) (lf 16443580645) (lf 16443580645))) (node (node (lf 43432789811215) (lf 927848735286345744) (lf 747687701318516772) (lf 43432789811215)) (node (lf 59926672416805) (lf 7527172385566955733016) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306960662733) (lf 7600977391653600460852) (lf 130306960662733) (lf 130306960662733)) (node (lf 17114718383) (lf 1062965524495695952) (lf 17114718383) (lf 17114718383))) (node (node (lf 117108257235091) (lf 139651064381486) (lf 8707709972986590625834) (lf 117108257235091)) (node (lf 92487031319406406334308386) (lf 837769590141796380) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 134705007206549) (lf 122604673695752) (lf 134705007206549) (lf 134705007206549)) (node (lf 140204511707358) (lf 8560136001704948105224) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 10551960982613777399830) (lf 6198817656675055681552) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1384601) (lf 7600896314765679738910) (lf 1384601) (lf 1384601)) (node (lf 1663131) (lf 122605479116820) (lf 1663131) (lf 1663131)) (node (lf 3326247) (lf 846774590507466764) (lf 3326247) (lf 3326247)))) (node (node (node (lf 22541666230281) (lf 3162467) (lf 90170691289124) (lf 22541666230281)) (node (lf 57727649128457) (lf 1008893188150378520) (lf 57727649128457) (lf 57727649128457)) (node (lf 40136939708425) (lf 1008908582655574060) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257863) (lf 122607492284464) (lf 15638257863) (lf 15638257863))) (node (node (lf 6420178585566483398790) (lf 123156242300952) (lf 1098968476816900132) (lf 6420178585566483398790)) (node (lf 129754989961386) (lf 774706000279355420) (lf 129754989961386) (lf 129754989961386)) (node (lf 114912858300559) (lf 7822347328837284118582) (lf 114912858300559) (lf 114912858300559)) (node (lf 1990771) (lf 882780298318807048) (lf 1990771) (lf 1990771))) (node (node (lf 10671562903) (lf 927848738104918074) (lf 130849266188336) (lf 10671562903)) (node (lf 64325524299827) (lf 139651399090204) (lf 64325524299827) (lf 64325524299827)) (node (lf 1827033) (lf 1098994316682887176) (lf 1827033) (lf 1827033)) (node (lf 3547567) (lf 1098956382188716044) (lf 3547567) (lf 3547567))) (node (node (lf 15100813471) (lf 6420241635954756255760) (lf 15100813471) (lf 15100813471)) (node (lf 1126003273486450858) (lf 6420241649148895789096) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1843423) (lf 116010423418930) (lf 1843423) (lf 1843423)) (node (lf 3227955) (lf 846764700405825550) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1138823) (lf 3162431) (lf 8781496933888400261134) (lf 1138823)) (node (lf 88255274414891845003001860) (lf 1008905282241593360) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 103916332548268) (lf 7822230227550390878248) (lf 103916332548268) (lf 103916332548268)) (node (lf 106994141370981130044981282) (lf 950362886474530852) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 6198790635083801870468) (lf 3482023) (lf 97867272699952) (lf 6198790635083801870468)) (node (lf 90068884532266470469812234) (lf 1144008873553002520) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 128107132035209) (lf 1144013273075974190) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449960491) (lf 122608163471420) (lf 7449960491) (lf 7449960491))) (node (node (lf 88520417992841) (lf 756694358199435294) (lf 1044926379994775590) (lf 88520417992841)) (node (lf 61027123585063) (lf 123156576927772) (lf 61027123585063) (lf 61027123585063)) (node (lf 123709085573265) (lf 1008919579651063880) (lf 123709085573265) (lf 123709085573265)) (node (lf 2023543) (lf 1098966279136378888) (lf 2023543) (lf 2023543))) (node (node (lf 10805780629) (lf 17047486627) (lf 8560172059089269456956) (lf 10805780629)) (node (lf 12148056213) (lf 6862963501421172195358) (lf 12148056213) (lf 12148056213)) (node (lf 729113) (lf 950352989393338382) (lf 729113) (lf 729113)) (node (lf 3375385) (lf 765702099425329164) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630618117) (lf 3375437) (lf 8560027921910960783380) (lf 4630618117)) (node (lf 1368103) (lf 7822347307946563190800) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 7822338313941447966760) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 1004400584578973734) (lf 1876069) (lf 1876069))) (node (node (lf 15944059559941) (lf 3539325) (lf 1062952876890751036) (lf 15944059559941)) (node (lf 26941055131685) (lf 7379517368183718068248) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928820162629) (lf 7600878312461798129716) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906676909) (lf 130856044576830) (lf 15906676909) (lf 15906676909))) (node (node (lf 7748434236364146507923) (lf 878304193193394216) (lf 801734195516145706) (lf 7748434236364146507923)) (node (lf 26941055115281) (lf 927837185984806940) (lf 26941055115281) (lf 26941055115281)) (node (lf 1990867) (lf 950337595827666952) (lf 1990867) (lf 1990867)) (node (lf 16846315707) (lf 7674611221371986198536) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550627467) (lf 756683904920027152) (lf 12550627467) (lf 12550627467)) (node (lf 16577388723) (lf 7600869293167915466782) (lf 16577388723) (lf 16577388723)) (node (lf 1827037) (lf 122606285127700) (lf 1827037) (lf 1827037)) (node (lf 3490079) (lf 846770192460890124) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9597689991) (lf 3539285) (lf 8560136008302017871892) (lf 9597689991)) (node (lf 8486322021408760414342) (lf 123155503087640) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5302198343) (lf 7379508371979579588652) (lf 5302198343) (lf 5302198343)) (node (lf 15906676933) (lf 950357389318963242) (lf 15906676933) (lf 15906676933))) (node (node (lf 87420906365067) (lf 123158389719056) (lf 8707610890496253411364) (lf 87420906365067)) (node (lf 33538124849165) (lf 1144024266716020760) (lf 33538124849165) (lf 33538124849165)) (node (lf 1062963875027697860) (lf 7822347327737772490804) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 140203773255855) (lf 1099005866588143720) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 117110136283269) (lf 954862087988478004) (lf 9003074050948594499626) (lf 117110136283269)) (node (lf 102816619602099) (lf 954863182198259740) (lf 102816619602099) (lf 102816619602099)) (node (lf 9003002018649834406036) (lf 1004406080123928584) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3187075) (lf 936823494652968968) (lf 3187075) (lf 3187075))) (node (node (lf 88521357615255) (lf 6862900443329807499280) (lf 88521357615255) (lf 88521357615255)) (node (lf 34638710399019) (lf 7822320294045380313118) (lf 34638710399019) (lf 34638710399019)) (node (lf 6241820749) (lf 1062965520469164052) (lf 6241820749) (lf 6241820749)) (node (lf 3260715) (lf 936852081955274764) (lf 3260715) (lf 3260715)))) (node (node (node (lf 79790579942186610048679940) (lf 3178857) (lf 936838893184614436) (lf 79790579942186610048679940)) (node (lf 11342766217) (lf 6641584554839210524696) (lf 11342766217) (lf 11342766217)) (node (lf 57729796874309) (lf 1008916279237083180) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 116011630624816) (lf 16040911015) (lf 16040911015))) (node (node (lf 7600842271574581174406) (lf 92369915805724) (lf 9002812838871671652388) (lf 7600842271574581174406)) (node (lf 34637904994347) (lf 837756396002066460) (lf 34637904994347) (lf 34637904994347)) (node (lf 8781650092566125297862) (lf 1144030865799151670) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16443662515) (lf 639585917098639368) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671546503) (lf 139651064479802) (lf 846774590641766450) (lf 10671546503)) (node (lf 33538661720085) (lf 139651667558428) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728711) (lf 14966587404) (lf 1728711) (lf 1728711)) (node (lf 3326217) (lf 81367081844748) (lf 3326217) (lf 3326217))) (node (node (lf 15100813457) (lf 7379472327789397770256) (lf 15100813457) (lf 15100813457)) (node (lf 1126002723126591642) (lf 7379472340983537303592) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123709622460577) (lf 103364831207484) (lf 123709622460577) (lf 123709622460577)) (node (lf 3424565) (lf 738668407435853838) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 155653) (lf 3424567) (lf 747675607630135310) (lf 155653)) (node (lf 417827) (lf 1144008873016131600) (lf 417827) (lf 417827)) (node (lf 4094124077) (lf 1144008874626744360) (lf 4094124077) (lf 4094124077)) (node (lf 1013431976446263456) (lf 114359947386960) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 92918464454791) (lf 3178861) (lf 846768000148668454) (lf 92918464454791)) (node (lf 128104447385737) (lf 7822176175558769311768) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135164195684672269221896) (lf 7822347323339725979692) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047028777) (lf 950362887414054962) (lf 7047028777) (lf 7047028777))) (node (node (lf 44531361898509) (lf 107214597963804) (lf 8707709969688055742500) (lf 44531361898509)) (node (lf 61026184060967) (lf 123155905757212) (lf 61026184060967) (lf 61026184060967)) (node (lf 1712209) (lf 1144026468021010490) (lf 1712209) (lf 1712209)) (node (lf 958549) (lf 666607515802435592) (lf 958549) (lf 958549))) (node (node (lf 1261021641035644936) (lf 927853686511222860) (lf 882803388063399986) (lf 1261021641035644936)) (node (lf 11363716799950764785684) (lf 139652204494876) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1826967) (lf 116011093688332) (lf 1826967) (lf 1826967)) (node (lf 3293453) (lf 93469226123276) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335435) (lf 3195205) (lf 9002947934765865107470) (lf 1335435)) (node (lf 99517145063557) (lf 1144014370574352400) (lf 99517145063557) (lf 99517145063557)) (node (lf 1432179320012849198) (lf 7527091329569755938856) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 1876131) (lf 950373881590972452) (lf 1876131) (lf 1876131))) (node (node (lf 7379454317793767399556) (lf 3449251) (lf 127554087092272) (lf 7379454317793767399556)) (node (lf 102815948431499) (lf 1008901984243531800) (lf 102815948431499) (lf 102815948431499)) (node (lf 8560262142083443769480) (lf 1144016571610906670) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040943819) (lf 1044957721713770556) (lf 16040943819) (lf 16040943819))) (node (node (lf 114358941237384) (lf 918841536971112478) (lf 846767993571999782) (lf 114358941237384)) (node (lf 131403384971431) (lf 837764092583575580) (lf 131403384971431) (lf 131403384971431)) (node (lf 15101206733) (lf 7822347340931912024140) (lf 15101206733) (lf 15101206733)) (node (lf 17114783927) (lf 7674584199774221926408) (lf 17114783927) (lf 17114783927))) (node (node (lf 14563942553) (lf 6346364587667236257808) (lf 8781587031169715273788) (lf 14563942553)) (node (lf 134702859460757) (lf 1008900885134540830) (lf 134702859460757) (lf 134702859460757)) (node (lf 15101272217) (lf 1004406080526581774) (lf 15101272217) (lf 15101272217)) (node (lf 3522841) (lf 882795691481792524) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11074084997) (lf 3408207) (lf 765693303735009300) (lf 11074084997)) (node (lf 88859811084653856798556166) (lf 711652306021744664) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125908377215173) (lf 1144027566324695080) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852630117) (lf 950367284655325222) (lf 7852630117) (lf 7852630117))) (node (node (lf 80999653353768227677749252) (lf 878288798419763216) (lf 129753110380606) (lf 80999653353768227677749252)) (node (lf 24741897609229) (lf 1144014371111223320) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344237589254090412032012) (lf 7822257255745224917044) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13503516619794991923246) (lf 1044951125180874820) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 46730922074117) (lf 918828887084204067) (lf 1098971775351783466) (lf 46730922074117)) (node (lf 1369121227842846736) (lf 837768490630152220) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 102762089264516544363790356) (lf 950349690455752712) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 958525) (lf 1098953083654111240) (lf 958525) (lf 958525))) (node (node (lf 10478164980977407000588) (lf 837748699420655632) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12282405033) (lf 7527091324072197799966) (lf 12282405033) (lf 12282405033)) (node (lf 1827019) (lf 950352989795991572) (lf 1827019) (lf 1827019)) (node (lf 3260709) (lf 97859890708492) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208351879) (lf 3539287) (lf 1098959680723992596) (lf 11208351879)) (node (lf 57727112241189) (lf 6641539518842936737816) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503794375) (lf 7527091331768779194412) (lf 15503794375) (lf 15503794375)) (node (lf 9003074085041038983332) (lf 950367284923760682) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 113810124972175) (lf 878288798956634136) (lf 8707628904894762926116) (lf 113810124972175)) (node (lf 103915460059301) (lf 7822347312344609701912) (lf 103915460059301) (lf 103915460059301)) (node (lf 61028331806735) (lf 139653010587700) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906709713) (lf 1099009165928333422) (lf 15906709713) (lf 15906709713))) (node (node (lf 954862087049461892) (lf 123158390014004) (lf 103358254252080) (lf 954862087049461892)) (node (lf 8929061901273753084066) (lf 927843783054671900) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 680007) (lf 950373879711924232) (lf 680007) (lf 680007)) (node (lf 3285391) (lf 8707800026287440527368) (lf 3285391) (lf 3285391))) (node (node (lf 999887088878043278) (lf 6641584550441164013584) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 94905178124558541550665754) (lf 1008918477320847390) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 761885) (lf 1099000914557960212) (lf 761885) (lf 761885)) (node (lf 3178801) (lf 114354578505740) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 548875) (lf 3440955) (lf 1044913185855242254) (lf 548875)) (node (lf 1466531) (lf 1008901983706660880) (lf 1466531) (lf 1466531)) (node (lf 4094074909) (lf 1008901985317273640) (lf 4094074909) (lf 4094074909)) (node (lf 827459) (lf 134151156957267) (lf 827459) (lf 827459))) (node (node (lf 92918464454789) (lf 3342701) (lf 93469226172458) (lf 92918464454789)) (node (lf 32438747504683) (lf 6715389545532692463640) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912455614601) (lf 1144030865128063020) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638241481) (lf 950373882530496562) (lf 15638241481) (lf 15638241481))) (node (node (lf 26939175837705) (lf 112163272884252) (lf 9003074047650059616292) (lf 26939175837705)) (node (lf 34637770743847) (lf 810740295393411100) (lf 34637770743847) (lf 34637770743847)) (node (lf 44535388905489) (lf 1008922877246472250) (lf 44535388905489) (lf 44535388905489)) (node (lf 134705544077493) (lf 765699906710355976) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1261056275853262856) (lf 139651668533324) (lf 882808885621538876) (lf 1261056275853262856)) (node (lf 12148170901) (lf 6715371534432717832222) (lf 12148170901) (lf 12148170901)) (node (lf 9076798002143725928598) (lf 129757338238988) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3408145) (lf 10737926156) (lf 3408145) (lf 3408145)))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 801728704534691860) (lf 7158066364012550996100)) (node (lf 125905692565637) (lf 1144016569597640720) (lf 125905692565637) (lf 125905692565637)) (node (lf 614467) (lf 1144014372184965160) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 1071972720797663268) (lf 1990891) (lf 1990891))) (node (node (lf 2885804043) (lf 3187075) (lf 97867272798258) (lf 2885804043)) (node (lf 129205167022219) (lf 7379508360984463310872) (lf 129205167022219) (lf 129205167022219)) (node (lf 13893214411) (lf 7822347324439237607470) (lf 13893214411) (lf 13893214411)) (node (lf 1941613) (lf 1071979319478042684) (lf 1941613) (lf 1941613))) (node (node (lf 1204243) (lf 123158389833758) (lf 8707709970787567370278) (lf 1204243)) (node (lf 130853629149350) (lf 954857684640038940) (lf 130853629149350) (lf 130853629149350)) (node (lf 123709085524113) (lf 1144030867275546700) (lf 123709085524113) (lf 123709085524113)) (node (lf 860249) (lf 6936723444023752441864) (lf 860249) (lf 860249))) (node (node (lf 2080612379) (lf 7379382255796850196496) (lf 9003074060844199149628) (lf 2080612379)) (node (lf 34638307680295) (lf 7822203200455068467230) (lf 34638307680295) (lf 34638307680295)) (node (lf 761883) (lf 1044957718626762766) (lf 761883) (lf 761883)) (node (lf 3473693) (lf 1098968476816801804) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221798021) (lf 3539279) (lf 81368021598228) (lf 13221798021)) (node (lf 96218610196615) (lf 810731499300290584) (lf 96218610196615) (lf 96218610196615)) (node (lf 125908377182341) (lf 6862972516317008347180) (lf 125908377182341) (lf 125908377182341)) (node (lf 7852564517) (lf 1062965521677123622) (lf 7852564517) (lf 7852564517))) (node (node (lf 81000834017453136398098436) (lf 878304191582781456) (lf 1098992669026058320) (lf 81000834017453136398098436)) (node (lf 59926403964941) (lf 7822257240352062128152) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306155323595) (lf 7600959377255090946100) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040911055) (lf 1098994320709419076) (lf 16040911055) (lf 16040911055))) (node (node (lf 83417800140907063963435012) (lf 123158389948460) (lf 7231970447087142141994) (lf 83417800140907063963435012)) (node (lf 63225878454323) (lf 954862082686615580) (lf 63225878454323) (lf 63225878454323)) (node (lf 121510599237781) (lf 950352988990685192) (lf 121510599237781) (lf 121510599237781)) (node (lf 140204578889967) (lf 846751500897583112) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 10478164998020038557708) (lf 954842291477118992) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 12282306713) (lf 1144014371513876510) (lf 12282306713) (lf 12282306713)) (node (lf 2056403) (lf 950362885400789012) (lf 2056403) (lf 2056403)) (node (lf 3211559) (lf 127550328537100) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1122313) (lf 3490139) (lf 8707908119275567382548) (lf 1122313)) (node (lf 26940786647049) (lf 7526983234382605828120) (lf 26940786647049) (lf 26940786647049)) (node (lf 8486430125394151096454) (lf 1144014372453400620) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449927719) (lf 1062965521945559082) (lf 7449927719) (lf 7449927719))) (node (node (lf 96217938911367) (lf 918841536568459288) (lf 1044925280483147812) (lf 96217938911367)) (node (lf 103365704237220) (lf 1144030863785885720) (lf 103365704237220) (lf 103365704237220)) (node (lf 100949364644900102929432590) (lf 7822338321638029361206) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15973843152) (lf 74770012012552) (lf 15973843152) (lf 15973843152))) (node (node (lf 3691192343) (lf 123158390030390) (lf 1062952873400696880) (lf 3691192343)) (node (lf 1482805) (lf 918844280247222300) (lf 1482805) (lf 1482805)) (node (lf 974871) (lf 1062965519663857672) (lf 974871) (lf 974871)) (node (lf 3350935) (lf 87970459795468) (lf 3350935) (lf 3350935))) (node (node (lf 10805829785) (lf 7822176171160722800656) (lf 10805829785) (lf 10805829785)) (node (lf 138001394393259) (lf 1008922875367424030) (lf 138001394393259) (lf 138001394393259)) (node (lf 123160135106764) (lf 122606687879206) (lf 123160135106764) (lf 123160135106764)) (node (lf 3326257) (lf 6936642382528994508814) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1204357) (lf 3244349) (lf 7674692289463813898254) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 7527082309176361648144) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12685107373) (lf 7379508369780556333096) (lf 12685107373) (lf 12685107373)) (node (lf 942187) (lf 122606552743972) (lf 942187) (lf 942187))) (node (node (lf 110511187435657) (lf 3260783) (lf 936842191719497770) (lf 110511187435657)) (node (lf 90067113590792198824411146) (lf 7600833261072361553944) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 128107668906181) (lf 7600869301964008489006) (lf 128107668906181) (lf 128107668906181)) (node (lf 1925227) (lf 1098994319501459506) (lf 1925227) (lf 1925227))) (node (node (lf 10035389073414974177288) (lf 15032672284) (lf 801731996492890150) (lf 10035389073414974177288)) (node (lf 61027123585067) (lf 918826688060915740) (lf 61027123585067) (lf 61027123585067)) (node (lf 123709085573321) (lf 1008918480139419720) (lf 123709085573321) (lf 123709085573321)) (node (lf 1103514964915290292) (lf 882793497022201864) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10805780631) (lf 123159530725460) (lf 1071960072789671996) (lf 10805780631)) (node (lf 12685058213) (lf 1144006674932367390) (lf 12685058213) (lf 12685058213)) (node (lf 5973385241) (lf 1004392886386851854) (lf 5973385241) (lf 5973385241)) (node (lf 3227925) (lf 129753110380556) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630585349) (lf 3424585) (lf 738671705970737172) (lf 4630585349)) (node (lf 8412490009117514285188) (lf 7822338300747308433424) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1613893) (lf 7822320299542938452008) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 1004396186532397094) (lf 1990819) (lf 1990819))) (node (node (lf 13624500363) (lf 3416479) (lf 882808891795603516) (lf 13624500363)) (node (lf 8633913990596238000266) (lf 1008905282778464280) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1679437) (lf 139653010538542) (lf 1679437) (lf 1679437)) (node (lf 15906726093) (lf 127558314950718) (lf 15906726093) (lf 15906726093))) (node (node (lf 12013707411) (lf 819747502097350696) (lf 1062940778772807718) (lf 12013707411)) (node (lf 26941189365801) (lf 819750793317302300) (lf 26941189365801) (lf 26941189365801)) (node (lf 696403) (lf 139653010800718) (lf 696403) (lf 696403)) (node (lf 17114816755) (lf 765686706665242632) (lf 17114816755) (lf 17114816755))) (node (node (lf 10671579275) (lf 1008889889078575120) (lf 9002947964452679057476) (lf 10671579275)) (node (lf 11437512784544503480342) (lf 6862999530218191224862) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 614427) (lf 1098956382189281294) (lf 614427) (lf 614427)) (node (lf 3408159) (lf 1044926379994693644) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617368583) (lf 3424597) (lf 9002812830075578630164) (lf 2617368583)) (node (lf 6715398561535624495238) (lf 918817891967795224) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8412670170696942895236) (lf 7822203208151649861676) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241477) (lf 1099000915765919782) (lf 15638241477) (lf 15638241477))) (node (node (lf 43433863553039) (lf 954852740864573456) (lf 6936723459416915230756) (lf 43433863553039)) (node (lf 33538393350157) (lf 7600959361861928157208) (lf 33538393350157) (lf 33538393350157)) (node (lf 130306960629957) (lf 7822338320538517733428) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040714415) (lf 1098992666072997968) (lf 16040714415) (lf 16040714415))) (node (node (lf 117110136283283) (lf 900827139937992756) (lf 8781496949281563050026) (lf 117110136283283)) (node (lf 92487031301390908245950482) (lf 900819985864507420) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134704470204565) (lf 950357387037261832) (lf 134704470204565) (lf 134704470204565)) (node (lf 140204243271902) (lf 8707709954294892953608) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 10551960982613777399822) (lf 6346391609265000529936) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 100067639099544) (lf 7822257243650597011486) (lf 100067639099544) (lf 100067639099544)) (node (lf 2056347) (lf 950367283447365652) (lf 2056347) (lf 2056347)) (node (lf 3162411) (lf 1062947375842476044) (lf 3162411) (lf 3162411)))) (node (node (node (lf 40133852274697) (lf 3195235) (lf 801730904363253796) (lf 40133852274697)) (node (lf 11342766245) (lf 1144001176971493400) (lf 11342766245) (lf 11342766245)) (node (lf 57729796874311) (lf 1144016571476688940) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257831) (lf 116011093688368) (lf 15638257831) (lf 15638257831))) (node (node (lf 7600770206283894702214) (lf 123158389784600) (lf 6936777502612443775012) (lf 7600770206283894702214)) (node (lf 129754989961380) (lf 783713199668314140) (lf 129754989961380) (lf 129754989961380)) (node (lf 114912858267791) (lf 1008919578443104310) (lf 114912858267791) (lf 114912858267791)) (node (lf 7852679219) (lf 936823494652559368) (lf 7852679219) (lf 7852679219))) (node (node (lf 10268893319) (lf 954870335869190202) (lf 134148203724848) (lf 10268893319)) (node (lf 29140480991253) (lf 927853678659469340) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777863) (lf 1099000913752653832) (lf 1777863) (lf 1777863)) (node (lf 3178761) (lf 87970862497804) (lf 3178761) (lf 3178761))) (node (node (lf 10805780625) (lf 6641602564839673528336) (lf 10805780625) (lf 10805780625)) (node (lf 1126003273486450842) (lf 6641602578033813061672) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1827023) (lf 122607493185586) (lf 1827023) (lf 1827023)) (node (lf 3277107) (lf 87970460188686) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1204359) (lf 3277119) (lf 9002857862773317533710) (lf 1204359)) (node (lf 88255274414894044026257412) (lf 1144013271062708240) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 34638576148527) (lf 1008905283852206120) (lf 34638576148527) (lf 34638576148527)) (node (lf 1892581) (lf 1004406082002976804) (lf 1892581) (lf 1892581))) (node (node (lf 7379382255801213173892) (lf 3252619) (lf 103364830920752) (lf 7379382255801213173892)) (node (lf 90068884532267569981440010) (lf 6641611576436974796824) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 128107668906121) (lf 6863008546213539004462) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040960235) (lf 950367286131720252) (lf 16040960235) (lf 16040960235))) (node (node (lf 114908697059465) (lf 878294296917508126) (lf 1098969576328527910) (lf 114908697059465)) (node (lf 61026049777679) (lf 139649251344412) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027448465) (lf 1144027568472178760) (lf 14027448465) (lf 14027448465)) (node (lf 974903) (lf 6125057697579801018376) (lf 974903) (lf 974903))) (node (node (lf 10268876937) (lf 17047486659) (lf 8707746011679214305340) (lf 10268876937)) (node (lf 16443154597) (lf 7379472335485979164702) (lf 16443154597) (lf 16443154597)) (node (lf 15101272277) (lf 122605076348942) (lf 15101272277) (lf 15101272277)) (node (lf 3408153) (lf 90163174998028) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2483200005) (lf 3391821) (lf 8707601874500905631764) (lf 2483200005)) (node (lf 30239724216359) (lf 1144027564714082320) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115941660810297348) (lf 1008918477991936040) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315726437) (lf 950362886608748582) (lf 7315726437) (lf 7315726437))) (node (node (lf 24740957921293) (lf 3383707) (lf 1098981673909780540) (lf 24740957921293)) (node (lf 33538393350187) (lf 7527091320773662916632) (lf 33538393350187) (lf 33538393350187)) (node (lf 44535388872717) (lf 7822239241346715402292) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906480301) (lf 130856849883198) (lf 15906480301) (lf 15906480301))) (node (node (lf 1220629) (lf 927848736896958504) (lf 846770192460939306) (lf 1220629)) (node (lf 11215841098488869093392) (lf 954858784151683100) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1728659) (lf 1004380791356112904) (lf 1728659) (lf 1728659)) (node (lf 16846250171) (lf 846751500763267080) (lf 16846250171) (lf 16846250171))) (node (node (lf 837756402512576650) (lf 774698303697944592) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12282290327) (lf 7822230222052832739358) (lf 12282290327) (lf 12282290327)) (node (lf 1810643) (lf 950349691261059092) (lf 1810643) (lf 1810643)) (node (lf 3522847) (lf 93462649454604) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10134560903) (lf 3359063) (lf 8707709960891962720276) (lf 10134560903)) (node (lf 8486322024707295297670) (lf 139648177504280) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6912811079) (lf 7527082324569524437036) (lf 6912811079) (lf 6912811079)) (node (lf 15906676901) (lf 950362886877184042) (lf 15906676901) (lf 15906676901))) (node (node (lf 96216999387275) (lf 139651064135696) (lf 765702099828031524) (lf 96216999387275)) (node (lf 59927477723173) (lf 7600977376260437671960) (lf 59927477723173) (lf 59927477723173)) (node (lf 1062970472298815690) (lf 1008919578308886580) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 9372022478413690945710) (lf 1099005867393450088) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 810731505810817156) (lf 954870335466537012) (lf 846774590507466800) (lf 810731505810817156)) (node (lf 133603213615283) (lf 123157516566556) (lf 133603213615283) (lf 133603213615283)) (node (lf 9002984002601856041108) (lf 74772361232392) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3195139) (lf 1071931485487349768) (lf 3195139) (lf 3195139))) (node (node (lf 88521357615247) (lf 7526983229984559317008) (lf 88521357615247) (lf 88521357615247)) (node (lf 33539064487979) (lf 1008916278297559070) (lf 33539064487979) (lf 33539064487979)) (node (lf 761941) (lf 1062972117538930708) (lf 761941) (lf 761941)) (node (lf 3309867) (lf 1044938474622779404) (lf 3309867) (lf 3309867)))) (node (node (node (lf 79791760605864921497911300) (lf 3211625) (lf 1044925284241702948) (lf 79791760605864921497911300)) (node (lf 15637749927) (lf 6715371531134182948888) (lf 15637749927) (lf 15637749927)) (node (lf 44535120437257) (lf 1144024268058198060) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781927) (lf 127558314950704) (lf 16577781927) (lf 16577781927))) (node (node (lf 7600842271574514024582) (lf 107213658325020) (lf 846766894060372004) (lf 7600842271574514024582)) (node (lf 26941189349391) (lf 900806791724777500) (lf 26941189349391) (lf 26941189349391)) (node (lf 8191291231262545068174) (lf 139653010604086) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577880243) (lf 6936615357632695353352) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282224791) (lf 918844288233209928) (lf 7231970451485188653106) (lf 12282224791)) (node (lf 64325524299813) (lf 954876376337989660) (lf 64325524299813) (lf 64325524299813)) (node (lf 2023635) (lf 122606552645644) (lf 2023635) (lf 2023635)) (node (lf 3178765) (lf 846758097832804364) (lf 3178765) (lf 3178765))) (node (node (lf 1008894837821472912) (lf 7527046280379342618640) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1548349) (lf 7527046293573482151976) (lf 1548349) (lf 1548349)) (node (lf 1013431976714764496) (lf 10738098238) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3506485) (lf 6936714440123032567822) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 90119) (lf 3506487) (lf 6936741461720796839950) (lf 90119)) (node (lf 1351843) (lf 6641611572038928285712) (lf 1351843) (lf 1351843)) (node (lf 4094124061) (lf 6641611585233067819048) (lf 4094124061) (lf 4094124061)) (node (lf 843877) (lf 127557510103144) (lf 843877) (lf 843877))) (node (node (lf 110511187370119) (lf 3195245) (lf 91270203031590) (lf 110511187370119)) (node (lf 15637749897) (lf 1008898685708599320) (lf 15637749897) (lf 15637749897)) (node (lf 99135754527527676485877768) (lf 1008919577772015660) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13282128667113555558440) (lf 116010422616114) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 26939175854089) (lf 102265520603164) (lf 8781496945983028166692) (lf 26939175854089)) (node (lf 34637904994319) (lf 139648580173852) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535523156041) (lf 7822347331036307374138) (lf 44535523156041) (lf 44535523156041)) (node (lf 958517) (lf 7674512142180183867400) (lf 958517) (lf 958517))) (node (node (lf 10330573011789929414664) (lf 954875284275494988) (lf 1062947375842574386) (lf 10330573011789929414664)) (node (lf 11363716799950764670996) (lf 17047486492) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 2023623) (lf 122608163454988) (lf 2023623) (lf 2023623)) (node (lf 3326221) (lf 10737811468) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597579) (lf 3227973) (lf 738678309751390228) (lf 1597579)) (node (lf 125905424130181) (lf 7527109330774125920272) (lf 125905424130181) (lf 125905424130181)) (node (lf 1548449) (lf 7600878305864728363048) (lf 1548449) (lf 1548449)) (node (lf 1925351) (lf 1044951123033391140) (lf 1925351) (lf 1925351))) (node (node (lf 1138699) (lf 3473785) (lf 129753110380592) (lf 1138699)) (node (lf 129205167038635) (lf 1144009973064646680) (lf 129205167038635) (lf 129205167038635)) (node (lf 1663051) (lf 1008916279371300910) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 1062965523153518652) (lf 16040943787) (lf 16040943787))) (node (node (lf 114359947894926) (lf 927848736225869854) (lf 7231970444888118886438) (lf 114359947894926)) (node (lf 131403384971407) (lf 900814488306286620) (lf 131403384971407) (lf 131403384971407)) (node (lf 123709085556881) (lf 1008919579919499340) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577781943) (lf 8560027915313891016712) (lf 16577781943) (lf 16577781943))) (node (node (lf 14563877001) (lf 6641512492847125954576) (lf 8707908141265799938108) (lf 14563877001)) (node (lf 134702322458773) (lf 1144008873955655710) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564270233) (lf 116008006696974) (lf 14564270233) (lf 14564270233)) (node (lf 3375389) (lf 1044925280483049484) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221568645) (lf 3440975) (lf 6936741465019331723284) (lf 13221568645)) (node (lf 88859811120682653817520134) (lf 756688302966538264) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 117111478853765) (lf 1008922876038512680) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693637) (lf 950373881725190182) (lf 7315693637) (lf 7315693637))) (node (node (lf 81000833945388945089052676) (lf 878294295977984016) (lf 130852622024766) (lf 81000833945388945089052676)) (node (lf 59926403964965) (lf 7379535382582227583000) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344827939109294114947084) (lf 1008908583192444980) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17114718443) (lf 1062965523690389572) (lf 17114718443) (lf 17114718443))) (node (node (lf 46732801155093) (lf 918828892922937388) (lf 801734196321468458) (lf 46732801155093)) (node (lf 1369121227708629008) (lf 900818886352863260) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 102762974726248130400632852) (lf 1004392885984198664) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 892989) (lf 6936777487219280986120) (lf 892989) (lf 892989))) (node (node (lf 10478164998020038606868) (lf 900799095143366672) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12282405017) (lf 7600878300367170224158) (lf 12282405017) (lf 12282405017)) (node (lf 2056415) (lf 116008409235476) (lf 2056415) (lf 2056415)) (node (lf 3309861) (lf 103358119936012) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355835527) (lf 3359067) (lf 8707745989688981749780) (lf 13355835527)) (node (lf 26940786663433) (lf 6715326495137909162008) (lf 26940786663433) (lf 26940786663433)) (node (lf 13490512007) (lf 7600878308063751618604) (lf 13490512007) (lf 13490512007)) (node (lf 7449944167) (lf 950373881993625642) (lf 7449944167) (lf 7449944167))) (node (node (lf 113811198713999) (lf 810737553325326360) (lf 801730896981262372) (lf 113811198713999)) (node (lf 130303739125925) (lf 1008919576429838360) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644900102929465414) (lf 1008908583326662710) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 130857723298000) (lf 639585914816921608) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 954862087250813060) (lf 918841538581725238) (lf 882808885621522480) (lf 954862087250813060)) (node (lf 8929043885775664726162) (lf 954865381221548060) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 679959) (lf 1004417075240370184) (lf 679959) (lf 679959)) (node (lf 3293443) (lf 8781587002582412951560) (lf 3293443) (lf 3293443))) (node (node (lf 999887088878010510) (lf 6715371526736136437776) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 94905178124558541550600218) (lf 1144026466141962270) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101305045) (lf 116009483894820) (lf 15101305045) (lf 15101305045)) (node (lf 3211569) (lf 130849266188300) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506491) (lf 6936777490517815869454) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 6715425569931664982032) (lf 1351717) (lf 1351717)) (node (lf 4094009373) (lf 1144009974138388520) (lf 4094009373) (lf 4094009373)) (node (lf 876647) (lf 950350791846445092) (lf 876647) (lf 876647))) (node (node (lf 110510650499205) (lf 3162479) (lf 846770199171924010) (lf 110510650499205)) (node (lf 32438613270539) (lf 6862963498122637312024) (lf 32438613270539) (lf 32438613270539)) (node (lf 128106595147913) (lf 139653010522156) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241449) (lf 1044951123972915250) (lf 15638241449) (lf 15638241449))) (node (node (lf 44531361882121) (lf 113262784528412) (lf 765703199339659302) (lf 44531361882121)) (node (lf 25841409253391) (lf 819747494782369820) (lf 25841409253391) (lf 25841409253391)) (node (lf 12396576851988690042896) (lf 1144030866067587130) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 134706416615636) (lf 87970057420808) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1261056275853246472) (lf 954876383787122766) (lf 936852081955291196) (lf 1261056275853246472)) (node (lf 16443154611) (lf 6862945487022662680606) (lf 16443154611) (lf 16443154611)) (node (lf 1777753) (lf 134155384815628) (lf 1777753) (lf 1777753)) (node (lf 3440913) (lf 107762877497356) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1089541) (lf 3162439) (lf 846764700808478740) (lf 1089541)) (node (lf 125906229436549) (lf 7527172381168909221904) (lf 125906229436549) (lf 125906229436549)) (node (lf 1614019) (lf 7822257249148155150376) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 1098994318561935396) (lf 1925315) (lf 1925315))) (node (node (lf 11476787339) (lf 3219847) (lf 936846589766008882) (lf 11476787339)) (node (lf 6862972516324592599178) (lf 7527082313574408159256) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15772278987) (lf 1008919577906233390) (lf 15772278987) (lf 15772278987)) (node (lf 59930564993069) (lf 1098994320172548156) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 3422724115) (lf 774711505823563816) (lf 8781496947082539794470) (lf 3422724115)) (node (lf 1071952929991475342) (lf 123156845395996) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14027399313) (lf 139653010784332) (lf 14027399313) (lf 14027399313)) (node (lf 1693418338862825560) (lf 747672309095251976) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 3959660571) (lf 7526956208386795044880) (lf 1098992666072973374) (lf 3959660571)) (node (lf 11437260579116744491030) (lf 1008901984646184990) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 778267) (lf 1062965520066510862) (lf 778267) (lf 778267)) (node (lf 3490077) (lf 91262686642188) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1105927) (lf 3211601) (lf 1062930883168043028) (lf 1105927)) (node (lf 127005338443943) (lf 819738698689249304) (lf 127005338443943) (lf 127005338443943)) (node (lf 8412670172896167502018) (lf 7379481350381815316524) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6778560549) (lf 1062972118746890278) (lf 6778560549) (lf 6778560549))) (node (node (lf 1171471) (lf 900827137522073616) (lf 1099005863165591656) (lf 1171471)) (node (lf 33538393350181) (lf 1008908581313396760) (lf 33538393350181) (lf 33538393350181)) (node (lf 130305886871749) (lf 7822320306140008218676) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040911023) (lf 1098986069003329604) (lf 16040911023) (lf 16040911023))) (node (node (lf 83418980840616371454885892) (lf 123156980588590) (lf 7674692304856976687146) (lf 83418980840616371454885892)) (node (lf 63225878470707) (lf 123157382332444) (lf 63225878470707) (lf 63225878470707)) (node (lf 134704738771141) (lf 1004396184519131144) (lf 134704738771141) (lf 134704738771141)) (node (lf 1148555360443678942) (lf 7231970428395444469768) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1302559) (lf 123154966216720) (lf 1302559) (lf 1302559)) (node (lf 1482921) (lf 7379535385880762466334) (lf 1482921) (lf 1482921)) (node (lf 1728667) (lf 1004406080929234964) (lf 1728667) (lf 1728667)) (node (lf 3227943) (lf 129749620228108) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13745036271623) (lf 3318163) (lf 9003056024455457079316) (lf 13745036271623)) (node (lf 57727649128485) (lf 7600770210677578252312) (lf 57727649128485) (lf 57727649128485)) (node (lf 1646665) (lf 7600896322462261133356) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 1071972721200316458) (lf 16040927463) (lf 16040927463))) (node (node (lf 113810124955783) (lf 927848735823216664) (lf 1062939679261065252) (lf 113810124955783)) (node (lf 1062952877763674276) (lf 139653010358296) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100949364644899552838074382) (lf 1008918478931460150) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15973810384) (lf 846751500762972168) (lf 15973810384) (lf 15973810384))) (node (node (lf 3691241495) (lf 900827140340645946) (lf 1071960072789655600) (lf 3691241495)) (node (lf 33538661834789) (lf 954873077803057180) (lf 33538661834789) (lf 33538661834789)) (node (lf 103367511432038938879508502) (lf 1062972116733624328) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3482023) (lf 846754799297871884) (lf 3482023) (lf 3482023))) (node (node (lf 10805829777) (lf 1008898685171728400) (lf 10805829777) (lf 10805829777)) (node (lf 138001260109995) (lf 1144030864188538910) (lf 138001260109995) (lf 138001260109995)) (node (lf 778319) (lf 116009886548010) (lf 778319) (lf 778319)) (node (lf 3162419) (lf 666610814337318926) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1335429) (lf 3277117) (lf 8560136005003482988558) (lf 1335429)) (node (lf 88255274414894044227608610) (lf 7600869285471334072336) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 103916399665325) (lf 7527082322370501181480) (lf 103916399665325) (lf 103916399665325)) (node (lf 876611) (lf 950357388916310052) (lf 876611) (lf 876611))) (node (node (lf 110512261177481) (lf 3285391) (lf 1062942981286101034) (lf 110512261177481)) (node (lf 90068884532267570048622626) (lf 7822194189957278826520) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 128106595131529) (lf 7822230230848925761582) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449976939) (lf 103359663554620) (lf 7449976939) (lf 7449976939))) (node (node (lf 10035389090457605750792) (lf 15033720860) (lf 846767993437683750) (lf 10035389090457605750792)) (node (lf 61026049810447) (lf 927833887449874460) (lf 61026049810447) (lf 61026049810447)) (node (lf 14027448521) (lf 1144026468960534600) (lf 14027448521) (lf 14027448521)) (node (lf 1103514964915290292) (lf 936836692550746120) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10268893321) (lf 123159530987604) (lf 1098981670956548156) (lf 10268893321)) (node (lf 12685058197) (lf 6420241643651337650206) (lf 12685058197) (lf 12685058197)) (node (lf 729161) (lf 950350790370050062) (lf 729161) (lf 729161)) (node (lf 3277077) (lf 134151156957196) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409392645) (lf 3457353) (lf 6567779561946705330196) (lf 1409392645)) (node (lf 8412526037914533249156) (lf 1008918476381323280) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 46734412161093) (lf 1008916278968647720) (lf 46734412161093) (lf 46734412161093)) (node (lf 1597603) (lf 122606686961702) (lf 1597603) (lf 1597603))) (node (node (lf 909820593553129611) (lf 3441021) (lf 936852087324147772) (lf 909820593553129611)) (node (lf 8633913991695749628042) (lf 1144013271599579160) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535388921869) (lf 7379517383576880857140) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906726061) (lf 129756532932670) (lf 15906726061) (lf 15906726061))) (node (node (lf 12013723795) (lf 878301994170105896) (lf 1098969576328642598) (lf 12013723795)) (node (lf 26941189365777) (lf 837765192095219740) (lf 26941189365777) (lf 26941189365777)) (node (lf 1745107) (lf 139653010849876) (lf 1745107) (lf 1745107)) (node (lf 17114816747) (lf 6936741458422261956616) (lf 17114816747) (lf 17114816747))) (node (node (lf 12550660251) (lf 1143997877899690000) (lf 9003074065242245660740) (lf 12550660251)) (node (lf 12282388647) (lf 7379508364282998194206) (lf 12282388647) (lf 12282388647)) (node (lf 1007643) (lf 1098994317085540366) (lf 1007643) (lf 1007643)) (node (lf 3440927) (lf 93461709930508) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764852231) (lf 3473749) (lf 846758097967349780) (lf 4764852231)) (node (lf 8486322024707362447522) (lf 927825091356753944) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8412670172895966150788) (lf 1008901985585709100) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241445) (lf 116009885630506) (lf 15638241445) (lf 15638241445))) (node (node (lf 43433863667727) (lf 954870333050617872) (lf 747687702258040868) (lf 43433863667727)) (node (lf 59927477755949) (lf 7822320290746845429784) (lf 59927477755949) (lf 59927477755949)) (node (lf 8707854109071898132676) (lf 1008918478797242420) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140203773485231) (lf 1062977069569114216) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117108257235077) (lf 918841538447507508) (lf 9002857878166480322602) (lf 117108257235077)) (node (lf 92487031319405306755432466) (lf 918834384642424860) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9003002018649834406084) (lf 1004400582565707784) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1148555360443678942) (lf 8781496930589865377800) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10551960982613777367054) (lf 6641539514444890226704) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1531963) (lf 1008908581716049950) (lf 1531963) (lf 1531963)) (node (lf 9224371956932425629850) (lf 1044951121959649300) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3195179) (lf 103358254252044) (lf 3195179) (lf 3195179)))) (node (node (node (lf 40134926016521) (lf 3228003) (lf 846766900637040676) (lf 40134926016521)) (node (lf 92919941079177) (lf 6346436649659320827928) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535120453641) (lf 7527172396562072010796) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577847527) (lf 122608163455024) (lf 16577847527) (lf 16577847527))) (node (node (lf 7600842263877932630150) (lf 139651064201240) (lf 801730897786585124) (lf 7600842263877932630150)) (node (lf 1433647) (lf 810734797835190300) (lf 1433647) (lf 1433647)) (node (lf 131405666967695) (lf 1144027567264219190) (lf 131405666967695) (lf 131405666967695)) (node (lf 16577896691) (lf 1044909887320064008) (lf 16577896691) (lf 16577896691))) (node (node (lf 10671546515) (lf 123157785894970) (lf 1062957271447273520) (lf 10671546515)) (node (lf 64324987412517) (lf 954875276826345500) (lf 64324987412517) (lf 64324987412517)) (node (lf 2023641) (lf 10738098188) (lf 2023641) (lf 2023641)) (node (lf 3227913) (lf 738671705165299724) (lf 3227913) (lf 3227913))) (node (node (lf 123705863905425) (lf 6715389541134645952528) (lf 123705863905425) (lf 123705863905425)) (node (lf 1126003273486385306) (lf 6715389554328785485864) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 2089183) (lf 103364831109180) (lf 2089183) (lf 2089183)) (node (lf 3375413) (lf 936836692953399310) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 936826793187852302) (lf 1335431)) (node (lf 99517413531813) (lf 7527091316375616405520) (lf 99517413531813) (lf 99517413531813)) (node (lf 34638576148511) (lf 1144013272673321000) (lf 34638576148511) (lf 34638576148511)) (node (lf 1925349) (lf 116009483092004) (lf 1925349) (lf 1925349))) (node (node (lf 7379454313395251101828) (lf 3375481) (lf 10737926192) (lf 7379454313395251101828)) (node (lf 102816082665643) (lf 7379481339386699038744) (lf 102816082665643) (lf 102816082665643)) (node (lf 8560262142083443769540) (lf 1008906383766503470) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16846266603) (lf 1004410481660166204) (lf 16846266603) (lf 16846266603))) (node (node (lf 114909770817679) (lf 810737553727979550) (lf 801731997298212902) (lf 114909770817679)) (node (lf 61027123585039) (lf 783720896249823260) (lf 61027123585039) (lf 61027123585039)) (node (lf 123709085556937) (lf 1008922878185996360) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114783987) (lf 738665108900970504) (lf 17114783987) (lf 17114783987))) (node (node (lf 14563877013) (lf 684626310076760080) (lf 8781532987974186729532) (lf 14563877013)) (node (lf 16443154581) (lf 7527046288075924013086) (lf 16443154581) (lf 16443154581)) (node (lf 14564368585) (lf 950357387439915022) (lf 14564368585) (lf 14564368585)) (node (lf 3424537) (lf 801730896981164044) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630683653) (lf 3457357) (lf 9002749779680795328532) (lf 4630683653)) (node (lf 56628540203047) (lf 1008922874427899920) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926681115943859833552900) (lf 1144026466813050920) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852597349) (lf 1004406082137194534) (lf 7852597349) (lf 7852597349))) (node (node (lf 42333143965709) (lf 878285499884830736) (lf 107762877497406) (lf 42333143965709)) (node (lf 26941055131661) (lf 7600878297068635340824) (lf 26941055131661) (lf 26941055131661)) (node (lf 59928820162573) (lf 1008906384169156660) (lf 59928820162573) (lf 59928820162573)) (node (lf 1067481769849749676) (lf 134154579509310) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 15944596496403) (lf 954870334661230632) (lf 93462649503786) (lf 15944596496403)) (node (lf 1369121227842879528) (lf 123156979630108) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1744981) (lf 950340894362599432) (lf 1744981) (lf 1744981)) (node (lf 1144052310303654074) (lf 74770951831560) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 33537051025421) (lf 783705503086903312) (lf 33537051025421) (lf 33537051025421)) (node (lf 16577388711) (lf 1008905283181117470) (lf 16577388711) (lf 16577388711)) (node (lf 1810635) (lf 1004392886789505044) (lf 1810635) (lf 1810635)) (node (lf 3178789) (lf 882798990016725004) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208302727) (lf 3424599) (lf 9002857866071852417044) (lf 11208302727)) (node (lf 1384489) (lf 6198817661073102192664) (lf 1384489) (lf 1384489)) (node (lf 6912860231) (lf 7822230229749414133804) (lf 6912860231) (lf 6912860231)) (node (lf 16443547845) (lf 1004406082405629994) (lf 16443547845) (lf 16443547845))) (node (node (lf 87420906365063) (lf 89620398440472) (lf 6567806592340562624548) (lf 87420906365063)) (node (lf 59926403915789) (lf 7822338305145354944536) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062970472097464516) (lf 1144027567130001460) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040960233) (lf 1099008065611399276) (lf 16040960233) (lf 16040960233))) (node (node (lf 954846693886673028) (lf 123157382332451) (lf 97860696031280) (lf 954846693886673028)) (node (lf 133603213631667) (lf 139650190983196) (lf 133603213631667) (lf 133603213631667)) (node (lf 9003002017000365523092) (lf 116007604043784) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3219847) (lf 1098953083654225928) (lf 3219847) (lf 3219847))) (node (node (lf 88521357582479) (lf 7822131135164449013776) (lf 88521357582479) (lf 88521357582479)) (node (lf 34638576115755) (lf 1144024267118673950) (lf 34638576115755) (lf 34638576115755)) (node (lf 6241820701) (lf 1071972719723921428) (lf 6241820701) (lf 6241820701)) (node (lf 3326251) (lf 1062952873400696844) (lf 3326251) (lf 3326251)))) (node (node (node (lf 79791760605869320014209030) (lf 3228009) (lf 1062939682751217700) (lf 79791760605869320014209030)) (node (lf 128104447402121) (lf 6862945483724127797272) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259970569) (lf 7822338316140471222316) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 130856849883184) (lf 15503777959) (lf 15503777959))) (node (node (lf 1187857) (lf 95668450738204) (lf 7231970443788607258660) (lf 1187857)) (node (lf 61026184060971) (lf 918821190502694940) (lf 61026184060971) (lf 61026184060971)) (node (lf 8781650092566125297806) (lf 1008916280176607290) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846315699) (lf 639585918038163464) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282159239) (lf 954873085252239432) (lf 8707709977384637136946) (lf 12282159239)) (node (lf 64325524299797) (lf 123159127375900) (lf 64325524299797) (lf 64325524299797)) (node (lf 1728663) (lf 122606686879756) (lf 1728663) (lf 1728663)) (node (lf 3195149) (lf 1062930883167813644) (lf 3195149) (lf 3195149))) (node (node (lf 303139) (lf 7600833256674315042832) (lf 303139) (lf 303139)) (node (lf 33539064504349) (lf 7600833269868454576168) (lf 33539064504349) (lf 33539064504349)) (node (lf 8302034753247350751392) (lf 14161281086) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3522869) (lf 738668408375377934) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 155655) (lf 3359035) (lf 846754799298150414) (lf 155655)) (node (lf 1368227) (lf 7527055287578597376016) (lf 1368227) (lf 1368227)) (node (lf 33538661785629) (lf 7379481348182792060968) (lf 33538661785629) (lf 33538661785629)) (node (lf 876645) (lf 127558315409512) (lf 876645) (lf 876645))) (node (node (lf 110512261111943) (lf 3244397) (lf 1062940782262845478) (lf 110512261111943)) (node (lf 1044928033423917192) (lf 1144006674529714200) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 99135754527527676485861384) (lf 1144027566593130540) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257865) (lf 122607492382770) (lf 15638257865) (lf 15638257865))) (node (node (lf 44531361898505) (lf 107214866432028) (lf 9002857874867945439268) (lf 44531361898505)) (node (lf 61027123601455) (lf 774711497837576220) (lf 61027123601455) (lf 61027123601455)) (node (lf 44535523155985) (lf 1008919578711539770) (lf 44535523155985) (lf 44535523155985)) (node (lf 7852433461) (lf 8707529810309797806088) (lf 7852433461) (lf 7852433461))) (node (node (lf 1261056275853262868) (lf 123158993854540) (lf 8707746006181656166450) (lf 1261056275853262868)) (node (lf 12685058227) (lf 6346436652957855711262) (lf 12685058227) (lf 12685058227)) (node (lf 1630359) (lf 5570543628) (lf 1630359) (lf 1630359)) (node (lf 3293455) (lf 97867272699916) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335443) (lf 3260741) (lf 765699907515662356) (lf 1335443)) (node (lf 99517413499013) (lf 7822257235954015617040) (lf 99517413499013) (lf 99517413499013)) (node (lf 1540256) (lf 7822239234749645635624) (lf 1540256) (lf 1540256)) (node (lf 1990887) (lf 1044957720103157796) (lf 1990887) (lf 1990887))) (node (node (lf 1006739467) (lf 3506553) (lf 130852622024752) (lf 1006739467)) (node (lf 102816082649227) (lf 6715425574329711493144) (lf 102816082649227) (lf 102816082649227)) (node (lf 5302231115) (lf 7822338317239982850094) (lf 5302231115) (lf 5302231115)) (node (lf 16846250155) (lf 1062972120223285308) (lf 16846250155) (lf 16846250155))) (node (node (lf 936836693155233928) (lf 954870333990141982) (lf 7674692302657953431590) (lf 936836693155233928)) (node (lf 131403384938639) (lf 918828887084204060) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027432081) (lf 1144027568740614220) (lf 14027432081) (lf 14027432081)) (node (lf 1144050111280365750) (lf 6272640657369000624136) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 7969714099905612644488) (lf 6715299469142098378768) (lf 8781695117560772362300) (lf 7969714099905612644488)) (node (lf 9002857884217955877012) (lf 6641611579735509680158) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1008925627771322520) (lf 122605076463630) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3391773) (lf 1062939679260966924) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11074183301) (lf 3457359) (lf 9002776801278559600660) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 774702701744455704) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125908377247941) (lf 1144030864859627560) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693605) (lf 1044951123167608870) (lf 7315693605) (lf 7315693605))) (node (node (lf 81000834017446539126980612) (lf 878297594512916496) (lf 134151156957246) (lf 81000834017446539126980612)) (node (lf 33538124898317) (lf 7527109335172172431384) (lf 33538124898317) (lf 33538124898317)) (node (lf 100344827939107644646129676) (lf 1144016572013559860) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040943791) (lf 1062972120760156228) (lf 16040943791) (lf 16040943791))) (node (node (lf 29139004465157) (lf 918828887084392492) (lf 8707664936990316838954) (lf 29139004465157)) (node (lf 1466419) (lf 918833285130780700) (lf 1466419) (lf 1466419)) (node (lf 102762974708232082422267924) (lf 950350789967396872) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7852630077) (lf 7674647250169005228040) (lf 7852630077) (lf 7852630077))) (node (node (lf 10478164998020038606860) (lf 918813493921284112) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1499305) (lf 7822239229252087496734) (lf 1499305) (lf 1499305)) (node (lf 1826971) (lf 122605479002132) (lf 1826971) (lf 1826971)) (node (lf 3326245) (lf 4161142796) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208417415) (lf 3391835) (lf 9002893894868871446548) (lf 11208417415)) (node (lf 57727649128487) (lf 6862900447727854010392) (lf 57727649128487) (lf 57727649128487)) (node (lf 15503843527) (lf 7822239236948668891180) (lf 15503843527) (lf 15503843527)) (node (lf 7047274567) (lf 1044951123436044330) (lf 7047274567) (lf 7047274567))) (node (node (lf 96217938911371) (lf 878301993096364056) (lf 846766893926055972) (lf 96217938911371)) (node (lf 130304812884139) (lf 1144027565250953240) (lf 130304812884139) (lf 130304812884139)) (node (lf 100948774286038799349235726) (lf 1144016572147777590) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15973843176) (lf 87970057125896) (lf 15973843176) (lf 15973843176))) (node (node (lf 1237015) (lf 927848737836482614) (lf 936852081955274800) (lf 1237015)) (node (lf 8929061900174174208146) (lf 123157785034780) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 778311) (lf 1044951121154342920) (lf 778311) (lf 778311)) (node (lf 3318163) (lf 9002947931467330224136) (lf 3318163) (lf 3318163))) (node (node (lf 999886538786652302) (lf 6862945479326081286160) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 103916399648939) (lf 7822347315643144585246) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101305037) (lf 122606553661476) (lf 15101305037) (lf 15101305037)) (node (lf 3244337) (lf 1062957271447273484) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1106053) (lf 3522875) (lf 846754799432466446) (lf 1106053)) (node (lf 29140078370853) (lf 6862999522521609830416) (lf 29140078370853) (lf 29140078370853)) (node (lf 11658617006051033448476) (lf 6715425583125804515368) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 942183) (lf 1004393987374891044) (lf 942183) (lf 942183))) (node (node (lf 110512261111941) (lf 3211631) (lf 93469226287146) (lf 110512261111941)) (node (lf 58827831877675) (lf 7379472332187444281368) (lf 58827831877675) (lf 58827831877675)) (node (lf 128107132035269) (lf 7379508373079091216430) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638012073) (lf 1062965522482430002) (lf 15638012073) (lf 15638012073))) (node (node (lf 44533509398541) (lf 116559171977244) (lf 6567806593440074252326) (lf 44533509398541)) (node (lf 61026049810471) (lf 837761893560287260) (lf 61026049810471) (lf 61026049810471)) (node (lf 123709085573325) (lf 139653010636858) (lf 123709085573325) (lf 123709085573325)) (node (lf 134706416615604) (lf 846764700003172360) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 10268893333) (lf 123159128334414) (lf 1044938474622795836) (lf 10268893333)) (node (lf 103915996995749) (lf 7822176178857304195102) (lf 103915996995749) (lf 103915996995749)) (node (lf 5973385289) (lf 950340894765252622) (lf 5973385289) (lf 5973385289)) (node (lf 3457297) (lf 114359947362316) (lf 3457297) (lf 3457297)))) (node (node (node (lf 872488965) (lf 3342663) (lf 882793497827508244) (lf 872488965)) (node (lf 6641602578041397330052) (lf 7822320286348798918672) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1630403) (lf 1008908582387138600) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 1099000915631702052) (lf 1925283) (lf 1925283))) (node (node (lf 13624270987) (lf 3375485) (lf 1062947379332612146) (lf 13624270987)) (node (lf 8633913991695816810658) (lf 7600869289869380583448) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 13893197963) (lf 1008922876441165870) (lf 13893197963) (lf 13893197963)) (node (lf 7315497005) (lf 1099000917242314812) (lf 7315497005) (lf 7315497005))) (node (node (lf 10134659219) (lf 878296496611885096) (lf 9002857875967457067046) (lf 10134659219)) (node (lf 130853629149326) (lf 139649519812636) (lf 130853629149326) (lf 130853629149326)) (node (lf 15101206673) (lf 1008922878588649550) (lf 15101206673) (lf 15101206673)) (node (lf 2056315) (lf 7674593206973476683784) (lf 2056315) (lf 2056315))) (node (node (lf 3959676955) (lf 7600743184681767469072) (lf 1099005860212703294) (lf 3959676955)) (node (lf 11437512784544503578662) (lf 1144009973467299870) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 680011) (lf 1071972719321268238) (lf 680011) (lf 680011)) (node (lf 3522845) (lf 846767993437601804) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1006706695) (lf 3375445) (lf 1098959680723877908) (lf 1006706695)) (node (lf 127005875364007) (lf 837753097467166744) (lf 127005875364007) (lf 127005875364007)) (node (lf 7822338331541218279556) (lf 7527055302971760164908) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906709733) (lf 1071972720931880998) (lf 15906709733) (lf 15906709733))) (node (node (lf 25840603766799) (lf 918841536031588368) (lf 6272640672762163413028) (lf 25840603766799)) (node (lf 26941055082509) (lf 1144016570134511640) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323589) (lf 1008916279773954100) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114718415) (lf 1099000917779185732) (lf 17114718415) (lf 17114718415))) (node (node (lf 83418980840616371656237060) (lf 123158389964846) (lf 8560136020396645777450) (lf 83418980840616371656237060)) (node (lf 92484965266054652776169490) (lf 139650056749084) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 134704738771093) (lf 116007603929096) (lf 134704738771093) (lf 134704738771093)) (node (lf 140204511772894) (lf 7674692286165279014920) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 10551960965571011592206) (lf 139647640633360) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1482905) (lf 7527109338470707314718) (lf 1482905) (lf 1482905)) (node (lf 2056395) (lf 116008409350164) (lf 2056395) (lf 2056395)) (node (lf 3309863) (lf 134148203610124) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13745036271621) (lf 3514795) (lf 765702107344224292) (lf 13745036271621)) (node (lf 57727112224777) (lf 7822131139562495524888) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259987013) (lf 7822257251347178405932) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577798375) (lf 1098994318964588586) (lf 16577798375) (lf 16577798375))) (node (node (lf 113811198828687) (lf 954870333587488792) (lf 1071946878650023972) (lf 113811198828687)) (node (lf 129753983303844) (lf 756691601501437980) (lf 129753983303844) (lf 129753983303844)) (node (lf 131405666967755) (lf 1144026467752575030) (lf 131405666967755) (lf 131405666967755)) (node (lf 15839592656) (lf 74770951536648) (lf 15839592656) (lf 15839592656))) (node (node (lf 10268893331) (lf 918841538850160698) (lf 1098981670956531760) (lf 10268893331)) (node (lf 33538661834773) (lf 123158724673564) (lf 33538661834773) (lf 33538661834773)) (node (lf 1777875) (lf 1071972718918615048) (lf 1777875) (lf 1777875)) (node (lf 3514795) (lf 78069486436364) (lf 3514795) (lf 3514795))) (node (node (lf 123705863954577) (lf 1144006673992843280) (lf 123705863954577) (lf 123705863954577)) (node (lf 846779546229620890) (lf 139653010407454) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 778271) (lf 14966587440) (lf 778271) (lf 778271)) (node (lf 3195187) (lf 87970460073998) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1597573) (lf 3309885) (lf 8707709957593427836942) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 7822230214356251344912) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12685058221) (lf 7600869298665473605672) (lf 12685058221) (lf 12685058221)) (node (lf 942147) (lf 1004400584444756004) (lf 942147) (lf 942147))) (node (node (lf 110512261243017) (lf 3342703) (lf 1098971778305130538) (lf 110512261243017)) (node (lf 90068884478223274941366282) (lf 1008900884731887640) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311039013001) (lf 1008905284254859310) (lf 119311039013001) (lf 119311039013001)) (node (lf 7315742763) (lf 116011093704764) (lf 7315742763) (lf 7315742763))) (node (node (lf 10035389090457605734408) (lf 15033983004) (lf 91263626248230) (lf 10035389090457605734408)) (node (lf 34637770711055) (lf 954855485616750620) (lf 34637770711055) (lf 34637770711055)) (node (lf 15101206735) (lf 7822347338732888768584) (lf 15101206735) (lf 15101206735)) (node (lf 134705476960436) (lf 1062937482117349384) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 88520954912905) (lf 139652205404244) (lf 7674728343549600366652) (lf 88520954912905)) (node (lf 16443220149) (lf 6715389548831227346974) (lf 16443220149) (lf 16443220149)) (node (lf 5973286937) (lf 1004393985898496014) (lf 5973286937) (lf 5973286937)) (node (lf 3293461) (lf 747687700647411724) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2483134469) (lf 3244363) (lf 6936714443421567451156) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 1144026465202438160) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926090784102505085681668) (lf 1144024267789762600) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8929278100447367282850) (lf 950357389050527782) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 15944059559947) (lf 3506557) (lf 1044938478381236284) (lf 15944059559947)) (node (lf 1417261) (lf 6863008534118911098904) (lf 1417261) (lf 1417261)) (node (lf 59928551710733) (lf 7527091336166825705524) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906676941) (lf 129757338239038) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013756563) (lf 837761900606865448) (lf 9003074048749571244070) (lf 12013756563)) (node (lf 26941189333009) (lf 918829986595848220) (lf 26941189333009) (lf 26941189333009)) (node (lf 1728707) (lf 122604673400840) (lf 1728707) (lf 1728707)) (node (lf 17114816699) (lf 765686707604766728) (lf 17114816699) (lf 17114816699))) (node (node (lf 12550627475) (lf 711647907975233552) (lf 9003074085033454960744) (lf 12550627475)) (node (lf 12282388631) (lf 7527082316872943042590) (lf 12282388631) (lf 12282388631)) (node (lf 104576584825608356753915930) (lf 116009215361044) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3473695) (lf 801734195516096524) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4765048839) (lf 3490133) (lf 7231970434992514236436) (lf 4765048839)) (node (lf 8486285992611741450374) (lf 954846689523630104) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630279) (lf 1144009974406823980) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 122606955397162) (lf 16443613413) (lf 16443613413))) (node (node (lf 81605370723237347941498886) (lf 123156242235408) (lf 8560036937906308562980) (lf 81605370723237347941498886)) (node (lf 59926672416781) (lf 1008916277894905880) (lf 59926672416781) (lf 59926672416781)) (node (lf 990906280989769924) (lf 1144026467618357300) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 140203773452463) (lf 1062977070374420584) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117110136316053) (lf 927848737702264884) (lf 1062942977796063274) (lf 117110136316053)) (node (lf 92487031319406406267060242) (lf 927841584031383580) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 8117540287063797563540) (lf 950362884595482632) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3162371) (lf 9002857859474782650376) (lf 3162371) (lf 3162371))) (node (node (lf 86441664369572064459407374) (lf 6715326490739862650896) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 34638710399027) (lf 1144016570537164830) (lf 34638710399027) (lf 34638710399027)) (node (lf 1810525) (lf 1044957719029415956) (lf 1810525) (lf 1810525)) (node (lf 3244331) (lf 882808885621522444) (lf 3244331) (lf 3244331)))) (node (node (node (lf 40134926082057) (lf 3309923) (lf 90170691403812) (lf 40134926082057)) (node (lf 128104447402149) (lf 6420223625954293252120) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259986953) (lf 7822320301741961707564) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911047) (lf 14965784624) (lf 16040911047) (lf 16040911047))) (node (node (lf 7600842271574581174410) (lf 107212987154460) (lf 8707664933691781955620) (lf 7600842271574581174410)) (node (lf 26941189349415) (lf 819741997224149020) (lf 26941189349415) (lf 26941189349415)) (node (lf 131405532717199) (lf 1008922876978036790) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846332147) (lf 720654014831771656) (lf 16846332147) (lf 16846332147))) (node (node (lf 12282159251) (lf 123158390063162) (lf 1099008059235991600) (lf 12282159251)) (node (lf 64324987412501) (lf 123158993141788) (lf 64324987412501) (lf 64324987412501)) (node (lf 1777815) (lf 10738196492) (lf 1777815) (lf 1777815)) (node (lf 3293449) (lf 765693303332175884) (lf 3293449) (lf 3293449))) (node (node (lf 15100813465) (lf 6862963493724590800912) (lf 15100813465) (lf 15100813465)) (node (lf 9224218816401005428890) (lf 6862963506918730334248) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1826975) (lf 116011094507580) (lf 1826975) (lf 1826975)) (node (lf 3391797) (lf 1098966279539032078) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 1062927584633274382) (lf 1597575)) (node (lf 95119098552453) (lf 7822239221555506102288) (lf 95119098552453) (lf 95119098552453)) (node (lf 34638576082975) (lf 6863008542915004121128) (lf 34638576082975) (lf 34638576082975)) (node (lf 1990885) (lf 122606552858660) (lf 1990885) (lf 1990885))) (node (node (lf 7379454317793297612932) (lf 3408249) (lf 107762877497392) (lf 7379454317793297612932)) (node (lf 96218878664843) (lf 7527055291976643887128) (lf 96218878664843) (lf 96218878664843)) (node (lf 7969930299079227113608) (lf 1144014372587618350) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906726059) (lf 1004417078730031164) (lf 15906726059) (lf 15906726059))) (node (node (lf 114909770817673) (lf 878300893987373086) (lf 8707664934791293583398) (lf 114909770817673)) (node (lf 91277957943850287122137102) (lf 810742494416699420) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027432137) (lf 1144030867007111240) (lf 14027432137) (lf 14027432137)) (node (lf 16577880247) (lf 6936714436824497684488) (lf 16577880247) (lf 16577880247))) (node (node (lf 10805780617) (lf 5829855753602429288464) (lf 9002893916859104002108) (lf 10805780617)) (node (lf 103915996881045) (lf 7600833264370896437278) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564368537) (lf 846754800841752590) (lf 14564368537) (lf 14564368537)) (node (lf 3473689) (lf 846766893925957644) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4630814725) (lf 3490125) (lf 6936723450620822208532) (lf 4630814725)) (node (lf 88858040197222780681601030) (lf 1144030863249014800) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 117111747322053) (lf 7822347321140702724136) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258181) (lf 116009617309734) (lf 7047258181) (lf 7047258181))) (node (node (lf 42334217707533) (lf 89619861569552) (lf 114359947362366) (lf 42334217707533)) (node (lf 59926672416811) (lf 7822239225953552613400) (lf 59926672416811) (lf 59926672416811)) (node (lf 59928551661581) (lf 7527109350565335220276) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 134155384815678) (lf 1957999) (lf 1957999))) (node (node (lf 29139004497941) (lf 123156577935400) (lf 882798990016774186) (lf 29139004497941)) (node (lf 11215841098488869093392) (lf 139649654046748) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 64327135043605) (lf 1004384089891045384) (lf 64327135043605) (lf 64327135043605)) (node (lf 8255283261) (lf 936823494652854280) (lf 8255283261) (lf 8255283261))) (node (node (lf 33537050976269) (lf 810727101253779472) (lf 33537050976269) (lf 33537050976269)) (node (lf 1107986125593821334) (lf 1144013272002232350) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2056413) (lf 950350790772703252) (lf 2056413) (lf 2056413)) (node (lf 3195173) (lf 1062942977795899404) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355786375) (lf 3473751) (lf 936830091722735636) (lf 13355786375)) (node (lf 26940786663461) (lf 6346391613663047041048) (lf 26940786663461) (lf 26940786663461)) (node (lf 98531217785703672605851654) (lf 1008905284120641580) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443547813) (lf 116009885745194) (lf 16443547813) (lf 16443547813))) (node (node (lf 96216999387271) (lf 107212584484888) (lf 6936741473815424745508) (lf 96216999387271)) (node (lf 59927477723149) (lf 1008918476918194200) (lf 59927477723149) (lf 59927477723149)) (node (lf 1062970472298815684) (lf 1008922876843819060) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 16040960209) (lf 1099008066416705644) (lf 16040960209) (lf 16040960209))) (node (node (lf 954862087250813074) (lf 123157383241780) (lf 1062947375842476080) (lf 954862087250813074)) (node (lf 133603213598867) (lf 900822184887795740) (lf 133603213598867) (lf 133603213598867)) (node (lf 778329) (lf 122604673810440) (lf 778329) (lf 778329)) (node (lf 3227907) (lf 7674728314962298044424) (lf 3227907) (lf 3227907))) (node (node (lf 8191075032088930599054) (lf 1144001176434622480) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 94902964506261946789871642) (lf 7600977379558972555294) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 761933) (lf 1098994317488193556) (lf 761933) (lf 761933)) (node (lf 3457325) (lf 1071960072789655564) (lf 3457325) (lf 3457325)))) (node (node (node (lf 79791760605869320014209028) (lf 3309929) (lf 1098968479770247204) (lf 79791760605869320014209028)) (node (lf 11342749833) (lf 7527028270378879615000) (lf 11342749833) (lf 11342749833)) (node (lf 57729796874249) (lf 1008918478260371500) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076870068535266164902) (lf 134154579509296) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9346855575561) (lf 107214463729692) (lf 7674692301558441803812) (lf 9346855575561)) (node (lf 34637904994343) (lf 927828389891653660) (lf 34637904994343) (lf 34637904994343)) (node (lf 8781650092566125265038) (lf 1144024268997722170) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9224480056519836713138) (lf 7674485120582419595272) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 6715326495144419672198) (lf 123158725419080) (lf 8781496953679609561138) (lf 6715326495144419672198)) (node (lf 64324987297813) (lf 139651801792540) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827015) (lf 116009885581324) (lf 1827015) (lf 1827015)) (node (lf 3244301) (lf 1098959680723648524) (lf 3244301) (lf 3244301))) (node (node (lf 319523) (lf 7822194185559232315408) (lf 319523) (lf 319523)) (node (lf 4094124085) (lf 7822194198753371848744) (lf 4094124085) (lf 4094124085)) (node (lf 1013431976714764448) (lf 10738196542) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3359031) (lf 8707601871202370748430) (lf 3359031) (lf 3359031)))))))
set_option maxRecDepth 524288 in
private def p32969 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x302415b9229046147ce16b8ef298130dac1ab82051812196c118823505d2011c7a78f0506fa0dbc7b392311e8d30261ab80c91ece1e0c1e58f390ece3d8c321836b12863d7c6048ef2a0b31d1c7a74c09815212fc8fb829892870814025866104691e0e0648f671ec60dac79f8205240a08c41178f5f0c36195400780471ec23bcc26c8f05097e47cc1bb89430dd23d1c1da91c08ecf03247b38f6306d63cfc10286930d2a1a5c7b28f39079648141178f5f00220ac477984d9064a12fc8f943cb9ec60dac79f820505c63d3c779837106fa3d1c7828047026608d430f86550cc23e8c1b38f611ebe13641da829d097e3cbc1e58f5881933d8c1b58f3f040a197c11882350026005c016804b008e3bcc7af84d91e0a12fc06486930d2a1a5c7b28f3905c63d3c1b78f470df248241b28637053a0ed43368f591e5e3d841e5c26705fe3022064cf630c8a12fc214865f0d62221c44487610ece20943c1843d0a7a052406480a91e720b8c7a7836f20b23d1a1abd1f907963d1c1ab8f3f05023d841398f2f0cd209748ff9235048147fe1398f2f07563d624a3d22d1e7d25162a987168fdf3d7c7798f6309b212fc4a2475d8ec21f323adc205046e19847af865b1ec63cfc77984d9097e251c8f943579e7e0d5c8ff8f388d5b3d643ae83ab0f9609021abc35705021bb21abc36b245e0adc1398f2f23f20f2c7a3825d040a1a9415883251dfe3d6402983ab047e1f243e587590eba20843ad87ef10e60d5c11b802d0096011c7798f5f1e0a029c214812d00190d5e1408f6104e63cbc33483cb1e8e18e432d86610cbe3d8c7af8f6708521bcc30c83570e0e1ab4001843ca45f0adc79f8205002208dc914cef30cb60b5c7b151f99eb23cfc17f82731e5d0f2e1b5820523f23c140239229046e187c1e58fa2a3f747ec79c43cb82660dac1e5522b8d2e0a52914c25d1e7e0adc9158f3904e647ac91792291e7d48f679c8f3f05f23d62915d1f91e0a04cc023836b040a48ac1e58360a4570adc099804704ba3cfc10282a31eb248ac318802b009a09cc1408f2f1ec20bfc334923b848648d619e92338f9222ac3f1522b8266011c1b582051f460f2e1e5815aa3f30dac8fc8f3924560b8c1108f4f06fa48ca915c36b040a48ac30e861f0cbe3d9c1be8f4f07ce0d9c01082b2a4570dac10282370022004c91583670c560aca915c36b07ce3d3c1be8f67078e48da90ccef300223cfc10282d305ae3d3c7b183e7243147e679f91f923ff0af477951f9a4560ea491a82811ec20a2413991eb1e5e09748ff865b0cc247e47b18f5f097e3bca91cc7e3067d47fe1b592371ece18f43348205046e004c016804b06ca3bcc7af862b085247fc25984bf0d7a3d8a91bc2050cbe1be411b801306c948d61b582210e0a48ce7b392318df21c3a917c7d30eb248b63f1833ca4570a2412e8f3f04e60a0479791eb1ec219a412087cb0eba1f54914cef3244f02a415e8292a44b1f2c911c8ad0fa94886096834e8ec71d8c3f9521f837e02a4163840f0526485c408521d885a012c3308450a43710b4025866108a5486634f82b28f2f1d9c3cb521791561f4a90ac7cb242722b43f744df80320ac226cc4df0b7a1362908c86d0f05483e3bf920d91362092905c7471ecd482637c8366a40f1d1c7b15205840a012c3308232a407226c3e052018c8e00ec10d494598b625141b98f23046e08c479f828104e6250c7b051fd8d5202cc15951fb87ce3d3a4a3c0ad0d02251411b861d0cb60ac419286e8928747ec797868104ce47f462d866905ea250c4a28947002600b402580471de647cc7af8f050c7e47fc79c83250dd947fe054877b0eb21f243e9824105260ea41a483d506c23d1a3bdc77b104203240a4843ca3fb099c1e68bfa90eb1d8443a8618a3f73cbc4a28c4f23d60c041818eff1eca02b435282b0a3f318e432d8f630d2e0a548fbc6b10fa622ac44151f586c20d8c009861f046d47ce7798eff024604044fd51f191761ec28f7c65d089903e62b687b51146217207bc0f7003203e282cc6f907221c4a81ccf231e9e0de47824f339e6640e41be91009e6f0dec1bf8f009e670dec1bf90589e5b014433482429e4f3cb47938f3305fe3cda796d1ef1e5a0be479451ef86160bdc79e48a7815a1a7c15a48a58cf21a6c36d476f8be217e43a685cf09f11db645288a70eda1dbc41a87a1090a15a40c451ed913220d28f5cf2f1e7e0bdc79c51e98be214d42cd858a9e4b099c12f8f248e7717c428784ab09f5124e2f991d68913124c244858a8e731cec39c8636a3cf470c0f391e5836600aa8f1c46308ca096a530c2f5019e2982350c6a30d421752530ca6101a629b28f0c8b310a1477e2ee854323bb070c8edc85311461ea28ecc4a7098521263b78848a3ab16842f8851323aa16f42fd51d788c213fa8eac4610be2144c27d51d38e6e1d4228ec5f10a3a179c2fd51d1895613528e7cf3b1e560bfc7a551cd8e6e1bf41b351cb8d4a0ad28e4c18b238f1ec445d8798a38b06b41fe83e2909b0fa405882b287e3208c456884c87df0fc42e983eea38705d40d881e6a3830c9c12d51bf836a07822d4c3490761025e04b84a08abf14cc2af85a90a8946f60b681d0a37718bc30e8047046d46e6100831307b20a527d1c13306c93c860fe82169de33c8401b80311de13c867d1802f1e41) (ReplayFast.packedGroup 6 0x251c1c680091e4607f46b18d650cae481c1098217207219343208fa31ebe3d841dc842d0092154c2448452a40f002479191f5806e3bca8f5c1fd0c960dec10a41359e5e3cfc8f58135070e0e348fa8f4ea3f7029c08080c2a3d71f240048f2303fa0ea48f5823f0c0a00049149243042d41661678ef2826b3cbc79f820b00123c8c09a836106ca1be47b391fb00123c8c1ea81fd20b23ce41f387431e9d41663e987c9052a0a4c3068005048511561ea80091e4607f49158f3907ce416209ac7d31e7e082c0048f2303fa00840098029025604dc0998f05007604d492383630c3e18ac37e86f91ece192c1bf82190f8622543ca9249249a0acc22a8f4f05ce492a22ad20700123c8c1bf803b1ac6359477981bf029a14f429f8f5f06ae1152926c0091e4607f43e98f39052e02a4779524b8e823d8a924c0091e460adc15c82b31e71491e0048f23248e47ee16682b923f5491e1ea80091e463c1401d81fd052a3ce41f39039248b490c109413580123c8c0998f0500761f4c3e48f2f1e7e07f4303860d0482090c002813507aa48b479c83e71e9e40e4166821924871efc45687e5067948b60fe82b9052504d60998f05026a04dc0108f3f04160d8c37e86fb0df248b47b3523b856a3ce2916c0091e460dfc0048f23007607f430382190f7e22b43f286931aca48b479c82b905263d641ec841d1e9e10943a781e1177d48b615982b7067947ae0048f2303fa0ea41da8f2f04be09024a3c38d076e04d41b2487d8b3a162a3f7c55302c50d2e034825880130d2c139800880170a5c00586188eb3226c43e40c9837206dc015400986960974916923b1e723cbc8f582811ec219a400492430eb2251a004c009071203241a582811ec20f1c91b87291ecd1ab610083d9243d032691d8f390d2e3d8c1748ef31e9e0d2c10f8009071248ec8f58f39040203247ac83d9243e3c141e8813302b50026797834b05023d84334923b23d63ce4100825d1e8e002435687d480133cbc1a582811ec219a491d91eb1e7248b412e80c90fde080414a82930c2600140048243242a0d52921c2010f921f4c1218005052d1df6456877ca48322ec44e47578eae003291fc101067548f6183833ca4770d2c14086ed06960a047b082731e5e19a40ff922d04ba3cfc91e8eff00a60c0491d523d8d4a0d2c1408205015a0c9415882e50ddd48be0df840ea45b3cfc914d1f71e9e0b4c77952199136221a266c205099948269198342a3ff10a4324853f087947de2128f1489a70814023839f046d13361c9823686af134c26685d486973cfc102834b056e0d5c1188ef305a60e4c7a74357869648a479f434b86963d3c1ab91f58e863d9a3d1c8ab0fd91dc63b887a2a3e71fc444d87d6a377186444188ab10e10f2e1e587ec981301942c5488b885a11523b0c0690b150f2e455881086970e4c1ab8f670192250c7af86490ec2196c7b18ef309b212fc62d82e31e720d2c34b8201015212fc1e5476186ae3d9c4a18f5f0c9210a41028231046a0b8c174802d008e3ce41a58ef31ec63c1410080a90d2e12fc29f8297087a1f4c455882086af081432f83570ec23d3c1d082e3046121ce03182568f070d043be877b915a1f923b3c25304aa006431282b48ec30d5c3ad865f05ca08143b08ef31ec603240258227008e3d7c26c8f05097e06fc5a3475b8cbe08143ad43578cbe08141ab875b873608c21abc3570eb60bc23b0c39b04691d6e79c83571ec61a5c1a582010742250c7798f5f015212fc32283cba3ee0a5a1abcf390cbe08141748f4f06ae0f541ed8f4707224824009823486af0e6c1ab434b9e723cfc8f582fb0696018c77f43579de60ba47a78f390402197c0648205046a003c0238f05243e0d2e79c8f3f040a0bd48f582fd04ae19e47b240c9840a0dac604835707aa0d2c3ad82b7079608d400987611ece032490482e505d23d1c79c83db1e9d1d861b5834b040a0f2c11a80471e0a3bcc016875b056e250c7af8429181219241be8f4f05c60ba491e8f391ec61d9c05484bf052e485c3bd43cb9de61d6c15b834b0cb60f2c79c8f630cbe3d9c3b3822b0c72186c1b589431ebe10a46048205007202a425f86b11106221c3ac87610fa6209414b843d05ea47ac29e853f04ae3c1400d81628eb70d2c1b58f3f040a08c432d8f6323e61e0a1a5c88b18120d5c1ea836b040a0d2c32f8237002648247a3875b1e721fbe1ee8f588eb70814604835707aa0dac32f8237002648247a380471e0a3bcc02580111e7e0acc34f8f6305ae1fba1a5cf67069647d47a3434b85023d8431e82731e5e19a4445825d18120d5c1b5820506960d241bb8f05008e08dc32d86611ec63d7c214875b1e7247ac34b82410c321f2c45688728eb70dac8dd804718120d5c1ea8205056648bc3ad51f5911630241ab83d506d60f1c10291f4911730241ab83d506d6081415b888b1e7248647a392251e9e0ba47798f6301521a5c8ff83a906c61be43828f66a44b0f647ac521991163ce415b8c0906ae0d241ed8f4f05d23bcc7b180a90d2e47fe79c825d04e60a0479791eb1ec219a41209225052d222e604835705c60ffc7a7476b8ed6222a8fcc8ab0f9130260ff8f2f04e6080479c836b040a30241e5865b05ca08c2604c2031e8e080479c8205056e486411743cb81921e0c1e58f6686af0dac79f820506ae)) (q (ReplayFast.packedGroup 6 0xf8c40488b30f660742458c8b311613cbe1a483829e4702f40398ee69e0b2144418c8b31061214e45188529dff15140c3894790a222cc3cd48938bea1d3a414c54510a6228c3d481c48f7321bc3dc47a791661e9a3f9c1c50fdb1ec445d87a48f9b06cc0f04217807e085a3e4c5e9087e155a3b9c07b0f9222ac3b947c18cfa19ec2c544558e6e0d2e391874e852b115437c80290c6d0846103867d069504de315862f026e0d9a001c0091e463cfc82c87cd1e7e002479180031ec209b48dc87bf115a1f94005c2f50679000e3e680091e4607f43e080030c72194c10d803f1ebd000e3e687c124521fb4782821100163d1c0048f2303fa0a541aa8003043619343258f5f1ece0e744a2429580163d1c37886f31ece08fe1ce870e84231f343e080091e4607f43f988950fb2084430391f5043508463e6823f1e5e08449148f3f05ea002479181fd052a3ce419089471dfd1fb63e687c124520bd40058f4700123c8c0fe803b025a480410d8f630c0a181c30483550fe6225444986dd0d823d923e0c7cd23ee3d3c91487c11136204c20787ed1e0a06fc77947eda3ee3d3c3e687ed0f8a21b4414823f1e5e09ec33980091e461d0c7b39207073a251438b86911ebe14f423684290c9a10ea3f6c64f0ca2482c7b147a190de1e8211fcf3f00123c8c12f800b1e8e3d641d5922905ea07f48dc87bd11561f243f6823f000e0d3a3eac587093d1f4e3d187bc842348a479f8f5905ea002c7a380091e4607f43e98eff04223cbc19383211eca3ce434c829506771f5445687e5068108461d5825f06761f9c44d82112449251632e89448fa73cfc17a80091e4607f43e691f71e9e48ac3f387e3113622ac3e087d3111a46e412f8f2f20723ce41918f65240e086c916c6050c0e1b023e6c00b1e8e0024791836d0f9948ae79f82f5068148a67ac800b1e8e0f5c3e6d1f71e9d0846304860503fa1f343f8824104220d42448c7cd11362244360522583fa1f043e68217000208fa8dcc0091e4607f48fa82128ef71dec3df4d658cae1af26b1c0b10ba9206e40d88950fb1137e33c86a509be096a438c65d0e1d205634c831501560a5a3b7c5730aea1dba3f7c89510291ba62f285588aa710a425f843c8913485c3de445584160e3437c8364877321b441442a9a3f21ef210ac61f0c561af20cec66f0c6d0296232802a8017082c0048f2303fa358c6b28f3f0016097412f826d1e5e3d841da867304b2006400d8067014a0d841b4836b07160e3430f862b0df63c147b392490076192c10d87c50d2221b4236848910523d7c09ac4290a7e10ea052cf3f00123c8c005825f1e5e09741da820b04da3d84339825900c63bfc0338069003e006c12a82f503fa358c6b283d5014a0d941b5838b070e0e347828f4f1ece00ec3258135059a3ce410d82a90f7a18dc455864f0fa611547b1413583fa0ae405582930fae226c3e0821a814b187c37d835b0b160f4c2d2869080173cfc10580091e4607f409a83b5014a0f5437482f5244a3ce415c819d077246e412c8f4f04f60e1c2a98f61042a1bc43f787bd11561f4c438922d001602ac7b283271dfd1fbe0048f2303fa1fba10ac0091e460ae417a820b03fa3e8c10a8f051eca00ec19382171dfe1ef405588ab0fa60a4a1dcc0091e46189c33c86731eca3d843208214833b0f546b18d65001e006c034806700c60ee477f86fb0df20d6c2c5819d1ecd489679f8135014a1ba417a80091e460f9c91446e987aa0ed410580091e461ba41dc825304b609ec33c8f611eca190410a8f3907ce3d3c7ac82cd060e489210ac20b00123c8c0fe82b905fa1a6414a87d711361f0410a821706d600ec7d18f0487730ed4105801b00c60d9477f83871e9e0ee43df88ad0fca002479182cd1eb20c1419d894782023bca374c3d5076a082c6b18d650c4e18ac1af86fb0df20d6c12d8f67001e0064034806700c6162c77f819d1e720ac41f382b71e9e3d641829224833b0024791864b03fa0bec15c80ab05261f5c44d87c1042a0dfc782819d02b5029609a83b504160294374862704b6095400d83cd06c11ba610583b506c60da400d83cd04a5029679f8135014a0ed44a3820b24561ba400d836106d20e1c3158f4f24924892915cf3f026a02941da894704161894313924906c60e1c9128f4ea07302ac81c46e99e7e04d41da89470416002479181fd04b209ec3748f39057246e47a7838706c60d8437c81331ece3c1401d837f2489002e34c8665001546e60048f2305720ed410583b90f7a22ac3e9903901563bfc8e08f651eb21a648dc46e99e7e04d405283b5128e002479183230dd248a67a782cd24491ba6105838706c618ac15982e70dd1489692183b8814b0ed44a3820b00123c8c00c8021014a0d841b4838b070e189c7828f4f04b600ec16683b90f7a1f04455889b0fa61dfc81c8f3906423bfc77991eb837e47ea81cc0091e464894916494784160bd44a380190042096c3138368928f0bd4105894704b6006c03183691dfe18ac17d923a928f0bd43128679056a3d9417e8f38826b3cfc797813505fe3d6209acf3f00123c8c0fe813511561ef41dc8f4f2452154c3f7d1f5042d154e1c380091e46192c7b386f90c721c3a1dcc0091e4607f41fd82cd23d63d9c1c683b91ec6191c10a8217207200b401f81330fde3d7a1dcc20b0df2) (ReplayFast.packedGroup 6 0x117e455845e8eaf22ac3ab48639156223240cc8ab1031186643b86188b6f21a42db486190d616da42fc8650b6d217643385b68adb217c2b6483790c615b2417c85d0ad920b6430856c895320dc254445f905a117a3b4c82f08bd00363b4800c8ebf1d7c00642458cd207fc12252b182da07462f781d08aab16742f48554a3af14548eb47cd8bee1f32936c1f924d947fe01e91fe902b080440a4873840e21ca453c209114d48de1c89236a3c7081c8f151d38bea474a8e6c20b2399472e10491ca846f081411b4235840a08d2226c42d0899114e21684528dff14e437f484d8412213209cc53b027108c6102823084670814119422f840a08ba12cc20704b1096e103825a855b082415646018be218022ffc5f10bfd17f62f885fc8bf717c42fd4257840e095a12ac20704a9094e10382528abb14d42ae45578a6a155a2adc5350ab512c621884b0889f10b42274451885a114227dc5f309f5180e2f8860288d710bc23542b584120ad2157c209055d0ace10482b28563082415844fd8be613f227cc5f309f114062f985008e9b17d43a647518bea1d421b3c20b06cd0da6105836886cb082c1b2436184160d821b1c20b06c53e8e1058fa283cb17dc0f241df8bee077a0f0c5f703c1078e2fb81e28ea717d43a952298e3a48a28fec20923f914762d0851ca38717dc8e152af82de069a93ec50b24f9079e2fb81e6a55b118c2c552ab839e16cc27352a9823e0282953c16b07654a963378690a54717cc230858aa5433bb47d782691fb54a7e40487b29ebf17dc7af5219891a162a73fc53f1cfd2096358921910494a762f181ad080a071241ac83511321e7c0c1485190a222cc3cd8182a5271c24949483f90de20fa929c5f124a520c622c91d9090620c441d529b9e0a120294cc5990e0649cc94bd26b0e594a5606c80dd005549ce2cc85e324e54a4e2f1840b10514a468fb8182a51f17bc0b481d0a49f0814927448b89160282946c13b030520ce45188328f5f207c3d7528b80ee27e28ebc6d323ad4a2613283b28fe3226c3f852878f521e740c15285817a3e3a92ec5f103de49728dec07523794a0e19b823b210149fe340872ca4fb1a0c03a8435090d0d2e2fb834aa3af17dc07791d68a8714cc2a15263817a071a922c1411dfd46f64f081151066228c3c64f5988b21212601c5e124fd20a60a4882898031ed440183b28ecb0034436876497ff193c31b4bfd82d2061a5fdc07103152fde09d81c488ab17d422a4bf38bde10848de4bf188c249125c3c0bd1f591e2e3d3878a960f47b43cf485790de215a420c8bb108115860388075151d06361048f58830706342b08182925f17d44974a758a6616440a487070bba15122aac5350aa91f2629a87c893c31a0c2ca807508b21424242492f8da21d42496cf3d222e098487447e18b26498a3d8c23b0765124e28a84928e9f22643f046e9980217c45fd8bf1125a24bc601872303ee07e40f8927b160e29d44f08b870e9e1d4c5fb81ad02d2172c39984050bc649f49388bfd17fe1ec445d87a524a207145f986e90e163d92940c5e3027e49448fa8186a4e714cc0a09272a4ff02f40e1527d8b36168c5ff927114e949de0a485dd0e0e20a25fdcb0724ee2fdc5f883c117e60ff41e48a75035a30045fd92710b362ffa93dc5f108a949e62ee814102d23bfa93bcbf1180217c422a8c02a4eb16fc2e083f2a4e71c0c2a24f3f8bee3cfa938c5e30b321c0c81c52418be24902937c4f501ed3d862e085b91ec149b62f8925ca4d7478444f4081811202040155267835e4962932c73124b30ec4400c3e31002202645988088fff22ec3ff52418b4617fa36ac6d517f147be92087fe90b722ec42d856c97f31c74390863697eb17c429485a10bf5211e44c884697e32fd458391ef17e249645c3816d24c92fc692c8b870bde06ac0b6926713c230042f881f714ea300c5fc879911761ec48de8421083a2fc45fb86d123a52fe62cc85f10316061c039814117f22ffc29485e50bf549a6039818aa4cf07e4600525983e230028f7cb0717ea49645c3816d23de499660085a30b3629d49308bfea4c705040c351ef98022fee2f88b07125e17fc30185e50bce14bc2948bff17f627845fc8703017a10d47ca91ef1f1916a638d85a8a4b32c1c5fa92591802168c2cd8a7517fe05ac930c5dd0282497e3818efea4bb14bc30052598bee4964601525b8bee1cdc926874ea4b330042ff85bf0b821d3c2c481e0a4af451417b915ca38b0d248e252558a72175227fc51b09fd494e2f385230bf51ba609d81410dd22ffa928c13f08160712927c655046146fe2fb91bea49b16042c491bea49714d437447bb903e1eea401c8a310051e76451879ca4931c2477f52478ada1e6445d885aa48b1b3c27c52438bea07842e9874ea4771cd43998636a45710648bc52298a721ccc37f5225862a45b23aac5f50e6e1d522acc5350bd21562905c5350ab1155621f8554a40f14d42aa51f7838a47d63d3879aa37306ac0b487f303a141668e38186814717d436887528143028400780a28daf1b5436b863697fb06bc2f781d1039e107c0688bf10db22ff281cc141105314cc4144f678ca21c527b2c6c50d9218da7b1c5f71ec305ec0f04f5f836603640ef4eff8b2614cc77f4f598d3e0ac27a3c0ff03853cfe0bd91be9e7317bc0b68349083a))) (q (q (ReplayFast.packedGroup 6 0x15dc0f04c6f8a2e46ca62ed2230fc9312e0d685e3080a071a54acf6b1dee042c7f74a8d98962a3464481f1152a31746338599152a47745d04c5d952a16640f88ba102d206ac0fc928118ba322c5d089ff02d24cd43cc91f126824bf463751dd835605a493e4c6f98a64d346374a8d98964d940fc81f123ba297c0d589a324be2a2c54c927b0e462a3444987530b7e1afc36886cf17ea2a245498a8f019e107c22c85092639497e2ee870315321c6c2c8816d0bde14cc92f87b30f6a478442f882f0a82115c21992c7151e1684294927f09394b1e22b8459086a2a4c54885170d9e1c5a92fc16d26824bf4544934d151947769b281f103f247746254185a3ee06128eed25f26de06ac8ee92c6a6df05045d2927324f621649b58b98a4bf05042ee936d24be2e5a9b6c16924c105963d6880c82bf0594009815ea51701c49455369835a4a42924c16b24914d9654b8c4b26d20504646927308aa4d9442c536b8f5e4a729b4cc4b02821774634925f82d6497a9b3c5270245471e8e392fca593004404d527d87824a0462e4f4782d206ac2c981410bba49f42a2884f10b247c43d78f47039d4b1e501927124f610144fb52ab8b1e4b1a8eec1690356477493992ab01fe4b229a2d3450f4921d605e80b7087220ac00644a990ea12a29b2c7af253a31c29b1c6a506460ac29afc405083a228a625cb2d03f207c45238c4b16554d7628b86d30dd9312e57889bb26ba2c849af8b23165e1c8c44987530b7e1afc36886cf17ea2c745948b25083e033c284845918964d8697084eaa6bf49ec597535d8e06176c2c98af102d226ec77f8145163e4d74591935f165d4d760b4935d25f94d7e578816913761cdc3a886d1163a4d049aec7b50f3a4cd29adc5bd0bf54cd61e6933503154d6636993578a2213f29aac14518b5312e0b48c4aa6a710c42ea53518cbe1c329a7c0d5039d4d3636891d288df11bc396534b8d9e13e29a4c6cf0ea5312e94781d5035e033c62553478db21d4a9a2d1f125f94d0e2c481e6a683108406781d4a67f48ec3a6533d835e4cee20f81d2a673195c99bc69b0c6d4cd603886e8a66718641dc8438a6631cdc1f9532f81a2044a996c0d1039d4cae91d8892a65320ac3e353278cb21142992c71b0e594c7698e84ea83a306ac0e8532388d6162a962c0d1259d13262a092c509914c862ec91d9258a150298fc73110394c7642587bb03a54c6e38893198e12052498bc40b20b94c563d291f1108215a62b481cea627189c38753118d1e14a4251530f8b224a4a986c6f70e1d4c2e23084f8a613129c40e53078aea16240d353058ba2136a981c459243d03ae229865909b5039e07380eb0055207e031881ea3a314448e853018cc2222a2b4c56909cd4bfe06a81d68447088c01552fd883a06bc9584f2d8b363cb297dc5a10a52180a97cc7a703854bde2c28500a5eb1e7445652f38b120782242c45901a21214456527da4fa1512242c83309094bc62d085fea5df176c0a287090a894b562cb87010aba10cc96a8482a5db01ac25052eb898a20f43d552e981364b9e00d815aa5cb1cdc44952e389d24b8642387b6a5bf011426c52dd811e111424f52db836a079a96cc04101354b5e010815a890f121c782cf050a8122b63da884511594b562b4818aa5a71a8427b84b0a5a305ac0c552cf88b2139a966c045089d22ce0be88b2a5934b2442751dd8bc605048ee9272a59705a40d581cea59347c40e752c7886a150c26092c5907a2152961c239050d4a6e2ec84352536150a960c0b500554afe32e8450a57b1aac3a44717895613e2388c7170c3e1c4295dcf210ef60d1295cd2031e414ade3e98352a56b1c8c44952b38ca61142955c599028249cc93ec947030949462f2859b0bf5489e35282b2a443012c3308236a43f129c2725201809211428f3d039018d477e26585d48fc305ac3f051c18f3a1f828dec6ab0dcd46e6329844ca0731d7c3bf4f2d8bca17fa792c041008a155a5f8c17d00bf017c2c548bb808e156a459c177005522b62f692aa915714248de48298bba20a2451c5ef237122862ee90388edb165c3b6489b8402487a44cc5f723cd225e29991de912b163c93e488d8bc6494214ac20b05291ab617c86ac910b14545f844ff8be613fa10bc64d042d1d9e10487668aa719142a944df8412137a440c2651e4921de101922090df09a4796486d8402489a435c1fd2401074e2f781d2903f081c8e0435384060d4a1a8c20306a10d561018354869f080c1a7424383fe090a123c1ff048d09060ff8240852f080414b429384020a4a14cc20105310a6e100829a887310a421c443b885210ea21bc429086d10f6214843c8a8f14cc2a3421b83fa086a273c5ed09cd151629985448a8314cc2a041d78bde075a0e7c5ef039d07562f781d489db17b427644eb8bda13aa272c5ed09c913a62f684e8843307f410c421383fa084a407c81f101d1ff640f87fc90c321bc430482d90de20b23d6c86f0f591d7e44d875e8f27226c3c9477591361dd2411c8ad10451efe45687be90d322b4442483d913220f23efc8990fbd1e3e44c878e905f228c417485f914622823fcc8a30ff12176459885c907722cc41d47f791661fda40ec8bb10bd201e45d88068ed320743b44867903a225a432c81d110120ae40e882a8f0f21b43c3477790da1dda3cac8950f29) (ReplayFast.packedGroup 6 0x31be5a585330bde2d3c3a991d30ea215d42c28b430e5e494c66692fd035e2d1c5a487b30bb64eba558c3c7079a0f4425b81f903e231bc5588aa714c6269429985910e36336455a4de182da4bf49a081cf15522a6c06891d30db22aba66cc16d19b24bf49a08aa9269a2a6a66cc5ef0f6a1edc417878f08ae333455780d108b22aac28e85a126222ab403580bd0a0e044a666c5170d9e13e465dc5cf0ea131be1e383cd096e07c455b926119c20f3425b83c703e22adc9308cbb177607e450b8c6f0f661e9c0d587b50f3a4e94666851d19a617849318599031601ac66c8405198533662d08737112616149884c6f83564bf49a081cf19c2330c64a80d123a61b6466c4ab782d605a45d84a658826109a529c0e103c514962f38524896f294c63783c7079a0f447698a6520d229d442988b510b21ebc42787070bba0524299939b0e2237849da8ab7081606b439881c9103a1d248ee84b715754ed663783c7079a0f447698a5314ca41a438381490e2229d442c87fd0b223cbc9da85e727994ed65298c6f078e0f447698a6520d229d48f0889f0e0e16449928681273605249e788590ffa3cbc56392fb276a2b1421a9066a79f29d442c87fd02921c1c5618f2f159d4f36300850325e22b148ee926d24fe2b1c4d48ac926df10d498bc0bd264141a65658abf07fa06b43988f39262d299676983d120d2299498bca6f27822baa532d06914a63b4c63783d1079a0f1c2c88707029229d442c91e10ffa227c98b93c10e6e474c53288e311c2224c99285750e3a1a042ff86030e22179c205838525f64ed436f8f65041a198a98bced318de294c0a485dd0e0e0f4453a88590f5e1ff49cd83cd0e224c5c1fd8413070a413c54c936f059e16d40e4506994a606ac7698c6f27360f441e683c725f64de4834873723a6224c35f86cf0da215d4301850325262afc56a8ae315424f2e0b6845908424e7a9bcc5910b2a2b52834d37925f617bc5618aeb15b205b429985910e0e17740a48a75252e213c42d845908e62b9c28b871120d1294e7698c6f07a20f1c52b8a4d0a661644383871b25f647745288a530bb210d42a0884f23c2227c39686812796290c2f7816d10b6116452a85170dda1b3c52d53cba782296a9e4c16b02d22bda9e3c71b16b94f163829316a78703840f253c1a76e17fc9dfc5750aee490a9dec1ab277716640b49280a77305a40d59280a76f17042df93b1a5e6224a926c70520613b4e6378ed3027e4e6c1e68ecd0e0a31ba769cc6f079a0f1c9268b59276216f42df85c10e221c1497d8b6d1da6115c22c8b7b0a2e4ee2769c16b0e364bec5b691dd16ea16649db89cb0a5e180c2b9857527722dec2f68505094e3b4c41788451706139435f874ca76f4bec8ee8b75276e2dec28b86030ae64ee627c86cf17054ede5b680730a16129c9db884509ce033406881e316014ede2cc93b6a7634bec5b691dd16ea166430085ff24da49fc281857713962dec0398459094e4ec42738845276f1e7496853b1819a03440f28b00a49b31bc0a2870727360f34766c711206131be1e883cd078e4934299859125f647749d88b471682292c5a285d9086a1c6c0b587110e06150442791e1113e1cb43408b4f276a3b3442d845908e631bc5a453b1a49a4e6c1e693b702821c449d853b7a49a17748ee92fb0b220f441e683c7154e2aac38d8aad086a1c44381854123c2227c3968681156a43249dac44f243a11340078045050e186c32c825b27671b4437351dd8bce477294cc71b25314ec638190308a5716842958602a75f129c42e52978b224a5c2a253ab8bba05ac922524da49a1e741e683c719760f449d58ab0a74f01ac094524d8f6a0f349d38cc3078e32ec1e88ab11696338439b91d311261b449268c95177610849d6c1ab251d4e9e1e683d115620f1c65d93ad0f524e9a9d6c79d27574bec66693a5142e49b429785bf27554ea62ba8892a74f0f345a593a72752175c2f091dd19a54ea60d693a90b7e179c6699263142e14bc9d5c6030aea224c67053a9a4da477450b926319a54e9e1e68405169514962928600a74b166403992d0a73305b49cc480f901e20da924c14524914e8e25885d4a7431ee4402539f81aa4d869b081d6a73b1c2483144c98bb210d4264539b87a20f340af5399883a16a29cbc5db1dfd41660b690592561488e9118382a72b480c3bf53938b7e224a9c8d2231e5d4e3e382870319bd4e269c49391271e44ec16c8fb4a7230ae416782cd1f714e3e16082c31f894e269c490e71f360b1c86d5389a7123e6416990dea71b0ae416882cd22a14e2e16082c522d54e2615e82bb1f3d450e15c82cf1f8122a68b78fcf058e450a2afc0470a8f197c11b446f8a6611bc427885923c2216c3b8889f031211dc396447182d24164947446f8a66157c2a3847103121e643b8885b115211ba238c47108fa216c44e872ca70f16442cc8ae8a70b17642a253838ce219bc2c553818b32165456b537f869228829bec16b030d4dee38d8cf8a6f31c6c56153778e3633ea9bad0a902023e529b9c0d115294dc600882b0a6df102438285910bb6151442c88530ffa22d41c282d10e914d9642988b50e914cd60678ff6a493176c924531d886a4c82963c0ab05f60a4a93fc5170c0149f614e83f4a4bf0a9431b522390ae1fea8eec5230c013cbe1ff8f2e9def)) (q (ReplayFast.packedGroup 6 0xf4425b805508ae10940748ab3197a28645a68477199e167425784610a2a4b72257c011001e286417a8cdb01ea034c804447782d61c6c03993a50f321e7c3ff878f076611dc79e804127d2412a23bc3350602317c10f835f19aa11a635d82f286bf02f4285811281d32d3450c8ab3197a05ac38d80e90a060d7c28a8ccf00e64e943cc879f0ffe1e3c1d9851119aa02f408b830102250d7e2818b4d14320bd45598cdb01a60d7c23480f50036018c032805902b611dc667859d0a3e1a3c2508cd50866178405e8fb123b23f1c18188391082416223bc5ed02d61c6c2cc845900e64e946ad924688d32d3450c80ad08d202ec05e8c5f19aa11d635d82f088d33f1c7dd833505fa317c7f286df05e10d7e50c80d3169a470c807815b1fda06fc7b741db880a3312074ca1912c6257c07491c302b6076c66d80d3258640720edd1c303b6079c44c85d108d213ea0edc58702f213ec257802a81db17440f340e994320bd45598cbd02d61c6c2cc896312be07740ed8d8701d203b423a802b06be04e409d81870f321ffc1d993cf199e026c0398f3d06063d6a1afccbd02d61c6c2cc8535068e0ec440287a103164e9423b806b199e474c1af859d08c24a8c393866f0945361e5a68a1919b6361c010815b258646347f1905e9b0f336c5a68a1901ea006c02c815b1b0e4b0c8c68fe3837e3f8a82cc4eb09d211642539058a587141c284905999aa333c781c59d0f91361e82f904b02223c0a23bccbd02d6166429a8187274a04ec66781390b3a4a8c37d836288eb1b3c6714457879a015417a83c7197a108420d8bbd19c633140da873708ae10941f983f523a6224c2c4871d03ce0d94056801b0d9e03d222bc3cd078e32f421093dd177901561e383cd197a258c4af92c300aa10845de821983da4a5202ac45725860f341e88ab3078e32f40b5871b0b3225844b1895f04ba11d494a909d1bf637fc5de8d8707664214402827304f609e43dc882d20ee430478881d500aa00c432082190cce11dc06a87690f8d361e1818301218a3fcc0ea84f50f6e336c42393e1094e4f7a23ac16b084a07b408e8b4d177a06ac82c92b127d21ed440183b306024f9a22bc45725860f1c1e68cbd12c6257c94a8bbd08420f341e88ab3078e32f42cc8457169a05ac0d592b10f6a1e749d3818a88af0f341e88ab3078e32f40b5871b0b3212dc21281ed169a2ef42f784210356416495887b50f3a062c22b81bf08e9115e0358e9508ae463223ac06b1b0e3f8c22bc82f08ae11d4667868f0b3a128a961c3cd07a22acc1e38cbd0b324f8c21281ed169a2ef421081ab20b24b0c9f4d163037e3f1a961c3cd07a22acc1e38cbd02d61c6c9f181ed177a10845a681ab25621ed440183b30b3241642128301258604749f3cf6f037e403a961d3e3084a0f345a683c7197a07b45de842107a22acc2cc81ab20b205ac38d92b10f6a200c1d982f705ea4f9c1d8885f027a022c00880fd04ba048c9f482b7043e4b0c1798681114e1cb41ea86f306aa1e8c3f18344a7d30bd49f253e79f7606fc8a453e585621a9434f86eaa7c7022c1e683d115660f1c65e8011001e0bd4090812927c6146c07d53e38242033409480e319b64f8425393df108a14b42f6816b0e3616646678459105e4f746fd53e18a4e33529efc50309ce11642968ccea52b05d494a91e582ea07940f1817923c94f7620d8ce324b633129edcbf90ea54f4e06d80df005549160458083005523762109020896f237425b83cd27a6337c1e38cbd0bb61c0c0b5924516994f663648bf926551b5644986d50ea14f5e28a86cf0dd94f5610c868510ca1f1a9e9c3cd11ba12dc1e88ab2a7a307b421353cf8d1e1bb29e2c1b503c54eee2bb858709414b0e0b5879d1006062c1d9806b258505d60d8817503c14e862968128a73310740b69399035e20143dc81d6a73705d48df48dd91ba12dc1e88a5911ba12dc1e38b810e0e31bc0b58b5a90eb0a7417840b9817221d29cbc64125754ae63838a7502920ff41a492229d9b1a1403d8ab18eee21fa46ec8dd079a0f449cd84b7084a2ac40a487071d9949361a2864725721f9a558c71115d204fc92648dd896e0f4446e8ae9079a4e6c2058ab0a633129c2744ab1827e1c44382905c91bb4e6c1e6931a896f4e6c1e883cd078e12dc21281f1156223749cb871127424c6453753a1827e4f129cbc1ab27421c449dd816d272e4c4438293cd1596102c8e9919508421b4455053cd83564c3a9ddc1ab277a4c3c55f53a183564e849dd8ac2a7434e84382840b0e222bac9d7c14920b94e860b681ab272f166494048dd95620f1c1e884b703e223745828705272e05b452d8c6f17054c469cc93a125f9237655883c7079a0f449cd84b7084a07c43888705272e237452193111601237638293af279a237483153cd883a1084527934d1491237646e88df232a0de41ff87450812442452791b1279a291a9d7c16d0e0a31bc488890f275e418c8ca837907fe1d14204910916ca46c459593cd84421cdc8e9869b276b2fe444953af883a10845b2934d16754e5e5ac8a4d26234f24637506984422fe2637c145272d2ac61e383cd07a212dc0fc81f115622d045258af5279226fc5a5853319b231ba769c29d07dd33662cc871b169e17bc36786d116922cc49a087b50f3a20bc0c5845708b201ac5a285a12621) (q (ReplayFast.packedGroup 6 0x17c462453df8ef648fa73ec6dd066136c66d88e7d060e4f8273ed3df1ced36c66d88ebb060a39f29f4d39501854f9e00f8636a52f0c8494b53e380a24be29f0c2f5063a0c646cd92971c694f7e17a83090606369c94b8e40a7bb17cc2fb805901f54f6634c8296a7ab016407a53cf8cca1a129d3c05306364be29cec05d0055328e20e8ca2a65f0f0c12d52f98cd6090a96ec5f30bea1a9433c86daa58717cc2fa86a50cda1b6a6f1c0ad2395376e6f187471bb54ac633c8872a54700dc10952978be617dc056806301f50ebe0a4939c875b0ebc2b583aca48f02b419082b0818b00e421c920f018947660188f20a28b00dc7904c5d867e317414b511380a6444a89cc3250561444e3348301067e48cc12146058c0a1834358477990561de2887c0a905ee0a5a885c731083a178c0d592b10f661e9c40488b1038e0f94165874894a707b452946cb8df20d92233c6cb08ce13e286ec5e90956144435b90c5888e135285fc4950ca6011422950bd8a0e4cba264c58f0991117e031845ea11f05ec0f681e4a0bf1c6c341872ca0b3167c0448155034d412e7e290e705ba45aa7f6c2f3055d3f960228653092a11427f1c11f09ad3f0e17287c89e3b0da41d34f1b92d623cc48b93ab132925761048207041625748a2910f05fe44e2502ca0504da099c1388f1a940b281413782631e5128165028f1c9f6f43c416c8fce9f4b3e948808fdb059e45a27d2cfb71f960b347d24fb785b20b4c8754fb18d9e14c43774f8b823e109a7b7c26304ce439a7adc19701313c46021865b046537fe0f581e09bf70c8c12a4de18a1e17ea6c3c65f0461287606080bb1439356e25b83d299b300341e948298b2220a23fec8590ffa0e12665cfab22160b5c8784cb58d4a0aba502c26921a127ce20d823b21092586010816292bb257417c830b222525768ae82f7223922669038162906320c47ce82b91f8520ee2c8927690630b0c15e90e4905b3edc89c82cf21b9207e38392968f93196c11845ab8bc203040e441cb8cf2207a0e0cc71017628a2037c1c10b56072a006c06f00191e867f087291fb519be33787918ea21d4c3b4c721247519be36293d88b5f16bc41746678dde13d437344af808e157223bc0470096155a225c44b240d11ce31180150c66056c387920a88bf096c39086790e99115e20681c6830f0fcc0dc82b080df12dc037925103f207c42f2859b07a20f340c3813b0aae10cc22b89d515ea298c2cc850317ea494c28b8bb5176e117c5dc4457896e17942cd821f07a20f341e38473035206bc0d58b4308ae2d3a239c3c7079a0f4425b806f03f217942cd81870276155c219847724a2140c10f84730f6620ec25789bf17ea494c28b8a13243a28542f084a70986130406086ab05e627ca257c7b50f3a1ecc41d816d0e36140c5fa84af0b2a070c9348517155d070e3db88470f6a17bc0e144af8a062d1492985171992332c05e85e123b111de92885030b3617945538b41141a16645fa92530a2e32d465b8cb908bf01cc05e85e11061061e25b806f03f207c41e883cd078e061a22bc73700da0fca0e1c0d108b220bc2d784e6830f49442cd85e508ae070c0c38ab5134a292c92981ab155a117c6f0418782da16640c3879923e24bf423985b103562d3c4df8b4319b2474a239d2fd02da2fcc0e7847301a2286c507934d140911ce28b8cdd19824d3464941c38e36275457a8a6317ea494c28b816b0b322ed45db8bb9030e02f42f085ed08b21e643cd885b0f4e16c40e1445f8f6602f42f092f888af140c5538bb1141a166455b8bf50a2e061c65a8cb90f3a116406888ac80df3cb425b406d8b36179403686f91f4601ba1d8c6f9047b195c3874049a40e0124905421f884a17fa074c3630dfa1bec44940b787e6023e0da81fa80df1c3c32e855680db482c9038133009301240ad40578b7e17041fa400d80ae1e6c3d383cd001a325c25b8ce312c6257c368805523a604ec662929d1699015e1e684b712be258c0068c9707a22acc1e38cbd02d616640c3813b19c6015636887530ea215d439085bf0aae482c32e923a801b0f3402a8a1907a22acc1e38cbd02d61c6c2cc845701d237ec6ff800d199e01cc9688f110f3209e4142885b213a4214860845906060c042398cdb218a3fcc27a90be801b03a422b83cd00aa28641e88ab3078e32f438d859912c6257c25b800d00ae47947f9808f1e22041484e405781d20f3425b83d115660f1c65e85990e36015422b800d02ea258c4af80571e2209e40478087213a421401582f7015a423a02bc46d08ae03a46ff8dfb079a015450c83d115660f1c65e816b0e36166412e806f00ae0ecc842880504e609ec41690772182199c32093d480af0f341e88ab300aa2864036806f01d212dc1e38cbd0b321c6c22b800d02ea16742368dff1bf60bd40b589610a7a08f402b84b30f9210fc09d815b217a061c0078011086e1e6407a882110b6138422f4057969a286466a80bd1f1500362368dff1bf6286417a816b12c2257429e8bbd019e4d047f987b501ee1e74401882f09c2061c0c583b30762015c096806f047a117c3b48791001a053405b8f8a81d301541e881fb084a115c1e6805514320bd41e38cbd07a22acc25b85350bee2d34074800f08ee333c2ce8445011e12bc19a8c5f043e1a3c14393bb0f82096a257c3c7079a) (ReplayFast.packedGroup 6 0xd526a8c05d013134ee69d8e489a9b18941584d4184120acc316802a9a6f379c70482d11bdd122624492a2994719cc12a4c758de60d52378c6f11b0236141668d7a8de31bc470982d31c352ebe13682cf0dd11bc616782d91ce9171e0d7928e8b0719541418581808608ca13ec27d1abd15fe3bb87c484a312fc63a412b8c96328a06dd3f104ba17c42fb83c1079e04ac06d839b04a22ebc69d86730ca2096434880631cae07ec296812284a3036c1ce85830b8e0e3409c839b02560f0420b857f27e209741b58d511c2639247388dc704c2194471a867304b2018c0078207025a39d415b8e7707ae094469f86f106aa1e8c408840f037e3602128c2ed0dba0cba06dc4171d0204ac1e7841727e217c42fb80db05d60bcc5d78d3b252e109c371812303f5036e09583c1082e15fc9f8825d0b8e17142c08583040a089c114838907321bfc09c80db1ab209941388e3d1d4634fc3398d4d05e1036e2e384170732160c1c481390b02171437f8229044e0814106812b079e0f042bf82f527e209741b585f10bee34dc69f82f11a9a19cc6c9825101b636240fd8d409a9b097412c801f00c618dc34d832e9a7f0a8414f82511ad934de69b82e51ad209947264d379ae6099469b8d4d1aaa4fe469f4d739c6635f471c93f91b8135b69f382589ad335cc3a38d6c9a7734ec6b4826b1c4d34ee1368d3a9a8309c46a0412b9b5604ac20b8e80825736ac1e084170afe4fc412e8deb0256357c7538d8d1c1d364e103857f0b8e170c2c18227071204e405a8250825737ac6d583cf078215fc9f8825d0b8e160c6c482671b7a04ac70f8d931c8136f61e783c1082e15fc9f8825d0b8e160c70d8e3d1b27081411383890732017409c82591bae0a7c12845b98cf20962095d3f11b5637ac6c482670782105c2bf82f504ba0adc7038209053e16e49f98d7b00ba4a5c12c8d930c5204041a087e70fca1fc43be812b071636f46c5c03523d504ae717836b074e385c02086f307ae00ac09583548b7315fc14f82091b56171c2c185b90ae2089c1c4839905ca482c09c8e4d1b164e72703c3cf0782105c2bf93f104ba0dac2e3858305d608141138389073204e46eb8dc11afa1ab47194dd780ba096404c867904a2036c1974d89882e0dac7138ea31d660e6476b8dd705ca36226f5cdab082e4fc413692dd27e2105c1e0820d04da37ac12f8dab04ba357c3a18e529bd7097476d8d5f1d4536ae1e0841727e209741cd8deb1cea3b6c70d8d5f1b5537ae1cd83cf0782105c2bf93f11cc237ac12e85f10bee07ec08f811905d60bcc70393f306461bb2703cd5f1cf937ae12e8de704be09b46f58d5f1c0d36f612e8dbd04be09b46e08d5f1bad39861ce85c7071a0e6c1e085c5082e15fc93e93f106d639c46e38e7704ba17d41eb8e611abe38d41d58ce69cc3384c01d82b71cf6190410d8d810f8606fc6edc7ef081d362673486ad1b11363617286dd0655362e6ed85b90b8610b426e8d8b1dbe363476784bf037e242a6c5c42d0e8e362c76381bf0a7e244272ed3e90435395e6a0826b1bcd09463148251005539267098d5104de39ea707ce1b0e8638ba6e8c67304b136ae1368ea29b4f06b49384d978912086a6afc67300ba09626a4c697052d15fe20b857e9a8b1bcc09692b7043534ee1388d44994700dc10d48a58cf2095240ad211102d15fe2bf8e75102a368c1e088a4993f018c12948a5a7e2171c2e28e99193e22941f983f505460e2494b93dd175d327e17f82f91c7a4a5c72e457f902a4fc42e385c5194634ec2bf8d9704be364c1e083891b4e0fcc17f88a48aff34ec9f888151946171c2e28d5f27e615fc1e0838907e6327c45282ff1a9209c4724457fa7e24fcc11482270bee17cc07b825d27ba016408d80ad05e21aec2bf85b90ae20f3c1cd8399013e482c445849c9abf17dc2f980f71abe366e08c84269abf4fc440a8ca31a762ebc1b5839b07324fdc75386dd1dc6357c7198e411b821ab46be4d5f8606500269dd3f1102a328c71a8d5f1aa2098469d8e129abf20546cd93dd015a0bac69dc39b1d01328e12e8d3b1946366a69dc25d1abe34ec6d586731b630f0412a4d3b84ba09c469d83c127f5357e12e8ca380c60f041294c9f9abe09c47594baf975e097c1328d44975f35241358e0e902b171c2e28db107ea395c40a8baf1ced20566d88e570b8e17141fa8815175f0f04452c5f50bee2ebc6518c9e902b4fc474c88151c82097c70f839b1d0d20566d88e611d324fc415b88a51d7620543eb87f11ba23a1e3a18ebe9ba309741b5839b1c3e0e741c6826d04d6374474393fd025a0f6c1d4834e914b3a649f885f30bea4b0c4528eb70e8e0e6c75f4e579cae0c1417d8e609caf39dc1888e569b6303349f893f7258636c4a00c5f50be232ca76dce1b1cea097c71e4e4d9c9a1d1c7294ed79dae1d1c76d53ff80ba095a9fec25504a619cc02e8d68a7f701741294ee39d561d0c77153f987b6226a9fbc2e527ed4fd633982569d4f4fd475787411d4d4fde9fb8ea70e820e6c75753f787364fd63a287431dbd3a067408e74a5bb3a8c3a18edaa5874fd417692c325ba4fca9fac5f30bea1b7445293f3a7e64fd4707826d1c914fd6133825f1c4d4fce7098e7b04c638d2740c7431d014fc61e693e0a7df04041a253ed81fe013c03c53eb9726108461553e18bea))))) (q (q (q (ReplayFast.packedGroup 6 0x4d4e29b9352a93b1c8c2ac84470aee51e491d53578d9e4d5aa4dd1ab22aa0afc8b747138c4218c438954998d1e12729abc4ab26ad17ce2f984ab0a22119c8e886b70d6649529acc4ab26b14cee0d7933aa92f08a417952558c6e1ce492a5495a8da3822a49c4a70ad303442b453498e464d22a48c6811c914d2e25585112695523e345849ca677033c99d548d8a364d2aa45d2291ec915160a08544a9130054013815aa90f1004a2b5485a41615742ce921ca9073824449488b8cb2222aa40c04702c551fe16e90a4a8fb219c3e852bf8aae4afc905488f808e08ba434c869111d51ee06483f2a8f3082c10383be87870f0c0e5547784ca4f8aa3aca7701aa2a02a39cb4f028a2e0aa38c20b04120fba241c4590a0a120aa37c06304b13aee75d802a8f6305b421087b0a8db196432b9206980305b42108bf304763002583c189160e3d62a35c395072e482aa34d29d23ea2ff2a33c21d053a105417654198b0a15d434794189c07380c2db54659e060e742aa5463812204a2a30c69f1099517e0b491c9039d1486290843f09ad0ece94f83e4847306bc0b691f10ffe201c0eb83b307ca033411c8289065951762938128a8b70a7417540eb81d6135aa2cc04102b9515e2f080c1038d515629384d8824f062c0668126a8a7111c2ae54518a4e0492a27c641043517f62f385230bf951361aa86090435512e25e90b4a89302ec0e3544780c603c2a22c3c304ad3b4e20a8ed2a55b10d49569302a8871dbc36785170b7a16fc27c94418b0a1d32981c505260550fe028875d25f150f606a9020a8771c442e785bf261a111c32b84d4a87305a463748718aae21c490554378a5a1bba98ac0d1094e4c540e35435827e40c2a19c52f0c05505e05e92eb1cad4ab6a0b92aca86310d4956c5910bb215020b9c17308c932b636786d119591c9639292aca85f1964226542d8a2e4942a15c75d0efd50a635484b0a32f465c25f8fd8a58b142c25392c4a84f15ec3a6524b8b36492a052c42f0149502e382940aa84b1964327849ca8471c8c051476f8d9e145c93f876f0bf5139e2f784a701a2141c27381cf0ac6508642e87b2a83f129c743477390de01443b9541d8e421d32a0dc28905d5506604a84a2a82f211c42a5415894e210440e8563243d13f636784fca827187435c82b505dd504635c865f05dd4c4e30d9312a81f1884318870ea81b1f0412c4ebf8c5218c43938ebea8171c0c6705409a62233da9d0c05901e1024e04993a095072a0c03a89b0a80f03dc7f7530180964c02a02c6df0e99500e19b8ef88b6f20bc2db540187324ff60238234a7f3011c8f5413382660d9a9fbd21d1b8d4fc637a870f0c361c9a9f4c25304aa019c3e053e78b36492c95f8d80a7bb12447928450a78316640b4818890fb02cc15a446588ca21f29c5d1fd0ba94e1634f82b2a6f3081410482ea9e633cc42ff5341843a0bca959c48f25654c96099838b06c94c7e09983f2a5df196c11a408788ca021c25052dd8c3a18ac38752d380b20262968c61d0c561c321e5c3cb081d4b0e0b4932ca56f1c8c3a952af8ae2175294dc6f91dc54a3e32b86590ab939f62f78e7ca4fb16442ca8d1ca4c74c44617412780d6049a8f5c65b046d471e42985b6a33f197c11a44fd8a3613f28abc6570e19451e8e38e52a273142c88cc45909cd443e14e832a91570cdc06788aaa1d702b419850d78d0246f282ac68b0d793d0620f85c6849309247a0502b828a1c1c9c24fb18d6a18da7bcc6531eb73ec43734f418da60cc279cc6af017e1312740c5151d013cc62ba92e49e0b017404e4ee38cbe1c3a76fc3ef076a0caa76dc28b07c93b5e79281a69d9f003c00880f089cf129c06881cf25c2139a763c6890d1a48ea1ecc3d922ae46141ed919087b30f648a883d7228d0f661ee83d922f93afe21785370b153aee2cf8151255d3ade2828b7c8ffb1ff49c24eb39f9e14fc7bc416f8c3a1894348413982de04e2757d16522de14fc8244ea7a0aa462c29f91949d33128c24f865311153a1e29985d910b9243e4878911005512062ca85df086a1c0c03fcf05090101f603e800100fd3a06369930a9cfb06bc98f4e7b8e461c741b24e7782f60792738c5190bfa15cc2bb84fb0ba2077a734c267222531be3848c6e9cc306bc79c4e578bc2498a729c59917f539362c7929a9c9316649924e41857a443a71cc0411eb538d615c938a9c6705b49a04e2f8b324b426fdc6791bf537862f38de09bff05c46ff4e278b324de270fc1ed278522162c992ee842f17d444241fd83fa085a2a9c0390aa5137e19184de9c1f05c47074d818b36360270bc1f12781157e1d2855e9c2707dc7964e0f83d646fa704c7210e3a48ec7b2875090fb14d443e40af8baa02bc9694e078e0a1c0c4ad4deb8a4e135a6ebd19f235612fc7f04dc78b3617949034d93885a18c4310859f0aae481c0ab870e910328146c9888121ae09ac79841c98f5e07226e0cfed05d9025e2d2842d085e1a3c04b4dbd8a3636ae218842f2695364e5028f4121d6098488c4d8da7122a326c4d02b06ea40926c0c5e50aad0f8605d80bd17390f7e1f085b507bd22862c988a09afb034c4e94d7b9af6314406789fc9af7035406889f09ae702b435291389adb1b3436386369ad33734757853f1d39357e515841d144535561e08cfa90df07fc43747d38fa6) (ReplayFast.packedGroup 6 0x31625f80c4963b2c748384c4d85ba191c72e4b958596436a58ed08b05863e12544c70311b90cb61038209065928fe1ee830b0756326a277c6a109de12c22fecc55147a2a240fb85fc947b31544f8c1810bfa2a342f289f117ea31324f8c1810bfa2a3492881f913e201cc58e81f1172a06ac2cc945f0a2e35ea2fed1dd1e5a314c62792fb189a10d42fe8a890b26315c3819431109e215442091ed147e16fc51e86030aea1d3435f86cf2606314251ec517147928fe7968c53189e4bec62684350bfa2a242c9860124fe28f62978c5113e201cc24145fd8b4617fc2d185e518a61c0c2c88b1d0bfa313ca2692fb0a06145c2978c4d18a24dbc4f84a3988aa532465a874c943f287c9c68e352275287e8739103057e437a50bc0e3211d282603885932392171a4f5c5f50e46162c2e5889293bb09ec6e849cb8346064c2c546c386061b0a41bc4590b3220dc3b880a491bb272c50b88d3147e1c1438892e50b0a115450f8737147a24bc6668e17141228e407b89dd01aa23724e5c8d30822109c4698a3d03e2272c4ee81ab147e11549728a1f0e3212dc4f58c01269a28229cfc04102c54a26206945691a7234c51f4a27835a1014a0d83e493632294a0e825491a750f44698417147a26c42df8a271396101470b89dd256a287c20e892f14120f343a889eb114a08ec89149b1947a385c4ee943d11a6105c513950f136205a41e689eb0782287c4e5841d0e364bf420287b522c61e7440192891c5d28ce38d8c0093ff0f9414482f091ab11649cf48d3939628f451f8e1713ba289c39889ff11aa234ca9385a3136228cc29194b3141254a620f8f41253e3b6aa93ca3d24a628ce4ff8a33144e28f451f8e1713ba06bc201943d28ae1e948f892fd0782287aa1ed527142e289ca9489dd0e221c1451f92b728461b3c5048a3901ee107ca1e552ba56a16fca875527aa4e2774a94ca3d1c2e28faa93ca1f144e4c4450b4edb835a100476d55258e62100c76d54c18e6210140d683e2908b17bc422884b105e1eeca6054a78d6e18da999c5e51e4a4f9a56ac42926651f4e30386130fa6086a541c3210ce621ca517ca83294e01dc0388a2e95072a0c56a55238ca6114a226c48f089951362d18602a4d30dcc1bb907ea4331f5c90187f1289943ce24d9218a07b1aec26c503584220964033858a8e4f187430f82b30e4e1b44197437d86fe21aa1bdc1ab18010de624a926886e30b942c1436d86e20de4a91837b06da414a1b8c37106fa441c1bb90f286fb0dbc1be90f886e340d481b83712079548e1bc905106ea41721bcc37f06f20dcc8c0552182063e12a8fc01900220262a8ed16521fa097c89246fb8dea1bec1d3551b877a09f2a8cc1a509360282a8bc6f306a515fe019857f00f5545600c801104ae0a7c11955138486001414b55118ba6079a0eac0d502da0752934c6530d2102962cb9268810b1694052802b010a127aa87c1f72481524e42091f10356524a0f7c51903dd052e096814aa6ff28a49bf8a18aa1b118c250550b8ca21c3aa84c01b004203d2a83c0112a0d07260e48858826304c40dd53af8e124ebaa83c0ad295525764ba894d06922572a82c97712d6258c988892a8aff15fc0fe550383e6109aa80d3e904aa19cc69d54ff83e6024aa7ec943046a195425054fb815a0ad2a7ccca12622325a3bcc1b525ca474c2c48d7303cd01f631f847d00fa1de421c54f59c2e0372a77c04329d7195411a5133808e504a06ec3c929de53e462f8cbd1c1e33144af896303d605c40f085d30b821f340068c1b19c6520c49786b9192e53d420d911722660cdc3a08a19226a0374a758710a9f30adc0f58e0f29ef106421354f5997a325c11d8c1aa9e7003460d54f1815a0ab2a77c3c9001a018c0e581eb1c1e05c42fb825904a619cc70f80ef0dda1b9c0f084270b9a1f042d285310d761062a76c17103d6079276bc59f02aa3b5aa75c59f03d6383c0b89059079200ac0d881510272482c37c8362a9d306bc0b6841d03ad4ff61d293fca9cf18fc43788238872208c3e554e5833e0262a71c10b1e1d538653a814929bf21643d7806ea9bb016404d94a9802203d216dc2db29514d0e0579342a1d70abc87582b28d4f1a9c15954db84760c7aa6cc035037e030aa6bc39b233d53561718393045d534e1369144a9a312fca67c0a7018d533602983010485412e0df8b2685b70b6c82582cd059e3f72825c2db1f9a0b6482542db85b60b741688fc4a9535334a548f9b05be412aa54c2d5295153368768fa705a6440aa65c7c12645532635382aea98f04fc45154c58262056a38ac5350a721c52738c71b0f6107be0718e7103de16f42e084fb0b0e077aa61c64f0d2153062d881d6a97f19449898690a97b004c00783650c4e0962a5dc02f0c7612fc23e8438a9730b948f546a98d520ac2238c14108e150660a088a29ce307bc738505f8b2a417a69fc52d283121f6354887c88e7081c69f446f8b2e11ba013c02708e5442e206910a838714240e154b782d64a02243c58f090d4cae391932aa96b07e421354b3925e1b4405187350dd61adc5fc52f7a5ee1d4aa58c6ed099e1b9aa57c1cb050d52b635b86eea9570bc497782eaa9530b5c7cf54a793d601cc61954a5808e08daa29c54728a608daa51c431085a1372a50c53b0a720d9265cc0d11971527e34586870c6d)) (q (ReplayFast.packedGroup 6 0x7e492885e5030e0c7c37485990a06385c5fa85172516207c9e48af113762c9459486830909207e94585991c2e207c4fa8b971de2319240fc71b0b32385c71787990f3e47c48f6881f13a62e6c4f08b9e903f06ac60092fd13e24d344fb8ef118d9121e0c08187063e1ba46358b2f191a1c6c2cc81f103f22e9450181ab180201c47788c57110a321a240c07125210f8e2ee881e863f0f2418f83e30bfa120424348858da6145c9ae86eb0a2649440b7864f151a477435e44818782508c6308ba5090216647fe92510a52145c9154487a8462a621f1c31f0792061c37482f507c62a6470b92b5256e297c2df86cf24da2fd407b8d7b134602842b0940287c70f8c24382f5063e061c3748599128e221458f927b0e461d4c36789fd18da35ec9b44b1f8b32061c3748a0300e2033ca2f81ab165d251e70b8c8703e23d8493f4885973e4d245d24487863e0f040fc935509022e7c28c8ba51afa1802240c1f90a563cb41e081870dd243543819279164a01dc58f8145110a251c9e043e387c60f0418f935503f214ac2928f2d030e1ba42408486a6ab28f420c94b4890307e479683c1030e1ba424090d5991649b46bec5bf256912060b4852b0a4a1c0c93c8b2500ee1a0c2408505164d120622c8599160e12049aa44879742313c5ce8b9b0bb6141421a80770d06121a1f1c31f078231841f180d51af931860f88a3d29ed0f8e27082f50792061c37480f718c2435495a85bf07c6274c038833717ea028477c43e38dd20f8c4fb8bf5083e02844fc8efd80ee3bf21f1c59900e23bc41f18b22a6d301c41f150d58b32061c3748a0300e22e941f18c7298c30f0422a8ba5030e1ba4501833718c23cb47fec1692a4d3186212900718c2102c5974a3d83e23cfa18fc3c90782061c3748c8d08aa0c7c62f8a9718e228041ff8071165a178c09f936887c706bca2f431f8e46224c2e9872f0b7e4adc35f845507920f040c386e92a66317c54b8c7117461664a1186cf07fe05a40d78a3d190a107c06a81d70f661ed43db880923c21e743a783e507c62214644831f1ffa361c257822e9ffb3ff487492b105ee435218fc37303120984135831eaa6707b47b14187878e061aa0cc52324a1499e2ee9418830f0f440c34b998bc24c520eac34924cd061e0c381d5153212dc2cc8f2d24a207c40fc85290a2e48ac5d2418783aa00341e684b71c2e3cb421281f900da49440c38a4714be178c20585230a2e2a4454993151345061e2cc818716424ee45cb41878b322e6457893111646474c39b83ef269a1b140c34b99a96e06a40d581ad26622e62a4ac57524a548ae63d8b2f1406321c0398ef09c1306ac59641d5991a252c4a4800d079a0f1c25b8c6903aa54c40748c711c12106c2fe892f0da2028c2df8ec70dce15d4a4a4e0987fe0d2491541d5878e31a41e88a97096e00344a4894b191a54b45d191d3269a4b9435f86cf0bfa15d42c28e09190a1a34210816b0e3616640ea87b509da1e7463c8e2f08864bb2a98c73724b606d43bc842507e920de2f68836a72305149c88884aa5f14a4928552d98d22e8c9888c70aa4f322c6378c60aa270804055804f0ead04d62cf9206807b00f409a50a3808e0e6411750818bd212ba786c6ab2149065623e868480b7016c0ca809898eb04b463a4f0b808a4c9a413c4bf0a7e2b72349c2b7214a1a4c7868f83104e010c84082bd1e16042c85190970726429c06087051425429e38289bea147196c85150818d263e0c78690a50cb60adc8408f9521470e8484fd2dd0d7942063498f831e1a209c15b90a507261f2432d84d31ee6004c35e862b21023e1c1e38364a1030ddc0064f83a1023e0c15c8f80a1030b3c15e906e9e1b3c3416982bd21193c367c482bb1f05209e15b951321491a4e85282b721163e1416382c3213641c4349804b2a251a4e15b82c721360b0c838865b09a640a401a86bd2a4e42a434d90a70d26427c29f8f0d11ba02ec05f91ff104e1e54840870519a542061b5838f029a04b484c4f0da152427c1619071058e426c15b865b09a640a401a80a90ab615dca89839300863c34324865b09a640a43e4841904ba0f548df952d05361f5c3ae920d27c604d4840847d04ee428aa96c011001e0bd418a80f11fdd549e1d092dcaa270e4c8f5535b87421c3a852d0a526b5536e1d08546a14b429416b82cb2115429684a82bd21494d6e7c28f93057e3e0a289c5a10a264d6c985543d8c9a10ec994d32903f912be02584aea83b3d8c2e9834a9cef038473b409181220482275c4590a1213aa79cc4a71e714dbe19a936e8a8705042a1530390824c0aa0dc1f91e594bde07092951e4a0482943c1b50ba9214609f928700dd15164288544a17b1b6465dccbb25ed1e2605e94930f1242f296ac1f11e594a3694692d4a63b1654381931ca62b06ac05e850726294ff6a4987a4a78b4cec3f68c4a88af02ec22b538d85ae3d4a9b7c0bb022d472607093c4941305a450451c1a53e5492881d1c10f51437e32f93fca1b719ac34c830f2a253bc60d580d128bd16be0198ef089ab17a421f84d489db1edc42387b50bde116406a85af09d9423e19b94da9cbb018c19082529ac747f434f8d630565313e3828c4e9c6b082c10483f8999b2ed421a8bba993714e41b34c53883a165406881af0386075a628cf8501fe3c32627c7031775) (ReplayFast.packedGroup 6 0x38260f48171278535f60b88ebe9af71784a0b4c89894e14142f0945701824baa643c527207932162f48d929907026424f44d58a3e1aec26a4c7f8b324da22afcd810abe371a63dc42d085e1684294949898e3005c21885e724a61474291859b01d513a606984e898db0d2c0bd951093232104275498f835e4b0a4c6c1ed1ced260e63690e921c20af47d0432d81a20cb24b3d1032539236e0d785d909ce236a4abc5db1277101498a49258a0a20e2273c16909cd24360fc88ce9073177c29984350b1e39f441c884f09821d042a048ed8bda129c2f08e57017a1e946ba881c91a306ac8fb8bfc82c3263c4868161085a005c01488d111da31c449d8957281e056c382840b277a371c82e89251ab6109479f493b82c224ec4b3927b132124ee216893b12e336041ce8dc692772344476816b24c22632383c5e51b2505864b8816112ce24342f184050e0e249420e898f130624ec476498398e2228a49dc90d131e234631886211c26543c0fb85a3131a1c342f394330e06260c46880bd1f291c1e383898e8e27105c9a041578b3e055a383ce17132105860b083c112ad05860b0898d06d6503c2168dc7131d0586014863106d60d9c4b880170c52188400f853d0e0e1c4c0b08967069212dc49d8259046a448487c825f22c105864b880290c620dac1b3853d0e261c1c00b862d004a0f244768161028a414c831899107ba508c15a904698f30a0ca774c778b1e49da638c42d027605046c0898c8b8b172c2e2858a811b02340944c6d98da0b3c161913c98db3f1c15c8fba98d71a7c9234c698e062282633c401289131961ee909498c7105c0c34c618a2203da62fc07725210a6e1ee829a98b7030405d8a3690371ae47d8429b8846206c14d4c598cae18da62bc63d08fa00f234bc27f29ad12a634b8e4088b7116422d84a8980f04047734a9d82c6003ca544897835a165c21a80bd0282225a53bca9d14ee01cc6034a9d80e201d454e4c559e2e1d0478c4c038d761baa5fdcf1f04ca434a5f8c1ed0bee03848e48a531c3e2fc42e681b30aee162481a86250cf20acc1974bf183da03848e48a5306520cc40d99226974b070c97e4ba197e23c9404c415782ae156a3c4c5070f112e7e41c84c4906b145c3014545828217742ca88351eb21ca42a2482f838620bc2d8932c973706ac9fe8c029643216c4279430963f0344284845902d22bc697a80a49523177c2538507292602f498a883915212a6605e931c952f06bca1094e8952705b49b045478bce543a196c0bd1ed5008e23b8546803b007401180f306591d863b094ca80ff163c21a850508b201fa548c745098922860d588a0951f00a400b815b27cd291e94f94c094030e846c349fd8dde4ce437649fb80824ba24faca7507fa052491149bba56e1b2499549a38d1652b24a4c709272117f629386bc8ac308ec4d144ff847626ea238c1ab0b2611c2243c16b17f512160ba836122390c7e2f1840b298d061e2438c8d090e15840c3872912960c7c6348949090a4d344fd8801174627f4644927913ea0f3c54b4187890e061c374831f18d217f45008ba302da39c421088050f72291c27f8e0903ad28060c386e9090e0c7c2b0868318f2252c4a48681090a2a3c500852d0dda2294646925b252a109c046841907262202547c1870dd2121c18f8c690bfa08ec4a48485066e291c92d8c7113ee106c88b4a47890e3232400c92f0146174c97943ad90020eb2501c255114a19ec3a944ff819a033c06a8a01190a1b3c27e84ff0b9e51022b0c56113fb121c59649f598e24c4462f4561890e12142b08c8d1912252c4a489f513f701549a68427072a10624fac487063e31a40c3848513ea3154374823b174610848428ca3218127d624385611912323424293b7277e27d4a35842693f307940f185890ba6224a4fbc255193e094c314800f23c927d62438c8d090a496ca7b49f18b3e17dc0b894ed1dae3afc07349bb8692268e20d911c928f009401481bb26a51dbe28a930a8ac3121c18f8c6925322a5c1e785608e5706ac94945618e360f8c62f437b8e360dea243c4850ac21cac8ee92fb1e5a0c7c0c386e9090e319c63b8c7d19161c6c70b8ba1035605b43b785030a5e145c46e911919051dbe7968e17174206ac30085bf125e30042fe4487a3ba4bec7968703090e14bc3b78947110a432c0948f95259a12ec8644947a19a1bbc9688d64890f1ba4243876f017a3e447ca88858ca21c3440fc6270d211dbe631871b27560f8c54883cf18b5121e4fa89fb090e27e2395d2fb1e5a061c374872b0d061ca463b8c7b1c2e2e6c0d59279151e0f3c9498c5887c705241f14561890a0c7c0c386e916423cb4595870325f647745928b27090f417c9359430890b1214243856103ee291a2b0c487090a207c54b4487890e12140c386e9110a2a3454b8e1703f217949288a5f13461dbc5fa85030a462a4c2b0878915212216243831f030e1ba40fb83cf03d631a438d8c5f174654b40d58c01269a315240fc1f71659121e2428a9903ee3232242c187063e06042438a8d0dd21214596894918d2252c2f185990e36207c0f68ba30356300462a934d00aa31c409d935e903f05ac59685e3129625240c08a8d0dd207ec500953100e22fec638879b035a10143d392911cae04ec63f80551e0617f4050841b066e3cf2242c181151a))) (q (q (ReplayFast.packedGroup 6 0x6ac94983cf12a50cb62168dc7002e00a40ae832d11d2234c4be81411e8e40c40fc88cc865b10b46e3832d0a4a31c447645258a4a31c400b842d1b8e00a40ae88eb02823d1c48690308a4b10b46e38c7113090cb62168dc71c4e1414196852511de3c5c0fc852f219514962828017085a371c014815d086a4c848649067017a07e40a088bc865b381c20887030a0a23bc78b81f90a5e1d0c85a4157885a245c0ab87010e06371c48841578a4a24241968917121610b400b863100520094310801f02ae07e43b88dc7219210d448747718e1a1c3c383c39d1b01055e196890b02c21494484850508b2059c48b815711be05a446080d115e1149624f891682af242c00b8029004a007c3838157121e0f24481871b02da11bc24f890888df164429985ed08b22c820abc42d0e021c1438188ff02ae2442196cc71122d025e04b898083130cb44bb832d02c218c4310849f12da06240fc941b0a4a14bc4b9896f0e1a225a0c4c167065a0584465890718e22a444b7416782ce0cb446189771c2e25e20b3c923122e248447988c302c217b400b86310052188447389950e1a0574381814124e621643b881670fc225ac1e089630816109482e416782821c0c93988590ee21664216842f1e7e46fc4b5857702ce1c6c94c846f03121a04976898091cf2484491842d002e00a4473940f11c6056c2ae85752726266a473c8c31246239c0da842d0c5a18a4310841113361cdc44983f30aea0a5447b48e791863cfc0f68923122e248447980170052007c46c83c112c6503c0ad88e7027e1c144c0809b00e63c22491c8c3147a248a498c7370695249e2818a989247230c49081f11e5a109c2088d5a9243230c70788c3065a25dc48fcdff0b82543a42dc71b02d6216a47bc38b0ab50e9690383a50aad23d6a07815b0ab923b6381898491cf1674471c42d002e00a40ad940f0ab5234e381897c918724ac4618927047f10b46e38d810c62188411f48c398e223dc0b089231186234c24f892091b71c0c7f448d38e064ab224fc5a1085a005c217801f093d230e2168017085e007c46189210b42127e97d8c7b0a52127c0fc81f70131230e28284590d7e129c2ee88d30282052446188e291a74aac86b8e4c919f07e429541d38356074a43ac41310e907d60fa852f289923260b481ab269d231e0fc85248acb1eb494e45458e062652196c545065a245c4638565131223640d688f3085a005c218801f080a49c44ca85e909ae528c28f86bb013626044a5807301763b9c2128eec8acb0cb446388d9122e15144798161096602f428388c90a0e02f42f084a7035a17b439884051896505c3d287a90d56505440e879d0d7e15943738e530d1e2502464c8d911e6005c00f809b0a6226040398ef2918f0cb448b81ad0a8a23cc0b085ed0e62178c2029271132a232449593bd12c6266c73e85c70f661e9c4638989094e4a2442e894b082e3a52463c42d0862231a464c1ad080a49c44ca899b03da10b43188621276e4efc903823f0aad231e2f48dea8b4b0a2c73b45458a8a0cb41ea89170b4a0f241e795048b4b0f240f9896b13364edc6c989f9079e265495c94f48a8b0f2446381eb0a8a05c42fb8ebf0b1a1692463c32d118e262446c8161004a007c079892b01a2266c49586310c4239f464289950e1a1c0c81045a583d615140b885f7002e00a431a80250c52188400f8dff03ca17040d483d1079e0f2407a82351d7e09644f884270b4a06941fd8691110223ec49e927712611516012801f0a89231e1968161118e245c46c85e1262a0ff41e78962918f0cb446c88c7065a18c43108917125602f46ff85c11b261c344ca87031f29231e19681eb1255230e1e7891e8baf1afc95b4545900203d44fc432d82c215140fb944d1c26477497d852f0bae0cb448888dd035a1cc420288ec865b07dca2685030b4617c40b083c9065a230c70b8d7c865b05842538025003e0734079832d10722422196c4a7065a20e446648c391ee230c54c89208baf384c4c2890b0792259495c83cf12a915160b086310c42231c2a281f90a561494936852f1e5a17042eb86030e1a15dc46488cf1246385c4c548cf83f2233c0f08926919f129c2f68533112e24243989273035a471a44bc42d112d232621688eb11d223bc44bc5050e0610d48d94545918e15144718e1711e915166418c71118e05842a288c903e223dc4618921112e2a3c49348c9802e007c04d842d00520094796815d1192242448788c1086a01cc78948c991922374791897c919310b40a0902f1ee610d405e88cc8a8b242c491897b119e07c403985091e5a15144c248c78be20f540b081cd035e234c0fc8c8318e22a3c46389470bae236c7438169035e3c5c46488e7121123260d788c891b7237c475893b1179231e46388df11d623bc4ab88bc918f1cbc46d81af118e3a1e48589851193101493848c7835e17b42538f171d0e17643d984e711923d04a1188c691b723d44c588db1e2f244446e897d00e61e22547c42d1b02371c1ce8a8e91cf44e446048d3802e00a4796815d25f647740e683d502c210b4012801f11ce03cc04d9373118222f446788cd11a610d40a0902e91cf4bec7968017003e14bc09484b7013d232697e88e7131e232273ec41f083a253ca11896a9cef08ec199910c990710b400b842f003e168463d85291905) (ReplayFast.packedGroup 6 0x14e429a853b0b76399c0cb8e631afe1a5c7378b1d072609fc6e192ef0a7e39ac26e84bf1872334c13383771c6239641da836484a3010c13f94e4832f14d401d8e11243601f42489301048a17242dd84db05d20e4c910407d848a395401d8e110b9214d42dd8d4b0c0a06040cb8e6704a209c41748d7f1cd6042c03e84531cc501f625f807c832f00ec70882450726352c72a85c90a6a16ec32a8af10502065c737924f128650040078d7f05d2398c26e8dc31cd612fc29f8c3919a609941bb8e311cb20ed44ee46058076384412283931a9639542e485350b76181432a8af10502065c737924f128650040168d7f056e0ba473184dd1b86042c73584bf0a7e209c8ff8cd3105604fc3c280ca8c0b00ec70882451a96395473382711afe094415b82e91cd618ec3ca8e6308fa52ec25f83b9111221fc30286848f2b00ec70885c90a6a16ec229d3012436147c26d42519cce00ec70882450726352c2bc856f2442398c250847d04a21c549fc8e6f08a6370a128ce631afe39542e485bb1cd6137416b825088a7352c01d8e11048a0e4c9108e6308fa395413885350a7e12dc61943cb879621da122c2451cb600ec708839b0e8639ba1b7c535096d098e08c92d2848b172c2e683f50a7600ec7088535290235fc72d85390a760d9c72c8e5f07ae370c0df836f1685065e14094ea807700ec0cb8dc2829b19a4a66403b807639bc547820d05d61c54177403b989a053401d81191bd900f6022888a8077053454782b700761e5c733864106fe086c3e283b9189a0914731803d08f2399408f8dec848b31342e685c90a6e14ec02282631c62081c02e92c0829b2a3c15b803b0f2e399c320837f0436053473182451c62098e3cb8e67189a01143e38865151e083429a826308a611b40a742638cb20bba122cc4d008a09e402e8a990131053e320826318f9053654782b700761e5c733864106fe086c3e283b90f861e543de91f9189a083429c85350a7614fc8ff803d11ba11b40a7825d04f238c46bf80bd029a001c09682451cb20ea41b2838705d5053e29a814f11b91e5e6268a8f056e14d414290bf1cc600fc3268c7b032e370c6418af11cde14fc46e837f04361f141dc879723fe00f4236814f814206040a780bd1afd2bc61cb8af0832f3134020819699072a3c10682ea98f7313429a90bf1cc637b41068a8f189a31ec6e18d7f01fa00fc15b811f0232399417782eb1b3212ec38a80a71cde031c90791fe98f714d429d819b28b1313672a8d4b18f63994088803104d631343df87e5151e0adc1a24c7b951e083417786df1a9631ec7364c7d8cd21a1263dc03104d631343df87e5151e0adc91e8e5e98eb0c0ca3b4c4d951e0adc79082130c9619041b58e6f15e2399a51fc66d147d2c8629f84bf18f92c7629a853b072a4e7a583c3d51241254e23e89528e2b0e5c38a4af18a7214d47b34a99833e37b2547ce55151e10946f64a8f9cb60b340c34a3f8a7214dc3279336947b0bac5464a3985d6061a4f8c04f020a01ea4cbc2ef030d065e6f685350a76065c0ae450d8ade4aba1f8c43907e21432165c2bb1fb90b264cb82cb1f6a0b247e242cb85be0b2c89d49979f9a4504163916a930b261416782d7057a438a4c2c9851f4e0ae47df4985857e0b447cc497d859e0b5c714497ba43a437c90347158cae1c524bcc4bd1d8903c600f802501e1067638f819c92e73acc7e4496f9f062c724a8c1b52661253e4a8894e92db109c1e481fa92cb1c0ca184951812e510c4a8495b88fa10ea4abc0371899255648594b292a700cca73407d806601f24a5c02f27d9251e2cc937c8a4b177c292407f8bb201fa2c9c03f287902460f980908a87164c2a1493d8b364cca49dc7231471248e16794d2887b193421e40ab857e02aa490c37718e916be03585ae8c930a14a8c403d8c9200f2488c6f52a151a5e0218696921f0b9ca30490d816650a2354c0b30d51242e6d58096921336f404b48ff864221cc31292468473107411c48f7885a5272477c597160d02e621480b891db17b4a0a48eb8bd2514a290c5e90a4110f601f843c91d306bc99d88e7883e470222bc1ab08ad237e0b890592529234e55a8141169d0b6e16d88cd85e6061a465c28129ad230e19392b081570bec0558d48918300dc25e8103018d22f616882d71f01225e16781868fc31a7c6b24771a0663dd481d82d7030d078ea7882ad0366078a383c64723b11b660b786e68a4b141c79c432d865a1b6429281868db34344877831b1ff1149616b8f9706063ea2196d0ed21b20c047ff4241864a378a0c4c33d246609020b3cb0b04762d020b1d0c3215e425451f908681df1b640778cba82c305d41b090aa82af0bd412a8560812f058c4cd818923a61afc22a8629065a059c0ab81ab039a0584012801f12d64d3407d825b129e03542108bf31fe6400c3db81f30476211c46c894109d6025a196c16302ce055c0d58189065a266c972857511c60dac4cd92e50e321cdc22a896b125e00344a78c0112810cb62a28f1b08aa266a0b1c6310c42058c387842d0e0e1c320b1c49f085a371c0b381570312058400b863100520cb40fb83c90a4a265c39b8f31079e1704703895b02c60d94818927521620fe41e894d524d114960b3818902ae0584196842d0a4a16440fb81ab0e064a4c8648435079e151c4aa45258b22)) (q (ReplayFast.packedGroup 6 0x25f414b8e2882571a94104812b0532225c70c42998b9214e429b85350b760e5c44b8e2d1c4a19b451f863712fa38a4329829789ba2c84710412b86d614d43348297070e0e5c0958d91096e2eba095c12b0cd253343e587bf12463854716812d0532387214bce191b420b3c10982a929990a4e3a38ed481570e4c1cd8389000e00ec10486a5052e0dac2e685cb0af615f41f9824106760efc19382d3052638fc6df8e371b2a00d40df83d7015647ea149c2d30b9617341f98351069e0a4a1a8cda51d620a44133942b02990d3e0df834f1b3a0f5c1d58b50869f0bfc0df803505a647ec3c092110fde1fa4207923f07ae099c74643279d063ab46e58ea11d2e36841938e3a86771a9410485390a6e19e41918637045232d2193c12d05330eac133814d242a545a14bc5390a6e19b432a86368527363c13a8dd485233a5c6e78d8b1b4909d60808e688403376425f8dd2832f0b3c1698e18827b513c10d864b1db102d601b80351b75001e0038387016904ae320863d1c59030e25d8978816b001c15e8187051201361c482ea800f001c1b58dc9009a02d474186ad1d0902d601a82bd01520a241c980b50f8a484409580c3021e04f4745412b857a00d405480b50f8a484429a85790ade04ac0cb8e8b021e031c25984bd1d1e222ca178015008a28fc251419785120af41c9813c82570af41c98e15006a0dac744864d04361ef43e283b90eee04ac1cb8e92827b1b7c4cb412b885237c401a85350a7e47fc05e84bb11ba3a2c08f811d1aa636741359513027a252a026c12b072604ac0268007057a02a41008e911b923a0c71b8197006a06fc3eb87db0eba484463a94d923f6354c6f880fd1b3a01641284201871204ae0268007057a0a241b5812b070e28e2095c2bd01523a4471b8e15032e097c244404d8256013400382bd01520dac01a820107120e341c38ea91c323ab40cb864b1b2d091e1c8838f1d59080615e80a91d223a0c0cb87d7240602d61b58393072e385405a8e928257001c15e80a906d637246ee819707120e343eb8dbb1bbe480c09540b58c96086a026c007057a02a41008673009a37246ee8dd505fa065c90b87e3067a09b41c48dba809b0dac35680b507aa013205ac1bf006a0fec15e80a905120dac2e685cb081e02d444d88131022205c1fb835905ea0bf417d9203242e48446d7829929b2327c303810b043635bc13a8e2a840317341fd800705120dac2e58201048e0f541fb835911360bd417e82fb04b6018c6d7424786d61ab4026c04d1d0908061fd8201051217342e583f48403001c6e4804d8a7214ec1da8368800f01341ed85cd07f6172c144834707ee02d41238d8f02020af405480071b7e080419d8292848f01341ed85cd07f6172c144834707ee02d415e80a9000e36fc10082931b6e485c3f18063057a0a2429a834101fa042c69e8251033e28f2111c3270785080617a82fd05f637741e18d8e816b0fec15e80a905120dac0df8b2305d60874587889b066e5364055c815081d001e02683db06d60bdc44d836b057a01341ed80a905ee0a4c3eb87f10eba001c1d58dce800f0d3c1a880070c1e091a026c0b507ba373c1118037057a02a4100836b025a02ac0cb87d70fb6480c3f8821304360974136825f0c12182c32583530eca0ea40268297072e0a4214bce3b1ba23a82148ced913ba3942055c223016a0f741488eb907ba02ac14b820d051212a4175845289530e5c75e8037057a02a41b592a30f7a485c09682011c7e12a472086150eae01446d28dfd1d6a35740cf87291d620a1451f801504c50a5e12f8e3e815700dc15e836b052e09b412f8e471c762bc4728864b04361ef490b80ab0dba392a14bc2fb057a0dac9ef92a2852304b41118037016a0f7415e80a906d6081c75c8e97072e3af4325821b0f7a1efc90b87a30fca545c1d4876305f602ac14b8eb5147e3ac41368101057a0a4419f47978a7214dc99c479584ea4ffa3b1cda503963ae23afc699032e19943ee88670d81185e2e59426844702d41ee82231c39184e1338e24844702d41ee822286ab08a40c340b5857a02a405a83550c260e4c1cd8dcb1c763ab417b892123e60a4a309ce0d1c3236ec17b8397052638b43eb87f112410d5615e80a906d6083401b8613025a0d5205ac0b5057a02a41b58355006a04b430986171c321f5c1cb87f1124238b230bc293258e0bd46c883c3032e38aa1e1c679078621ca309c7d324320a621aac2bd01520dac6e58dbb072e00dc6ef864b04361ef490b8795032e377205ac0b50726372a05ac2bd015202d43b187d905260be4111c3931d2d02d60968035068e0af4054828904020dac1aa88770c2e184c14c87d70ebe013405a827305120ea40268223040e0af42e685cb0a6e14ec2bd8dd104a61d341fc879727a6039c415887f104d20ae085882b13cd21fe1e792d29057042c13889d91abe3ac2413c3931aad1e5e1138c72816b081c2e685c90a6e14ec05a802b044e061a111c2070b9a172429b853b0cf2072c12c80b504451e5690b87a305320a4c963861305ee0d441aa83a9025a363c0e58dbe8f0b38ec72883a11c1918162dd84330b92137429a8d6b164234f2229c2bd030d09160c08262832f0bf49ec407d81fa040404e80591b1d00ee01d8e11048a01f40cb839318f1065e01d8e1100fa010c1228e550b92) (q (ReplayFast.packedGroup 6 0x42fc721864d04361f1c3b580d71c9604ac25d86e31c8904ae1b58e0d1b7e00d4326821b0f8a0ee429a843923fe11b44428e5081af1a5425f86b0808b0974029800700760dac29a812b006a080c0228223150619cc055897d01ae09ac1a8827d217e0ea41aa886b06a61f146d78ec92422029c08084bf018d0d561b58ec5070e0e5c3268e8f1a8a3b721a9c535217e0dac323886b0d2a1f1c3b586b1097e030c76083c509324aa470043519ad60e5c3a08d7081af19cc055897d04ba2a0c7158d9102020c2406b87e9068102ae10485390a6e02aa06bc101014e00d410485390a6e48441dc80d71c420c9c8ff80c71c5a25f432b869f0c6d0c9e25d84bf1c461b8c71440d78f0e48441848101014e082429c85370a6a42fc3298d430c6e013c34f80d712fa138c0638e2309661132111c203008a088c13684251c09088e2128de4808b080c0958053000e00ec1b581970446186c339833b037e0a8401a825d0b9615ec1938e5d27f60bd43a680451b2204043c191fa808b097472e93fb0a7214ec1368da923f62cbc3bf84732406011410d864d1d850cee70c826d1d410c9e1d4833b076a38541938e1c86770ea413683b51d1a3ac4193c3d707950a86150826d04d6359a150cd4304e23892111c25d1b62080c0cb812b04ba014c003803b0b9615ec3a683c104b201741118b2f037e0a8470c42238a7214ec14e82231e390a861358d568447082429c853705423164179420382560974003803b0412172429a85bb04460a5c19382030f2a0cec14f9515240a197c26e83931d4a3ab474d82d71641080e19380070076088c14b825d0736080c6ab8d6b1ae20b8c16b92050c0a3582101c3270736001c01d8223052e04ac12e8271072600d47528ead1d420e2454182991d06368474d8203025a029c02784290a7e1d5c4108552864f001c01d822302560974193839b05a60a5c10483552a2a0cec1a7cd6b0e8e35c219dc5370a76010c9ce4327852e0974138839b037e0b4c01a87431db20e2454182991d2636d47658203025a029c02791fb085240e214cc5c90a6a16ec980921b091e136a14bc2090a7214dc34f865b0c6d088e095825d000e00ec29a8673044609c41cd83931db23a8416981bf05260b949028b2b0a7e3b0a149cea105263b62111c12b04ba001c01d8223104e0b4c0df839b1ae20a5c17287471ad50a5e29a9205165614fc6b0422384ba001c01d861b008608cc29b853b0412017401582a3053e0f043b3412b84ba001c01d836b0256088c30d86731baa09c469e839b0726010c6ef8dcb04660b9414b422386d6001c01d812b00a6097410485390a6e088c69e82711baa0e6c1c986551bbe372c31b869f052f1d1c6ec42238412172c2e485370a7615ec2dd80430f2a0174015829f2a2a1d34902865b1bb2080426e82d7190104ae12e82090a7214dc29a80b51b760b3c136826b1baa34f45418673217e363c6e980a70202193410d87c52422031c10080ab8d3e2ffa029c007007602ac0298dbb0256097412f826b1b7e34f433c832327fd04ae003803b015602d40298dbb059e04ac6c7820906d614e429b82130f7e1f9419d8dbf0cf20a5c193841510360bca095c0ab00a636ec16780b506d6088c6df825f04261efc3f282991b9d014e05580b5000e00ec104836b00a635cc12082b7082a0bcc51f8223025638ec70c813d04261efc3f282091ae6090420a82f3147e38ec09e82b71d2e0a6617f833c8257001c01d82090156014c6b98241082a0bcc1118a3f07aa0adc19280b50a6a06fc095813d05320bfc25b8b08853302ac003803b041235cc120841505e628fc05a82b707aa088c095813d06d6103c40992032546387209ec25f0c2504ae1b5812b1c1a084c6ed87c282570974461834e80a702ac003803b00a60fec16981bf02560a6412e813d1b223654135867906464ffc69c413d815602d4003803b06d6029c08091fb0efe480c09e82f3052e38344ab8e4a827b09741048a3f027a1e5c33c834f9c1a09b4723413d86d60e9c09e8e0d076a37ea14cc12b05a602ac05a800700760dac14c91fb0efe1e0490187ef2546383419383d5081d0a661b58d911b2a084c19387c307aa376a095c0ab016a0b4c003803b041204ac12f836b04261efc3f2833b07f614e429a829905e612dc58b870322ae36d214cc2d3030d04ae1698d9123f61dfc3ae812b1c4a099c0a6412b87f628fc4664053815602d4003803b0a6a04ac15b829903fe0d3c6c88e19070e3854053810100a60b9c0968e2906a209941338d431c4a42fc7108429097e479a1a8c3010202029c91c805303fe47e43ab861129990d3e15b836b04be084c3df87e50676368417383971b5a1d046da433b860248fa14cc12b056e02ac05a800700760a6417384150d4a0e5c1938e0d1ca2365472580a702020df43e287bf24221ddc3f280c7118212cc25f8e451c860cec0088045056a351c17a826b247d0cee29a92b3089e391c236849104da27c46a343278cf20c8c8e58019265e095a14cc2b70d4a08241b585390a6e386471d82f30cf20c8c51f86370f2e3a8409e8659074e3ab43e28e9b076a0ee462b825504f2355a095c0ab000e00ec0958297112e383214bc67906464d8c26f8019288904ae05580b5000e00ec10485c90a6a16ec095825f04ca099c70c8e251a860e5c51f90bf1c5a) (ReplayFast.packedGroup 6 0x1c445c0814520c6107c193d42316790c6e39b831b064e2d94a1c8af8864f0c6c388818102be16fc1ff8705064e2c040a2905d1ab6109425b92b70c024bc457786e115f61a0c83643278b7e05a49368c6f11ba2fd4a218b6d163e2dea18dd2510a0616fc399812b0276506c39b870506362be44db852317ea510c57e8afb15fe01cc22c81830f321e6c42087f7243e3cbc35f92b715ed0c6e2df8733025604ec2cc8bfd0f3221048f8816924a2506c39b831b039e06bc4e187370b7e148c5fa944316c22d7c9628b62863716fc399812b027616645fe879923e2506c39b831b26223d041a7898f28860c9a1a7c9bd28462702193cb5728462ce218dc9c301a2510c5b142238e46088c95b429fa56e1b3c14cc7230ba654cc0bd822303ce54248e64297a3020a4e2128175277e0122148d46d0dce091e3298651240d091635c86e6844705ec1df81e7078e230a109d179084a0582100c74b0e66173c2df85f510e20804a368203128a1372101c61b0b9616fc0249207003604bc2219322840316fc01388e30e961ccc387923b009219dc09785c4834f16143a9419798520d246174165a53a0594a60414b8102069a095c59b10e102d62cf887080fb41441ee904480a704cc1df4045a22a0c6c8b6403b85d64e240c3403585da287c0c3400b9e7609a48b440078a76326a002c005008a04ac466812b06d600d400280b5008a01f410987bf0fca014c0038ddd247a373a003c36b006a001405a804500fa084c3df87e50f861fbc029800707aa48bc754923d1d2d001e1b58007007600d40228005016a01f410987bf0fca002c45393ef000a02d41b58035008a01f410987c524221efc3f280531b5e48f4148413d833e0282095c04518c5032e24892cc81870c2419f407d800a011403e8c63119901f600280531b76011401a80070076052c70c81bf06de172c2bd874d1635011600280b5006a014c003803b056e0b3c4be81971b7638ac02280ab01863884344807c818702ac3398e0d0a6a42fc6a1810b18ea01443e587cf24261ddc03d846d2a460e1c00883971c2a4e145838e2c80fb10cc19385c90b7615bc37185fb09ae30ea022c007007600144be869f00a60b3c15b8035041214e429b85790af60dbc022863700fa19fa022c2cf000a001c01d8053006a0adc4be836f008a38846dd85350cae38b429f86b71872030458b407d9c56172c2e485790af623fc2808d910e9a040447f8d911886138c711807d0a4e27ba03ece250fc21ca471640458d3e38ac10485cb0b9214e429b85790af6196431b867f11fe14046c8874d1886138c71184cf0d7900161c98005006a001c01d85cd0b9614d42b7804501860adc169807d240a372c750865b052e3a6c119801100864e146ab950d08fa0fcc619853f048d030e003803b006a011437482e5000a014c373404587260874022818700fb0b4c16b8ea4808b00140298007007615e42bd829704e619fa002c3930b7601142e4829909ba00d429a80050506160c15b807d1d4a372c74d84bf019630e40a08df7033e29fa03ec0050506011414c803500fa080406181bf040614d458b84bf086a3b4424c8b1080fb160c15b8283008616ec02285c90532137401a8053019606fc6ee8dd91ba636dc32280d70072221c444920d242210e4236807d13d2031c08c80a71b1d00162dd80450b920a6426e803500a60014169812b1a7a35846b581bf097e032a095c2d3008a0a6401a810b025608040df813d04071d14762413d8532030c29a84bf1da2061c10e8b17137210d42968b1082570b4c2dd80450b920a6426e803500a6032c0df8ddd1bb204ac6e9864501ad04ae017810b110622243b591f924221fac63a80c7067e36fc05382f504ee19cc4398d8e81972c4c10e8b26800b3a946ab8dcb1d523a6c16b810b005e191425f80d7110e222490687752422154c06380cb000a050403c40458caa001c01d85c90b761a7c14b82e50d121b8c90284d70d7900d6003803b025600d410180350256011412f8007007604f470c814b85ce061a09ec035008a04f412f864f0a7214d438687431c5900d6095804504ca097c02985c90a6a16ec01a8dbb027a38ac6a18e29217e13747108645097e035c443920d23fe38b41cb82f32096386201ac14b07f604ac022826704ca014c003803b07120e6c149834f0b76172414c84dd0086160c01a87431db900d60ff80351bba374c6e48ddf0cd61a54214864501ae1bcc8dd4035841214dc29d8035037e1d1c7708ecb0606191425f80d7166e222414f9211005647ec02c8db48297011413381ff00a60e4c6e58ea51d523a841c4839b0d2a19ac14c8e831d5a3a6c37986430a7e10a430c83b90aa504ae16982d7025625f41c98ea482570ce416982b7008a099412f825d000e00ec29a812b1b7604f46a18197072e38b485f864f0d3e172429a85bb1c4214fc46e8deb0d7904ae7888826808b0114095814b05a60e4c71d414b825601142e485350b76088c0a5930124360a6426d8e47092209c46a3414b808a088c725812b041a36fc01a80531c9e09741b585c90b76390c26e8645097e035c4438889241a1e4c90891ff0f0a39440df839123f6032c5938e371b2a042c113814b1a8e09146f442238256001c01d820385ca061a095c0451b7e00d40298e4f04ba0dac29a8e0d059e09b41358e471a8e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4adc36486cf284601a41a783530036163405a8157038206b42df87110b4e49b41e393b901424a4c5508a2f083e1c147ae4353a56e1b24a118723016a055c0e087330e6e16fc2fa8bf506a6057c3888355a77a2ba41d7841f15450d4e232859d10e204cc1df83c704ad0d3e95b86c928461c8c05a81c102ae1ccc39b85bf0bea0d3c5fa835108ca16744388133077e003412b4351956610140d6927119bd0d3e95b86cf0d92508c05a81c102ae16fc1a7801b0b1a169c936800d06a229e454d8aab155e22ac4d24351801a51a40a088dd192a30640678c7e80371c8c2e585f513d61d8423583bf003647321a7c7230e661cdc2e585bf0bea014c5598723069e0d1c64b841f148e3d021a7c3bf001a21cc9ff8c9719b6333c60d841f01aa3bf2034d2b70d9e1afca1180b502ae070420281ad0bc61ccc2df806914c62e9c5dc8bbd24da2fd44ea8bb501a649c42758bbb108604ac3d38bf680d302d40ab81c1080a06b495b86cf0d92508c39187330e6e172c2df85f5107601a45388a6f17ea014e2cd812b0ec2014a034c83b0e0a178c09f8599111a4a4494087a90ad61fe442f872d070a0e0c1378347077e0f1c12b8b91171e01a48f44327827e1202122c24527b508e620d823b075902d62df950f064e258c2e98dff177a257c0ab81c1080a1ccc39a87370e5e02d4a1186d1014632f49ed85750e3210741488711271e465420c86b90dce527c7638ccf1836417c11c889c816b0c9c2df950f0ba637fc5de8157038210142f185cf192e02d409d83c9197a0d4450c834f29d21ed44018e7129e50d460d687f326750d3e06680d509fa336a05ac5bf0e6602d42df950f064e174c6ff81c1177a325c20f8711271e0f2465e815722e60d3c50c94ff001a333c60d8e7123de417a1a7cbbd192e107c07e93c5019e043c05e9021235a318466a43278b7e543c2e98dff0382055c399834f0276052405a83c9064d0d3e0e08157069e16fca8785d31bfe0d441e48bc886a31c142df950f0ba637fc494892b0e5e4ae45f58f2f0b3e1fd440391c508360c6c5d6434f83824c441e485bf2a1e055c0e084050e0a0d3c1aa835119ee0e142df950f0e6e174c6ff95050e6602d41a983d118510d562b287fa86a709742cf85bf2a1e25a42e585f5041a0c6c9f4819b11010d3e2df950f12d21cdc2e98dff2a0a0d441a78cf686a310140d6883a869f1ccc2e585bf0bea167c05a82472476063c9c14327a8122faa14bc7ad1cad088e00892d6838b3b8c9fb41c182ae0a5c20585e30e6e07140c0813f0b324ef41118bd505320704a5b8ce528460a7a14cc7330e6a1cdc2e985bf03da54cc52993bf02ea27e42138d5b009253ec20c94110e1d070639b81c5277a178c205813f0446173c51481c10d9e1dbc65d92b70ea633f40668ce50b0a01cc4a3934b0f3e34043c7835e838307142f1840b027e4ef4111873714522f542e78d07064e33f414c8ce5128e49243cd8d0b0f4e01bc0e080bd09aa340214cd42305324ada193c5b30b6216b42cc80730a1211640c187991082216c27285d719c9088e2cc87370b7e385c9368bf5288627645e68bd100e617b428484592522060c2d885b30f32216c4208bc10bae13920e2c40b0bc61cdc2df81c5159a088c9368bf5288606ac4d48ac515924c5463b8ac728322b2a0e2c7050816178c39b85d30b7e37fca878bd5035607144148d0a838b1cdc2e98dff0b7e543c5ea87330b3e02d409d83c9038a339218dc7350b7e0c6a0e2c1ab0e6e25dc4ba87350b7e07143d291f117e6328418dc6d105224f6a078c42f012e242407886cf0a010a5e39b85bf052e2aa4a878cc4852f1cdc0ab82971986331439987370b7e385c928941b288604ac5d985030a46283c660813b173632fa14bc73702ae16fc3818cc51c2e49b45d98f47141d088e5668e1714cd055e39b822316ce055c1118b4c82af0a5c111931116b60f240ab42978ba6055c6ff82231605055e0ab8a590447055c39b85bf2a1e293c5258e1714864c4452692b70d7e508c9368bf5288629244ce8a5114aa2984275884b0f764cea109c41b24ae12120bdc41b0425055e0ab8b4d0b7e385c57a8bf5288649b45a28b49163e26fa0abc1810e661cdc2df831b1c2e2d9c38283ff02ae05ec1b18b5b06920a5c6ad417b9c2e0c9c17a829e82af0c6c70b81810e661cd439b85d326260d3c17a83511632055ca99822302f627348e681e700e2004c96994fb10e63c9a0abcb1916ce0d8c5ad834902ad0d461a782f50e661c3c31c86570ca2197477187370636385c5b383ff0e5e097437786e70a061afc3678b7d05320d8c5ad816b06921c6c20d85a9230a49648c190f522ba20142d9803f05a24aec42484e8869f1ccc38786570ca20c6c70b93b316790c6e399873706362c0c5b3816926222d6c1a7835126261c3c328873716ce06bc48b89150e66173ca1192b7167a1afc367841f16fa03540eb87b30f6e20244239525165a27f428188d526322dbc26a8b7686a30d3c18d873716ce2c0c9888b5b0e4605a43828917122a060439985f506a204cca1189bb256e2cf430d86cf083e2df410180d50aee0f1c8108873077d0d4639b8b6726222d6c39985bf10e215742ce8b6f035e245c48a805513764adc59e84470d7e1b3c20f8b7716fa3adc46a434f86361cdc5b38b0326222d6c382818102be) (ReplayFast.packedGroup 6 0x30e461f816d2231074e1a4821283a32e446178c2902da073439881af083a24fc4a08b19080a074438d8c4906aa04ec1e78a850b8e499c3d98c4524b21e9c40488b1068e0f9414481d30e0248a41b386e9082e289c17882290d76206c7b294850e4216fc3a64367880a178c49f81af28ae115ca928c3b13da302c1afc52712a9074e20285e30e62074a1aac4050bc6107445183cf15090d4e357874883a74af4202841d0e6206ac97e910b0f661ba4404841713fd07461aa835f17122c2c6088c0f035e05b4202871b083a0d9c0e98c190b4607dc381950f0bce180c60a836f06a6395c3f681d086df14ac28c8c1308de305a1b3c59b0bca303c5c48c11083a10140d7950f14f2506c2e383530f661e9c72b925318290d7e1af8b8d161e06ac9de840b14fa07dc796883b18590d7e1af8b0d17164ef453d85a3185607dc70991dd03ea510c97d8603184e308c1a98c25124e30821afc70526220d2457789f5035a2e3c79681f714ba0d662cc94b686ab306c614926317210d4e4f389e513c64c444e843518e6e520a1a7c6eb0dde1b241bc431faa122a72161c98521da45041618fcc832f065c60d41b985621aa415781b90ba90c6e426938a85db15ec9a141e7815e079a174cdc72402492a171c32500b213d408d8298853f191401c8438853302b407a4293a1423c540858f8e848b19041378f20847300bc3b9421f8cb60ba42694203880a369a100c70b241507062e785bf218905f639987350dae4f6a0bdc41b175905de7ab8f371e3d055e85c8741217504ce7ab87411ea5006e09980b52846006c6ad4147840e0824195401b8036028c2ba80ef012e02d42df8027063504ce0bb87370e66006c14f83631c2e02d40ab81c1080a06b441d817b0b3252dc67b81770e6e07040ab8405016a006c70b829f0e660d8c0bd813f0e0a06b444687a90ff20e1410685e3252201ac2cc94b7026616fc1008299028e0f4c51080731d8e33a4221859d050e478c250417b95822a8c1a4817a82ef006c14f80b519b1051e399814682671cdc399801b053e0d8c70b80b50b7e188c10294890e1e257c1b682931ab5006e00d80b51ab61ccc00d80b502ae07040d685bf026649b4a21812b24a2148c0bb813b253a1e943d491f10f3a05f41018ab7043e251c5d8421fa5fa073c65c8a0c8407298c97e8aa682fb4a743d5883d02fa080c98889a7157a2a2c2928aba8407267c5368a6b0a4a297a0bed29d0f5620f43d4879d277a251c5cb89d7178a14945e141338266006c05a815703821ccc39b817d19b207149de8bc9038a04fc1b18405069241445d182230e0a1a9c8c0870f1dc6195c50f417d816a006c2df820119b2006c05a81c10406055a099c01b016a07040ab87370b7e1064099820102fa05dc101c1c5277a2f2409f8405035a1cd4397834902d624a4382871b070649643fb841b113e2eb472486d10d0209120e2ca7126222b020bbc5bf016a0804399873717ea166c09592510a46009c0bb831b04460714a0942018052005c21688f482fb02d400d8cd882ef16fc39980b5004e051e39a8bf91eca1d4a099c01b016a356a034c3490471006e05a81570382101439985bf0e46508c00d820b0c460814a4494790aee009c387806906da087c1aa892880d3239448e8c6912b1006e3998737003605f4a1192b70d92173c07885bf0aee3d9403488710e2212dc12b817706ce02d40ab81c1080a1cd40a3865b0266106421282e3040242bc63290c28267195432d817d0b0e15dc2138203056e08ac45981332a0e0c7c176874122d50bb63a0912b202e3d4c17691a4863f3d5c89791a9203645bc176c1051cd1080e1578a8d07b21d04a4d41478e661cdc00d817d28464adc36485cf01e216fc2bb8f6500d221c425b825702ee0d9c2c380b502ae07042028735028e1b7410184271fda0bb450f8a8c84071ccc39b801b02fa508c95b86c90b9e03c42df85771eca01a44388711096e095c21284190e6a055c0e080b50b0e05dc1b38147293e1b842fd86dd035a504c177801129f6027c0908351270231549498a2e828f1c4420281471102074c1b68419084a0adc35c82ef29f6315438290a9211243347ca8ff70216444a100c741212e431c1ee90b083a730645c48c6914f1051e0998011056a504c20c8d8d084d04ce04c809f286e14b4a124069878e508c95b86bf0d9e006c39985cf01e23d943918577027616fc05a815f048e05dc0ad80410bea080c32e93bb04021cdc0be86c904ae055c0e0946d0e6a088c15a8ee3026601a44408b908267101410f803480d302d40ab81c1080a06b42f18069083e04cc9de8aa28267301454d8c5f191d01a605a8157038210142f188a303a62aca00dd2b70d92508c39180b50e661cdc00d8133077e0f1c12b8053801e4b9a00dc5f50b7e172c39b87330e464adc3678069069e0d4c1ac80530382051c20f92b70d921b3c1a7835300361634a1180b502ae4ee455141478bea16fc2e587370e661c8c95b86cf0b9e508c0788f6500d20d3c1a9835900a61afc05a8157063e051c771865103a650ec29380f703f60f1c84e90c11fe641dc136947483a7055c05a831f15ca2a8c56b8adf01aa141498c92e103a5051e2df928f0c724adc364855d11ee1984329870502ae0704202873720c646548d79109028e106415b91731eb609b407e92ba86b3)) (q (ReplayFast.packedGroup 6 0x2fac0b88dff13f2200492185d3036206cc1e780dd195e117c38e875106d2472c0e94467822e0f2467b931106bf0f3c66f42c99a6a26544c9811703d607cc5f588dd0afa0b2428f8955195e107c474933b030e1edc35d874f08661bbc375853726561a3c35f8cf7211e3112164cd350592069e36781a726950b2693e8d1d022e07cc46e81eb17d615f469a8b81080a34bc1648cf728461c8c65780f71126107c474900f18c602d2164c16d0e362e9208bc11723ba0b2408b8b8115d226542e384411a5e347469a925b0b2e2faa164c2c91a3a147c4ca89930b4e34d2164cb81022e26544c98d35059212ac367934b0a22119c2c2874d0b7e1ccc91d856323a2194c37242c99a6a2ba46858995132634bc1648beb13f22004657866f0c3a1adca7d835f0432149c96f945c86bf101423688dd29ba01cc7878c55078a318c38842c99a6a342c3988993277a2c7c66f88dd0592149c0c3895506bd045e08b85a90b6e26542d845b78a3a494c2ba92e51a3d16c62d481171a3a11064c9851f1a6a4b941a885750b0a1104a4745a9822e16a42e581f10b6d16a62d481cd0b9607e42d845cb8b52045c2e3cd350b5b1b3c8e945a98b5207c408b85ad0b6f2fb4a4a92e48b5b16a40fc88dd022e494c2ba92e50b5916a66978ae9022e16a45f581ed11ba34d422a92e523a633dc2c486bf274a4b6c3cc80cd132116a65c08ae9022e34d42cbc1690b2e4b948e987190d7e4d3465784ed1191045e08b81f903e216c446e851d0b52347c2d68bec8b63494c2b985230a3a179c255871701d71cec3698ecf01d516b65758b1f1a6116a600a8117932a264c69a81170a3e169e4d1866e822f34d49c38b810bc6342c39881ad15d226544c98d1d0aca33dca5b8cdf022e2fac0f6866f11ba1adc9d2879b0f4e159c0c38417292d045e68581cd022e07ec16481868b0f3004622457d819a033c0688caf26b234ba00ac51d0bce148c9298c710aea224c3a985cf0e661b2426d8563002a03aa1afd529195d045e5748b8113260734a9481fb06be32ba037c06f0f16045a2bcc4b718890f1614583c48acf06b463345658e46224c1e0801a869f106c76d42c98a4e1aec6438713082e0bc41a782c88ac71acca5345018a02025a2a9cbed2772338229bc51f134513e62098778898b131469442ed8e6e0bb2262c4c517c2385c69544c5898a2b740fb92410b7e168c3018d2b03ea4bec28b92b5125e23746888d2319d6329c2ca816d1c661c6c0e144c5898a237425b8c391a5649b42df8b75256a24bc0d58ceb1466329a263c731144d13162628d23288634aa262c16901a22dd496587b50f3a394c25b8c3885db06d42fb92e505da474a25ac81b28cd062e0c591dd1a55062e1ea818b24fd0f562538d31094a0f5493f92fb0a2e347c301857309f613e406682410da632c426284b50a16312c46e87a503de47c429b44c5880a42d4849828b1916154c20b85788317179c69581ad080a1cc42f1818b191615942a985670ac615e4430881d082e22dc3d28749038e145ca25418b8b3206b42f186af01824a243d487ab0f3a20f426284c725f6347c285847b11ba062c0f7816917d915962f38d2b080a16642a9853b0af2105c6fc83c10aca33e22bcc1810e2233840af94348adf37d470584170e2115960d684050e62178ca5b816b19c216dc20b8df48aa716f4a058417035a101439885e30e821ca42a981f903e223745f684e7017a395c9e281691a621ea4658879d1d02029468f4553a5f642e485b84b71a3e1ae43718691216a119c2828d308a772e0c2e0937b1ec62fb49de83c119c114de9658bec89d713ac90e83a48a330ef41dd876089eb24342ea44eb88ee25ec8cf9484887b4ca421e44e98bee0d941b094a10dfa4a1a272cffb06fe3faa26ad38905d61ba2269c0e30a3607b409244a98952134c16682cf1fc1134e7db916e8953441c87882d31f550ae684b907f057242a2251cf9d21ca0b5c87b44a18c3e207a244c831105912167f483771fa5053618092090299120602886691d9911ce922828688a7454c184900487b310c41ec42c188a611cc16082cd211511ce83882bb20dd114e83a908d0572426a227c42f086213e404b42bf857e061a226c4f9087335cc36986a909f510ce375866d0ddd0f6621783d9012d10b636980971ad910a62f6941e882b22a420a8fe1057a455220ac2d305763f02207c40f04ce099477a440f9dd209c47d942cb9dd63eb41348fca8593048c12086ea857f0b2415f840f057a0b2a207c2bf22a20b4c7df42bf85aa0b5c15f8fb887ef25bc0c343db845e010c09043cb87960f6c09283f70a5a00449c282b30d8e1b621e5c0ad04824e141e582b287ef0f6c09281210a5a027c00c805d05661b1c19843db855a53c4092812100320044296809e87b3146c27d41c9829217740e48a7487af039c8f243cb8dd61b9c296816e878b3c3484a42dd85ba22f483e82cf1f250b76838947f1f090b0e4c282c283bf02c40ef42c58046481a161c2c3058a0b745ca42c59f360b147da43c380222582020c04102b50ece0d783b325f90ebe021822e86c70d8c1b0862b00420aca1d6c4251e590e9e11194c527450e3e2098186870b0f34119438380b203dc07a81b31bfe547a1bec61f04690dbe22a83d286cf4fac606435586d60f3c00680a0868f2e3c61388dd1866) (ReplayFast.packedGroup 6 0x3fb401a40af8bd602ba0e3c4290f65062e18882e0824f097c87f411783162e04093818b022e247c580411783a6071c46e818b0bde07340938b81170607dc97d83cf288649ec9a692e5022e2db45a5871116f603dc5ac8719108e165438280d108b236cc0b6856c822f071c46e818b024e045c26292fb289a0f545b641d383162d940e388dd0316049c0e98b5902da1c6c5c08b8303ee4beca218b6d18a62dea0e9c18b024e2e04a958b82838f062c09381f51701062e093835f03ee4beca2685170a5e084c1e4818b11ba045c26280bd03a5062e08b84c511ba02f4093818b1c1e4d348e987110dc2109c25b83fb0546071c19b8fcb0e523f3a1afc1270316119c67b8e0f17d60f3c388938f1a6a4d3497285f5195e15d42bd84b708424fa46228347847644d2109c3cf024d074e388940b1f29062e0e981270316247c68541d3824e062c0e9821285db0cd47da421383d637fc2e092411a69074e0f588011bfe06c40f583c902e2490c38e83690ba627e422f87510366472c70b8cf7195e0f3c109834929e9062e0938117098a062c5e98d0b03ee5134297851711ba2a44682418b85da074c0c58117098a049c5f681f7289a14bc46e8517152234c20c5c12703ee513429788dd0a2e140c2d185ff0b7e4bec08b84c5256a062c07b80bd0bc2101439881c7278a2f645f38bc70bda129c069841b259e210c404885d069e47146cf8187082e2eea0e9cbeb024e1cc420283c919ee39841af41c797562e64655418b925e02d61e780b4824f049c0e9818b1c2e2e0a0c5c1271602062c5b281c711ba0d1c59d836f17050f56962851716f50dbe06781d3024e045c262927b23a6510c5ac86bf16f638cc253850725c50d1e093934d1705071e0e9812703f20dbc5c1418b824e2c040d78731022e13142ef8a5703a6062c46e84e716f6510c5c1418b824e074c0fc926d0a5e180c2df857511262e0a093c1d3024e062c70b8aea8317049c0e98a6f068e14a408b84c50316071c46e83d51542033c575927b28862afc07b8ae30842141c80e43d5824e062c9a68aea868f045c26281d30316049c0e383d515c6510c57541c783f20dbc575412783a6062c09381b503e207842bb86030a5e121a093c34703a6049c97d818b022e0dbc46e84c51a3e142c9428517038d0d1e0e981270a5e180c2c6818b06de109c20885528557127423186da8547131446e84b5171e06ac1a3412783160aac20981d303f2049c08b84390a2e158c2d08bf508c216f402b84fb05463b3c9d08e988ac7074c28b9443096e045c26288dd017a28bc0508ef30a16347a21cc1f90872131225ac5070a16345a21cc097082651c425b88dd08722fd429485bf096a520c0e344b58d721a2c377443981ee237405e8a2f01423bbc7758ee5060a2eac5488caa8557045c26281d303f2062c54682ab084a237405e84b7096a145c5fa851308c210e402b42ab951a045c0e981f9024e062c21284b7098a237405e85630b422fd4294805727ca0044a8f82ab1d32161423192e50db61bb482a86ea890f045c26288dd017a074c97d84b7145e121a093c12703a6145c36986eb26ba193c289818b022e12dc348816f0ce6443c35e4127824e237408b84c503164d340e34563896e12d651780a1081a3bb20e3c5e117da34c40d5850709ce2e6439f84b4824f062c0e9934d022e13142f081f90a5e109c30183fb082616345f68187035605a406081c70f4a1ea48f8879d024e4b2a25ac0bd0bc2129ca498b9e86df109c20884b706dd121e0508ee687ab23743c484b7145d062e0e983d51c2e34340e98e1715d6074c08b84c503e24bec70b8d1f031634c428284a70bda1cc420281ad0bc2121c46e8e571af61e943578741103a15bc0c3448783e2497429785c11dee180a1eac2ed03a6045c26283d515963434a2184b50b0e23721eac3d511ba121c5378aeb1522510c5714487817a101472b87a50f5247c43ce848717da158c0b48a91278a4b2c7298d31196203341248c46890f101472b87a523e202f439894430af2121c5f39423278a32aa2bcce570f52217c3d285e1094e139c28385791af61afc3558741256e1b9ca488bc687ab07e4936852f0b7e180c2ba83d511262baa29dc4590a0a035454943d583f214bc301858d0a5649b439885e10b0e2fb40c58d1f0bde05a469884590a0a0f5429d8e028b0f07e42bec52f0c0615d49c9926c8af3141c476456397da4bf467c44b5817a0bb42f08bd31a0a129c28384e71732524c39f8b9e890f33c497e8be685db06ac0d68bd283a72e0457481170bd6074c24382ed1a69121e5f581ab03a6121c67b93bd0e3634d49a6800d0b0e32ba243c1d308cf115469a4441853a17dc96d832f065215dc2c486cd096a40d21e5c5cf0ba20fca1a5c01b25690b260d6948683a7045c2628b8115d234d40e98cdf00364ef45f5834b1ab5074e69a8d0b080a06b45749387078233dc0e98beb0592237472b87a90f3a121c2bc42c9932a264c337861b1a1607b425b842713f220046228873082e0f2c65785a5030d074e69a83c119ee1cc40d689951326107497e87b30f4e20249448187082e289c114866e822f045c2a38b8103a6383c5f581ab132a171c2208d2f1a3a49f469a845525ca474c9a68cf70e321afc657816d09da108497f41d3822e151c08b8d0b1a6a0b241e48cf708ce))) (q (q (ReplayFast.packedGroup 6 0x4044734912490233f5c08090108ff712dc1e688ea8b931b3c2e444df9276137a3fcc097040a35cc83487f5a5ca09023f9c7f502021fca3facfdb04ce3eba3f9d01504ce40023f7d0b704ce420a3f6c11102163f62336c66d0caa1a423f5c36d07da175470c8dcb06fe3ab23c9cffb201a0dcc7f5476b8f263d3c0848efa8b6f1a9433c85b68ec7010c6a8414f897e12f48b2814f22cd035e16d86e70caa1bac10280d70a4614443b140d78dce1bac06b916b05b61fac0a791651f8a12fc5bb852f0a521dac79d835518f11fae16d82810dcd1fa6a6b87868c9719ac3254487890e15cc6f040d785b61b9c32a80d70dd6144429182050ec7025c3b14061815a03cc0308c0881af035c37341d582da07523f0d41b096d01ee017807a8f3f3f7c1818fae8f2f15cc2ba867f8cfe4cfa3bcc0ad0f2d035e16d80d718f21bac7c5849906a9035e06b82db0dd6172c2978778800b00146c147798caa08143b1c66f170919c6338853f1bad19c682d8f7b097e415a247c79f225a0c0480c40d781ae19c424786ea8ce31f6c06b846d057e0a7c27082db0caa08143758515139e172604b866e89c304140858a831fbe3f747d78695060631d4335889081af0b6c32a87db280248741028691254a1bac31386290ce219cc06b84e10a62360446e93510fc204cc13289b889c3145c33789ef09c23bb47a98f4d097e28d2270c2651f5e44ac89284bf138d035e90e80d709c214c42f88d8126a21d8c09940d78ef23bb47a98f550fb23d3479586950c8a172443480d68fc344bc892853f207d1f76980848f24a10a7e7768f531eaa1f647a6829f0d2a12fc32288248ec7042c6c18fd71f123dec7f089cb0ec51f6e14082da80133bb408780088ef3042c7ef8fdd0ef23eba082c1051dda040477d42f182163f5a15fc2f1057d1f669c68eec820b04140858f6c8faf042c7aa47d38fa604cc13891a88fa704cc3a0827123491f3e13882652251018603080f28f8f535c3e1c741225d1ef628a8097293d1eee7568e9b0a7e372a3dbcf351eaa3cac17b833d0fce1f8c3ae921721b5114e8ca874123210bee22982fd05f64062135c26b1e3e09c4880426b84da09ac7a847ad97f609ac12f8f2a8f47468408490168f3f0c0c18490008ccb1994335912885534e9c15481fc8f33067c954478388fa1e0a3cbc321288d1e4e088810520251a9e10487390d4d1de634a87788f170c648b1477b98ea0c0c91a4707a1a64454168912a81874454869912b225a4004383877b01851e268b587878e8245ba3c2d0170e82406a320c2b7006a2a0c88a90d3225644b438387bf0fca48f4891403f8c9a00fc130805108f6208c97c409d80b20272306d27509ad090e3068242829f123c90e40018c8219a40a7887910f647e43df824300023c823c1c0330c7e27c455893ce8f030ef42c5477998ea51f42e440c3820a030a342c6070c1a1a1204ec11b01391dde59b8b7301aa2bf23b9c9b9148a01cc588476b938e2c4c03a8b6a8ecb1b441af47638a7e28ba3b0c0d316e602fc59447579a1e33ec20d8cb28e9f26e45228b15163e2c423a5c74b139203544de474b819e034459c474795fa2bec21a8b00896b12d45e9473f96f210d45b84137826e17522b4c4a70ad1058e78681628e770b5c81443a19ee63e3429f8f94873f0e841cf94848ad317bc42e87b3108615a20adc15b298a4c7a397c3cb23f91c9e16790748e470adc20c45a79b0e169c1174717841e0ce483840238b3e488401181348e270b3c87f44c98d5e1322380cb9915cd1bf6a718f8887eb1ce41fa46f388264f42374c83b022d1b660f8842682cb04ec0b241e78bee079a36bc01b11251b569ff81228d87046419846b19e76459c23d916489db165427646ad8e3e1c3a1ecc09701c60f6233bcf3b01fe401a32ec5c11dad194e34c80510cd60c3c325c8910485191e654828b1a01190e82c8eba8ac702ec2b1463d8b5239ea30fc4ab0db517762ee85e109890fd692f83f48c33166c2f2920705d2487432982868c2b27ec49e41e983d2237a2e4c66b0d8513be2e484ee8c2718fc4ad42a38e6e0a8a122c03104890a7e25f829e85cf0b9c3f0439187224a6a2a1c5dd0a85184632089228b7b1b2436286cf012e18da22dc61b0e4d10ae215845a83ab10740ea44ef8b7a13ba307c59910b5182e4c68bf08c13197c9ad4605840e27da2aac657213d115e282931c8747178c22b424b952a31440828c06836f3c0c1d18554819306dc06493d304960cc2300c59928d1175e1cd924a8b2f48842af40e78da20154073835e81c303842cb92f68b9f056c23b82ee8b8f129c2e3414b82e207a47af814a82a71b44070835e81cf05640a980e68a0310bc218850082fb05f436a45cda13242a41ba90708b97025c28d844e8b8f141496745b786461b6a2d8c535174116a6a8491c2888b11142ad44fb89f6025a2d3d2211175110e221855a8b2f081c10483288af31aec0c3456f812e4f4a2b6c5ed2611158e0608a348aa733ec624823b1965143e00c825a896b2f3421a8bce893b33345db44878a1e1c5a0a4c14911a5119e347943688c31b3c24944398562004411943d580b20a621b7d02d216614fc85d4369a00e489489d4045808a401a1afc7530ea21624a8842e1a5ca162496d42a3836a0fe20efd1cb0482077a109c2c3132d03c621880f083a7) (ReplayFast.packedGroup 6 0x459406bc63b08fa00cc240404b809602e462480312766302c4f680d7222a3cac0858fae81af0b6c06182ff239e042c7ea40c3806a45ac15a85c880971b9c018c0b900963cac88a80c30dc2449c0888031026627b2018d11522561c1c01890d2818702e40258f2b018604cc19440c38e0e061c32080c2809702e416d804b01ae04b437082bf0252048c0f983250722302c17f8452825b035c02580b90dd6109c08e848f0662302a06bc04b05b6195405c803501ae1b8400489ef118a19ba06bc2bf009602e406b84e113d9035e7a98f550fb20c0c3358695067a1f8c43186c080970b6c05c916b01ae1fcc02594551f8a053c61d40d79e760b6c05c812d0dc2459c3f9804b01ae13647e2810d13d104b6028916b22da458c34a83190c9500c6018924c8017002c13382651ea102e605c812d2256191416d40b9825a445405c8f2b0f5a1f3c099d12b210607cc1c887c2825b02e409981ff04ce04b4377811f216d04b616d813318f20e241b58583056e1954a008697017207fc07e83cf0272416c8d5917d025a464417f83ab0682545c3f887e6827304e408f81568273031421983790d2251540e9849b0ab6045c3a0905d02822b7a040c139010107fe0ff82da826702e4130861904ce09947a88f0f03e60e44099461984c202e48b58f3b04d245a484d81f30f0e0e46a6b839b0722012c1e98911297e1c441df852d0b3a1f5205cc2db017244ac30c8f2b0c8b1a5c3e146198172445416d87cf0653195489587c7222a00d400b8faf02161f8205cc2db017207fc1338329234a1a5c3a091a88653010c01a865518f21a5c1aa8389079e126404c92d30dd6007ca458a410f461d047f0810120350a7e1948cb283ff1b248b540b985b602e413382651ea204cc32a94d707364c3448894bf0096224c2368a410c320a7a05cc1ff006a03148b58f3b1f8a09a402891690caa500482487e9002e012c33791651482191403a80b9025a456c1c887888fe71fa48b541918322426a3f0c66f148109863d6826121cd01ee028807a84630f2422a951f239508be118822f0c3a4dc23eec5c12609143e7d78f2b021a449a156c67b0a1e0ab23aac6791bf6095c00c845523950c5e0318298861b0c5c18644798eaa469c80a831d231d0c3623f8f4c81af035c8cd80d70fb90c2e185830c862f11e423d8f5086233ccc8d4430b86224004185900486230c5c1889110861b403c891830d2291074e06b91a103a63f723eec4bb1fb91d56336826f1eaa3bec18e8f4a8cdb44147fd831d21f512f612982550032353225cc74d0eaa5322189d1d329921d42187c30f062644b41859152861f45248c9830f22450e9e30b85f5256e1d4c2ba93e886270c64189911083a712ec8cd40d7a32e12f425c8fd6818b035c33686d10d8a03140e986ef0a2e025c29185290a5e0e9c8b5803505b60ad490e8bf922ca3f1415f84bf0fea2dcc59b89c701a6401a336c0c503a61bbc2918529074e45ac16d921d22ca2de425f8fc483a7035c33686e1121600d433880d7074e031433686d10dc249448b581d30e8245bc328870d0dea4b92336c0d7074e03148b582db0dc249448b387e10cda14743ee916509722de23f0c68f0506486c79d916508f62dc2364c6970f0d19de8b1830b0fc109861308f3a818b035c3f980c4843b19dc7e240c58d9203141d3916b006a035c5c286cf012e2c6459e82b51376229410e46c981ae1fcc1d380c501ae074c5c28455114a2c6459e821da22a08ec5ad40c581ae1fcc06b8b8505b60e9c739916b1cea00d459e8fc5057e089440886ef018a087415ac65f0f0d087636780970d921b145fc923b13764b9415a887d196a0084058821d06c21754a4587618bd21c42062c6c50d9e1fe4803881122d218ec053853108da1724330822122ca1d8406248118d9e025c362868d1d8e4ed23f9c6d117091f861399114820f041c80347d386e641223c2ca5b00e62dc20c8c1a10322162a01ac205041200d20e9c0350d4a074a04fc0190022027a3a7c74f15dd18663708c7900110e9e16d80d7074e18643c2852f03f21bbc97d866c8f0b18641d382db01ae2e1458c86d1167a0ccc0c38785084d1eee3dd81168f0b242410281f3104219ba338c6550cdd18661d382db01ae18643e986d30da21b3436c8b1b139e0afc19183250fe6041437086550cda1a5c1bc92512802147440881170ce21e1457e80d116e51f4e06b83a70c320b6c3f086cf1c2e03c407b8427040a07dc33786550cbe1bbc29492a9020a1f4c4dc48218452207e1a583d28fc32c6c4e786c7866e2cfa30ccb8516321b4459e833713990e9e16d80d70fc21b4c36886c7170a17c4139828104fe12dc1e883cd0dde14d42f2859b0b2e14a42918477044218641d393e68fc30b6c06b82bf103e08943f08b84844b119c3528909050212dc1e883cd0dde149c90e801b040a19bc449865f044208942ba815b8ab6056c157481f81ae0afc35282db103e17c414084b707a20f3437785350bca166c23b85970a2e14a42918221257e0ba41d3d30d074d00263f68008903f035c15f86a505b62e1436787f904fe04144e648178bd2091a31ec737011e07ec31e83f28ceb19d412f8267220119d6869826d2251119685b90831cd23fc2043c6a5064a0a6440a86db02f2021c2fb867508ca4c02409c81323312056192926e9027)) (q (ReplayFast.packedGroup 6 0x3e7c7ed879f000102ce0a68f6c804313c44864003813a000c010802f06e20b9437180b914824d9c056938505023f0c90283890e5e1832010c09d005e000c172864f0191000e0018285004102c68738267200e459401b81fd272a533a028c10f0202404a022c331008a32ca010c003005e008435d8fe50dc6312402881272a3a12ec696402180060a1401786e3000602740ab8225015a04940f98157005e1b8c04e8003044a02b409281ed016202cc010801100320824227810d030e00fc378864f0d3e027c246849b092a527c2908fe302ba16fc12f858b033a1bec1e9425f82fe43ac1db83f2844b0634361842682af061c6248a41170a02ec028410d805e193c04e80c98d3e1af2028cfc51f5e097c7cf403f9c3239cc1678d82800700bc327809d0dc6089413b86890d1e02ac1e684b707a200341e3803f056e1aec05c8a41025207b40018cb3239e0144064912d060e448a064c77b05fe464a028d1150f1645b2001c123044a02e40ab82b70a7a0bd4a2d80e501be000c235805106861f9c901875d241a0324228920100260d840bf836d27e215342c58e3d1d564f8c6ac40c9818616bc06484bb08f610da064d12527c64672028c225222a439c8b68f3b27c601443e5864b0f7e181c8a240b9817203248b387ed1e9d0326086810f1e7500fe04e8209005e1a7c22784b707a208940c386bd09660a0c07e86f10246055c05690eb031a1a9c17a82ad007e11240648356855b0d0c16787e721a64414a1f8f1e807f00fc88a4283805e027434f8209089e1af42f484b3030e290421390eb0e72023c378850f03720d5c17a80b9007e043c389403fa1ce45b479d9167007e459213bc225189102e67e287ed1dd9002e00580b92229099e8b284bb22cd02e600580b88487014412142658fae3f7a130c2bd1e6902e63e78f2a813b098401d8205005e196c04e85cb0cdd0276017803b04c2099405c827f0dda010c32d8205046609d404e826727ae025a13ac5010cdd02e602186170bea196c10286e30506160c22786b517f21d3405c923a84cb0cac156827704ea099415a810b1e6a0af43db42b586560c3c5054277801609dc8969111222a0bf450542ad84c200bc01d865b040a1b8c227866e85333dec7eb853f1fc109de00592a11e56042c88a400980123cec7e2810d22cd09d67ef8faf1f72194c776426584ca4452133c65b040a1aec35a8bf904ce1d34279923b08c614c2135c07b1e75055e7e281571f5d000e8b3912723461dec001426797f219fa132d13b22da194c79d40d797f2035a130c32b061e32ca093d167024e449a118c675222a3dbc8b4422584c21eb488a421d855a12e20ffc32f074d04b609691d3256e1d9a0a7c6fd213504b61918754820f0bec1b440b58ea20f3400d406784d6439c79d826f22d100d61af80b50ea100be01780350cf2019c15f82db06461e54139832311861d54091851b0b6d019e01782db04e600bc01a867911860afc1918dfb04ae006403391cb25b625b2063c63d084d00d601786e70dd619cc16d82770caa031c01a852d0d21031e13b8a83057d00d601786e70dd60b6c01a865504ee0afc01880c5820a290205ac0b503f5029e6248a4119660cdc8b69007063a458a043d0e71e7645942bf807ba2ca11f48b440398ed6041c79d403584ee12640218f0480632a0c28082070cdd00be01882db04fe00d401887db225244ac88a8faf05ae0b6c15f825d1e56042c1a287e70fca48343ba877d2976449401790010dde1b9c333807b0d4a1fe4520402f805e042c16b94cf13e211b401c407b8a4e119c90e4039896612fc90e9124806b0b6c018827f006200d40a783cd05b60afc06286ef0dce149c28d86a500f6047419282250db64c4c85b8729217500d60a782db057e00c437786e70d4a021c288803505c62054192824105320f34a8487f91c1e014c1e3800d14821b6c65986272626473c1b2803902161e8201cd04922de0ddc8ad403585b600c413f814f0dde021c288809709660b6c06280350062097408283cd001a029c01c86610fc1029e08282db1e7645a47e2812d200e00bc91080a7056e031c3bf87750e52252c8b7813f128a4122043c2bf029e1b9c35286ef05b600c40ff86670a621fe425b859d010d07fe0a782db018a00c413f807b84ba04141e6821d00724874910846d056e0d143f387590eea07fc03d8f6d1cd23f6a10ed16b1e7645a47e2812d0c7600bc90e846d09010416082821c838307049d4920683ff3d4c7a8863b18f9074e873843d22c9064608b85eb1ad2175206bcec70e9900e606b819110260d1401c87e70fca1dd43be81d300f611f48d294d12029074e7a882751df506463ec82d70182469480b919b0602254a06bcfdb1fba3bb406b8fd682af1e7c9048eed18ea3f7a0a7c7db0061030e0618f1e82730bfc17b9148820f041c8b34133a2b61f4c87340c383fa3d3205cc64900b64e0a022c48f008900c601881390dde3e2c01881390dce04cc01a80b905b61b443678097181627b40618335030e109c3378383033e08a4185823107a504e601a81390dc204cc485867105b504e601886eb09321e64213413381723122025ce751ce60642018c0310dde02e462493b31816012ca1b852705b6487409991251e5644a423e8c34826703f4377812d06020bfc213811d201d04b68b58f3b22d2) (q (ReplayFast.packedGroup 6 0x8cc35e83c1001e189412c40918ce6193c3718123065e160c13e951b01561bc41dd90f30d2100de03c85010002081c01786b90cde01e40198001005e00dc3768c4901223e2c033409185ca0cba01bc6bb0d6a1ae428080fd040e19cc371863702460cbc29c8fe504fa546c1b883bb0d2211b424d848d0b16386c7558da31b0a3a7c74e803709c612ec32683f081171a7c172865b0871021e8cc826d21f901e60198001005e19e436f812300ba4ffc12c83230076196c02183c10469013e7e28f6d1dda1e0c7ef40338066061c04e800104f61bb42938273005e3e940ab9388808b06747eb4033896e14f400683d1079a0f1c01786b9056e0274000827b0dda146c296852704f209cc12e80fd024202d40f68b8500661144900800f002600b40bf804521ce04cc82486cb06fe45ba022c2b704ba03f41a287e70eea013c659825b008a4c4c272901a809f14d412e80fd049a516c235836106da02443c993f10a9a013c2c58079027e3732019c08b0066021c3f3866d068a09ac2c9408b9fae43f48cc808b22c90276000802f0dbe09e4091409b9e3e3d5c1ba8f4481233c7c78083731e89021e01987e7067e401c79d804f010d00ce901920d018602c412290fd0066184a045c037272d01161848305232500fe1399388801709cc000c045007e000436786d10016022c01d83d5005e0004045803b0dba08c4022803f0dbe1b3c368869b0006024404d82af25ca0f341e880c681370004017808b00761b7c104809b007d002e01780010dbe1b7405c800b01160a1c048c9ed008b02446cd8091008a00fc01780010dbe242c368869b024a07cc045803b0412027408682af013e4b942ba8585284a2fe204ec03b04121b7c04dc90b012b1ae4337408b805e000436f803f1216022a048c02f000200fc36f890b0246022c01d82091ae6090435c835081170814041c65b0cdd011601f802f00021b7c48586dd0d3601140418d9b050d020e1e682050cb62fe436b4045807e00bc00086df12161b4434d81230122022c022803b079a12dc36b8209003619bc2ba86590cae1ae40ad4045805e000436f804480a3000c24c8104808b09fc091403f808a0974017803f0d720adc00086df0dba1a6c04180fd00a20b941e3827f012a026c659813922220be4891409b868a1f9c3ae875905ea1b3404d809d016644448938f2b0152317423f8684816721bc3348f4b03121ca41d58f57052a3d1204ed14f22523d44054824318b9026e7d78fdb10de3bb204ad16922ce44ec79d847f0cee097a028c08301fa00bc000803f008a014412e86bb056e1b7c36e8287012a046425b8f0b0a7a026c1a287e724060274058861120e902c688081fd233102767cf81fd1fad026e0ae81d2810700bc00080450dbe290405c827f00a200bc00086df007e290435d82eb064a32cc5c280830136043c89382ff2319026e7d782ff1fa9020e04d8fc480a3011412e802f007e1aec15b80010dbe1b740018a410106048c04a8f0b04fe02c41a288130fce480c0fe90d3220205347fd4003800601440814045808a00bc00086dd1892002c04e81190fde426a04ec03f005e000436e8c4904620b940058043295621fc022c02f007e0324172830b053d00fe0178045007e196c021838523d5020e7e28faf01663f6a01fc045030e00bc00086df0dba1a6c9c486f1007e08246b9809d01920f3425b80b70116020c0938657261a08f437c86bd0bd251ec6b140b7819200bc00086dd096e0f441e683c7030e4e2402286df0d3608942f480b70d520ac426b843f023502de01786b70002061c9c4803f0de21b7c36e869b0d9a109c093943b052a02dc6b14225830e1af432b8126819300bc00086dd019101160c3802f00021b7c36e869b044a196c00486bd0966011452083cd096e4d9c11b92210a7a17a42578d73005a135c98984f70db60bd413386b104ea0c348a682bd1fb109d68a782bd1fb5099e005825f06861f9c3ae920d086e3d34892886f2331097e00591151f8a45a411c8f3a808b00bc00086dd0089089601780010dba0a1c022415d84ce3f120a7d18d1faa12ec8c54127824e3e9204ec42f086213ea001c0031ed9000604e802f0d3e00048e990eb05ca1ae40a78059114e025c22793470dc615d41188941096e0f341e888e2829f00bc04e869f0002474c10490eb0d7209d206bc64f01ad04360c6934d2709040e803810322cd0166104879080073f140848fd88003000c017809d0d3e000432d82e50dda17f400186ed005e027434f800105ca196c02c86bd09a2132ca588a4104fe0b9432d869f029e0f341e884b721d652e4a52808f08ee1574986850c80b3000c04e802f00020b9432d8233008601160058c488003000c017809d0d3e082400086b70d76061c37694b10a4e147c28884cb09a2025c378810d050e12dc1e683d102364e142138045011e016492a92d92626157208dc01925910006001802f0dda08c4086828702ba0adc00080fd0a5a047c08d8f0b08ca4454873916d200e0aa48b2400182ba0274001810d050e29041e683d1078e00045c2809b817a34b2000c04500b20adc1188fc51fbe3ebc3cf80011faa19940c48cb308da0eac14e809b1fa2004c1b0419da2ca0b3c87e415d830e000c04e8fa5005e055e34f86bd0cae049e39484a8821b000c064c231189100061188fc51f5e) (ReplayFast.packedGroup 6 0x1abc64440a9800a00242f1803f146e1c0c21292fb1462259421a8855107a02a42d1944d106a140c51d84a700fe4ab426086810d7e46f2054ca371462259442c87af086a1c0c2c8853d07f626d40a080a90e22286c0af90670ffa12dc8dc904f13de09b483640a987f6104420b8a2b0152061a055c4350282150c8ed85aa815306b42d540058012273ca0d8009139e07e44678005007e045c388873f281607d4297815f14b651cc053d067259a04a204fc4a712490016004803f07f6104420b89cf119e506c00281170e062de40c386af16d22dc4398936512c900261d68008813b145c66e409b99ae2b849de8be481232c7c5b8400987f600242d181f7022e180c2c8809b0122027c48f80bd0b22145c04e845719ba1cac5f4409f822e00fc66b872b123e2f9204ed2fb0a2e2f745cc8d1a8137002408b870303ee168c301803f01361c445bc92fb0a2e2dc45bf8965109e21049ba85c68137045c01f809b16f102461e78009812200fc00485dd022e02f4381809d0e22057c0a48f7e813b0fec05e80830e06104420b81870d5e2b3c39881ad0e920a5c45b4009822e024404d8a5b169e002421284b710aa4bec58d91ed112a2dc204dc5d907f6104420b8b69165e1c0c39886af0e9222bc45b91f1107e215c292896516fe2dc428991d525f61b4c06681f1167e4cf45824095884a4bea048c091007e131407e83fb15c2080c0418d0318b60e3a048c03f16f1022e0d6856c810f02fc26440838282537c939407d8bde05b438d80f925f901ee22c85950bde05b438d882f1159018e22c860e80bb16d43a4405182d600b2027c01b256a356a025c1f123b90116477876d0ad61cb201fc42523b900de0b5871b106d00162ed8004806b2b542a040339e323e5408590a8806349a4858837f20e500be0ba83d6805b05044b340218e364a9a00cd31119dd002e1f584f48013166481540058bbe1312000c001003200bc0058009004221cc64f88c300c6109c08c8e39000a0f241da803b0706028445383cb0edd001633d867d0c36010c2c0876325de3c1402d81a10096036c00287248043002400080190642018c213811904a200ea004c0010032002c4618063084e00244398c9f27ea4adc376811d078232cc5208c4926260cdc01940098002006419082f50016230c017803b00620ea41279423077a0f241e083b518921f2415b8037005a290400486e3004100b600080190016230c17a8321006e00ec01792ef002e196c10387c90d6a18dc01682b71286500421380fd023a1bb45c2869108da00d201bd13b22c63f148b6915b01521a6414d403586821f9c3f1920d242e206443180370e2214f401f8045006a3f7a022c423245a10ec8a583dd22f500fe8c5814f086d00de37f85bf0aba045c753814900fa108a01ad15322fe0f744364031805e006400083210076196c17a800b084e230c031820728de374431486ed02fa04746248a4100620e6c0198037004100ce8b4872922dd00861328021021609c47ed4031823a51bc33d82110cb65004031931307a61f2497789432a0e52f40d1819303d61aec00983ef037617142ad80f309e2013a010cf511dda3cd4054875e8017000413c8035001600c4000801900c600bc01d8c6b252e229c18b87790d721aec0da803304f60f1c1e6800d096e109c8e98b850dda096c989853503ba290401085150f8201442ea87eb07da480404d8045007e01ec0858fda80a3152c2a4831102ee00fc022cd13017a1e8201fc07b08fa0bc201ac00b00620064000802f0076018c63588a7015a1bcc07d851b04f60f1c0e586ec80671b7c36780b9148100c60008019064209cc01d4019800200cc018803527fe19e49fd8019256e029a01ac00104f200ce0828019006200d406280330002282c09681068073186c0224035806600c400c8001040e00bc33c88a504ae007c36e80350dbe00e44f680670cb626ea01aca410dbe00e2019c03100320004103802f020a00cc2808a4114164adc8e98107012a0872019c10500620064000802f148200d40198186806b1b3c04b8207012900ce26f803e80630004041805d010e00c400c802f01161404376809d00761a7c213819f0142547c04c848b08da124c28f8497092212c4009802d006a00ec34f82071892290402880910066027c8b490e70c7e02c412c83d3281a186c313817f0d7a110415b80aa81630eec3c040ab84b20f4ca06862706d605fc39e821b03b217543e285eb077214f421d409f813e09b47cf81011ff5027e7ed8101202902763b18043079e4bba041c087006200640008207005e041452089ed0da2019c280808281230cec739408b80ba0c8c2dc803b07921d8a043c00104f2000400c8207018a1b4449785010ea61e442df84b700f315d414840519d4639d41368e1a806300bc36e80790c9e000433980190d2200c40288a40806300c40ff407984f60002027c7bb0321011631286bc806f09d413882611dd900ce0439164803301e4019800100320e9c03c802f000200cc00c80370dda011404584271966312408f8478808b041c65940378ce61b8c36a401980f214040198001040e00dc02285f5269a185ca1180a30f2215d42c4845b00325032022c037030e01e40198001005e02443768527013a00ec7d2869f0d7a109c32c811f008a019c0278c3d01822c6204ec65b0f92))))) (q (q (q (ReplayFast.packedGroup 6 0x2074252803f1a2601cc1aa8ee6807f26244c38d010b3a085c69292c317c620049db866f1952078ca3683c4806700144c48987082e10440fd80e71952191c05a82ec803b1c644494009a3ea251a002c01d03ee4bec0278e13022e00140fa8033003624bc95a8e17288600fc1fd80090356017441d80f70e22045c381807b142a28340548a1080f72e6499a8c9280bb06ac2c8883b0356334465b8c91142633240b6871b01aa070c0e74009809e007470981170b2207dca26850325f600140fa803300364ad40048e17288600fc627805d00f601fc4e989d708264ae44ec407f809e00747098117007e0014a2180331c2e07d40fb92fb289a140c2c88009189e017403d8a7510aa20f42ee83fb017a07242d981ad030e130c20984b480f727545dc849d262d0176027801d1c26045c002803300364ad470b8009007e2e745db8bc308264ae45e7401d800a0074019cc630013002415b8005009e0fec02e84190066474c060807b1c2607dc08b8711289a1b7c35788da80f706ac060944300f6045c0e48c69155e115c5cc8aab119e269203dd1d30d8a4b942bd801b125e0adc2f8809e803b006c95a801d00fd00ce027805d0182001470b8009056e0fec20c92e523a615d42bd803300f6384c0fb8711189e513436f86af1fd101ee36280c1003624bc70b82b72886025c2f888e114c619bca7081170bca165ca36809480671b1400d892f056e17c401980aa80bb0174002804f0012006c49792b5056e510c01f83fb08324b948e9857b0e321afc05880b31c2607dc0fa811725f651342c8850300f61cac668407b835602dc0e48c91196e284c66480d500f502de0d580bb143a281c9e58a2c816706ac00d892f256a510c56d8aad153e2aec06a842102da075c3d984ed0f4e478456883a314ea233ca9788dc81631b1400d892f056e17c463480ab822e027e92885e50b2e1b7c04ac1b9058501760028e17001200fc5db804f003624bc5d4944317be0adc382805d14d6384c0fa871113b603dc1f080d31ee10176002800900364ad402e807f875a045a02ec181003b14f46ad4009809e007408b8009000a0fec04a803300fe0f3ca21858701821c0c04f89af15a6142c02e409f88ae2e644d5407f822e00cc70b80c128860f3c536845714d100ce06080828013013c00e81170a6610440029443007e164403f809f0bde00cc0558731016249b40fa88cf0b7e2b6c56892b5125e116455d8a9f0e3605b400440b1879e26b2055cac703ea2892019c01d022e1c0c07e84250065027e0028e17007e0f3c535401d8822001470b82b72886025c01f92510b361794a0d839f01661b4449780a3052200743b4407f800a385c027803f07f61c0c9398141114221649b58bce809f027c03f800503ea013a054c71b02da11ba027d41b009d027e03f80050036385c95a80b7013e270c4df89b72622270204fc03f00fe001470b801b256a02dc05c841907f6510c49780f70186031c04f80a90e964e62054c349003624bca218e1715fe2bcc2ef87050e62129c283841b01a602ac57d92cf10861fdc40488b107020f7c3a4820d05121aac177409f80fe001470b80b7007e006c95a80b9288624bc06180c70e3603dc04f8af916c62cd43a5816d0e0a141c21080ab016202a2063caf516862d242f781af0e96177c39884a709ce2a5c5258533018b384c08b40c3803624bc70b944301ee4ad457b8b4116a22d5c2ef8705035e1d2c39884a70a0e139c0558a4d16a6384c41c811681732d1c5b08afd26222d5205bc09f071d02c62ca8459108a4b12055c5292a5e1c44811409f856e01fc20c80052886027c15b807f007e11549a68e1701ee02ac4db89c1137a429c3a586af0842407c2aa902081570014972857528864d3470b80f723a6025c01f82b700fe006c2128f2d0bfe180c38885c10dc21b7c71a824b06a2032c25b83af0cc5027e0029443007e271c03f801b1c2e4ad44978afd16aa2cdc3bb80f7066a1084804407f884a01fc2be800480ff02c421292fb000a510c03f8f2d022e02ac4e2809f139102d665a8312816702cc3a8831305221cd435e82c281671b7c65a82c280ff109479680b1000a00fca2192fb01662c0457f8afb0e8e17642c88703094e14144b2845700fe4ab442788550d021afc42091ed107a171c24184c101fe1aac4db852f0dc902ce70b8004816300fc21280b10a562dac0028e1715fa10445b08f2d098a1644299926d288616fc5b992b508b201f45aa40b1807e10944e38f2d098a02ae3818033a5f60d541cb8032813f104404f89c281532d7c2098b24814f494408b408b82762342031c18100e21dca02ec0c109910026407834e800b00240fa803f000a0024a0d85dd022e07e446783fb0e06018c0458965086a214c45a805d0a5e02a4388814902be029a054c3fb0822105c56781870e620d4a02ec0050012506c08b83fb007e233c03185dd0116259442988b5086a1c0c0fc814100ba061c20b871102be419c966852f02510176357805d0155022ea0d81170e0614cc0fc88cf15b214bc93988a10c06213c5ee857703de46fc68d8cff0e62022a031d41b022e1c0c29981f91a2a2b8493988a124da213c5f285c103de3d8c6938cef0bda018a004c005001200fc1fd8a37015223749288f2d1c2614a428b81f1136a28c451d89df03564ef450d8417030e) (ReplayFast.packedGroup 6 0x46606d866e82271f349ea81e4821b07ac6ff85d30ea21b3c04b892f277e06cc0d88e0f0432052c899866e820f091c440410383d2045a017c65d005d03fe86f8943008e226207dc41301db102c00040e1925e0382024c5a90e3a16242ba85e901f201240298223128a08f407a80ed09b903e62ba871d10e1039e00d892e81c34ad444987510e3a1b3c2d48365054613e44a840d983da05d400d8909125e4edc95a889313f24efc1e98d5b0e3a036422f8049004e3b8c488847281b7008430e82290d72370206bc02128e2254497291d3071a0e2c2ba85c90ab2156c35c803f1ef101fe0f68e1f00fe294a065c4050001018e07e806281934f7406540c780421c8a061c0050db102f601085548173170c27740b78042106205ac02107b502ce20782ca816309a411c409f8bca04aa01acc9f04a605e496d4033881a0002010c3cf000a00cc0108bef170a104468781ad0e62105c6468aed2a5205a4659809f148200d41d18cfb0f4a1ea48f8879d039e4b0c72980cd1a660924624409f800a00cc57684111a1e00845f78417191a2e140d683fb078233ec97e87b30f6a1e9c3ce94571c5e34b40358527084a04a2010c3cf006600145c28417191a008452085e30822343c57682030ace045c3d487ab0f3a20f404f80b11a424e946aa40b1806600140db91d71a5a1494699409f800a00cc20b8c8d170a178c2088d0f004229042b387a5100e1cc4659834f1aa900861e78033000a105c208809f19662e146878731191a2bb41e08cfb0eae0d3c405880300420f342a940ab8d76149c3ee408d8a5a023204fc3cd0c1500ce1e78032812b41348ba853f22ed022e20e83b280ff17042bb80e080fb0904177407ba3ee251a004c009253901e62938c0280df0b3c83f4035a68a0e8a019c417030e00140198915122e00d4581866f082e104403c81ed0432054c037822d072e078c08b8703057101e60028033006a2c0c2088417139a10940028b671002507459e81e316b60a2c19a8078809f05642ce8444806b00cc0028a59006610440028b67009e00cc0028913122a16644848731035e05a42f783fb00f62cf4a1180a300ba01540be8b5b0e32045c5be8639083a0ecc97e92590a661c0c2ed8eff051e0a343d9834d00fa050c8f0842910ba10ac22e803480f706bc4738f40809f0014019841116ce00140198411039a273448b88e9167a508c02e8b5b022e0f3420e8a0903a100ce20b8187009e00cc20b8411000a2b3403d8a7103da054ca0e89f903c60f345518ac1193e1694542407b882200145668731035a24241fd807b15460a2c20f83e51016203440187b900fe0f04560407f91e2242473894e9150a033406a8ae50a361b3c27e86ed0dd612b406b407b800a23c42088acd284601740be8ac1022e0f341cb8393083a1c0c542910922e609b416891af0c9e46c203cc41b22790176368814700b1015607290bc809f00cc0278055000a10444ba86af018224241fd8083022e0164650805d17aa07b4037d3b7277e51aa02ec0c10356515c3d287ab23e21f7c9d692cb060a062a02cc6d1125e028c0be85bf00f1015601981ad07f649c408b84251212105c20883950726015405a896e80ab1b440a38054809f00cc2088005009e3404002841112ea017429380591212105c20880b50cde0f341e083870c361adc12a816280bb149c002841112ea24241fd81ed0cde2f5402e81ab24e2045a027c731035a00141fd9271022e013c037852700b2242402e83cd078219bc49f8969040e27cc4a6406f8a4e242400281ed00b20174337894d2a5224a202ec5e90d6e111c38581c080b325543688146809f06b41fd9271022e1cc40278005130e242402c8ca92a522f8c10c93b7277e19bc1cb844a80b324241ca8054809f00144c387310b3224242f183fb03da2f8ca948ca901160152019c417030e01640198411000a013c5664059806603041fd86af0106045c0278411000a25dc4ba84251f2619bc385864f1f2a1ca47c8404f8d5e03042f084b307f60b2439887af11721d2439484251f263e4437186dd0c9e1a4c48580588067105c0198186807f16742214033800a00cc4d98033000a2b7c2088005159a02ec62587a91066001447888f3034e19bc572853715ae27841e68a84806700cc01f8005082228a40d688d711b20fec93881170bd219bc3858447072a157201fc005146900ce019803f0176104400283fb0106045c0db804f00ba25dc4ba866f0bd2437438584471a0e481c58f93bf17a90176002841107f602ec0418117036e013c62587a90f3a4e9402e85030a1201ec1e086cf19e5017605d8c4b0f5e22e43d5878f0f521e74419873100e60fec04181170bd2178c20b8411251a044c3a480cd1e1a4d5c10480b5072a025c02a404f817626044bf8cfd035a312c3d291f10cde17a486e870b088e346490392c3277e2f6a01fc00503f602ec20b841107f6178c0418117036e17a40278073007e25dc4ba866f01ce437438584471942341c2ae83350a1204ec037403f80e602ec2b387a90f561e743c793a500ba140c284807b0da232b465a803e80f7242c37592b70ea61adc359896917f1017605d936f022603343b28c6d1939013e4c0897f19fa039c65280b5007f0a2c17640338176105c208800507f6178c6808083035a1cc42b381170f4a47c40198d751aee)) (q (ReplayFast.packedGroup 6 0x34e2028743159a33949d5805d022d018e07380b280b32e1448a8917139a02cc12e80a302fa24bc36880590e3a187435c801b0dd61b9c08b8021079e19443de8703000229641aa80630e8a3da2059c03501660f041e480d301ff0d2c5208d0f035a338c0968aec81a702cc1e0834b170902ce01a814f029a1094010825d07a6034c650894f1966253464e8c972572006c33794f9022e26c43a88893175a167c367858902ea4edc08980f9048e02ca069c0d302a62902069c25d07a6006c4d8875111261b3c2ba8589012e0564510896919e60cdc33780d3280e05d44fc93b702264c1c07f8107063d0566074928314524dfc2b04157a9f22eb20a7c035029a026406d8001029e29046598153866e33ec12e823b0eae05220a7c40512ea25dc337414d84ba27345ad8b3d01da08ec19b8149a22e1d9c4528c9f227a45c418a90088287050c19b8b3516624c445794143936e270c98889be8273270419b8b3282672cd41ff8b30822b253c47e866e81f7240c480866e81db2d6c59e841b16cd035e5b383ff1699033e5ad8b3d16ce13fc5a64099807a000202bcb0316b62d9c9888b4c807b102c0ed4035882600f414e83ef006a3b7c1ae841328e210b435c8874809b2ad40528a5a806b00d4209803d053a0fbc076804d07a500d6209803d053a015ca878034807b00f401a81f114c900f601e8413296a00d201ec03501da00f41e083c924f602645438b1b17264ef460e4099807a035c07d8115019e00d493d83c1177e00d41e483c10826026405240cf806a06ac038927b078204b464c80cf0b32517a096c5e308160c9a08ac0fb01ae00f401a927b13be045404c8034824f4ef450d4115822e2a2493c40fb81ae00f401a927b0782273c58280fb022e49442818b3f02d201c419b80cf022a1e343ce8e5281f705a46378b4e81af104c01a803d07820f2493d8a5b0132029455a4099879217c407685350b361794928925317ea145c05085190131029608b815f2635026607684130bca4944275805b05e500f601a8a6503ee03b404c803d06ce035c08b859b0bca49449298bf50a2e1d3c07d89ef172605a49d687b50f3a029461b40fb81f6268206bcb1b150e11c45c9403d806a29940fb80ed07a617c4209803d022e14d42cd85e524a2035c9f48bf505e6028402dc6e3110100f604c803514ca07dc07683d3082604b401e839907360e2493a83ef17ea0b94050814300e204e40a08f010e8a3c1a01ec12d006a299404c853d03ee03b41e9803d028601c402d81330282060c3cd91e124e5016e12a88a51946094c33d86ed024e003c2fc805a8267104c4408133110a04e636381388287273c9b689de825b00d453280990a7a04b40fb80ed07a6104c4da8a5b154a0cdc0a1839907364c040a44143806a29940fb809914e614f44da8aa5019e0cdc07683d3007a050c6518c9f20163be41378ff882933abc4b981bf0e86413a0a1c0ed0a7a299401a81f707a6026401e8881026622144da841302860cdc5524143925a04e453b807508422ae209ccf3b0e863d0a01ec12d03ee03b420983552a3e4e8429485a10266475417582f30dda0a9401e82aa8267104ca388bf5093e1a1c34585c124ea0d6c1fa412d8a461aec2f384db0dd610cc351861e824f0a846a7411d899e0bca07dca5d14fe2a44540409994ca4b9438e8721006a07dc07683d3082651c4078811f0cdd017e5fc92e480b703ec44093f300b6017c04c40af88420d1a01ac413015e04e40968127006a383c076811d07a504b61e08132806b04e409380af082604cc1e08e0f15da32cc07683d30aa600d467d816b1c1e03b43798aed1892290419b807124c23ca469a835528ca2e1c6964127815e049c5c2812d17de2bb49de811d19c504b620980af170a0f3c0994127815e03b420981391892000409383c1025a2fba09cc0af170904ce0938000825b06ac67d8a331965049e2058ce281f74feca8040d787320e6c1c49275241502ce07f8880815f104c39b85f501da035c0598e0f036a254449883d307121d4497282e10af611a405740b3a69a03ec06b81170b2203b40598c1b17221cac58c40b388aa1cdc20992e50e3216142ba80ed1362035c6ad811728e203c43378427033e00049c781270d021a0c502822b29fa02cc5ed8b6f19d232940de8c00824f1644396889d0ffe048c1f18bbd192e1ec465e412396b62c0c7388b3c81af03b40918e0f12620f4c37980d6824711549a68123079e104ca3880ed01e219bc21392e50d72066407c92751cf6004c17994d7024d048e07683d301f74d3409140ed81f612dca0d85e501da0f441e683c7082601b496a83ef053a04cc4e78a5b16ba2c1459f8e330f6a2fd43ce87851c5d03ee0768b85025a0f441e680e18e6e0382076c0ed07a200341e683c7096e104c21380fb0b361794a0d806d24a207c41f7829d02662fd492985170c2a03dc205810513bd04ce70b812c81c3036407040ed839a0f4400683cd078e12dc209812d01da166c2f2941b00da2fd4928925307de145c30a829d277a073407b840b020a26d2096c41328e24d34078866f0d7204ae11082f2824f167c4a181350ab649d40aa837d1f45048e01080f125ca474ca3887210e3a16f408fc81b292d0476010829d009a3b4a08dc0210001006600c8cd680fb1aec2938c8700f25144a31894300f9) (ReplayFast.packedGroup 6 0x2601a8b668007012400484b724a20f4400683cd078e000c02c8035004e339c79681f1158604fc3008bca8013000c00c802d00120f0461540098032012402c8003006a00240168051080a018c9288f2d03e217942cd8535030200142f889ef07a614a428b8523014213ac17984d5020a51b403086ad05d1018e01680590092006401a8003001210140288181022e057c0a08c69000a1c4482e80c3189d014602883cf078229ea028c00500a2384c5434051811602941e48c2a805b016401a80190092000c00481ad1c2e15945c58935126610140168a7b18d2045c2cd85e507a61664a34813b00f500b61e78e130dd2303a004cc1f0aca30c2001c049000612dc92883d1001a0f341d48059000a00d40368027001206b41fe834922f2107479681f106b229ca004cacf25aa032a001c05900920064035800300120f3c01681170bca166c1e7800513de17fc0f880f1172500b60288a8680130ea41e980c525723072001c06b00b2012400c8e17000605ac03880631232246c0168009022e04ec2cd85e500f7080433740638092000c035841d00b211c408b807125fa1ed43ce87b31012001406d89468007012470b805900d606b4002801900e20f3c4d08a5d080a4bf43d987a71cae510c0318a7f01ee148c001407180920ea4054406b803200d461880350032012402c8e17171a06ac0388181127224dc1d4806b07a501c653e83cf1c263044987811680b3012402c807107a20f1c01a84b724a20f340138b5c80e3012402c84b724a20f4400683cd078e00d403880271e5a07c49888b04804f166c2f2802711c614d400285f11c2e006c449875101f2088c09885d50d4202e4265812b17f101c65b48e170165016600c8059161a159458d40598032012401a8b0f00b22c6c024801911f223ec01a806b80c6046202ccb0b26222bbc70b8b1a8093006402c804900e201ec01a83c719ca06b400683fd027e25ac4b483cd0bc64ef49488bc919f60004035801b0cde10943a8868d044252bc4fc407b98520f041a58c4880e3012400c8b19078e2d6a024c059003200d40248071079a003409f8009027e00f42f193bd00f6343c0008bd50352006c21293b080e305ac1d48c2f03a21014016811700e200040108425032e0582038c9410836312402e8c0a8093016400c8035163212dc1e6800d03022d9c038834902d62e145b3873101ae1c6c29a89170752006c02e80e911261d4407685890d9e45e492c8049084a06a49db81e680b3006402c8066811729e41e48c0e80cf019c1e383d11581016600c803500b2022c25b83cd001a0f4401e88f1159a23cc9888a7100022bb4212801b00ba19bc9df8175276e224c3a886b90b1203e40ef85ce811701641d481d1150a30bc0f58171079e306c0cb92b9022e312407393b72486302c07c841b02c901c69888b0280cf2a141e48c2880b32964026c3d1163100be63489de8033028c02c802f000a17c412e80350bc600641e083c9011602740d68405009a01c4948813b0282045c2cd85e524a2027c6c0871f128616c4033404d8782027420280c3079200140268a730b36494492985170e02026a04ec3c9078203ea045c9b5018603fa00cc0590bc6028c0178005006a006404e8107035a1014061808b00e24a4409d8141022e166c2f2925112e2492c100839b023a0324033c06705e5022e1e780050e6210140d68ac314e64bf404587b305121e9c72b847515c1041e04e8035005e01640518019079e030c567807119ce2f5c2cc816d1de24984684942d022d027601a802f00b2028c00c8a2b018610140d683cf000a00d451189b513be49c400492fd1abe045c09d87b3249620241cd84c6803309741e981f7020e044c2a38e13289a030c08b871100322f2c95c8bbe803314cc2818731080a06b42f18005003242ec2b487090139044e70980c3022e331c9e68bd6820f07dc0028a2b080a384c3888a892175019e371806681ff049c4ef40fb800a03ec79680a5198d03ee0f88acf0197331c9de8bd6814700bc2b280cb04ba001405140f1880a107497e91630f661e9c4048c4b098e042c08082271e96098c80740db898e04ec2eb40cb819600bc70b8005006a03c406d93790cdd03be00284268197097401780a981520f4a059ca4f13862be405981170bca49445fa851716be2c7c5b140b3949e2d449248b4280b3016406583c1079e00bc00280350db22da40598b048197016401780350186032c4e78b69169e296c582816918fe31bc0688117285a2dfa065c3c916d22d3c9e3873107fe2d740ea8b04815300140fb842680b300bc002825d00b2028e21381f7103e018e0029443125e1b4405180970e66051c3c88721023d016602c8035005e02a470b80db01e2032c08a80630cdd032e1e0825d022a03ec11d841b0291016601a802f0152241c06d80588153385c00285f104ba0d2c1e981f70b46151ca878e130b76045c38893e928864bec07780a90e06032a077c1430271032e88d916f02660ffc0b340a996a22be45b08b6316be1c0c05440b3939e2d7452d816d228d018e19b88be80b32414337402f806a016401783c1079203fa017c0590166097401a8063005e026601080cb1a1d00be1e98099084a343c4cd8cfb1332338c98892b917de045c0b8802f1bfd018e02c80b3006a018c01083cf0002109c0fd80ef012e))) (q (q (ReplayFast.packedGroup 6 0x1fea011c2b70045031615b859681870adc0c640c1856e0eba05ac2b7016902f615b855e81730adc0dc40b7856e0d8a059c2b7063502c615b9384815f0adc85140ad856e493a055c2b718d502a615b94da814b0adc50040a3856e02f204fc2b71ac9027615b922081370adc8f54099856e4fe204bc2b71ae5025615b87c881270adc902408d856e47f2045c2b7246d022615b8236810f0adc1194085856e1af203fc2b7056100a61cc839b0ab500361e684b7001a0adc2cb802880a301fc02882d305aa3f9c7f4853f1ef902061b783a1058e4244813853f212d012620a80491d5e0a6415e90450a7e452a028c09505be25ca024c04900a225ca03fceaf05320b5c82d919b0a7e46aa03ecb85027e2bb202ec00323a64d3436282b0802f005c02e4079802e1e5a033c0170f21018600b866e80b7005c042404d802e17ca015c01717f1006600b802a80170f4400b801900b6149c1e780590016167c33786b7102e1bba005c04d002e07d40058019022e0f3c02c805b0a4e06040338c1b0e360f8c34094ad0cdd01360fa800b0099016e0fa800b189100661e7801903ea002c0f981810006061c04981171632019c61d8c3518364ae40608457189230bc2d68c408033005c0f980030126167c0fa800b079e0f2402c806100b64c9c10a81e9047a07442ad81350336054499285bf0b820fe409080ad0032063202dc0170b3e0f3c02c83c903ea002c0f98013011205540a5930700b60742030c59f00060f3c2d381f300060b740c3405ba5ca3122005c3c9079e002a01ec0392985002e01e800b00fd00f6005825d03e6000c01e81868017540c03e83e707d20164005934d054e01e400b805903ea09740f98003030e024c094812111fe037c192805b0dce018492794bf031e190c671820f00f6332a02dc25d0f92016a030c25d00061b9c92794bf00c2338a03cc01703360202005c07d04ba07cc0018187097a08bc0058d73024a1b7c16e40618006061c107877119960ddc251400b83e6000c12e8093045e0fa40fa818723a6021c0c68011015a0494090851b0a4e1b8c0cd81a505ce4c9c9f9855b022e17ac005806100f1021e12e8003045e061c373816f19c632cc158820f015a0cb203ec003016e01f203fc003030e07cc4b7407d83ea000c0c38001005b1034016407b804200149c740799cf239fc6e24007800e04da02fc01700b24b7402f40738006536c008802125ba0aca038c2ff016101b621282dc80d7000c05b4069884a018e00183f680b30164012800512bd016600181870c66082410282070c46082c02c89830912018c1d583750e1e450c88d406384120814103820b130612241d590d1219e0af47cb4061866632ca02cc025000a25a401283c9084a001400180b71e7e23c448a93bd125100a62048000804b000c0c38209040a4e2200fc7c9057d005e04b80170c5a18c40148635085e0094310801f00c2266c001934b0b7a1af48e98d4100b1018611f80610e06045a030c06300c2025ca218c711315018e03080050c6218843868097086218b421784b30a2e000c0c386bd089a1abc8ac91ab057645da030c003030e025c218842f132a15144cd948d042e4d2c48588d913022624281808680b3000c0c380170c420afc26682c280af006409040558b1e05ac0a080730309014615d8f770a7e3ef2024c2d3058e410c29f913e808b1cec7b9403d8f92429201acf851f120b347c0402d8812100c5a14027a40a0e9200ed22105890066072856e801332f45de8421192d000e01a8003001212dc1e383cd001a0f44a0d801d0bc600f400c84d301b2025c03f8d0f15da06b49bb8cfb069205ac3ab9264803300f4a82802d035a071409f859911a22f241a4871b02d61cc4013925900ba0062016cbd5277a2b3200ed41b00ae03645c24009800600240fc80ee80130074624801d006a002404c8003006a002400e802d00920f2457681ed1ec602ac1ec8a170b32338c4cc8d331a5a1c1409f8219011a348434180770a0a0112024c0350006002400e802d009200f40288cfb0e6206b40018aed00aa338c4a48117133601fa02accb300d2338a028c1ed02ea0d8470481710c0a32cc0f28cfb0ac20d2406e4049806a0074687402d8132009e6878ce317de4ef49888aed079233ea00ec0350012000c00e8c2f080a009c08d8c2f0696306c4a0893f18520f4c95c8102804f15940e8401d8006007401093d1003a0f041e78021006a0024000840512ee034c6728bd506f6328200ec34b00360024001802703da0f4ca7f817103ca038c04b802d197a25a467481e90d06045c00e83e2805b000c7048035021a25744af4027803624bc00d803500060f4c01394ff03e632f467487050b2a1a0c03e88930ea233b438c86bf0d9e1cb467993031139009e00d8035001200f400183d329fe07cc4d888930ea2009c0d680190e621afc03e86cf02ae01a45de8ccf19aa14ec66d402799fa33145ea8ca10d061c14210823b226224440574019883a05ea004c003003200849e88b8500320f0401a81d10042002400080030e621d0c48b8b5b160606bc013805500ba1b445be811700f22ddc0e392fc804f2c0c5ad8b3d024620143ff87b9113a53a482f80cd01aa2dbc2308b7c80332e1440f8b85006a0f240268003003238246ff85c10ba206c450184e9019d006601a83c900ad) (ReplayFast.packedGroup 6 0xae001840d080600aa00fc3e70161006600c801e800f00841f3808d000d00ae00e8b668033006412e828104e600bc0168f69236e44dc8da802b236100be835906520c23c1c820847d021601c2016c377230e462488f91851e9200ae17f8042803345dc826837722bd005e14080ac80270e7400c822300a601ac00180230e22005c21285510a6a251496e805905ba195c016823d07624c3437a896f07d2013401480130bee4e6c06f8041001200141fd8b8515da290405d82931f0a04444284013884a000c004800501e600ac0098717189100ae2128005005609e4071402b800a0cc436f8073148100a6001945d0a4e0104092812f0156025c1df86ed050a0f4a00cc39d128a1c440a8802b0ca21c3c4888155119601640cc806b00060f442508029054e006402d81730dc634da015c06b073a1c440aa80590336066402b818f0a6a4c4c0708003002e008c1e483d127e200a415380190056162c81a80651102092c4f7402b9a764f82014c213043e01a2012d1d311261a6c0154007800e02ca00fc4851ef9004e0028a40801f00a40078035084a000c01d800d003d003e01c8029006a003c00980210076196c01781f9004a019c5c240398052003c0018021005e07e4019402f800600742b18b77017e2732009c035004200ec32d80130005003e0018049001e004e34d8084801f00a4212800f001a013a007c04f009200d40018095010e00e40668021001e004c1e0805500be012c12c8cfb065600ba02fc0d300ee3f1a02ac0670c5e0212027c029006a011a024c0350052196c023c425007500d600e8029084a00d434f8080806b1a7c00180850002195c3a184a8805300a434f8003010a195c327865b006a002406383e70b9a00f4167907b0e5241fa01ecf951f020dd47c3403580521a7c00180850cb600d2014c0830006018c32d800d011602540498047019e00a4027805e8053000c01c808300c6023c00680950782196c045800f04b2033c049820500aa00f40258049000200a403c807e811f000c04182c10106000c066801387de196c045801300060e241b283c70129022e0018089079a021a041c0030042018c04a809b0102008c25b83c7002612bc315869d0b820d9404740558d36000c02a806281030154001407f970a1004687407785a60aec7dd405f8102045a023c65b008e021a00ec01500060014025801d006e0b6c34f809e803b0054001804b000a007416d84a90d3e1ca402f8fa4803b000c002801d022e4c0425b80af00a21a7c02ac65b01090076001859b0bca03141e6801c80970054002803b057e196c01b80490bca2fd417440498076000c08b9301096e02bc024403780060e6c06780c5096d007e00f803a805f0ea43ab40278192000a00ec027003900b604f8002802b000c2f3926d006e00b400a8523139e029c025840d005d00de01680150bce231ca8789b4805b012c28e802d01fa148c25585e724a217ec243857301d500b601b80150bce148c2fd85a30006029c20680bb005a020c539402d8a46179c2fd85a3005a000c01b801500aa06ac1d180d10f4a47c496181cf02da2b0a01bc0150bce148c92885fb0a3a045c2d18533005a00dc02a809114b500de57f8afb148600dc57b405580aa00542f38cf52a1e00b202ac0150bce148c5bf85e30356000ca878bf5014e103457380551a3500b61e383c1005900562919251002901d635b8060805b01d403f8b0b1496000c2f38523000a49442fd851d169e1c4408b8575168a231c972870300ee02840168f5680ff179c9368523014e01d4001807f0bce001429e815f1ab615948ee8bf5027a1024045814514b5022e81b8f01041e1dca03ac0030bce148c00288c717ea49440af8711022e01d420393ae80eb0284206808b0282269453c8aab0e0601d47ab408b8e06417203fc523128601fc2bc84d880ff250c04a84d880e7036c0398f6b021e3fba039c1092a4100d6039803505a61c9a039c03521360b64838405f8c9e0212021c86f0fa22194334863f0329008e05283c7011610940118021050201cc05480430022001432f930d25ba031c02f83f900fe028c19286e681470484071407d8012001403e4073884a01ca047c3f9018d01ce03980210ec2028a039c021004602a40218609019a517406386f70cbe48c438a8011014a017c03983f9000a030c14086ed064a038a039c02101be15c400e84b6804702a40218011001e008404e80a50b8217442e98073121e182437a80cd09ae501436f85270a22008c047800504e60cac07a80e384962902047c005011e031a011c02100461c42039c0e307d201ca071c4252149030613f80c081c3153c38840318062362481840df89a2477a06ed079215a0dd486540dba1423e3c0808ff481b3379c6dc83731be502de01083e7016d03566f38def059e35e2004c021000a002406c80d51566383c03540d58302002406c8021000a338c01080e100d50026002802119c601ac0e680050042000c22a91d325ca4d345a68cbd0d7e1b3c38c8009192e06ac0b68cdb01aa075c3d987b509da1e9c4018ccf074639c450c8d3f1835036601080051779035e0158892801b003400140d3a2c63f5415e9148819f0adc3ad40cd856e085200fc2b7003d00f615b803c804f0adc013401d856e0072001c003030d00e615b803881970adc44740c9856e)) (q (ReplayFast.packedGroup 4 0x8404a8007013500160018425000a4292004c425000600144b74007801e420425b4005800600440108009084a002c04c80050786007c388807b0b9a01bc01e4005802200840058099084a0354008800f0bd214d4010800b0132109400d890f0d3e0024002800706ae037c05c8013026a481c2ba88930b9a00f406e810f00522902005c4250022006c00583d1078e12dc05b80250032005a012c011001e008401190812971006e1f5806a8033036400440178d3e003c2f4928f002e14d4212890f001200141ab85570aee16340f08b8517de4ee457640178042016400d80d680171094008802100b2002404a806b07ce0fac0058017004a195c0184017800a3122005c01100420254212800f00b21adc0308009041e41c4004820f000a0ce4520800b00fa4092008c06b0022008c036401180da000c01080050182005c21280390dce025c008800b260e4b940714011807210940108003002e030404e83e70012001401680110112535400c8121096e009c01f80451eb601f2016c4250042000c00b80c1005a02d401a402d807210940108003002e030404e84b70ab615742ce85e9005a04840174039884a008400180170182032c1e88223006a1b9c04b8120806b000c017824b012e1b9a017c00500ba2902016c6ef000a03f429886670495) (q (ReplayFast.packedGroup 2 0x33c0068009000a00040018093015e0044009855d022d00560058002801b00dc0018015001e001404980bd022e02bc009400187120002005c00b17090016002800c802700140284011800a49d2000c00500060004204840d16990026002800880170014019400980560002003c2db000b002400280030046) (ReplayFast.packedGroup 1 0x1801d000a08240008007001e01d400540058002011c0318001801a0814000865b00c20052000c0050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32969 : (runProg 6 (evenMask 217) (s32969,get4 s32969 0) p32969).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2192 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2194 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 15] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 30] [40] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 57] [40] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6263 := (m.poolC false [15, 30] [46] 0 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6647 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6665 := (m.poolC false [39, 57] [40] 0 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6704 := (m.poolC false [54, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h60 h62 h64 h70 h78 h88 h92 h95 h96 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u62 (R u60 Z3265 60) 62) 64)
  have u48 := (R u64 (R u62 (R u60 Z3276 60) 62) 64)
  have good : Claims4 f s32969 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3574,Z7086,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4808 u48 48),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1527,(R Z5322 u48 48),Z1527,Z1527⟩,⟨(R Z2485 u128 128),(R Z6266 u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z172,Z3800,(R (R Z7308 u16 16) u88 88),Z172⟩,⟨(R u92 Z1030 92),Z4945,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1858,(R Z5487 u63 63),Z1858,Z1858⟩,⟨Z2628,(R Z6488 u88 88),Z2628,Z2628⟩⟩,⟨⟨Z356,(R Z4142 u78 78),Z7456,Z356⟩,⟨Z1154,(R Z5067 u78 78),Z1154,Z1154⟩,⟨Z2048,(R Z5727 u48 48),Z2048,Z2048⟩,⟨Z2946,Z6755,Z2946,Z2946⟩⟩,⟨⟨Z565,(R Z4604 u48 48),Z7703,Z565⟩,⟨(R Z1329 u28 28),(R (R Z5178 u48 48) u78 78),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u107 Z2236 107),(R (R Z6056 u70 70) u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3376,(R (R Z6917 u16 16) u70 70),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3632,(R Z7150 u95 95),(R u65 Z28 65)⟩,⟨Z922,(R Z4844 u48 48),Z922,Z922⟩,⟨Z1589,Z5354,Z1589,Z1589⟩,⟨(R u113 Z2509 113),Z6322,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z192,Z3860,(R (R Z7337 u16 16) u88 88),Z192⟩,⟨Z1072,Z4973,Z1072,Z1072⟩,⟨Z1887,(R Z5537 u48 48),Z1887,Z1887⟩,⟨(R u113 Z2718 113),Z6582,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z4220,Z7520,(R (R Z400 u70 70) u88 88)⟩,⟨Z1186,(R Z5090 u78 78),Z1186,Z1186⟩,⟨Z2088,(R (R Z5810 u48 48) u63 63),Z2088,Z2088⟩,⟨(R u107 Z3042 107),Z6786,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z609,Z4735,Z7783,Z609⟩,⟨Z1351,Z5216,Z1351,Z1351⟩,⟨(R u107 Z2273 107),Z6134,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3437,(R (R Z6938 u70 70) u95 95),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3680,Z7211,(R u65 Z63 65)⟩,⟨Z958,(R (R Z4897 u48 48) u63 63),Z958,Z958⟩,⟨Z1769,(R Z5398 u48 48),Z1769,Z1769⟩,⟨(R u49 Z2526 49),(R Z6372 u95 95),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z267,(R Z3980 u78 78),(R (R Z7372 u16 16) u95 95),Z267⟩,⟨Z1100,(R Z4997 u48 48),Z1100,Z1100⟩,⟨Z1964,Z5601,Z1964,Z1964⟩,⟨(R (R Z2809 u56 56) u63 63),Z6630,(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨Z472,(R Z4296 u48 48),(R Z7574 u88 88),Z472⟩,⟨(R (R Z1225 u32 32) u56 56),(R Z5115 u78 78),(R (R Z1225 u32 32) u56 56),(R (R Z1225 u32 32) u56 56)⟩,⟨Z2176,(R Z5968 u16 16),Z2176,Z2176⟩,⟨(R u64 (R u62 Z3169 62) 64),(R Z6824 u88 88),(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4756 u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u96 (R u92 Z1440 92) 96),Z5247,(R u96 (R u92 Z1440 92) 96),(R u96 (R u92 Z1440 92) 96)⟩,⟨(R u109 Z2317 109),Z6180,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3491,(R Z6969 u70 70),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3722,(R Z7268 u95 95),(R u65 Z125 65)⟩,⟨Z992,Z4923,Z992,Z992⟩,⟨(R u107 Z1815 107),(R Z5442 u63 63),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2558 113),(R Z6420 u95 95),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z334,Z4054,(R Z7415 u95 95),Z334⟩,⟨Z1119,(R Z5035 u63 63),Z1119,Z1119⟩,⟨Z1996,(R Z5642 u63 63),Z1996,Z1996⟩,⟨(R u120 Z2872 120),Z6702,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z509,(R Z4451 u48 48),(R Z7641 u88 88),Z509⟩,⟨Z1301,(R Z5140 u78 78),Z1301,Z1301⟩,⟨(R u43 Z2214 43),Z6002,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3322,Z6869,Z3322,Z3322⟩⟩,⟨⟨(R Z773 u95 95),Z4784,(R Z773 u95 95),(R Z773 u95 95)⟩,⟨Z1488,Z5286,Z1488,Z1488⟩,⟨(R u45 Z2338 45),Z6227,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3540,(R Z7007 u70 70),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3591,(R (R Z7110 u88 88) u95 95),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4820,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u62 Z1537 62),Z5332,(R u62 Z1537 62),(R u62 Z1537 62)⟩,⟨(R u49 Z2492 49),(R Z6280 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z178,Z3816,(R Z7318 u16 16),Z178⟩,⟨Z1042,Z4952,Z1042,Z1042⟩,⟨Z1866,(R Z5494 u48 48),Z1866,Z1866⟩,⟨(R u120 Z2661 120),Z6506,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z363,(R Z4156 u78 78),(R Z7466 u95 95),Z363⟩,⟨Z1158,(R Z5074 u78 78),Z1158,Z1158⟩,⟨Z2056,(R Z5737 u63 63),Z2056,Z2056⟩,⟨(R u62 Z2965 62),Z6762,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R Z589 u28 28),(R Z4632 u48 48),Z7723,(R Z589 u28 28)⟩,⟨(R u92 Z1335 92),Z5195,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u107 Z2240 107),(R Z6084 u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3392,(R (R Z6923 u16 16) u70 70),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3639,(R (R Z7176 u16 16) u88 88),(R u65 Z32 65)⟩,⟨Z927,(R Z4854 u48 48),Z927,Z927⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5358 u48 48),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2513 113),Z6334,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3864,(R (R Z7341 u16 16) u88 88),(R u1 Z200 1)⟩,⟨Z1083,Z4980,Z1083,Z1083⟩,⟨Z1913,(R Z5561 u48 48),Z1913,Z1913⟩,⟨(R u113 Z2726 113),Z6590,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R Z4234 u48 48),Z7534,(R (R Z405 u70 70) u88 88)⟩,⟨(R (R Z1195 u88 88) u95 95),(R Z5095 u78 78),(R (R Z1195 u88 88) u95 95),(R (R Z1195 u88 88) u95 95)⟩,⟨(R u120 Z2092 120),(R Z5823 u48 48),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u64 (R u60 Z3063 60) 64),(R Z6794 u88 88),(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨Z618,Z4740,Z7789,Z618⟩,⟨Z1360,Z5227,Z1360,Z1360⟩,⟨(R u45 Z2297 45),Z6150,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3454,(R Z6943 u70 70),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3686,(R Z7229 u88 88),(R u65 Z70 65)⟩,⟨Z967,(R Z4907 u78 78),Z967,Z967⟩,⟨Z1775,(R (R Z5411 u48 48) u63 63),Z1775,Z1775⟩,⟨(R u49 Z2530 49),Z6384,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z272,Z4004,(R Z7381 u16 16),Z272⟩,⟨Z1104,Z5005,Z1104,Z1104⟩,⟨Z1969,Z5617,Z1969,Z1969⟩,⟨(R u120 Z2818 120),Z6642,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z478,(R Z4350 u48 48),(R Z7597 u95 95),Z478⟩,⟨Z1255,(R Z5120 u78 78),Z1255,Z1255⟩,⟨Z2192,Z5976,Z2192,Z2192⟩,⟨(R u62 Z3183 62),Z6835,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z696,(R Z4761 u78 78),Z696,Z696⟩,⟨(R u96 (R u92 Z1445 92) 96),(R Z5253 u48 48),(R u96 (R u92 Z1445 92) 96),(R u96 (R u92 Z1445 92) 96)⟩,⟨(R u109 Z2322 109),Z6190,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3498,(R (R Z6975 u70 70) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3737,Z7281,(R u65 Z130 65)⟩,⟨Z999,Z4928,Z999,Z999⟩,⟨(R u107 Z1828 107),(R Z5449 u48 48),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2579 49),Z6432,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z341,Z4088,(R (R Z7426 u88 88) u95 95),Z341⟩,⟨Z1139,(R Z5042 u48 48),Z1139,Z1139⟩,⟨Z2020,(R Z5675 u48 48),Z2020,Z2020⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z6717 u70 70),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4494 u48 48),(R Z7655 u88 88),(R u43 Z519 43)⟩,⟨Z1306,(R (R Z5147 u63 63) u78 78),Z1306,Z1306⟩,⟨(R u43 Z2223 43),Z6012,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3327,Z6879,Z3327,Z3327⟩⟩,⟨⟨Z808,Z4791,Z808,Z808⟩,⟨Z1500,(R Z5297 u63 63),Z1500,Z1500⟩,⟨(R u109 Z2360 109),(R Z6238 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3550,(R Z7032 u70 70),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3598,Z7138,(R u65 Z20 65)⟩,⟨Z898,Z4829,Z898,Z898⟩,⟨(R u96 Z1546 96),Z5341,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u49 Z2497 49),Z6298,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z184,Z3821,(R Z7325 u16 16),Z184⟩,⟨Z1057,Z4958,Z1057,Z1057⟩,⟨Z1876,Z5513,Z1876,Z1876⟩,⟨(R Z2678 u124 124),Z6522,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z372,(R Z4168 u78 78),Z7492,Z372⟩,⟨Z1162,(R Z5079 u78 78),Z1162,Z1162⟩,⟨(R u120 Z2078 120),Z5790,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R (R Z2995 u124 124) u126 126),(R (R Z6771 u16 16) u95 95),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z596,(R Z4672 u63 63),(R Z7772 u95 95),Z596⟩,⟨Z1342,(R Z5203 u48 48),Z1342,Z1342⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6110,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨Z3412,(R (R Z6927 u16 16) u70 70),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3653,(R Z7186 u16 16),(R u1 Z38 1)⟩,⟨Z931,(R Z4875 u63 63),Z931,Z931⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5372 u63 63),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2518 113),Z6350,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3874,(R Z7351 u16 16),(R u65 Z237 65)⟩,⟨Z1091,Z4985,Z1091,Z1091⟩,⟨Z1939,(R Z5576 u63 63),Z1939,Z1939⟩,⟨(R Z2757 u56 56),(R Z6610 u95 95),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u65 Z437 65),Z4264,(R Z7541 u95 95),(R u65 Z437 65)⟩,⟨(R (R Z1199 u88 88) u95 95),(R Z5102 u78 78),(R (R Z1199 u88 88) u95 95),(R (R Z1199 u88 88) u95 95)⟩,⟨Z2097,(R Z5842 u63 63),Z2097,Z2097⟩,⟨(R u62 (R u45 Z3115 45) 62),Z6801,(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨(R u109 Z657 109),Z4745,(R Z7813 u95 95),(R u109 Z657 109)⟩,⟨(R Z1383 u28 28),Z5235,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2308 45),Z6160,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3460,(R (R Z6951 u70 70) u95 95),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3708,Z7239,(R u1 Z91 1)⟩,⟨Z981,(R Z4912 u78 78),Z981,Z981⟩,⟨Z1780,Z5424,Z1780,Z1780⟩,⟨(R u113 Z2550 113),Z6394,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z309,Z4024,(R Z7399 u88 88),Z309⟩,⟨Z1108,Z5021,Z1108,Z1108⟩,⟨Z1983,Z5625,Z1983,Z1983⟩,⟨(R u120 Z2822 120),Z6658,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z489,(R Z4420 u63 63),Z7601,Z489⟩,⟨Z1276,(R Z5127 u78 78),Z1276,Z1276⟩,⟨Z2200,(R Z5984 u88 88),Z2200,Z2200⟩,⟨(R (R Z3261 u95 95) u128 128),Z6851,(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨(R Z747 u16 16),Z4768,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u96 (R u92 Z1456 92) 96),Z5261,(R u96 (R u92 Z1456 92) 96),(R u96 (R u92 Z1456 92) 96)⟩,⟨(R u109 Z2326 109),(R Z6204 u95 95),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3506,(R Z6983 u70 70),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z158,Z3765,(R (R Z7295 u16 16) u88 88),Z158⟩,⟨Z1008,(R Z4932 u48 48),Z1008,Z1008⟩,⟨Z1841,(R Z5459 u48 48),Z1841,Z1841⟩,⟨(R u113 Z2604 113),(R Z6452 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z347,(R Z4102 u48 48),(R Z7432 u88 88),Z347⟩,⟨(R (R Z1145 u70 70) u88 88),(R Z5058 u78 78),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z2026,Z5687,Z2026,Z2026⟩,⟨Z2893,(R Z6724 u70 70),Z2893,Z2893⟩⟩,⟨⟨(R u107 Z545 107),Z4528,(R (R Z7664 u88 88) u95 95),(R u107 Z545 107)⟩,⟨Z1314,(R (R Z5164 u63 63) u78 78),Z1314,Z1314⟩,⟨(R u107 Z2227 107),Z6022,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3339,(R Z6899 u70 70),Z3339,Z3339⟩⟩,⟨⟨(R u96 Z813 96),Z4799,(R u96 Z813 96),(R u96 Z813 96)⟩,⟨(R Z1514 u95 95),Z5313,(R Z1514 u95 95),(R Z1514 u95 95)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6250 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3557,(R Z7059 u16 16),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3606,Z7142,(R u65 Z24 65)⟩,⟨Z907,(R Z4833 u48 48),Z907,Z907⟩,⟨(R (R Z1570 u78 78) u126 126),Z5346,(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨(R u49 Z2505 49),Z6314,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z188,Z3830,(R (R Z7332 u16 16) u88 88),Z188⟩,⟨Z1067,(R Z4965 u63 63),Z1067,Z1067⟩,⟨Z1882,(R Z5520 u63 63),Z1882,Z1882⟩,⟨(R u49 Z2694 49),(R Z6572 u95 95),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z384,Z4190,(R Z7507 u88 88),Z384⟩,⟨Z1166,(R (R Z5083 u48 48) u78 78),Z1166,Z1166⟩,⟨Z2084,(R Z5797 u48 48),Z2084,Z2084⟩,⟨Z2999,(R Z6777 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R u92 Z603 92),(R (R Z4706 u48 48) u63 63),Z7777,(R u92 Z603 92)⟩,⟨(R u92 Z1347 92),Z5211,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u60 (R u43 Z2252 43) 60),Z6118,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨Z3432,(R Z6933 u70 70),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3671,Z7197,(R u1 Z42 1)⟩,⟨Z936,Z4883,Z936,Z936⟩,⟨Z1754,Z5391,Z1754,Z1754⟩,⟨Z2522,Z6360,Z2522,Z2522⟩⟩,⟨⟨Z258,Z3879,(R Z7366 u16 16),Z258⟩,⟨Z1096,Z4993,Z1096,Z1096⟩,⟨Z1955,Z5591,Z1955,Z1955⟩,⟨(R u120 Z2773 120),(R Z6618 u95 95),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z455,Z4272,(R Z7567 u88 88),Z455⟩,⟨Z1213,(R Z5108 u78 78),Z1213,Z1213⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5958,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u109 Z3150 109),Z6812,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4752 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u92 Z1390 92),Z5240,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u109 Z2313 109),(R Z6172 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3465,(R Z6962 u70 70),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3715,Z7260,(R u65 Z115 65)⟩,⟨Z986,(R (R Z4916 u48 48) u78 78),Z986,Z986⟩,⟨(R u43 Z1789 43),Z5434,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2554 113),Z6406,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z328,(R Z4032 u48 48),Z7407,Z328⟩,⟨Z1112,(R Z5028 u63 63),Z1112,Z1112⟩,⟨(R Z1992 u70 70),Z5632,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2833,Z6682,Z2833,Z2833⟩⟩,⟨⟨Z505,Z4446,Z7628,Z505⟩,⟨Z1281,(R Z5132 u78 78),Z1281,Z1281⟩,⟨Z2204,Z5996,Z2204,Z2204⟩,⟨Z3318,(R Z6857 u95 95),Z3318,Z3318⟩⟩,⟨⟨Z751,Z4773,Z751,Z751⟩,⟨Z1468,Z5279,Z1468,Z1468⟩,⟨(R u45 Z2334 45),Z6218,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3522,(R Z7003 u70 70),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z162,Z3793,(R Z7301 u16 16),Z162⟩,⟨(R u92 Z1023 92),Z4939,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1849,(R Z5476 u48 48),Z1849,Z1849⟩,⟨(R u113 Z2614 113),(R Z6466 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z351,(R Z4126 u78 78),Z7442,Z351⟩,⟨Z1150,(R Z5062 u78 78),Z1150,Z1150⟩,⟨Z2043,(R Z5697 u63 63),Z2043,Z2043⟩,⟨(R u113 Z2928 113),(R Z6736 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4552 u63 63),(R Z7697 u95 95),(R u107 Z556 107)⟩,⟨Z1324,(R (R Z5171 u63 63) u78 78),Z1324,Z1324⟩,⟨(R u107 Z2232 107),(R (R Z6040 u16 16) u70 70),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3359,(R (R Z6905 u70 70) u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u96 Z823 96),Z4804,(R u96 Z823 96),(R u96 Z823 96)⟩,⟨(R Z1518 u95 95),Z5318,(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨Z2479,(R Z6259 u16 16),Z2479,Z2479⟩,⟨Z3566,(R Z7070 u88 88),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,(R Z7087 u95 95),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4812 u63 63),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u62 Z1528 62),(R Z5326 u63 63),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R Z2486 u128 128),(R Z6269 u16 16),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z173,Z3810,(R Z7311 u16 16),Z173⟩,⟨Z1031,Z4946,Z1031,Z1031⟩,⟨Z1859,Z5488,Z1859,Z1859⟩,⟨(R u60 Z2648 60),Z6498,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z357,(R Z4144 u78 78),Z7457,Z357⟩,⟨Z1155,(R (R Z5068 u48 48) u78 78),Z1155,Z1155⟩,⟨Z2049,(R Z5731 u63 63),Z2049,Z2049⟩,⟨(R u62 (R u60 Z2958 60) 62),(R Z6756 u95 95),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4624,(R Z7705 u95 95),(R (R Z586 u16 16) u28 28)⟩,⟨(R Z1330 u28 28),(R (R Z5182 u63 63) u78 78),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u107 Z2237 107),(R Z6066 u70 70),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3378,(R (R Z6919 u16 16) u70 70),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3633,Z7161,(R u65 Z29 65)⟩,⟨Z923,(R Z4848 u63 63),Z923,Z923⟩,⟨(R (R Z1594 u32 32) u63 63),Z5355,(R (R Z1594 u32 32) u63 63),(R (R Z1594 u32 32) u63 63)⟩,⟨(R u113 Z2510 113),Z6326,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z193,Z3861,(R (R Z7338 u16 16) u88 88),Z193⟩,⟨Z1076,(R Z4974 u48 48),Z1076,Z1076⟩,⟨Z1888,(R Z5541 u63 63),Z1888,Z1888⟩,⟨(R u113 Z2719 113),Z6584,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z4224,(R Z7531 u95 95),(R (R Z402 u70 70) u88 88)⟩,⟨Z1187,(R Z5091 u78 78),Z1187,Z1187⟩,⟨(R u120 Z2089 120),Z5817,(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u107 Z3044 107),Z6787,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u92 Z610 92),Z4736,Z7784,(R u92 Z610 92)⟩,⟨Z1352,(R Z5217 u48 48),Z1352,Z1352⟩,⟨(R u107 Z2275 107),Z6136,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3439,(R Z6939 u70 70),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3682,(R Z7215 u88 88),(R u65 Z64 65)⟩,⟨Z959,(R Z4904 u78 78),Z959,Z959⟩,⟨Z1771,(R Z5402 u63 63),Z1771,Z1771⟩,⟨(R u49 Z2527 49),Z6374,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z268,Z3984,(R (R Z7373 u16 16) u95 95),Z268⟩,⟨Z1101,(R Z5001 u63 63),Z1101,Z1101⟩,⟨Z1965,Z5602,Z1965,Z1965⟩,⟨(R Z2810 u56 56),Z6634,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z474,Z4337,(R Z7576 u88 88),Z474⟩,⟨(R (R Z1226 u32 32) u56 56),(R Z5116 u78 78),(R (R Z1226 u32 32) u56 56),(R (R Z1226 u32 32) u56 56)⟩,⟨Z2177,Z5970,Z2177,Z2177⟩,⟨(R u64 (R u62 Z3171 62) 64),(R Z6827 u88 88),(R u64 (R u62 Z3171 62) 64),(R u64 (R u62 Z3171 62) 64)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4757 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u92 Z1441 92),Z5250,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u109 Z2319 109),Z6182,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3493,(R (R Z6971 u70 70) u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3724,(R Z7270 u95 95),(R u65 Z126 65)⟩,⟨Z993,Z4924,Z993,Z993⟩,⟨(R u107 Z1818 107),Z5446,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2574,Z6422,Z2574,Z2574⟩⟩,⟨⟨Z335,Z4056,Z7419,Z335⟩,⟨Z1126,Z5036,Z1126,Z1126⟩,⟨Z2006,(R (R Z5646 u48 48) u63 63),Z2006,Z2006⟩,⟨(R u120 Z2878 120),Z6704,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4452 u48 48),(R (R Z7652 u88 88) u95 95),(R Z510 u78 78)⟩,⟨Z1302,(R Z5141 u78 78),Z1302,Z1302⟩,⟨(R u43 Z2216 43),Z6006,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3324,Z6870,Z3324,Z3324⟩⟩,⟨⟨(R Z774 u95 95),Z4786,(R Z774 u95 95),(R Z774 u95 95)⟩,⟨Z1489,(R Z5287 u48 48),Z1489,Z1489⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6228,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3545,(R (R Z7010 u70 70) u95 95),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3593,(R Z7113 u88 88),(R u1 Z14 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4821 u48 48),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u62 Z1538 62),(R Z5335 u48 48),(R u62 Z1538 62),(R u62 Z1538 62)⟩,⟨(R u49 Z2493 49),(R Z6285 u16 16),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z179,Z3817,(R (R Z7320 u16 16) u88 88),Z179⟩,⟨Z1044,Z4954,Z1044,Z1044⟩,⟨Z1870,(R Z5498 u63 63),Z1870,Z1870⟩,⟨(R u120 Z2666 120),Z6510,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z365,(R Z4160 u78 78),Z7484,Z365⟩,⟨Z1159,(R Z5075 u78 78),Z1159,Z1159⟩,⟨Z2062,(R Z5738 u48 48),Z2062,Z2062⟩,⟨Z2992,(R Z6766 u16 16),Z2992,Z2992⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4648 u63 63),(R Z7769 u95 95),(R (R Z590 u16 16) u28 28)⟩,⟨(R u92 Z1336 92),Z5196,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u107 Z2241 107),(R Z6088 u70 70),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3393,(R (R (R Z6924 u16 16) u70 70) u95 95),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,(R Z7177 u16 16),(R u65 Z34 65)⟩,⟨Z928,(R Z4858 u63 63),Z928,Z928⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5362 u63 63),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2515 113),Z6338,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3866,(R (R Z7345 u16 16) u95 95),(R u1 Z206 1)⟩,⟨Z1088,Z4982,Z1088,Z1088⟩,⟨(R u109 Z1918 109),Z5566,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2734,Z6592,Z2734,Z2734⟩⟩,⟨⟨Z406,(R Z4236 u48 48),Z7535,Z406⟩,⟨(R (R Z1196 u88 88) u95 95),(R Z5096 u78 78),(R (R Z1196 u88 88) u95 95),(R (R Z1196 u88 88) u95 95)⟩,⟨Z2093,(R Z5827 u63 63),Z2093,Z2093⟩,⟨(R u64 (R u60 Z3069 60) 64),Z6797,(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨(R u45 Z622 45),Z4742,Z7792,(R u45 Z622 45)⟩,⟨Z1371,Z5229,Z1371,Z1371⟩,⟨(R u45 Z2301 45),Z6152,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3455,(R Z6944 u70 70),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3688,(R (R Z7230 u88 88) u95 95),(R u65 Z71 65)⟩,⟨Z968,(R Z4908 u78 78),Z968,Z968⟩,⟨Z1777,Z5420,Z1777,Z1777⟩,⟨(R u49 Z2531 49),Z6386,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z273,Z4008,(R Z7386 u16 16),Z273⟩,⟨Z1105,Z5006,Z1105,Z1105⟩,⟨Z1972,Z5618,Z1972,Z1972⟩,⟨(R u120 Z2819 120),Z6646,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z480,(R Z4352 u48 48),Z7598,Z480⟩,⟨Z1261,(R Z5121 u78 78),Z1261,Z1261⟩,⟨Z2194,Z5978,Z2194,Z2194⟩,⟨Z3248,(R Z6848 u95 95),Z3248,Z3248⟩⟩,⟨⟨(R Z697 u16 16),(R Z4762 u78 78),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u92 Z1447 92),(R Z5257 u63 63),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u109 Z2323 109),Z6198,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3500,(R (R Z6977 u70 70) u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z141,Z3739,Z7283,Z141⟩,⟨Z1001,Z4929,Z1001,Z1001⟩,⟨Z1833,(R Z5453 u63 63),Z1833,Z1833⟩,⟨(R u49 Z2588 49),Z6434,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z343,Z4092,(R Z7429 u88 88),Z343⟩,⟨(R (R Z1142 u70 70) u88 88),(R Z5046 u63 63),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z2021,Z5681,Z2021,Z2021⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R Z6719 u70 70) u88 88),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4496 u48 48),(R Z7656 u88 88),(R u43 Z522 43)⟩,⟨Z1307,(R Z5157 u78 78),Z1307,Z1307⟩,⟨(R u43 Z2224 43),Z6014,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3328,(R (R Z6885 u16 16) u70 70),Z3328,Z3328⟩⟩,⟨⟨(R u96 Z809 96),Z4793,(R u96 Z809 96),(R u96 Z809 96)⟩,⟨Z1501,(R Z5298 u48 48),Z1501,Z1501⟩,⟨(R (R Z2381 u78 78) u126 126),(R Z6240 u16 16),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,⟨Z3551,Z7044,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3601,Z7139,(R u65 Z21 65)⟩,⟨Z904,Z4830,Z904,Z904⟩,⟨(R u96 Z1547 96),Z5343,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u49 Z2499 49),(R Z6304 u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z185,Z3822,(R Z7326 u16 16),Z185⟩,⟨Z1063,Z4959,Z1063,Z1063⟩,⟨Z1877,Z5514,Z1877,Z1877⟩,⟨Z2681,Z6526,Z2681,Z2681⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4169 u48 48) u78 78),(R Z7501 u88 88),(R Z375 u16 16)⟩,⟨Z1163,(R Z5080 u78 78),Z1163,Z1163⟩,⟨Z2080,(R Z5791 u48 48),Z2080,Z2080⟩,⟨(R Z2996 u124 124),(R Z6772 u16 16),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u92 Z597 92),(R Z4674 u48 48),(R Z7773 u95 95),(R u92 Z597 92)⟩,⟨(R u92 Z1344 92),(R Z5207 u63 63),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u43 Z2246 43),Z6112,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3415,(R (R Z6928 u16 16) u70 70),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3654,(R Z7190 u88 88),(R u1 Z39 1)⟩,⟨Z932,Z4877,Z932,Z932⟩,⟨Z1731,Z5384,Z1731,Z1731⟩,⟨(R u113 Z2519 113),Z6352,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3875,(R Z7363 u16 16),(R u65 Z239 65)⟩,⟨Z1093,(R Z4986 u48 48),Z1093,Z1093⟩,⟨Z1943,(R (R Z5580 u48 48) u63 63),Z1943,Z1943⟩,⟨(R u120 Z2763 120),(R Z6612 u95 95),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4266,(R Z7542 u95 95),(R u65 Z440 65)⟩,⟨Z1202,(R Z5103 u78 78),Z1202,Z1202⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5846 u48 48) u63 63),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u109 Z3143 109),(R Z6806 u88 88),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4746 u48 48),Z7821,(R u109 Z659 109)⟩,⟨(R Z1385 u28 28),Z5236,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2310 45),Z6161,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3462,(R Z6954 u70 70),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3710,Z7246,(R u1 Z100 1)⟩,⟨Z983,(R Z4913 u78 78),Z983,Z983⟩,⟨Z1781,Z5425,Z1781,Z1781⟩,⟨(R u113 Z2551 113),Z6396,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z310,Z4026,Z7402,Z310⟩,⟨Z1109,Z5022,Z1109,Z1109⟩,⟨Z1986,Z5626,Z1986,Z1986⟩,⟨(R u120 Z2823 120),Z6665,(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨Z495,Z4436,Z7602,Z495⟩,⟨Z1278,(R Z5129 u78 78),Z1278,Z1278⟩,⟨Z2201,Z5986,Z2201,Z2201⟩,⟨(R (R Z3262 u95 95) u128 128),Z6852,(R (R Z3262 u95 95) u128 128),(R (R Z3262 u95 95) u128 128)⟩⟩,⟨⟨(R Z748 u16 16),Z4769,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R u92 Z1463 92) u124 124),Z5262,(R (R u92 Z1463 92) u124 124),(R (R u92 Z1463 92) u124 124)⟩,⟨(R u109 Z2327 109),Z6206,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3517,(R Z6988 u70 70),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z159,Z3767,(R Z7296 u16 16),Z159⟩,⟨(R u92 Z1017 92),(R Z4936 u63 63),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1843,(R Z5463 u63 63),Z1843,Z1843⟩,⟨(R u113 Z2605 113),(R Z6458 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z348,(R Z4104 u48 48),Z7435,Z348⟩,⟨(R (R Z1147 u70 70) u88 88),(R Z5059 u78 78),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z2029,(R Z5688 u48 48),Z2029,Z2029⟩,⟨(R u49 Z2902 49),(R Z6725 u70 70),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z547 107),Z4532,(R (R Z7665 u88 88) u95 95),(R u107 Z547 107)⟩,⟨Z1315,(R Z5165 u78 78),Z1315,Z1315⟩,⟨(R u107 Z2228 107),Z6024,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3351,(R (R Z6901 u16 16) u70 70),Z3351,Z3351⟩⟩,⟨⟨(R u96 Z820 96),Z4800,(R u96 Z820 96),(R u96 Z820 96)⟩,⟨(R Z1515 u95 95),Z5314,(R Z1515 u95 95),(R Z1515 u95 95)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6252 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3559,(R (R Z7060 u16 16) u95 95),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3610,Z7143,(R u65 Z25 65)⟩,⟨Z908,(R Z4837 u63 63),Z908,Z908⟩,⟨Z1583,(R Z5347 u48 48),Z1583,Z1583⟩,⟨(R u113 Z2506 113),Z6316,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z189,Z3854,(R (R Z7334 u16 16) u88 88),Z189⟩,⟨Z1068,Z4966,Z1068,Z1068⟩,⟨Z1883,Z5521,Z1883,Z1883⟩,⟨(R u113 Z2708 113),Z6574,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z386,Z4192,(R Z7510 u88 88),Z386⟩,⟨Z1167,(R (R Z5087 u63 63) u78 78),Z1167,Z1167⟩,⟨(R u120 Z2085 120),(R Z5801 u63 63),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u60 (R u43 Z3009 43) 60),Z6779,(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨(R u92 Z605 92),(R (R Z4708 u48 48) u63 63),Z7778,(R u92 Z605 92)⟩,⟨(R u92 Z1348 92),Z5213,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u107 Z2269 107),(R Z6124 u88 88),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3433,(R (R Z6934 u70 70) u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3672,Z7198,(R u1 Z43 1)⟩,⟨Z941,(R Z4888 u63 63),Z941,Z941⟩,⟨Z1755,(R Z5392 u48 48),Z1755,Z1755⟩,⟨(R u49 Z2523 49),Z6366,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z261,Z3881,(R Z7368 u16 16),Z261⟩,⟨Z1097,Z4994,Z1097,Z1097⟩,⟨Z1956,Z5592,Z1956,Z1956⟩,⟨(R u120 Z2776 120),(R Z6620 u95 95),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z459,Z4288,(R Z7569 u88 88),Z459⟩,⟨(R Z1222 u32 32),(R Z5109 u78 78),(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5960,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u109 Z3151 109),(R Z6820 u88 88),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4753 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u92 Z1394 92),Z5241,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u109 Z2314 109),Z6174,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3467,(R (R Z6963 u70 70) u95 95),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3716,Z7261,(R u65 Z116 65)⟩,⟨Z988,(R (R Z4920 u63 63) u78 78),Z988,Z988⟩,⟨(R u43 Z1792 43),Z5435,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2555 113),Z6414,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z329,(R Z4048 u63 63),(R Z7411 u88 88),Z329⟩,⟨Z1113,Z5029,Z1113,Z1113⟩,⟨(R Z1993 u70 70),(R Z5633 u48 48),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2839,Z6684,Z2839,Z2839⟩⟩,⟨⟨(R Z506 u78 78),Z4448,(R Z7634 u88 88),(R Z506 u78 78)⟩,⟨Z1287,(R (R Z5133 u48 48) u78 78),Z1287,Z1287⟩,⟨Z2205,(R Z5997 u95 95),Z2205,Z2205⟩,⟨Z3319,(R Z6860 u95 95),Z3319,Z3319⟩⟩,⟨⟨Z752,Z4776,Z752,Z752⟩,⟨Z1471,(R Z5280 u48 48),Z1471,Z1471⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6220,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3524,(R Z7004 u70 70),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z164,Z3794,(R Z7302 u16 16),Z164⟩,⟨(R u92 Z1024 92),Z4940,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1850,(R Z5480 u63 63),Z1850,Z1850⟩,⟨(R u113 Z2616 113),(R Z6476 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z352,(R Z4128 u78 78),(R Z7453 u95 95),Z352⟩,⟨Z1151,(R Z5064 u78 78),Z1151,Z1151⟩,⟨Z2044,(R (R Z5701 u48 48) u63 63),Z2044,Z2044⟩,⟨(R u113 Z2934 113),Z6739,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z557 107),Z4592,Z7698,(R u107 Z557 107)⟩,⟨Z1325,(R Z5172 u78 78),Z1325,Z1325⟩,⟨(R u107 Z2233 107),(R Z6044 u70 70),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3372,(R Z6908 u70 70),Z3372,Z3372⟩⟩,⟨⟨(R Z825 u78 78),Z4805,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1519,Z5319,Z1519,Z1519⟩,⟨(R Z2482 u128 128),(R (R Z6261 u16 16) u95 95),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3569,Z7073,Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3578,Z7098,(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4813,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u62 Z1529 62),Z5327,(R u62 Z1529 62),(R u62 Z1529 62)⟩,⟨(R u49 Z2490 49),(R Z6274 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z176,Z3811,(R (R Z7312 u16 16) u95 95),Z176⟩,⟨(R u92 Z1035 92),(R Z4947 u48 48),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1862,(R Z5489 u48 48),Z1862,Z1862⟩,⟨(R Z2651 u56 56),(R Z6502 u95 95),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z359,(R Z4146 u78 78),Z7458,Z359⟩,⟨Z1156,(R (R Z5072 u63 63) u78 78),Z1156,Z1156⟩,⟨Z2050,Z5732,Z2050,Z2050⟩,⟨(R u62 (R u60 Z2959 60) 62),Z6758,(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨(R Z587 u16 16),Z4628,(R Z7708 u95 95),(R Z587 u16 16)⟩,⟨(R Z1333 u28 28),(R (R (R Z5186 u48 48) u63 63) u78 78),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u107 Z2238 107),(R Z6068 u70 70),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3380,(R (R (R Z6920 u16 16) u70 70) u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3635,(R Z7173 u16 16),(R u65 Z30 65)⟩,⟨Z925,Z4851,Z925,Z925⟩,⟨(R u96 (R u92 Z1663 92) 96),Z5356,(R u96 (R u92 Z1663 92) 96),(R u96 (R u92 Z1663 92) 96)⟩,⟨(R u113 Z2511 113),Z6330,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z194,Z3862,(R (R Z7339 u16 16) u88 88),Z194⟩,⟨Z1077,(R Z4978 u63 63),Z1077,Z1077⟩,⟨Z1890,(R Z5554 u48 48),Z1890,Z1890⟩,⟨(R u113 Z2720 113),Z6586,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z4228,Z7532,(R (R Z403 u70 70) u88 88)⟩,⟨Z1190,(R Z5093 u78 78),Z1190,Z1190⟩,⟨Z2090,(R Z5818 u48 48),Z2090,Z2090⟩,⟨(R u107 Z3045 107),Z6788,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u92 Z611 92),Z4738,Z7787,(R u92 Z611 92)⟩,⟨Z1353,(R Z5221 u63 63),Z1353,Z1353⟩,⟨(R u107 Z2277 107),(R Z6138 u95 95),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3451,(R Z6941 u70 70),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3683,Z7218,(R u65 Z65 65)⟩,⟨Z960,(R Z4905 u78 78),Z960,Z960⟩,⟨Z1772,(R Z5403 u48 48),Z1772,Z1772⟩,⟨(R u49 Z2528 49),Z6378,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z269,Z3988,(R (R Z7374 u16 16) u95 95),Z269⟩,⟨Z1102,Z5003,Z1102,Z1102⟩,⟨Z1967,(R Z5603 u48 48),Z1967,Z1967⟩,⟨(R u120 Z2815 120),Z6638,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z475,Z4338,(R Z7580 u95 95),Z475⟩,⟨(R (R Z1227 u32 32) u56 56),(R Z5118 u78 78),(R (R Z1227 u32 32) u56 56),(R (R Z1227 u32 32) u56 56)⟩,⟨Z2178,Z5972,Z2178,Z2178⟩,⟨(R u64 (R u62 Z3173 62) 64),Z6830,(R u64 (R u62 Z3173 62) 64),(R u64 (R u62 Z3173 62) 64)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4759 u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u92 Z1442 92),Z5251,(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u109 Z2320 109),(R Z6186 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3495,(R (R Z6973 u70 70) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3733,Z7274,(R u65 Z127 65)⟩,⟨Z995,Z4925,Z995,Z995⟩,⟨(R u107 Z1819 107),Z5447,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2576 49),Z6426,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z336,Z4070,(R Z7423 u88 88),Z336⟩,⟨Z1128,(R Z5037 u48 48),Z1128,Z1128⟩,⟨Z2017,(R Z5658 u48 48),Z2017,Z2017⟩,⟨(R (R u120 Z2887 120) u128 128),(R Z6713 u70 70),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R Z511 u78 78),Z4484,(R Z7653 u88 88),(R Z511 u78 78)⟩,⟨Z1304,(R Z5142 u78 78),Z1304,Z1304⟩,⟨(R u43 Z2218 43),Z6008,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3325,Z6871,Z3325,Z3325⟩⟩,⟨⟨(R Z775 u95 95),Z4787,(R Z775 u95 95),(R Z775 u95 95)⟩,⟨Z1490,(R Z5291 u63 63),Z1490,Z1490⟩,⟨(R u109 Z2356 109),(R Z6234 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3546,(R (R Z7013 u70 70) u95 95),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3595,Z7119,(R u1 Z18 1)⟩,⟨Z883,Z4826,Z883,Z883⟩,⟨(R u62 Z1539 62),(R Z5339 u63 63),(R u62 Z1539 62),(R u62 Z1539 62)⟩,⟨(R u49 Z2495 49),Z6294,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z180,Z3818,(R Z7323 u16 16),Z180⟩,⟨Z1050,Z4955,Z1050,Z1050⟩,⟨Z1873,(R (R Z5502 u48 48) u63 63),Z1873,Z1873⟩,⟨(R u120 Z2667 120),Z6514,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z366,(R Z4164 u78 78),(R Z7489 u88 88),Z366⟩,⟨Z1160,(R Z5076 u78 78),Z1160,Z1160⟩,⟨(R Z2072 u56 56),(R Z5742 u63 63),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z6767 u16 16) u88 88),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4652,(R Z7770 u95 95),(R (R Z591 u16 16) u28 28)⟩,⟨(R u92 Z1337 92),Z5197,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2242,(R Z6096 u70 70),Z2242,Z2242⟩,⟨Z3394,(R (R Z6925 u16 16) u70 70),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z35,Z3642,(R Z7179 u16 16),Z35⟩,⟨Z929,Z4868,Z929,Z929⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5367,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2516 113),Z6342,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3868,(R Z7347 u16 16),(R u65 Z232 65)⟩,⟨Z1089,Z4983,Z1089,Z1089⟩,⟨(R u109 Z1930 109),(R Z5567 u48 48),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2744,Z6594,Z2744,Z2744⟩⟩,⟨⟨(R u1 Z414 1),Z4254,Z7536,(R u1 Z414 1)⟩,⟨(R Z1197 u88 88),(R (R Z5097 u48 48) u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u120 Z2094 120),(R (R Z5831 u48 48) u63 63),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u60 (R Z3076 u28 28) 60),(R Z6798 u95 95),(R u60 (R Z3076 u28 28) 60),(R u60 (R Z3076 u28 28) 60)⟩⟩,⟨⟨(R u45 Z628 45),Z4743,(R Z7806 u95 95),(R u45 Z628 45)⟩,⟨(R Z1381 u28 28),(R Z5230 u48 48),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2305 45),Z6154,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3456,(R (R Z6947 u70 70) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z88,Z3690,(R Z7234 u88 88),Z88⟩,⟨Z969,(R Z4909 u78 78),Z969,Z969⟩,⟨Z1778,Z5422,Z1778,Z1778⟩,⟨(R u49 Z2532 49),Z6388,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z300,Z4016,(R Z7390 u16 16),Z300⟩,⟨Z1106,(R Z5007 u48 48),Z1106,Z1106⟩,⟨Z1975,Z5619,Z1975,Z1975⟩,⟨(R u120 Z2820 120),Z6647,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z484,(R Z4402 u48 48),Z7599,Z484⟩,⟨Z1267,(R (R Z5122 u48 48) u78 78),Z1267,Z1267⟩,⟨Z2195,Z5980,Z2195,Z2195⟩,⟨(R Z3258 u128 128),Z6849,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z724,(R (R Z4763 u48 48) u78 78),Z724,Z724⟩,⟨(R u96 (R u92 Z1450 92) 96),Z5259,(R u96 (R u92 Z1450 92) 96),(R u96 (R u92 Z1450 92) 96)⟩,⟨(R u109 Z2324 109),Z6200,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3501,(R (R Z6978 u70 70) u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z146,Z3756,Z7285,Z146⟩,⟨Z1002,Z4930,Z1002,Z1002⟩,⟨Z1837,Z5457,Z1837,Z1837⟩,⟨(R u113 Z2602 113),Z6438,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z344,Z4096,(R Z7430 u88 88),Z344⟩,⟨(R Z1143 u88 88),(R (R Z5050 u48 48) u63 63),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2022,(R Z5682 u48 48),Z2022,Z2022⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),(R Z6722 u70 70),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u43 Z531 43),Z4520,(R Z7657 u88 88),(R u43 Z531 43)⟩,⟨Z1312,(R Z5159 u78 78),Z1312,Z1312⟩,⟨(R u43 Z2225 43),Z6016,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3335,(R Z6892 u70 70),Z3335,Z3335⟩⟩,⟨⟨(R u96 Z811 96),(R Z4794 u48 48),(R u96 Z811 96),(R u96 Z811 96)⟩,⟨Z1510,(R Z5302 u63 63),Z1510,Z1510⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6242 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3553,(R Z7045 u95 95),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3602,Z7140,(R u65 Z22 65)⟩,⟨Z905,Z4831,Z905,Z905⟩,⟨Z1550,Z5344,Z1550,Z1550⟩,⟨(R u49 Z2500 49),Z6306,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z186,Z3823,(R Z7328 u16 16),Z186⟩,⟨Z1064,Z4960,Z1064,Z1064⟩,⟨Z1879,Z5515,Z1879,Z1879⟩,⟨(R u49 Z2682 49),(R Z6569 u95 95),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4170 u48 48) u78 78),(R Z7503 u88 88),(R Z378 u16 16)⟩,⟨Z1164,(R Z5081 u78 78),Z1164,Z1164⟩,⟨(R u120 Z2081 120),(R Z5795 u63 63),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R Z2997 u126 126),(R Z6773 u16 16),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u92 Z599 92),(R Z4676 u48 48),(R Z7774 u95 95),(R u92 Z599 92)⟩,⟨(R u92 Z1345 92),Z5208,(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u60 (R u43 Z2250 43) 60),Z6114,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨Z3417,(R (R Z6930 u16 16) u70 70),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3656,Z7191,(R u1 Z40 1)⟩,⟨Z933,(R Z4878 u48 48),Z933,Z933⟩,⟨Z1742,(R Z5385 u48 48),Z1742,Z1742⟩,⟨(R u113 Z2520 113),(R Z6356 u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3876,(R Z7364 u16 16),(R Z244 u70 70)⟩,⟨Z1094,(R Z4990 u63 63),Z1094,Z1094⟩,⟨Z1947,Z5589,Z1947,Z1947⟩,⟨(R u120 Z2764 120),(R Z6614 u95 95),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4268,(R Z7544 u95 95),(R u65 Z446 65)⟩,⟨Z1204,(R Z5104 u78 78),Z1204,Z1204⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5856 u48 48) u63 63),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u109 Z3145 109),Z6809,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4750 u63 63),Z7828,(R u109 Z660 109)⟩,⟨(R u92 Z1388 92),Z5238,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u45 Z2311 45),Z6162,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3463,(R (R Z6959 u70 70) u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3712,(R Z7257 u95 95),(R u1 Z101 1)⟩,⟨Z984,(R Z4914 u78 78),Z984,Z984⟩,⟨Z1782,(R Z5426 u48 48),Z1782,Z1782⟩,⟨(R u113 Z2552 113),(R Z6402 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z320,Z4028,(R Z7403 u95 95),Z320⟩,⟨Z1110,Z5023,Z1110,Z1110⟩,⟨Z1990,(R Z5627 u48 48),Z1990,Z1990⟩,⟨Z2828,Z6674,Z2828,Z2828⟩⟩,⟨⟨Z500,Z4440,Z7603,Z500⟩,⟨Z1279,(R Z5130 u78 78),Z1279,Z1279⟩,⟨Z2202,Z5988,Z2202,Z2202⟩,⟨(R Z3263 u95 95),Z6853,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R Z749 u16 16),Z4771,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1466,(R Z5263 u48 48),Z1466,Z1466⟩,⟨(R u109 Z2328 109),Z6214,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3519,(R (R Z7001 u70 70) u95 95),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z160,Z3769,(R Z7298 u16 16),Z160⟩,⟨Z1018,Z4937,Z1018,Z1018⟩,⟨Z1844,Z5473,Z1844,Z1844⟩,⟨(R u113 Z2612 113),(R Z6460 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z349,(R Z4120 u63 63),(R Z7436 u95 95),Z349⟩,⟨Z1148,(R Z5060 u78 78),Z1148,Z1148⟩,⟨Z2032,(R Z5692 u63 63),Z2032,Z2032⟩,⟨(R u113 Z2921 113),(R Z6726 u70 70),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4534 u48 48),(R Z7669 u88 88),(R u107 Z551 107)⟩,⟨Z1316,(R Z5166 u78 78),Z1316,Z1316⟩,⟨(R u107 Z2229 107),(R (R Z6037 u16 16) u70 70),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3353,(R Z6902 u70 70),Z3353,Z3353⟩⟩,⟨⟨Z821,Z4801,Z821,Z821⟩,⟨(R Z1516 u95 95),Z5315,(R Z1516 u95 95),(R Z1516 u95 95)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6257 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3563,(R Z7062 u16 16),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3613,(R Z7146 u95 95),(R u65 Z26 65)⟩,⟨Z920,Z4841,Z920,Z920⟩,⟨Z1584,(R Z5351 u63 63),Z1584,Z1584⟩,⟨(R u113 Z2507 113),(R Z6318 u95 95),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z190,Z3858,(R (R (R Z7335 u16 16) u88 88) u95 95),Z190⟩,⟨Z1070,Z4970,Z1070,Z1070⟩,⟨Z1884,(R Z5527 u48 48),Z1884,Z1884⟩,⟨(R u113 Z2712 113),Z6576,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z388,Z4202,(R Z7514 u95 95),Z388⟩,⟨Z1168,(R Z5088 u78 78),Z1168,Z1168⟩,⟨Z2086,(R Z5802 u48 48),Z2086,Z2086⟩,⟨(R u107 Z3037 107),(R Z6781 u88 88),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u92 Z607 92),(R Z4733 u78 78),Z7779,(R u92 Z607 92)⟩,⟨(R u92 Z1349 92),Z5214,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u107 Z2270 107),Z6126,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3434,(R Z6935 u70 70),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3675,Z7200,(R u1 Z44 1)⟩,⟨Z954,(R Z4889 u48 48),Z954,Z954⟩,⟨Z1756,(R Z5396 u63 63),Z1756,Z1756⟩,⟨(R u49 Z2524 49),Z6368,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z262,Z3976,(R (R Z7370 u16 16) u95 95),Z262⟩,⟨Z1098,Z4995,Z1098,Z1098⟩,⟨Z1959,(R Z5593 u48 48),Z1959,Z1959⟩,⟨(R Z2785 u126 126),(R Z6622 u95 95),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z460,Z4292,(R (R Z7570 u88 88) u95 95),Z460⟩,⟨(R (R Z1223 u32 32) u56 56),(R (R Z5110 u48 48) u78 78),(R (R Z1223 u32 32) u56 56),(R (R Z1223 u32 32) u56 56)⟩,⟨Z2155,Z5962,Z2155,Z2155⟩,⟨(R Z3153 u126 126),(R (R Z6821 u88 88) u95 95),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z679,(R Z4754 u78 78),Z679,Z679⟩,⟨(R u92 Z1395 92),(R Z5242 u48 48),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u109 Z2315 109),Z6176,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3488,(R Z6964 u70 70),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3719,Z7263,(R u65 Z117 65)⟩,⟨Z989,Z4921,Z989,Z989⟩,⟨(R u43 Z1801 43),Z5437,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2556 113),Z6416,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z331,(R Z4050 u78 78),Z7412,Z331⟩,⟨Z1114,Z5030,Z1114,Z1114⟩,⟨(R Z1994 u70 70),(R Z5637 u63 63),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u120 Z2867 120),Z6694,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4449 u48 48),(R (R Z7635 u88 88) u95 95),(R Z507 u78 78)⟩,⟨Z1293,(R (R Z5137 u63 63) u78 78),Z1293,Z1293⟩,⟨Z2206,(R Z5998 u95 95),Z2206,Z2206⟩,⟨Z3320,(R Z6861 u95 95),Z3320,Z3320⟩⟩,⟨⟨Z755,Z4778,Z755,Z755⟩,⟨Z1477,(R Z5284 u63 63),Z1477,Z1477⟩,⟨(R u45 Z2336 45),Z6222,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3525,(R Z7005 u70 70),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z166,Z3795,(R Z7303 u16 16),Z166⟩,⟨Z1025,Z4941,Z1025,Z1025⟩,⟨Z1853,Z5482,Z1853,Z1853⟩,⟨(R u113 Z2617 113),(R Z6484 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z353,(R Z4134 u78 78),Z7454,Z353⟩,⟨Z1152,(R Z5065 u78 78),Z1152,Z1152⟩,⟨Z2046,(R Z5720 u48 48),Z2046,Z2046⟩,⟨(R u113 Z2937 113),(R Z6740 u95 95),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z558 107),Z4600,Z7701,(R u107 Z558 107)⟩,⟨Z1326,(R (R Z5173 u48 48) u78 78),Z1326,Z1326⟩,⟨(R u107 Z2234 107),(R Z6048 u70 70),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3373,(R Z6913 u70 70),Z3373,Z3373⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4806,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1525,Z5320,Z1525,Z1525⟩,⟨Z2483,(R (R Z6262 u16 16) u95 95),Z2483,Z2483⟩,⟨Z3570,(R Z7074 u95 95),Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3589,(R Z7109 u88 88),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4818,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1536,Z5331,Z1536,Z1536⟩,⟨(R u49 Z2491 49),(R Z6276 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z177,Z3813,(R Z7316 u16 16),Z177⟩,⟨(R Z1038 u88 88),(R Z4951 u63 63),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1863,(R Z5493 u63 63),Z1863,Z1863⟩,⟨(R u120 Z2660 120),(R Z6504 u95 95),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z360,(R Z4148 u78 78),Z7459,Z360⟩,⟨Z1157,(R Z5073 u78 78),Z1157,Z1157⟩,⟨Z2053,(R Z5733 u48 48),Z2053,Z2053⟩,⟨(R u60 Z2962 60),Z6760,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4630 u48 48),Z7714,(R (R Z588 u16 16) u28 28)⟩,⟨(R u92 Z1334 92),Z5193,(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R u107 Z2239 107),(R (R Z6069 u70 70) u95 95),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3388,(R (R Z6921 u16 16) u70 70),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3637,(R Z7175 u16 16),(R u65 Z31 65)⟩,⟨Z926,Z4853,Z926,Z926⟩,⟨(R (R u96 (R (R Z1675 u88 88) u95 95) 96) u128 128),Z5357,(R (R u96 (R (R Z1675 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1675 u88 88) u95 95) 96) u128 128)⟩,⟨(R u113 Z2512 113),Z6332,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3863,(R (R Z7340 u16 16) u88 88),(R u1 Z195 1)⟩,⟨Z1082,Z4979,Z1082,Z1082⟩,⟨(R u45 Z1892 45),Z5560,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2725 113),Z6588,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z404 u88 88),Z4232,Z7533,(R Z404 u88 88)⟩,⟨Z1193,(R Z5094 u78 78),Z1193,Z1193⟩,⟨(R u120 Z2091 120),(R Z5822 u63 63),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R Z3047 u124 124),Z6793,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z613,Z4739,Z7788,Z613⟩,⟨Z1358,Z5222,Z1358,Z1358⟩,⟨(R Z2294 u124 124),(R Z6140 u95 95),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3452,(R Z6942 u70 70),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3684,Z7225,(R u65 Z69 65)⟩,⟨Z962,(R Z4906 u78 78),Z962,Z962⟩,⟨Z1774,(R Z5407 u63 63),Z1774,Z1774⟩,⟨(R u49 Z2529 49),Z6382,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z270,Z3996,(R (R Z7375 u16 16) u95 95),Z270⟩,⟨Z1103,Z5004,Z1103,Z1103⟩,⟨Z1968,(R Z5607 u63 63),Z1968,Z1968⟩,⟨(R u120 Z2817 120),Z6640,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z476,Z4339,Z7584,Z476⟩,⟨Z1254,(R Z5119 u78 78),Z1254,Z1254⟩,⟨Z2179,Z5974,Z2179,Z2179⟩,⟨(R u62 Z3176 62),Z6833,(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4760 u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u96 (R u92 Z1444 92) 96),Z5252,(R u96 (R u92 Z1444 92) 96),(R u96 (R u92 Z1444 92) 96)⟩,⟨(R u109 Z2321 109),(R Z6188 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3496,(R (R (R Z6974 u70 70) u88 88) u95 95),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3735,Z7276,(R u65 Z128 65)⟩,⟨Z996,Z4926,Z996,Z996⟩,⟨(R u107 Z1827 107),Z5448,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2578 49),Z6430,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z340,Z4076,(R Z7425 u88 88),Z340⟩,⟨Z1130,(R Z5041 u63 63),Z1130,Z1130⟩,⟨Z2018,(R Z5662 u63 63),Z2018,Z2018⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R Z6715 u16 16) u70 70),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z512,Z4488,(R Z7654 u88 88),Z512⟩,⟨Z1305,(R (R Z5143 u48 48) u78 78),Z1305,Z1305⟩,⟨(R u43 Z2219 43),Z6010,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨Z3326,Z6872,Z3326,Z3326⟩⟩,⟨⟨(R Z776 u95 95),Z4788,(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1497,Z5292,Z1497,Z1497⟩,⟨(R u109 Z2357 109),(R Z6236 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3547,(R Z7018 u70 70),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3596,(R Z7137 u95 95),(R u65 Z19 65)⟩,⟨Z894,Z4827,Z894,Z894⟩,⟨(R Z1540 u32 32),Z5340,(R Z1540 u32 32),(R Z1540 u32 32)⟩,⟨(R u49 Z2496 49),Z6296,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z183,Z3820,(R (R Z7324 u16 16) u95 95),Z183⟩,⟨Z1051,Z4957,Z1051,Z1051⟩,⟨Z1875,Z5512,Z1875,Z1875⟩,⟨(R u120 Z2673 120),Z6518,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z369,(R Z4166 u78 78),Z7490,Z369⟩,⟨Z1161,(R Z5077 u78 78),Z1161,Z1161⟩,⟨Z2077,(R (R Z5746 u48 48) u63 63),Z2077,Z2077⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z6770 u16 16),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u92 Z594 92),(R Z4656 u48 48),(R Z7771 u95 95),(R u92 Z594 92)⟩,⟨Z1338,Z5202,Z1338,Z1338⟩,⟨(R u43 Z2244 43),Z6102,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3395,(R (R Z6926 u16 16) u70 70),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3651,(R Z7181 u16 16),(R u1 Z36 1)⟩,⟨Z930,Z4870,Z930,Z930⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5368 u48 48),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2517 113),Z6344,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3873,(R Z7349 u16 16),(R u65 Z233 65)⟩,⟨Z1090,Z4984,Z1090,Z1090⟩,⟨(R u109 Z1931 109),(R Z5572 u48 48),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u62 Z2754 62),Z6596,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u65 Z434 65),Z4256,Z7537,(R u65 Z434 65)⟩,⟨(R (R Z1198 u88 88) u95 95),(R (R Z5101 u63 63) u78 78),(R (R Z1198 u88 88) u95 95),(R (R Z1198 u88 88) u95 95)⟩,⟨(R u120 Z2095 120),(R Z5838 u48 48),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨Z3105,Z6800,Z3105,Z3105⟩⟩,⟨⟨(R u45 Z634 45),Z4744,(R Z7810 u95 95),(R u45 Z634 45)⟩,⟨(R Z1382 u28 28),(R Z5234 u63 63),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2306 45),Z6158,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3458,(R Z6950 u70 70),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3707,(R Z7236 u88 88),(R u1 Z89 1)⟩,⟨Z980,(R Z4910 u78 78),Z980,Z980⟩,⟨Z1779,Z5423,Z1779,Z1779⟩,⟨(R u113 Z2549 113),Z6390,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z308,Z4020,Z7398,Z308⟩,⟨Z1107,(R Z5011 u63 63),Z1107,Z1107⟩,⟨Z1981,(R Z5620 u48 48),Z1981,Z1981⟩,⟨(R u120 Z2821 120),Z6648,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z485,(R Z4404 u48 48),Z7600,Z485⟩,⟨Z1275,(R (R Z5126 u63 63) u78 78),Z1275,Z1275⟩,⟨Z2197,(R Z5982 u88 88),Z2197,Z2197⟩,⟨(R (R Z3260 u95 95) u128 128),Z6850,(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4767 u63 63) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u96 (R u92 Z1451 92) 96),Z5260,(R u96 (R u92 Z1451 92) 96),(R u96 (R u92 Z1451 92) 96)⟩,⟨(R u109 Z2325 109),(R Z6202 u95 95),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3505,(R (R Z6980 u70 70) u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z152,Z3763,(R Z7294 u16 16),Z152⟩,⟨Z1005,Z4931,Z1005,Z1005⟩,⟨Z1840,Z5458,Z1840,Z1840⟩,⟨(R u113 Z2603 113),Z6442,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z346,Z4100,(R Z7431 u88 88),Z346⟩,⟨(R (R Z1144 u70 70) u88 88),(R Z5057 u78 78),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z2025,(R Z5686 u63 63),Z2025,Z2025⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R Z6723 u70 70) u95 95),(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u107 Z542 107),Z4524,(R Z7658 u88 88),(R u107 Z542 107)⟩,⟨Z1313,(R (R Z5160 u48 48) u78 78),Z1313,Z1313⟩,⟨(R u107 Z2226 107),Z6018,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3337,(R (R Z6893 u70 70) u95 95),Z3337,Z3337⟩⟩,⟨⟨Z812,(R Z4798 u63 63),Z812,Z812⟩,⟨(R Z1513 u95 95),(R (R Z5306 u48 48) u63 63),(R Z1513 u95 95),(R Z1513 u95 95)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6248 u16 16) u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3555,(R (R Z7056 u16 16) u88 88),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3603,Z7141,(R u65 Z23 65)⟩,⟨Z906,Z4832,Z906,Z906⟩,⟨(R u96 Z1556 96),Z5345,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u49 Z2502 49),Z6308,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z187,Z3825,(R Z7330 u16 16),Z187⟩,⟨Z1065,(R Z4961 u48 48),Z1065,Z1065⟩,⟨Z1881,(R Z5516 u48 48),Z1881,Z1881⟩,⟨(R u49 Z2688 49),(R Z6570 u95 95),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4172 u48 48) u78 78),(R (R Z7504 u88 88) u95 95),(R Z379 u16 16)⟩,⟨Z1165,(R Z5082 u78 78),Z1165,Z1165⟩,⟨(R u120 Z2083 120),Z5796,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R (R Z2998 u124 124) u126 126),(R Z6775 u16 16),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z602,(R Z4692 u63 63),Z7776,Z602⟩,⟨(R u92 Z1346 92),Z5210,(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u43 Z2251 43),Z6116,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3418,(R Z6932 u70 70),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3665,Z7193,(R u1 Z41 1)⟩,⟨Z934,(R Z4882 u63 63),Z934,Z934⟩,⟨Z1753,(R Z5389 u63 63),Z1753,Z1753⟩,⟨(R u113 Z2521 113),Z6358,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z249,Z3878,(R Z7365 u16 16),Z249⟩,⟨Z1095,Z4991,Z1095,Z1095⟩,⟨Z1953,Z5590,Z1953,Z1953⟩,⟨(R u120 Z2772 120),(R Z6616 u95 95),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u65 Z449 65),Z4270,Z7562,(R u65 Z449 65)⟩,⟨Z1207,(R Z5107 u78 78),Z1207,Z1207⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5956 u70 70),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u109 Z3147 109),(R Z6810 u95 95),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4751 u78 78),Z7844,(R u109 Z663 109)⟩,⟨(R u92 Z1389 92),Z5239,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u45 Z2312 45),(R Z6170 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3464,(R Z6960 u70 70),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3713,Z7258,(R u1 Z104 1)⟩,⟨Z985,(R Z4915 u78 78),Z985,Z985⟩,⟨Z1784,(R Z5430 u63 63),Z1784,Z1784⟩,⟨(R u113 Z2553 113),(R Z6404 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z323,(R Z4030 u48 48),Z7406,Z323⟩,⟨Z1111,(R Z5024 u48 48),Z1111,Z1111⟩,⟨(R Z1991 u70 70),(R Z5631 u63 63),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2831,Z6676,Z2831,Z2831⟩⟩,⟨⟨Z501,Z4444,(R Z7608 u95 95),Z501⟩,⟨Z1280,(R Z5131 u78 78),Z1280,Z1280⟩,⟨Z2203,Z5994,Z2203,Z2203⟩,⟨Z3317,Z6854,Z3317,Z3317⟩⟩,⟨⟨Z750,Z4772,Z750,Z750⟩,⟨Z1467,(R Z5267 u63 63),Z1467,Z1467⟩,⟨Z2329,Z6216,Z2329,Z2329⟩,⟨Z3521,(R Z7002 u70 70),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z161,Z3773,(R (R Z7299 u16 16) u95 95),Z161⟩,⟨Z1019,Z4938,Z1019,Z1019⟩,⟨Z1847,Z5475,Z1847,Z1847⟩,⟨(R u113 Z2613 113),(R (R Z6464 u88 88) u95 95),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z350,(R Z4124 u78 78),Z7440,Z350⟩,⟨Z1149,(R Z5061 u78 78),Z1149,Z1149⟩,⟨Z2038,(R Z5693 u48 48),Z2038,Z2038⟩,⟨(R u113 Z2924 113),(R Z6732 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4536 u48 48),(R Z7683 u88 88),(R u107 Z554 107)⟩,⟨Z1317,(R (R Z5167 u48 48) u78 78),Z1317,Z1317⟩,⟨(R u107 Z2230 107),(R (R Z6039 u16 16) u70 70),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3357,(R Z6904 u70 70),Z3357,Z3357⟩⟩,⟨⟨(R u96 Z822 96),Z4802,(R u96 Z822 96),(R u96 Z822 96)⟩,⟨Z1517,Z5316,Z1517,Z1517⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6258 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3564,(R Z7066 u16 16),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3620,(R Z7148 u95 95),(R u65 Z27 65)⟩,⟨Z921,Z4843,Z921,Z921⟩,⟨Z1586,Z5352,Z1586,Z1586⟩,⟨(R u113 Z2508 113),(R Z6320 u95 95),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z191,Z3859,(R (R Z7336 u16 16) u88 88),Z191⟩,⟨Z1071,Z4971,Z1071,Z1071⟩,⟨Z1885,(R Z5531 u63 63),Z1885,Z1885⟩,⟨(R u113 Z2714 113),Z6580,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z397,Z4204,Z7518,Z397⟩,⟨Z1173,(R Z5089 u78 78),Z1173,Z1173⟩,⟨(R u120 Z2087 120),(R Z5806 u63 63),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u107 Z3041 107),Z6784,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u92 Z608 92),Z4734,Z7780,(R u92 Z608 92)⟩,⟨Z1350,Z5215,Z1350,Z1350⟩,⟨(R u107 Z2272 107),Z6133,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3436,(R Z6937 u70 70),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3677,Z7206,(R u1 Z45 1)⟩,⟨Z957,(R Z4893 u63 63),Z957,Z957⟩,⟨Z1768,Z5397,Z1768,Z1768⟩,⟨(R u49 Z2525 49),(R Z6370 u95 95),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z263,(R Z3978 u78 78),(R (R Z7371 u16 16) u95 95),Z263⟩,⟨Z1099,Z4996,Z1099,Z1099⟩,⟨Z1962,Z5600,Z1962,Z1962⟩,⟨Z2787,(R Z6624 u95 95),Z2787,Z2787⟩⟩,⟨⟨Z471,(R Z4294 u48 48),(R Z7571 u88 88),Z471⟩,⟨(R Z1224 u56 56),(R (R Z5114 u63 63) u78 78),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2175,Z5964,Z2175,Z2175⟩,⟨(R u62 Z3167 62),(R Z6823 u88 88),(R u62 Z3167 62),(R u62 Z3167 62)⟩⟩,⟨⟨Z688,(R Z4755 u78 78),Z688,Z688⟩,⟨(R Z1412 u95 95),(R Z5246 u63 63),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u109 Z2316 109),Z6178,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3489,(R Z6967 u70 70),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3721,(R Z7266 u95 95),(R u65 Z118 65)⟩,⟨Z990,Z4922,Z990,Z990⟩,⟨Z1807,(R Z5438 u48 48),Z1807,Z1807⟩,⟨(R u113 Z2557 113),(R Z6418 u95 95),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z332,(R Z4052 u78 78),Z7414,Z332⟩,⟨Z1115,(R Z5031 u48 48),Z1115,Z1115⟩,⟨(R Z1995 u70 70),(R Z5638 u48 48),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u120 Z2869 120),Z6696,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4450 u48 48),(R Z7639 u88 88),(R Z508 u78 78)⟩,⟨Z1299,(R Z5139 u78 78),Z1299,Z1299⟩,⟨(R u43 Z2211 43),(R Z6000 u95 95),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z3321,Z6863,Z3321,Z3321⟩⟩,⟨⟨Z772,(R Z4783 u63 63),Z772,Z772⟩,⟨Z1487,Z5285,Z1487,Z1487⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6226,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3531,(R Z7006 u70 70),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z167,Z3799,(R Z7305 u16 16),Z167⟩,⟨(R u92 Z1029 92),Z4944,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1856,(R Z5483 u48 48),Z1856,Z1856⟩,⟨Z2626,(R Z6486 u88 88),Z2626,Z2626⟩⟩,⟨⟨Z354,(R Z4140 u78 78),Z7455,Z354⟩,⟨Z1153,(R Z5066 u78 78),Z1153,Z1153⟩,⟨Z2047,(R Z5724 u63 63),Z2047,Z2047⟩,⟨Z2942,Z6742,Z2942,Z2942⟩⟩,⟨⟨Z559,(R Z4602 u48 48),Z7702,Z559⟩,⟨Z1327,(R (R Z5177 u63 63) u78 78),Z1327,Z1327⟩,⟨(R u107 Z2235 107),(R Z6050 u70 70),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3375,(R Z6915 u70 70),Z3375,Z3375⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4807,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u62 Z1526 62),Z5321,(R u62 Z1526 62),(R u62 Z1526 62)⟩,⟨(R Z2484 u128 128),(R (R Z6263 u16 16) u95 95),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3572,Z7078,Z3572,Z3572⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32969 ok32969)
