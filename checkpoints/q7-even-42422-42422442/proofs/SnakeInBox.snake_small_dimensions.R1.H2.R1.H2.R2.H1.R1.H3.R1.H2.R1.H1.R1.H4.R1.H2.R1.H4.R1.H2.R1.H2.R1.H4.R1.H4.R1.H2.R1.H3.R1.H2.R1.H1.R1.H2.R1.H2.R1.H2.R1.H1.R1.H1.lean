import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s35522 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424565) (lf 5460866824533992112136) (lf 57349)) (node (lf 105563922038928) (lf 1116999922857476160) (lf 97860293378096) (lf 105563922038928)) (node (lf 35738356244535) (lf 6346436652957855711262) (lf 35738356244535) (lf 35738356244535)) (node (lf 7852564517) (lf 900825485033406528) (lf 7852564517) (lf 7852564517))) (node (node (lf 79791760605864921497911300) (lf 3178857) (lf 747674507178983436) (lf 79791760605864921497911300)) (node (lf 128104447385737) (lf 1116971880478621712) (lf 128104447385737) (lf 128104447385737)) (node (lf 1646665) (lf 774711501327269928) (lf 1646665) (lf 1646665)) (node (lf 15906676941) (lf 122604942131212) (lf 15906676941) (lf 15906676941))) (node (node (lf 7600770206283894702214) (lf 1144021517937393688) (lf 6567779561946705330196) (lf 7600770206283894702214)) (node (lf 32439284441139) (lf 109961363914776) (lf 32439284441139) (lf 32439284441139)) (node (lf 1728659) (lf 9371765739143089799212) (lf 1728659) (lf 1728659)) (node (lf 66528440393785) (lf 130856044986478) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12282224791) (lf 878301994438541356) (lf 9002776810074652622884) (lf 12282224791)) (node (lf 855784546461073558) (lf 900812289282998300) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1827037) (lf 864790088797077556) (lf 1827037) (lf 1827037)) (node (lf 3178765) (lf 116011093688368) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597575) (lf 3350935) (lf 846764700003172360) (lf 1597575)) (node (lf 95119098552453) (lf 684626314640162832) (lf 1099008059235991600) (lf 95119098552453)) (node (lf 1144019871287656606) (lf 9371720695450234617886) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 7449927719) (lf 1144024264971386952) (lf 7449927719) (lf 7449927719))) (node (node (lf 7379454317793297612932) (lf 3228021) (lf 855760899175481356) (lf 7379454317793297612932)) (node (lf 128654337392778) (lf 774702701744455704) (lf 128654337392778) (lf 128654337392778)) (node (lf 5302231115) (lf 7600869298665473605672) (lf 5302231115) (lf 5302231115)) (node (lf 16040960233) (lf 950357387439915022) (lf 16040960233) (lf 16040960233))) (node (node (lf 88520417992841) (lf 112161125400604) (lf 846758097833099284) (lf 88520417992841)) (node (lf 31339638579221) (lf 819738701508034584) (lf 31339638579221) (lf 31339638579221)) (node (lf 9003002017000365523092) (lf 9371864818334892130348) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1040507) (lf 1044957720103157796) (lf 1040507) (lf 1040507))) (node (node (lf 88520954912905) (lf 12885450816) (lf 1098968476816965668) (lf 88520954912905)) (node (lf 35737953542185) (lf 12214255644) (lf 35737953542185) (lf 35737953542185)) (node (lf 6241820749) (lf 954862083492184116) (lf 6241820749) (lf 6241820749)) (node (lf 3375385) (lf 1004407182454145074) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630683653) (lf 3457357) (lf 855758700152225800) (lf 4630683653)) (node (lf 100616656707719) (lf 7526983229984559317008) (lf 8707718990081450033212) (lf 100616656707719)) (node (lf 106115624304800) (lf 819742000042917918) (lf 106115624304800) (lf 106115624304800)) (node (lf 13282196222757233557544) (lf 950337595827666952) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 11476885643) (lf 3383707) (lf 8781496932788888633356) (lf 11476885643)) (node (lf 59927477755949) (lf 6641539518842936737816) (lf 59927477755949) (lf 59927477755949)) (node (lf 15906480325) (lf 7379562412976084877352) (lf 15906480325) (lf 15906480325)) (node (lf 8121131061) (lf 950350790772703252) (lf 8121131061) (lf 8121131061))) (node (node (lf 46731190509587) (lf 878301993499017246) (lf 91270202982438) (lf 46731190509587)) (node (lf 64325524299797) (lf 900803494800850968) (lf 64325524299797) (lf 64325524299797)) (node (lf 2023635) (lf 139650191573046) (lf 2023635) (lf 2023635)) (node (lf 140204578889967) (lf 846767995786592294) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 86871821664394) (lf 98966986031156) (lf 846767993437749286) (lf 86871821664394)) (node (lf 33539064487979) (lf 1144013269854748700) (lf 33539064487979) (lf 33539064487979)) (node (lf 843877) (lf 9371810780636921724982) (lf 843877) (lf 843877)) (node (lf 3178789) (lf 134154579509304) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9597689991) (lf 3539287) (lf 666609713886167052) (lf 9597689991)) (node (lf 31338833174537) (lf 109960827043856) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681115941660810297348) (lf 918821191845249054) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7181262891) (lf 1004406080123928584) (lf 7181262891) (lf 7181262891))) (node (node (lf 95117487743109) (lf 756688304778575896) (lf 855761998687174670) (lf 95117487743109)) (node (lf 846771849111306380) (lf 9150341748868272947224) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8781650092016033906830) (lf 1116985074618466344) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1117027413064843444) (lf 116009483894820) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 954846693886673028) (lf 11275624488) (lf 882808891795603516) (lf 954846693886673028)) (node (lf 1098981675319574692) (lf 756691601501437980) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6510288921) (lf 136353133035596) (lf 6510288921) (lf 6510288921)) (node (lf 8120967233) (lf 122606955462698) (lf 8120967233) (lf 8120967233))) (node (node (lf 105014166282383) (lf 107215269134394) (lf 1062942977795948586) (lf 105014166282383)) (node (lf 4094124061) (lf 954868679756480540) (lf 4094124061) (lf 4094124061)) (node (lf 1990887) (lf 1116998268757737530) (lf 1990887) (lf 1990887)) (node (lf 3309867) (lf 1098994320306765886) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 155655) (lf 3506487) (lf 6936606350433440595976) (lf 155655)) (node (lf 417827) (lf 112163273048140) (lf 104457765847088) (lf 417827)) (node (lf 69823350956087) (lf 756691602709479454) (lf 69823350956087) (lf 69823350956087)) (node (lf 15638241477) (lf 9150503900445091135552) (lf 15638241477) (lf 15638241477))) (node (node (lf 84122371432583) (lf 3309929) (lf 6567806579146423091212) (lf 84122371432583)) (node (lf 1044928033423917192) (lf 864770299735310352) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729259970569) (lf 11274764328) (lf 57729259970569) (lf 57729259970569)) (node (lf 1067481769849749676) (lf 1004407179904008204) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 927828394254614662) (lf 107213658325020) (lf 9002749779680795328532) (lf 927828394254614662)) (node (lf 92487031301390908245950482) (lf 136349643374616) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327135043605) (lf 1144008871808286764) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528305946681) (lf 1004396186398179364) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 31337759301653) (lf 878307491996762156) (lf 855774093315014692) (lf 31337759301653)) (node (lf 1107989974220062870) (lf 1116985074618007580) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2056415) (lf 7822284277342989189172) (lf 2056415) (lf 2056415)) (node (lf 3326221) (lf 122608700391472) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335443) (lf 3178821) (lf 1062937482117349384) (lf 1335443)) (node (lf 99517413499013) (lf 9663905808) (lf 7010609522600271380530) (lf 99517413499013)) (node (lf 35738356260921) (lf 10603986974) (lf 35738356260921) (lf 35738356260921)) (node (lf 16577798375) (lf 9372062994310682837068) (lf 16577798375) (lf 16577798375))) (node (node (lf 1006739467) (lf 3375481) (lf 1071933684510490636) (lf 1006739467)) (node (lf 26941055131661) (lf 83566776254488) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893197963) (lf 9371756729744811786280) (lf 13893197963) (lf 13893197963)) (node (lf 15973843176) (lf 1004406080526581774) (lf 15973843176) (lf 15973843176))) (node (node (lf 9731940489) (lf 10939531292) (lf 8707709960891962720276) (lf 9731940489)) (node (lf 64325524299827) (lf 900803493190123544) (lf 64325524299827) (lf 64325524299827)) (node (lf 729111) (lf 1144008871808598060) (lf 729111) (lf 729111)) (node (lf 17114816747) (lf 1071979317867429924) (lf 17114816747) (lf 17114816747))) (node (node (lf 7969714099905612644488) (lf 14228414548) (lf 8707709969688055742500) (lf 7969714099905612644488)) (node (lf 66524279119897) (lf 13690830876) (lf 66524279119897) (lf 66524279119897)) (node (lf 6241755165) (lf 1144013269855109172) (lf 6241755165) (lf 6241755165)) (node (lf 3375389) (lf 1071972721737187378) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074084997) (lf 3539279) (lf 855758700152291336) (lf 11074084997)) (node (lf 1035927981128999074) (lf 92368640737296) (lf 8707746011679214305340) (lf 1035927981128999074)) (node (lf 12953567392) (lf 900806791725006878) (lf 12953567392) (lf 12953567392)) (node (lf 16712016101) (lf 950349690455752712) (lf 16712016101) (lf 16712016101))) (node (node (lf 15944059559947) (lf 3539327) (lf 765699907113009166) (lf 15944059559947)) (node (lf 59926403915789) (lf 711652310450946072) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886822541) (lf 9150449844055423057960) (lf 130305886822541) (lf 130305886822541)) (node (lf 136905641320661) (lf 122605479002132) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 46732801187861) (lf 878307491057238046) (lf 1062942981286101034) (lf 46732801187861)) (node (lf 93091568025198314593222676) (lf 918817893310365720) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1826967) (lf 16643981370) (lf 1826967) (lf 1826967)) (node (lf 1148555360443678942) (lf 950367284655325222) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10478164998020038606868) (lf 1144021519816441908) (lf 7010609516003201613862) (lf 10478164998020038606868)) (node (lf 94905178124558541550665754) (lf 954863182198259740) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 876647) (lf 9150503894947532996662) (lf 876647) (lf 876647)) (node (lf 3309861) (lf 1044951124644003900) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208351879) (lf 3490139) (lf 87970325856268) (lf 11208351879)) (node (lf 26940786647049) (lf 136349106503696) (lf 26940786647049) (lf 26940786647049)) (node (lf 125908377247941) (lf 954849988864278558) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906726059) (lf 1044957718224109576) (lf 15906726059) (lf 15906726059))) (node (node (lf 918813498284261508) (lf 13087473688) (lf 8707709957593427836942) (lf 918813498284261508)) (node (lf 8707709974640019669132) (lf 6715389545532692463640) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1695945) (lf 116559775957036) (lf 1695945) (lf 1695945)) (node (lf 8523800631) (lf 116009886548010) (lf 8523800631) (lf 8523800631))) (node (node (lf 954862087250813060) (lf 878300894658461736) (lf 1098981673909780540) (lf 954862087250813060)) (node (lf 1499191) (lf 819741997224149020) (lf 1499191) (lf 1499191)) (node (lf 14564368585) (lf 136353267253326) (lf 14564368585) (lf 14564368585)) (node (lf 3252619) (lf 1004407181917274154) (lf 3252619) (lf 3252619))) (node (node (lf 8191210140627843104910) (lf 116561319460922) (lf 846770192461004842) (lf 8191210140627843104910)) (node (lf 4362575901) (lf 109957605818396) (lf 4362575901) (lf 4362575901)) (node (lf 1990851) (lf 1144024264971190330) (lf 1990851) (lf 1990851)) (node (lf 3244337) (lf 1062972120760156228) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1106053) (lf 3277113) (lf 666607514862911496) (lf 1106053)) (node (lf 1466531) (lf 1144030864524427348) (lf 855787287454646320) (lf 1466531)) (node (lf 69823216705567) (lf 9371702681051725103134) (lf 69823216705567) (lf 69823216705567)) (node (lf 15906676901) (lf 954868680561950784) (lf 15906676901) (lf 15906676901))) (node (node (lf 92918464454789) (lf 3244397) (lf 7231889365801174908940) (lf 92918464454789)) (node (lf 10994520700901422022666) (lf 918813495263854608) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 12101532535098123517960) (lf 113260972589096) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 17114718443) (lf 950340894765252622) (lf 17114718443) (lf 17114718443))) (node (node (lf 26939175854089) (lf 98960543219740) (lf 8707628896098669903892) (lf 26939175854089)) (node (lf 819754100241744018) (lf 7084360455804573614104) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 134705007239381) (lf 7822284272944942678060) (lf 134705007239381) (lf 134705007239381)) (node (lf 136905641238745) (lf 116009483042852) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10330428896601853558792) (lf 1116987273641484332) (lf 801730897383931940) (lf 10330428896601853558792)) (node (lf 31339772813337) (lf 819749693805658140) (lf 31339772813337) (lf 31339772813337)) (node (lf 1728667) (lf 900818887963639860) (lf 1728667) (lf 1728667)) (node (lf 3408145) (lf 130856044576816) (lf 3408145) (lf 3408145)))) (node (node (node (lf 872488965) (lf 3293509) (lf 747672308155727880) (lf 872488965)) (node (lf 8412490009117514285188) (lf 864770297587531792) (lf 882808885621522488) (lf 8412490009117514285188)) (node (lf 4362592313) (lf 810734798238023710) (lf 4362592313) (lf 4362592313)) (node (lf 16577781927) (lf 1117009263874277460) (lf 16577781927) (lf 16577781927))) (node (node (lf 2885804043) (lf 3219847) (lf 846753699786588172) (lf 2885804043)) (node (lf 59926403964965) (lf 927825091356753944) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928551710733) (lf 7822239234749645635624) (lf 59928551710733) (lf 59928551710733)) (node (lf 16443662515) (lf 1044957718626762766) (lf 16443662515) (lf 16443662515))) (node (node (lf 1812111379) (lf 878294296917508126) (lf 765702107344224292) (lf 1812111379)) (node (lf 33538930286629) (lf 1116976278525132824) (lf 33538930286629) (lf 33538930286629)) (node (lf 974871) (lf 116560312827956) (lf 974871) (lf 974871)) (node (lf 958525) (lf 1004396186532397094) (lf 958525) (lf 958525))) (node (node (lf 972865490711117960) (lf 16644333688) (lf 9003056033251550101540) (lf 972865490711117960)) (node (lf 66524279021593) (lf 16643981340) (lf 66524279021593) (lf 66524279021593)) (node (lf 794719) (lf 927841584031416374) (lf 794719) (lf 794719)) (node (lf 3490077) (lf 116011227922488) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221601413) (lf 3473749) (lf 7231970428395444469768) (lf 13221601413)) (node (lf 1384489) (lf 756683908678221840) (lf 8781713131959281877052) (lf 1384489)) (node (lf 1614019) (lf 1116979577060016158) (lf 1614019) (lf 1614019)) (node (lf 16712016041) (lf 950352988990685192) (lf 16712016041) (lf 16712016041))) (node (node (lf 42334217805837) (lf 810737552788455440) (lf 1062937482520002574) (lf 42334217805837)) (node (lf 130303739125925) (lf 92369177608216) (lf 130303739125925) (lf 130303739125925)) (node (lf 61028197556239) (lf 7822338313941447966760) (lf 61028197556239) (lf 61028197556239)) (node (lf 136905641205941) (lf 950362885400789012) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 83418980840616371656237060) (lf 927831144039825438) (lf 129753110380592) (lf 83418980840616371656237060)) (node (lf 99517816152213) (lf 927825092565123096) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002143725928598) (lf 12885688384) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1040505) (lf 1071972720931880998) (lf 1040505) (lf 1040505))) (node (node (lf 1302559) (lf 900827140072210486) (lf 8781496947082539794470) (lf 1302559)) (node (lf 1548349) (lf 105557411708956) (lf 1548349) (lf 1548349)) (node (lf 942147) (lf 9150539923744552026166) (lf 942147) (lf 942147)) (node (lf 3227943) (lf 1071972722408276028) (lf 3227943) (lf 3227943)))) (node (node (node (lf 40133315338247) (lf 3408225) (lf 1098966279404814348) (lf 40133315338247)) (node (lf 57727112224777) (lf 9150395787665754980368) (lf 57727112224777) (lf 57727112224777)) (node (lf 7822338331541218279556) (lf 1144001175227203614) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16846250155) (lf 1071979315988381704) (lf 16846250155) (lf 16846250155))) (node (node (lf 918828891648401540) (lf 89620398686232) (lf 87970862727188) (lf 918828891648401540)) (node (lf 35737416572945) (lf 7822194189957278826520) (lf 35737416572945) (lf 35737416572945)) (node (lf 1679505) (lf 7084360466799689891884) (lf 1679505) (lf 1679505)) (node (lf 16712130791) (lf 14161281080) (lf 16712130791) (lf 16712130791))) (node (node (lf 3691241495) (lf 864783498371137576) (lf 7010510435711887654948) (lf 3691241495)) (node (lf 65424767508531) (lf 1116979577059786780) (lf 65424767508531) (lf 65424767508531)) (node (lf 14564270233) (lf 139652204838996) (lf 14564270233) (lf 14564270233)) (node (lf 3318163) (lf 1062965521945559082) (lf 3318163) (lf 3318163))) (node (node (lf 106113677910169) (lf 900827140743299136) (lf 7010609518202224869418) (lf 106113677910169)) (node (lf 4094009373) (lf 1117004865827602460) (lf 4094009373) (lf 4094009373)) (node (lf 7315726437) (lf 1144027563506122810) (lf 7315726437) (lf 7315726437)) (node (lf 3162419) (lf 1062977070374420584) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 765699906710355976) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 684626310076760080) (lf 1071960072789655600) (lf 88255274378863047984037892)) (node (lf 140200686117023) (lf 774706001218994206) (lf 140200686117023) (lf 140200686117023)) (node (lf 9003074085041038983332) (lf 9372062987713613070400) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 110512261243017) (lf 3211631) (lf 9002776796880513089548) (lf 110512261243017)) (node (lf 94569476931722) (lf 1143993478645809168) (lf 94569476931722) (lf 94569476931722)) (node (lf 13490495625) (lf 139649252048936) (lf 13490495625) (lf 13490495625)) (node (lf 17114718415) (lf 950350790370050062) (lf 17114718415) (lf 17114718415))) (node (node (lf 1225005488064790536) (lf 10939219996) (lf 1062930883168043028) (lf 1225005488064790536)) (node (lf 1089971177395601554) (lf 9150395792063801491480) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9003002018649834406084) (lf 900814489917128748) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1121531563521933528) (lf 950363985986175012) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10330573028832560988168) (lf 13087719478) (lf 846766893926121508) (lf 10330573028832560988168)) (node (lf 66524816023607) (lf 954857684640038940) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510321749) (lf 9150503893848021368884) (lf 6510321749) (lf 6510321749)) (node (lf 3195157) (lf 122607492333618) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1409392645) (lf 3424585) (lf 765686706665242632) (lf 1409392645)) (node (lf 10846928731713944436742) (lf 1143993478645252112) (lf 1098981670956531768) (lf 10846928731713944436742)) (node (lf 4362575921) (lf 9371756724247253647390) (lf 4362575921) (lf 4362575921)) (node (lf 66527500509225) (lf 14966587475) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 13624254603) (lf 3441021) (lf 1098955282677432332) (lf 13624254603)) (node (lf 33538393350181) (lf 1143997876691763224) (lf 33538393350181) (lf 33538393350181)) (node (lf 12249052438445024641036) (lf 864783491727310888) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 2007157) (lf 1098994317085540366) (lf 2007157) (lf 2007157))) (node (node (lf 12013707411) (lf 13087522846) (lf 846766900637040676) (lf 12013707411)) (node (lf 64325255864357) (lf 7822284261949826400280) (lf 64325255864357) (lf 64325255864357)) (node (lf 1777863) (lf 12214288438) (lf 1777863) (lf 1777863)) (node (lf 2089087) (lf 116009617260582) (lf 2089087) (lf 2089087))) (node (node (lf 3959676955) (lf 878301994975412276) (lf 846767993437683750) (lf 3959676955)) (node (lf 94300641405253634983526424) (lf 864790088797028380) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1827023) (lf 7379562420672666271798) (lf 1827023) (lf 1827023)) (node (lf 3440927) (lf 127558314950712) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1105927) (lf 3408215) (lf 9002857859474782650376) (lf 1105927)) (node (lf 57727112241189) (lf 7084324422609508073488) (lf 57727112241189) (lf 57727112241189)) (node (lf 46734412161093) (lf 9371810767442782191646) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925227) (lf 950357387037261832) (lf 1925227) (lf 1925227))) (node (node (lf 81000834017453136398098436) (lf 878307490117713936) (lf 6936741461720796839950) (lf 81000834017453136398098436)) (node (lf 103915460010125) (lf 7084306412609045069848) (lf 103915460010125) (lf 103915460010125)) (node (lf 12322920488879339913230) (lf 9150512894450206359592) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1117027414004498612) (lf 1062965520469164052) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 99516071190661) (lf 107212987695134) (lf 103364830920760) (lf 99516071190661)) (node (lf 134702859460773) (lf 9371900836136794882072) (lf 134702859460773) (lf 134702859460773)) (node (lf 8120901717) (lf 13422559304) (lf 8120901717) (lf 8120901717)) (node (lf 8523620417) (lf 116009885630506) (lf 8523620417) (lf 8523620417))) (node (node (lf 10551960982613777367054) (lf 100066497658934) (lf 846770192460939306) (lf 10551960982613777367054)) (node (lf 33539064504349) (lf 136347495383068) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990885) (lf 900825483422728250) (lf 1990885) (lf 1990885)) (node (lf 3162411) (lf 1044951124778221630) (lf 3162411) (lf 3162411)))) (node (node (node (lf 40133852274697) (lf 3162467) (lf 6936714439023520940044) (lf 40133852274697)) (node (lf 57728185999369) (lf 9150404794865009737744) (lf 57728185999369) (lf 57728185999369)) (node (lf 5302198343) (lf 6715389554328785485864) (lf 5302198343) (lf 5302198343)) (node (lf 7315497005) (lf 122606285062156) (lf 7315497005) (lf 7315497005))) (node (node (lf 9961376916589078724614) (lf 900827138058944536) (lf 855771900063236116) (lf 9961376916589078724614)) (node (lf 1369129474381414416) (lf 98966247473176) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 696403) (lf 819749694074175532) (lf 696403) (lf 696403)) (node (lf 17114783975) (lf 122608701145156) (lf 17114783975) (lf 17114783975))) (node (node (lf 12282175639) (lf 1144021519011135528) (lf 765702100364902436) (lf 12282175639)) (node (lf 93696104730989123407855638) (lf 810740295393411100) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761883) (lf 7822239241346715402292) (lf 761883) (lf 761883)) (node (lf 3211529) (lf 116010422517808) (lf 3211529) (lf 3211529))) (node (node (lf 88521290481808) (lf 954868685058244672) (lf 8781496949281563050026) (lf 88521290481808)) (node (lf 12886450348) (lf 1144030862041055260) (lf 12886450348) (lf 12886450348)) (node (lf 7852630117) (lf 136347495694394) (lf 7852630117) (lf 7852630117)) (node (lf 3309875) (lf 1071986467847127148) (lf 3309875) (lf 3309875)))))) (node (node (node (node (node (lf 90117) (lf 3506485) (lf 720652915320127496) (lf 90117)) (node (lf 303139) (lf 1144021520621748288) (lf 846774590507466800) (lf 303139)) (node (lf 35738356244511) (lf 92369580261406) (lf 35738356244511) (lf 35738356244511)) (node (lf 6778560549) (lf 9150485886046581620800) (lf 6778560549) (lf 6778560549))) (node (node (lf 79791760605869319544422404) (lf 3211625) (lf 6936723446222775697420) (lf 79791760605869319544422404)) (node (lf 92919873962120) (lf 1143993478645497872) (lf 92919873962120) (lf 92919873962120)) (node (lf 57729259987013) (lf 9150359772062875484200) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676909) (lf 122604942196748) (lf 15906676909) (lf 15906676909))) (node (node (lf 927820697673220230) (lf 89620801110044) (lf 738671706507608084) (lf 927820697673220230)) (node (lf 63225610002451) (lf 113259898847256) (lf 63225610002451) (lf 63225610002451)) (node (lf 1744981) (lf 864785690750566444) (lf 1744981) (lf 1744981)) (node (lf 8121131113) (lf 950350791846445092) (lf 8121131113) (lf 8121131113))) (node (node (lf 12282159239) (lf 94568939208748) (lf 801730896981262372) (lf 12282159239)) (node (lf 1107989974220161190) (lf 918826688060915740) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1810643) (lf 98962489425972) (lf 1810643) (lf 1810643)) (node (lf 3195149) (lf 122608163455024) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1204363) (lf 3375425) (lf 855771899257929736) (lf 1204363)) (node (lf 125905692598437) (lf 9150269686876188377104) (lf 846774590507515954) (lf 125905692598437)) (node (lf 139650863194270) (lf 10603675678) (lf 139650863194270) (lf 139650863194270)) (node (lf 7986798631) (lf 9372062992111659581512) (lf 7986798631) (lf 7986798631))) (node (node (lf 7379454317793767399558) (lf 3277173) (lf 882782497342357516) (lf 7379454317793767399558)) (node (lf 1417261) (lf 10200776728) (lf 1417261) (lf 1417261)) (node (lf 7181295691) (lf 7822230227550390878248) (lf 7181295691) (lf 7181295691)) (node (lf 1958125) (lf 116008006647822) (lf 1958125) (lf 1958125))) (node (node (lf 9731956873) (lf 112163272884252) (lf 1098959680723943444) (lf 9731956873)) (node (lf 64325255864371) (lf 9150404799263056248856) (lf 64325255864371) (lf 64325255864371)) (node (lf 729171) (lf 954857685445673004) (lf 729171) (lf 729171)) (node (lf 1007675) (lf 1062965521542905892) (lf 1007675) (lf 1007675))) (node (node (lf 119307280490633) (lf 13087801408) (lf 7010609514903689986084) (lf 119307280490633)) (node (lf 35737953542169) (lf 475164) (lf 35737953542169) (lf 35737953542169)) (node (lf 761941) (lf 9150539922645040398388) (lf 761941) (lf 761941)) (node (lf 3408153) (lf 950367285460631602) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630814725) (lf 3359055) (lf 1044909887320358920) (lf 4630814725)) (node (lf 127005875314855) (lf 711647912404434960) (lf 8781505966376422457404) (lf 127005875314855)) (node (lf 12953567420) (lf 9150404802561591132190) (lf 12953567420) (lf 12953567420)) (node (lf 16712016103) (lf 1004380791356112904) (lf 16712016103) (lf 16712016103))) (node (node (lf 13624500363) (lf 3408255) (lf 9002857861673805905932) (lf 13624500363)) (node (lf 59926672416781) (lf 6715326495137909162008) (lf 59926672416781) (lf 59926672416781)) (node (lf 13758931085) (lf 7527136365566029725736) (lf 13758931085) (lf 13758931085)) (node (lf 66528305913909) (lf 950352989795991572) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 29139004497941) (lf 89620801339422) (lf 846768000148668454) (lf 29139004497941)) (node (lf 64324987297813) (lf 9150485864056349065240) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728663) (lf 12885426234) (lf 1728663) (lf 1728663)) (node (lf 140204578889919) (lf 1004406082137194534) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 33537050976269) (lf 107214464090164) (lf 855775192826708006) (lf 33537050976269)) (node (lf 34638576115755) (lf 100059450884124) (lf 34638576115755) (lf 34638576115755)) (node (lf 876645) (lf 7822320307239519846454) (lf 876645) (lf 876645)) (node (lf 3195173) (lf 134155384815672) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10134560903) (lf 3359067) (lf 6936642381429482881036) (lf 10134560903)) (node (lf 57728185999399) (lf 112159850332176) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681115943859833552900) (lf 9371864810638310735902) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040960235) (lf 950363984107126792) (lf 16040960235) (lf 16040960235))) (node (node (lf 112709673787525) (lf 774708756306296856) (lf 7010609502809062080526) (lf 112709673787525)) (node (lf 1062952877763674276) (lf 9371702677753190219800) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 13893214409) (lf 1144006672785342504) (lf 13893214409) (lf 13893214409)) (node (lf 2023543) (lf 122606553661476) (lf 2023543) (lf 2023543))) (node (node (lf 954862087250813074) (lf 13087604776) (lf 1044938478381236284) (lf 954862087250813074)) (node (lf 1098981675319574676) (lf 774706000279355420) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 8120901705) (lf 139651667968076) (lf 8120901705) (lf 8120901705)) (node (lf 3162371) (lf 950362886877184042) (lf 3162371) (lf 3162371))) (node (node (lf 105014032031887) (lf 109962102112314) (lf 1098971775351783466) (lf 105014032031887)) (node (lf 35738221977629) (lf 105559559241756) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892547) (lf 1144019866924613690) (lf 1892547) (lf 1892547)) (node (lf 3326251) (lf 1099000917376532542) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 155659) (lf 3178809) (lf 720654014831771656) (lf 155659)) (node (lf 1351843) (lf 116559172075604) (lf 127550328602672) (lf 1351843)) (node (lf 69823350956063) (lf 7822176178857304195102) (lf 69823350956063) (lf 69823350956063)) (node (lf 15638241445) (lf 9371864829330008408128) (lf 15638241445) (lf 15638241445))) (node (node (lf 92918464454791) (lf 3342697) (lf 765688906225369100) (lf 92918464454791)) (node (lf 127554691580040) (lf 9150449830861283524624) (lf 127554691580040) (lf 127554691580040)) (node (lf 12101532535098123534404) (lf 105564391079976) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1957999) (lf 1004410478438940684) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 1335324) (lf 6936723450620822208532) (lf 1187857)) (node (lf 92487031319405306755432466) (lf 139648178307096) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 102762974726248130400632900) (lf 7379562415175108132908) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121032761) (lf 122606552743972) (lf 8121032761) (lf 8121032761))) (node (node (lf 31337759301641) (lf 954870334929666092) (lf 1044925280483147812) (lf 31337759301641)) (node (lf 9076653868811560468630) (lf 1144006672784883740) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826971) (lf 864790090944610356) (lf 1826971) (lf 1826971)) (node (lf 3162383) (lf 127558314950704) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597587) (lf 3195205) (lf 1098966279136378888) (lf 1597587)) (node (lf 125906229502117) (lf 810727101253779472) (lf 9002857882564526833714) (lf 125906229502117)) (node (lf 35738356260913) (lf 136350046027806) (lf 35738356260913) (lf 35738356260913)) (node (lf 15638257863) (lf 1117005965339394126) (lf 15638257863) (lf 15638257863))) (node (node (lf 1812045835) (lf 3424633) (lf 1098955282677366796) (lf 1812045835)) (node (lf 59926672416811) (lf 864774695634042904) (lf 59926672416811) (lf 59926672416811)) (node (lf 8634004080183119200394) (lf 819747495050919976) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1990771) (lf 950363984509779982) (lf 1990771) (lf 1990771))) (node (node (lf 10805715085) (lf 13087014940) (lf 9002857866071852417044) (lf 10805715085)) (node (lf 29140480991253) (lf 918817891968040984) (lf 29140480991253) (lf 29140480991253)) (node (lf 680007) (lf 100067638165556) (lf 680007) (lf 680007)) (node (lf 139654823035114) (lf 1098994318561935396) (lf 139654823035114) (lf 139654823035114))) (node (node (lf 972865490711134356) (lf 14228676692) (lf 8781496945983028166692) (lf 972865490711134356)) (node (lf 35737953443865) (lf 13825064988) (lf 35737953443865) (lf 35737953443865)) (node (lf 761885) (lf 9372062981116543303732) (lf 761885) (lf 761885)) (node (lf 3391773) (lf 1098994319501459506) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221568645) (lf 3375445) (lf 1044909887320424456) (lf 13221568645)) (node (lf 1035920284480454790) (lf 6641584550441164013584) (lf 8781532987974186729532) (lf 1035920284480454790)) (node (lf 12953551008) (lf 918821190502924318) (lf 12953551008) (lf 12953551008)) (node (lf 15638241449) (lf 1004392885984198664) (lf 15638241449) (lf 15638241449))) (node (node (lf 24740957921293) (lf 734173610343907344) (lf 87970460073998) (lf 24740957921293)) (node (lf 59927477723149) (lf 9150296712871999160344) (lf 59927477723149) (lf 59927477723149)) (node (lf 8707854107422429315212) (lf 9371810772940340330536) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136905641320629) (lf 950357387842568212) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 83417800140907063963435012) (lf 900809546275553310) (lf 10737877040) (lf 83417800140907063963435012)) (node (lf 103915996995749) (lf 9150503878454858579992) (lf 103915996995749) (lf 103915996995749)) (node (lf 2023623) (lf 17046683706) (lf 2023623) (lf 2023623)) (node (lf 1148555360443547838) (lf 1044951123167608870) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10478164998020038606860) (lf 107214597996598) (lf 7231970444888118886438) (lf 10478164998020038606860)) (node (lf 94905178124558541550600218) (lf 100062001020956) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942183) (lf 9371864823832450269238) (lf 942183) (lf 942183)) (node (lf 3326245) (lf 1044957721713770556) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208417415) (lf 3539291) (lf 87970325921804) (lf 11208417415)) (node (lf 57727649128485) (lf 139647641436176) (lf 57727649128485) (lf 57727649128485)) (node (lf 117111747289221) (lf 9150539910550412492830) (lf 117111747289221) (lf 117111747289221)) (node (lf 16846282987) (lf 1062965519663857672) (lf 16846282987) (lf 16846282987))) (node (node (lf 7527046280383705464964) (lf 810737553325326360) (lf 8781496933888400261134) (lf 7527046280383705464964)) (node (lf 1062952877763625100) (lf 774702702684110872) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1695889) (lf 11543511084) (lf 1695889) (lf 1695889)) (node (lf 7986798647) (lf 122606956314666) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237015) (lf 819747502097350696) (lf 747687701318516772) (lf 1237015)) (node (lf 34638441930803) (lf 86865311154204) (lf 34638441930803) (lf 34638441930803)) (node (lf 16711885013) (lf 139651802185806) (lf 16711885013) (lf 16711885013)) (node (lf 3260675) (lf 950367284923760682) (lf 3260675) (lf 3260675))) (node (node (lf 8191210140627843072142) (lf 10939531322) (lf 855777391849963562) (lf 8191210140627843072142)) (node (lf 33538661785629) (lf 1117002666804314140) (lf 33538661785629) (lf 33538661785629)) (node (lf 1990819) (lf 1144026463994478650) (lf 1990819) (lf 1990819)) (node (lf 3260721) (lf 1071972722945146948) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 1138821) (lf 3309881) (lf 666607515399782408) (lf 1138821)) (node (lf 1351717) (lf 1144030866671910996) (lf 882808885621522480) (lf 1351717)) (node (lf 69823216672799) (lf 94568603549726) (lf 69823216672799) (lf 69823216672799)) (node (lf 16443547845) (lf 9371900858127027437632) (lf 16443547845) (lf 16443547845))) (node (node (lf 92919001391241) (lf 3309933) (lf 8560054939110678544396) (lf 92919001391241)) (node (lf 10994736881380184383522) (lf 9150503874056812068880) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 13490512009) (lf 116559507521576) (lf 13490512009) (lf 13490512009)) (node (lf 16040943823) (lf 122606285078542) (lf 16040943823) (lf 16040943823))) (node (node (lf 26939175837705) (lf 107214463729692) (lf 801722100888240148) (lf 26939175837705)) (node (lf 1089971177462849698) (lf 7379508360984463310872) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 134704738771093) (lf 864785692898099244) (lf 134704738771093) (lf 134704738771093)) (node (lf 1121531563521933528) (lf 122606552809508) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10330573011789929414664) (lf 12080930868) (lf 6936777502612443775012) (lf 10330573011789929414664)) (node (lf 66524279136309) (lf 94561892663324) (lf 66524279136309) (lf 66524279136309)) (node (lf 2056395) (lf 9150485879449511854132) (lf 2056395) (lf 2056395)) (node (lf 3457297) (lf 130856849883184) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1409359877) (lf 3342661) (lf 747672308692598792) (lf 1409359877)) (node (lf 8412526037914533249156) (lf 918813493921284112) (lf 1044938474622779448) (lf 8412526037914533249156)) (node (lf 4362592305) (lf 7822230222052832739358) (lf 4362592305) (lf 4362592305)) (node (lf 15503777959) (lf 1144030862041153620) (lf 15503777959) (lf 15503777959))) (node (node (lf 9597722763) (lf 3375485) (lf 855760899175546892) (lf 9597722763)) (node (lf 33538124898317) (lf 954846689523630104) (lf 33538124898317) (lf 33538124898317)) (node (lf 51132458639373) (lf 819747497601056808) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577880243) (lf 1062965520066510862) (lf 16577880243) (lf 16577880243))) (node (node (lf 3422724115) (lf 774708756708950046) (lf 90170691289124) (lf 3422724115)) (node (lf 33538930286613) (lf 1143997876692008984) (lf 33538930286613) (lf 33538930286613)) (node (lf 103367511432038938879508502) (lf 12080382004) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 892989) (lf 116009617195046) (lf 892989) (lf 892989))) (node (node (lf 2080612379) (lf 16644595832) (lf 9003074047650059616292) (lf 2080612379)) (node (lf 94298575369917379513745432) (lf 17046683676) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 778319) (lf 100062001053750) (lf 778319) (lf 778319)) (node (lf 3522845) (lf 122608297689144) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074183301) (lf 3490133) (lf 8560136001704948105224) (lf 11074183301)) (node (lf 26940786663461) (lf 9150341744470226436112) (lf 9003074060844199149628) (lf 26940786663461)) (node (lf 1630403) (lf 1144001175226892318) (lf 1630403) (lf 1630403)) (node (lf 15638012073) (lf 1004396184519131144) (lf 15638012073) (lf 15638012073))) (node (node (lf 80999653353768227677749252) (lf 819744752043212816) (lf 6936714440123032567822) (lf 80999653353768227677749252)) (node (lf 103915460059277) (lf 6641584554839210524696) (lf 103915460059277) (lf 103915460059277)) (node (lf 12322920488879339946054) (lf 918826689403387944) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 136905641074869) (lf 950363984912433172) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 99516071190675) (lf 954852741804097566) (lf 97867272749106) (lf 99516071190675)) (node (lf 134702322573477) (lf 9150512885654113337368) (lf 134702322573477) (lf 134702322573477)) (node (lf 1777753) (lf 136352327729216) (lf 1777753) (lf 1777753)) (node (lf 1040481) (lf 1071979318001647654) (lf 1040481) (lf 1040481))) (node (node (lf 10551960965571011592206) (lf 918841538581725238) (lf 9002857875967457067046) (lf 10551960965571011592206)) (node (lf 35738222026781) (lf 109955995090972) (lf 35738222026781) (lf 35738222026781)) (node (lf 106994141370981130044981282) (lf 9371900852629469298742) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260711) (lf 1098994320172548156) (lf 3260711) (lf 3260711)))) (node (node (node (lf 22541666164743) (lf 3440993) (lf 6272631652368769122316) (lf 22541666164743)) (node (lf 31339370061833) (lf 9371756716550672252944) (lf 31339370061833) (lf 31339370061833)) (node (lf 8412634141899923931268) (lf 9372062969021915398174) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15772246187) (lf 1098994316682887176) (lf 15772246187) (lf 15772246187))) (node (node (lf 1171471) (lf 107212584730648) (lf 801728704534691860) (lf 1171471)) (node (lf 11215908654132547092496) (lf 774702705234247704) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1646737) (lf 7379508371979579588652) (lf 1646737) (lf 1646737)) (node (lf 16712130743) (lf 14966587448) (lf 16712130743) (lf 16712130743))) (node (node (lf 10268893331) (lf 878307491728326696) (lf 8560036937906308562980) (lf 10268893331)) (node (lf 34638441930791) (lf 1144001175226662940) (lf 34638441930791) (lf 34638441930791)) (node (lf 16711884953) (lf 16643981408) (lf 16711884953) (lf 16711884953)) (node (lf 3350935) (lf 1071972721200316458) (lf 3350935) (lf 3350935))) (node (node (lf 106113677910161) (lf 918839888039215168) (lf 7231970447087142141994) (lf 106113677910161)) (node (lf 95507501207548606221221916) (lf 1144026463994478620) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 7852597349) (lf 116554675683386) (lf 7852597349) (lf 7852597349)) (node (lf 3195187) (lf 1071984268823871592) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1138823) (lf 3440955) (lf 87970057420808) (lf 1138823)) (node (lf 88255274414891845003001860) (lf 6346364587667236257808) (lf 1098981670956531760) (lf 88255274414891845003001860)) (node (lf 140200551833759) (lf 7822194193255813709854) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892455) (lf 954873078608461896) (lf 1892455) (lf 1892455))) (node (node (lf 6198790635083801870468) (lf 3285391) (lf 801717702841729036) (lf 6198790635083801870468)) (node (lf 128654404575394) (lf 9372062961325334003728) (lf 128654404575394) (lf 128654404575394)) (node (lf 128106595131529) (lf 6715425583125804515368) (lf 128106595131529) (lf 128106595131529)) (node (lf 140203773485263) (lf 1004393985898496014) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 79724190736521) (lf 13086703644) (lf 801722101290909716) (lf 79724190736521)) (node (lf 1482805) (lf 9371756720948718764056) (lf 1482805) (lf 1482805)) (node (lf 8117540287063797563540) (lf 9371846803936382615596) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136905708339416) (lf 1004407181514620964) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 10330573028832560971784) (lf 1335354) (lf 855774093315080228) (lf 10330573028832560971784)) (node (lf 31339772715033) (lf 94564442800156) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510321741) (lf 9371864822732938641460) (lf 6510321741) (lf 6510321741)) (node (lf 3227925) (lf 950362887414054962) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2483134469) (lf 3457353) (lf 6936741458422261956616) (lf 2483134469)) (node (lf 10847144912192706764834) (lf 86871082516496) (lf 1062953972912341048) (lf 10847144912192706764834)) (node (lf 4362543153) (lf 819741997492781086) (lf 4362543153) (lf 4362543153)) (node (lf 13282196222757368004648) (lf 116009886015530) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 10403045515) (lf 3506557) (lf 7231970430594467725324) (lf 10403045515)) (node (lf 26941055082509) (lf 6198817661073102192664) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249124504285601153036) (lf 92365419659304) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 8121131123) (lf 116009215361044) (lf 8121131123) (lf 8121131123))) (node (node (lf 7748434236364146507923) (lf 810737553727979550) (lf 1044925284241702948) (lf 7748434236364146507923)) (node (lf 64325255864341) (lf 864774697781821464) (lf 64325255864341) (lf 64325255864341)) (node (lf 2023641) (lf 116560447045686) (lf 2023641) (lf 2023641)) (node (lf 8523800687) (lf 122606687027238) (lf 8523800687) (lf 8523800687))) (node (node (lf 3959644179) (lf 864790095440904244) (lf 1044926379994775590) (lf 3959644179)) (node (lf 94300641436780481642561560) (lf 927840484519739420) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 2089183) (lf 7822284278442500816950) (lf 2089183) (lf 2089183)) (node (lf 3473695) (lf 129756532932664) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1006706695) (lf 3424599) (lf 720654015100207116) (lf 1006706695)) (node (lf 31339370061863) (lf 774698307187736592) (lf 31339370061863) (lf 31339370061863)) (node (lf 55530505183301) (lf 7822320294045380313118) (lf 55530505183301) (lf 55530505183301)) (node (lf 7449976939) (lf 116007603994632) (lf 7449976939) (lf 7449976939))) (node (node (lf 95117487743115) (lf 107212048171024) (lf 846754799298150414) (lf 95117487743115)) (node (lf 130304812884133) (lf 7527028270378879615000) (lf 130304812884133) (lf 130304812884133)) (node (lf 13893165199) (lf 954855486422417448) (lf 13893165199) (lf 13893165199)) (node (lf 1117027414004367540) (lf 1062972117538930708) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 117108257235077) (lf 1144021518340046878) (lf 127554087092280) (lf 117108257235077)) (node (lf 134702859460757) (lf 1116976278525444120) (lf 134702859460757) (lf 134702859460757)) (node (lf 5973385241) (lf 139651399532616) (lf 5973385241) (lf 5973385241)) (node (lf 991329) (lf 122606955397162) (lf 991329) (lf 991329))) (node (node (lf 86441664369572064459407374) (lf 107214598307894) (lf 855777391849898026) (lf 86441664369572064459407374)) (node (lf 4094124085) (lf 139646432919580) (lf 4094124085) (lf 4094124085)) (node (lf 1876163) (lf 918839882200645690) (lf 1876163) (lf 1876163)) (node (lf 3195179) (lf 1062965523287736382) (lf 3195179) (lf 3195179)))) (node (node (node (lf 40134926016521) (lf 3195235) (lf 7010501415318493364236) (lf 40134926016521)) (node (lf 92919941079177) (lf 9371765723749927010320) (lf 92919941079177) (lf 92919941079177)) (node (lf 6912811079) (lf 774711498777133096) (lf 6912811079) (lf 6912811079)) (node (lf 13429720636300764741676) (lf 1004392886252634124) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 87420906365067) (lf 954870333587488792) (lf 1098966279941685268) (lf 87420906365067)) (node (lf 1369129474381381648) (lf 100065759117336) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 1745107) (lf 7084369473998944649260) (lf 1745107) (lf 1745107)) (node (lf 17114783927) (lf 127557510103144) (lf 17114783927) (lf 17114783927))) (node (node (lf 10671546515) (lf 11544059948) (lf 6936741473815424745508) (lf 10671546515)) (node (lf 105015642841255) (lf 819747494782369820) (lf 105015642841255) (lf 105015642841255)) (node (lf 680011) (lf 819754094670823476) (lf 680011) (lf 680011)) (node (lf 3227913) (lf 122607492284464) (lf 3227913) (lf 3227913))) (node (node (lf 105563922088088) (lf 954870336271843392) (lf 9002857878166480322602) (lf 105563922088088)) (node (lf 12685050028) (lf 136347495694364) (lf 12685050028) (lf 12685050028)) (node (lf 7315693637) (lf 139646433230906) (lf 7315693637) (lf 7315693637)) (node (lf 3326259) (lf 1099008065611399276) (lf 3326259) (lf 3326259)))))) (node (node (node (node (node (lf 155653) (lf 3522869) (lf 6272523563778688778248) (lf 155653)) (node (lf 319523) (lf 954873085252239432) (lf 1062947375842476080) (lf 319523)) (node (lf 69823350956091) (lf 6641584558137745408030) (lf 69823350956091) (lf 69823350956091)) (node (lf 15906709733) (lf 9371846814931498893376) (lf 15906709733) (lf 15906709733))) (node (node (lf 79791760605869320014209030) (lf 3228009) (lf 7010510422517748121612) (lf 79791760605869320014209030)) (node (lf 127554691580068) (lf 7379562399781945344016) (lf 127554691580068) (lf 127554691580068)) (node (lf 40136939708425) (lf 9371720700947792756776) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906480301) (lf 950362884863918092) (lf 15906480301) (lf 15906480301))) (node (node (lf 927828394321764490) (lf 107212987154460) (lf 6936714443421567451156) (lf 927828394321764490)) (node (lf 92484965266054652776169490) (lf 116558433779736) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 64327672045637) (lf 94564442914860) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121131065) (lf 1004393987374891044) (lf 8121131065) (lf 8121131065))) (node (node (lf 6715326495144419672198) (lf 107213926907948) (lf 90163711967268) (lf 6715326495144419672198)) (node (lf 1107989974220161174) (lf 954855485616750620) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2056413) (lf 1116991671687921716) (lf 2056413) (lf 2056413)) (node (lf 3244301) (lf 122608297689136) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335435) (lf 3506497) (lf 882793497022201864) (lf 1335435)) (node (lf 99517145063557) (lf 9371630615761105649680) (lf 855781789896474674) (lf 99517145063557)) (node (lf 139650796011678) (lf 105563719991326) (lf 139650796011678) (lf 139650796011678)) (node (lf 6912794663) (lf 1117004865827766348) (lf 6912794663) (lf 6912794663))) (node (node (lf 7379454317793767399556) (lf 3342709) (lf 1044912086343614476) (lf 7379454317793767399556)) (node (lf 26941055131685) (lf 810731499300290584) (lf 26941055131685) (lf 26941055131685)) (node (lf 15772262603) (lf 810740298346299432) (lf 15772262603) (lf 15772262603)) (node (lf 1958121) (lf 122605076414478) (lf 1958121) (lf 1958121))) (node (node (lf 10805715087) (lf 116559171977244) (lf 7010609506107596963860) (lf 10805715087)) (node (lf 33538661834789) (lf 9371765728147973521432) (lf 33538661834789) (lf 33538661834789)) (node (lf 729159) (lf 9150539918246993887276) (lf 729159) (lf 729159)) (node (lf 8523833403) (lf 1062972118612672548) (lf 8523833403) (lf 8523833403))) (node (node (lf 119307817394313) (lf 13423370312) (lf 7231970443788607258660) (lf 119307817394313)) (node (lf 31339638497305) (lf 12885426204) (lf 31339638497305) (lf 31339638497305)) (node (lf 6241820701) (lf 9371900851529957670964) (lf 6241820701) (lf 6241820701)) (node (lf 3424537) (lf 1044951123972915250) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9463472261) (lf 3408207) (lf 6936777487219280986120) (lf 9463472261)) (node (lf 127005875298439) (lf 9150296708473952649232) (lf 9002866895261339729980) (lf 127005875298439)) (node (lf 106115624304800) (lf 9371765731446508404766) (lf 106115624304800) (lf 106115624304800)) (node (lf 15638257833) (lf 950340894362599432) (lf 15638257833) (lf 15638257833))) (node (node (lf 7453250302387237781643) (lf 3441023) (lf 9003056020057410568204) (lf 7453250302387237781643)) (node (lf 33538124849165) (lf 711652307900809240) (lf 33538124849165) (lf 33538124849165)) (node (lf 14832738445) (lf 7822284270745919422504) (lf 14832738445) (lf 14832738445)) (node (lf 7852433461) (lf 1004396185324437524) (lf 7852433461) (lf 7852433461))) (node (node (lf 46731190542357) (lf 107212987383838) (lf 93469226172458) (lf 46731190542357)) (node (lf 93091568025198314593337380) (lf 9371846792941266337816) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1827015) (lf 14227767354) (lf 1827015) (lf 1827015)) (node (lf 140204578824383) (lf 950363986120392742) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 10478020865789331144716) (lf 1116991674574110772) (lf 1044926379994841126) (lf 10478020865789331144716)) (node (lf 32439015923739) (lf 864791188308672540) (lf 32439015923739) (lf 32439015923739)) (node (lf 942181) (lf 9150485880549023481910) (lf 942181) (lf 942181)) (node (lf 3227941) (lf 1004407183125233724) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208302727) (lf 3391835) (lf 738678309214519308) (lf 11208302727)) (node (lf 57727112241161) (lf 116557896908816) (lf 57727112241161) (lf 57727112241161)) (node (lf 117111747322053) (lf 927828391100006430) (lf 117111747322053) (lf 117111747322053)) (node (lf 16846266603) (lf 950367282642059272) (lf 16846266603) (lf 16846266603))) (node (node (lf 112711552868493) (lf 878296495538143256) (lf 7231970431693979353102) (lf 112711552868493)) (node (lf 1062944631225090188) (lf 94568200896536) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1695949) (lf 9372062974519473537064) (lf 1695949) (lf 1695949)) (node (lf 8121147447) (lf 116009618112550) (lf 8121147447) (lf 8121147447))) (node (node (lf 7822230218758660702340) (lf 810740302842593320) (lf 1062952876890751036) (lf 7822230218758660702340)) (node (lf 1098977826827436180) (lf 10603446300) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 5973286937) (lf 116562057658446) (lf 5973286937) (lf 5973286937)) (node (lf 3187075) (lf 1004406082405629994) (lf 3187075) (lf 3187075))) (node (node (lf 8191075032088930599054) (lf 113260637044794) (lf 6936777505910978658346) (lf 8191075032088930599054)) (node (lf 4362575925) (lf 1116998268757737500) (lf 4362575925) (lf 4362575925)) (node (lf 1990891) (lf 954873077803057210) (lf 1990891) (lf 1990891)) (node (lf 3178801) (lf 1044951125180874820) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 548883) (lf 3211577) (lf 6936615357632695353352) (lf 548883)) (node (lf 1368227) (lf 116561319559252) (lf 129749620293680) (lf 1368227)) (node (lf 34638576148511) (lf 756691605259616286) (lf 34638576148511) (lf 34638576148511)) (node (lf 16443613413) (lf 927847082797678656) (lf 16443613413) (lf 16443613413))) (node (node (lf 110512261111943) (lf 3178861) (lf 6936741460621285212172) (lf 110512261111943)) (node (lf 127554691563656) (lf 9371810759746200797200) (lf 127554691563656) (lf 127554691563656)) (node (lf 12101460469257547055112) (lf 109962437656616) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1648386740300103782) (lf 1044957718492545036) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 9346855575561) (lf 1597468) (lf 765693303735009300) (lf 9346855575561)) (node (lf 100617462112403) (lf 6715425574329711493144) (lf 100617462112403) (lf 100617462112403)) (node (lf 102762089264516544363790356) (lf 7527136367765052981292) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 113643491687329514818043960) (lf 950357388916310052) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 31337759285257) (lf 94568939520044) (lf 1062939679261065252) (lf 31337759285257)) (node (lf 35737953558581) (lf 11543085084) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728715) (lf 9150449850652492824628) (lf 1728715) (lf 1728715)) (node (lf 3293455) (lf 129756532932656) (lf 3293455) (lf 3293455)))) (node (node (node (lf 7158066364012550996100) (lf 3227973) (lf 738665109437841416) (lf 7158066364012550996100)) (node (lf 6641602578041397330052) (lf 819734300642738192) (lf 9002866889763781591090) (lf 6641602578041397330052)) (node (lf 4362592317) (lf 139648580960286) (lf 4362592317) (lf 4362592317)) (node (lf 15638257831) (lf 1144027563506270286) (lf 15638257831) (lf 15638257831))) (node (node (lf 2885787659) (lf 3449251) (lf 6936777489418304241676) (lf 2885787659)) (node (lf 33538124898341) (lf 900803493189877784) (lf 33538124898341) (lf 33538124898341)) (node (lf 1679437) (lf 7084369471799921393704) (lf 1679437) (lf 1679437)) (node (lf 7852679219) (lf 950367283044712462) (lf 7852679219) (lf 7852679219))) (node (node (lf 10805715081) (lf 139651063988252) (lf 9003056024455457079316) (lf 10805715081)) (node (lf 64324987412517) (lf 954846689523875864) (lf 64324987412517) (lf 64324987412517)) (node (lf 679959) (lf 12080070708) (lf 679959) (lf 679959)) (node (lf 1007725) (lf 1099000915631702052) (lf 1007725) (lf 1007725))) (node (node (lf 972861642219094152) (lf 1335392) (lf 9002857874867945439268) (lf 972861642219094152)) (node (lf 66524816023593) (lf 14227767324) (lf 66524816023593) (lf 66524816023593)) (node (lf 14832804045) (lf 864791188308705334) (lf 14832804045) (lf 14832804045)) (node (lf 3440925) (lf 116011093688376) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000375941) (lf 3391829) (lf 1098953083654176776) (lf 10000375941)) (node (lf 8486322021408760414342) (lf 7084306408210998558736) (lf 8707908141265799938108) (lf 8486322021408760414342)) (node (lf 1597507) (lf 954849988058759198) (lf 1597507) (lf 1597507)) (node (lf 136904835899561) (lf 950350789967396872) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 42333143965709) (lf 878288798419763216) (lf 846764700405825550) (lf 42333143965709)) (node (lf 103915460059301) (lf 9371657641756916432920) (lf 103915460059301) (lf 103915460059301)) (node (lf 1695823) (lf 9150485872852442087464) (lf 1695823) (lf 1695823)) (node (lf 134706483601589) (lf 116008409301012) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 83418980840614172431630340) (lf 900827138461597726) (lf 103364830920752) (lf 83418980840614172431630340)) (node (lf 103915996995733) (lf 9371864807339775852568) (lf 103915996995733) (lf 103915996995733)) (node (lf 1630359) (lf 113262583201856) (lf 1630359) (lf 1630359)) (node (lf 1148555359906676926) (lf 1062965521677123622) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 85837127663780156267462668) (lf 864791194952532022) (lf 8560136018197622521894) (lf 85837127663780156267462668)) (node (lf 94905178115550791936065562) (lf 1116992771199516700) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 942187) (lf 9371873831031705026614) (lf 942187) (lf 942187)) (node (lf 3162407) (lf 1062965523153518652) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13356032135) (lf 3318163) (lf 846764700271607820) (lf 13356032135)) (node (lf 31338833158153) (lf 7084360451406527102992) (lf 31338833158153) (lf 31338833158153)) (node (lf 125907840311429) (lf 9371900839435329765406) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040943819) (lf 1062972116733624328) (lf 16040943819) (lf 16040943819))) (node (node (lf 918828891648401546) (lf 819744752580083736) (lf 9002857862773317533710) (lf 918828891648401546)) (node (lf 26941055115281) (lf 7084324427007554584600) (lf 26941055115281) (lf 26941055115281)) (node (lf 1679561) (lf 136350985551916) (lf 1679561) (lf 1679561)) (node (lf 16712130803) (lf 14966587440) (lf 16712130803) (lf 16712130803))) (node (node (lf 2080579607) (lf 878301994170105896) (lf 747687701855387684) (lf 2080579607)) (node (lf 31339772796967) (lf 954849988058529820) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564368537) (lf 14227865684) (lf 14564368537) (lf 14564368537)) (node (lf 3285391) (lf 1004410480452206634) (lf 3285391) (lf 3285391))) (node (node (lf 8191210140077751713934) (lf 13087014970) (lf 1044928579018096682) (lf 8191210140077751713934)) (node (lf 4094074925) (lf 1144024264971190300) (lf 4094074925) (lf 4094074925)) (node (lf 8929278100447367282850) (lf 954876376337989690) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309873) (lf 1098994320709419076) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1204357) (lf 3326265) (lf 6936642379230459625480) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 136352529055840) (lf 1044938474622779440) (lf 88253503491431971867082756)) (node (lf 106115691372703) (lf 6641602572536254922782) (lf 106115691372703) (lf 106115691372703)) (node (lf 16443547813) (lf 1116998268757999680) (lf 16443547813) (lf 16443547813))) (node (node (lf 110511187435657) (lf 3342701) (lf 8707628891700623392780) (lf 110511187435657)) (node (lf 10994736873683535806474) (lf 9371864802941729341456) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 14564270277) (lf 11275075624) (lf 14564270277) (lf 14564270277)) (node (lf 17114718439) (lf 950349690858405902) (lf 17114718439) (lf 17114718439))) (node (node (lf 1224988445433233416) (lf 100066497314844) (lf 81367618945044) (lf 1224988445433233416)) (node (lf 8929043885775664726162) (lf 7822230218754297856024) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134705007206549) (lf 9150449846254446313516) (lf 134705007206549) (lf 134705007206549)) (node (lf 136905708437736) (lf 950362886474530852) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10330573028832560988180) (lf 13087703092) (lf 8707664933691781955620) (lf 10330573028832560988180)) (node (lf 35737953558569) (lf 864785690750451740) (lf 35737953558569) (lf 35737953558569)) (node (lf 2056347) (lf 9371846808334429126708) (lf 2056347) (lf 2056347)) (node (lf 3522833) (lf 134155384815664) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2483101701) (lf 3375433) (lf 6936723444023752441864) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 79171279880208) (lf 1062952873400696888) (lf 8412526040113556504708)) (node (lf 35738222010417) (lf 810734800788160542) (lf 35738222010417) (lf 35738222010417)) (node (lf 9076870068535266164902) (lf 9372062998708729348180) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10403029131) (lf 3391869) (lf 1044912086343680012) (lf 10403029131)) (node (lf 59927477723179) (lf 83569326391320) (lf 59927477723179) (lf 59927477723179)) (node (lf 59928551661581) (lf 9150404808059149271080) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846315699) (lf 1071972719321268238) (lf 16846315699) (lf 16846315699))) (node (node (lf 10134659219) (lf 878296495940796446) (lf 801730904363253796) (lf 10134659219)) (node (lf 64325524332597) (lf 7379562404179991855128) (lf 64325524332597) (lf 64325524332597)) (node (lf 1777875) (lf 136351522422836) (lf 1777875) (lf 1777875)) (node (lf 7852630077) (lf 122606686961702) (lf 7852630077) (lf 7852630077))) (node (node (lf 1946378251) (lf 17046986878) (lf 6936741474914936373286) (lf 1946378251)) (node (lf 94300641436780481776877608) (lf 819754091852234780) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1040479) (lf 1116992771199549494) (lf 1040479) (lf 1040479)) (node (lf 3359007) (lf 116011630624824) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221666949) (lf 3539285) (lf 8707709954294892953608) (lf 13221666949)) (node (lf 31338833174565) (lf 9371702673355143708688) (lf 9003083068043453907004) (lf 31338833174565)) (node (lf 1663171) (lf 7822284265248361283614) (lf 1663171) (lf 1663171)) (node (lf 136904835670185) (lf 116007603929096) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 81000834017446539126980612) (lf 878301992559493136) (lf 6936723447322287325198) (lf 81000834017446539126980612)) (node (lf 130304812884139) (lf 6715371531134182948888) (lf 130304812884139) (lf 130304812884139)) (node (lf 12322848423038629232654) (lf 9150503887250951602216) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 134705544077493) (lf 950367283447365652) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 117108257235091) (lf 954870333990141982) (lf 846774597218435122) (lf 117108257235091)) (node (lf 134702322573461) (lf 954846690329395224) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510288981) (lf 139650862661696) (lf 6510288981) (lf 6510288981)) (node (lf 1040449) (lf 1098994318696153126) (lf 1040449) (lf 1040449))) (node (node (lf 10551960982613777399830) (lf 954863187500105782) (lf 801734195516145706) (lf 10551960982613777399830)) (node (lf 4362575931) (lf 116553870163996) (lf 4362575931) (lf 4362575931)) (node (lf 1892581) (lf 1116992771199860790) (lf 1892581) (lf 1892581)) (node (lf 3309863) (lf 1099000917242314812) (lf 3309863) (lf 3309863)))) (node (node (node (lf 40134925950983) (lf 3514795) (lf 738667307924226060) (lf 40134925950983)) (node (lf 57728186064937) (lf 7084369458605781860368) (lf 57728186064937) (lf 57728186064937)) (node (lf 8412670170696942895236) (lf 94569274638376) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9224444023324234301610) (lf 1004384090159480844) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 43431850270727) (lf 864780748853870616) (lf 87970862792724) (lf 43431850270727)) (node (lf 1369129474381414440) (lf 9150359763266782461976) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 113263389507728) (lf 7527082324569524437036) (lf 113263389507728) (lf 113263389507728)) (node (lf 17114783987) (lf 122608164274236) (lf 17114783987) (lf 17114783987))) (node (node (lf 10671562903) (lf 92369916264488) (lf 765702099828031524) (lf 10671562903)) (node (lf 65425170178103) (lf 774711497837576220) (lf 65425170178103) (lf 65425170178103)) (node (lf 761931) (lf 17046683744) (lf 761931) (lf 761931)) (node (lf 3547567) (lf 1098994318964588586) (lf 3547567) (lf 3547567))) (node (node (lf 106113677861009) (lf 918841539252813888) (lf 8560136020396645777450) (lf 106113677861009)) (node (lf 106115557138605) (lf 113256140750876) (lf 106115557138605) (lf 106115557138605)) (node (lf 7047258181) (lf 1117009263874179130) (lf 7047258181) (lf 7047258181)) (node (lf 3227955) (lf 1099005866588143720) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1204359) (lf 3506491) (lf 801728703729385480) (lf 1204359)) (node (lf 88255274414894044026257412) (lf 83572547584016) (lf 1062953972912341040) (lf 88255274414894044026257412)) (node (lf 105565935550622) (lf 774706003769131038) (lf 105565935550622) (lf 105565935550622)) (node (lf 7449944167) (lf 9371900862525073948744) (lf 7449944167) (lf 7449944167))) (node (node (lf 7379382255801213173892) (lf 3342703) (lf 76969572433932) (lf 7379382255801213173892)) (node (lf 1053936882281627786) (lf 711652306021744664) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15638012041) (lf 810740295796162600) (lf 15638012041) (lf 15638012041)) (node (lf 140203773452495) (lf 950352989393338382) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 88520417992845) (lf 105564055535644) (lf 6936777493816350752788) (lf 88520417992845)) (node (lf 33538930286643) (lf 7084369463003828371480) (lf 33538930286643) (lf 33538930286643)) (node (lf 9003002018649834406036) (lf 7822338316140471222316) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905574121688) (lf 950367284521107492) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 88520954929301) (lf 1597498) (lf 1044925280483213348) (lf 88520954929301)) (node (lf 66524279136297) (lf 1116987273641295900) (lf 66524279136297) (lf 66524279136297)) (node (lf 794717) (lf 7822347327737772490804) (lf 794717) (lf 794717)) (node (lf 3277077) (lf 855781791305809970) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630618117) (lf 3375437) (lf 74770549178376) (lf 4630618117)) (node (lf 10847144904496058220550) (lf 6641539514444890226704) (lf 1062977062656868408) (lf 10847144904496058220550)) (node (lf 11806208975238779568176) (lf 7084369466302363254814) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 13282128667113555558440) (lf 130856044576863) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11476787339) (lf 3539325) (lf 8560136003903971360780) (lf 11476787339)) (node (lf 59926672416805) (lf 6346391613663047041048) (lf 59926672416805) (lf 59926672416805)) (node (lf 12249124504285601103884) (lf 1116985074618155048) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7852679253) (lf 950349691261059092) (lf 7852679253) (lf 7852679253))) (node (node (lf 1220629) (lf 878300893987373086) (lf 1098968479770247204) (lf 1220629)) (node (lf 33538661720085) (lf 9150449835259330035736) (lf 33538661720085) (lf 33538661720085)) (node (lf 1777815) (lf 12214599734) (lf 1777815) (lf 1777815)) (node (lf 8523735103) (lf 846767994981285926) (lf 8523735103) (lf 8523735103))) (node (node (lf 10671579283) (lf 878307492533633076) (lf 801731996895559718) (lf 10671579283)) (node (lf 34638710399027) (lf 98962489376796) (lf 34638710399027) (lf 34638710399027)) (node (lf 1826975) (lf 864791190456238134) (lf 1826975) (lf 1826975)) (node (lf 3490079) (lf 129757338239032) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617319431) (lf 3473751) (lf 6936615359831718608908) (lf 2617319431)) (node (lf 26940786663433) (lf 100065222246416) (lf 26940786663433) (lf 26940786663433)) (node (lf 55531042054213) (lf 900806793335734302) (lf 55531042054213) (lf 55531042054213)) (node (lf 7315742763) (lf 122604673761288) (lf 7315742763) (lf 7315742763))) (node (node (lf 112709673787531) (lf 734173610880778264) (lf 855761998687109134) (lf 112709673787531)) (node (lf 130303739076749) (lf 7822176175558769311768) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714383) (lf 9150539916047970631720) (lf 16040714383) (lf 16040714383)) (node (lf 9150688575524852891828) (lf 1071972719723921428) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 117110136316053) (lf 774711505823563816) (lf 134151156957240) (lf 117110136316053)) (node (lf 134702322458773) (lf 1143997876692320280) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288969) (lf 116561923440716) (lf 6510288969) (lf 6510288969)) (node (lf 991297) (lf 950357389318963242) (lf 991297) (lf 991297))) (node (node (lf 105014166282395) (lf 1144021519950659638) (lf 882798990016774186) (lf 105014166282395)) (node (lf 33539064438813) (lf 900825483422728220) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876131) (lf 954868679756480570) (lf 1876131) (lf 1876131)) (node (lf 3244331) (lf 1062972120357503038) (lf 3244331) (lf 3244331)))) (node (node (node (lf 40134926082057) (lf 3228003) (lf 8707601870102859120652) (lf 40134926082057)) (node (lf 128104447402149) (lf 864770297587777552) (lf 128104447402149) (lf 128104447402149)) (node (lf 15503794375) (lf 7084324435803647606824) (lf 15503794375) (lf 15503794375)) (node (lf 15906726061) (lf 1004393985764278284) (lf 15906726061) (lf 15906726061))) (node (node (lf 87420906365063) (lf 89620398997528) (lf 6272631656766815633428) (lf 87420906365063)) (node (lf 11215908654132547092496) (lf 10201022488) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1728707) (lf 819749696624312364) (lf 1728707) (lf 1728707)) (node (lf 16577781943) (lf 127558315409512) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159251) (lf 13087637548) (lf 7010528450110397169700) (lf 12282159251)) (node (lf 105015642742935) (lf 92362869375004) (lf 105015642742935) (lf 105015642742935)) (node (lf 614427) (lf 9150404814656219037748) (lf 614427) (lf 614427)) (node (lf 3293449) (lf 14160429104) (lf 3293449) (lf 3293449))) (node (node (lf 105563922088080) (lf 105564055797824) (lf 8707718980185845383210) (lf 105563922088080)) (node (lf 105565801316524) (lf 139646433230876) (lf 105565801316524) (lf 105565801316524)) (node (lf 7315693605) (lf 1144050653250650170) (lf 7315693605) (lf 7315693605)) (node (lf 3375413) (lf 1099008066416705644) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 90119) (lf 3408183) (lf 630578717843881992) (lf 90119)) (node (lf 352291) (lf 109964249792584) (lf 103358120001584) (lf 352291)) (node (lf 35738356211743) (lf 6715371534432717832222) (lf 35738356211743) (lf 35738356211743)) (node (lf 16443580645) (lf 918839883542921280) (lf 16443580645) (lf 16443580645))) (node (node (lf 79791760605869320014209028) (lf 3260777) (lf 765688905688498188) (lf 79791760605869320014209028)) (node (lf 1044928033423917192) (lf 7527136352371890192400) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 48933166948361) (lf 98967321215016) (lf 48933166948361) (lf 48933166948361)) (node (lf 130307497500845) (lf 1004406080392364044) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 927828394321764486) (lf 92369915805724) (lf 8707601874500905631764) (lf 927828394321764486)) (node (lf 92487031319406406334308386) (lf 10201333784) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 64327672045589) (lf 1116987273641410604) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528306077753) (lf 950352990869733412) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1253401) (lf 864785697394393132) (lf 846766893926055972) (lf 1253401)) (node (lf 1107986125593821334) (lf 92365419511836) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1827019) (lf 1144013269854797876) (lf 1827019) (lf 1827019)) (node (lf 3293453) (lf 116011630624816) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597579) (lf 3547567) (lf 1044923083607834632) (lf 1597579)) (node (lf 125906229469349) (lf 756683904920027152) (lf 1098976173398360114) (lf 125906229469349)) (node (lf 1581121) (lf 116558836432926) (lf 1581121) (lf 1581121)) (node (lf 16040927463) (lf 1144026463994642508) (lf 16040927463) (lf 16040927463))) (node (node (lf 1138699) (lf 3252619) (lf 1062926485121531916) (lf 1138699)) (node (lf 33538393350187) (lf 819738698689249304) (lf 33538393350187) (lf 33538393350187)) (node (lf 15772278987) (lf 9150395800859894513704) (lf 15772278987) (lf 15772278987)) (node (lf 1941737) (lf 950362884998135822) (lf 1941737) (lf 1941737))) (node (node (lf 88520417976457) (lf 116561319460892) (lf 7231970434992514236436) (lf 88520417976457)) (node (lf 33538661834773) (lf 864774695634288664) (lf 33538661834773) (lf 33538661834773)) (node (lf 974937) (lf 1116987273641721900) (lf 974937) (lf 974937)) (node (lf 17114816755) (lf 1071972720797663268) (lf 17114816755) (lf 17114816755))) (node (node (lf 720660063086346376) (lf 13826023502) (lf 8560136017098110894116) (lf 720660063086346376)) (node (lf 66524279119913) (lf 13422362652) (lf 66524279119913) (lf 66524279119913)) (node (lf 761933) (lf 1116991671688233012) (lf 761933) (lf 761933)) (node (lf 3522841) (lf 1062965522482430002) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10000343173) (lf 3457359) (lf 846751500763332616) (lf 10000343173)) (node (lf 819747502366670982) (lf 9371657637358869921808) (lf 8560172059089269456956) (lf 819747502366670982)) (node (lf 106115624304800) (lf 864777994169171998) (lf 106115624304800) (lf 106115624304800)) (node (lf 136904835915945) (lf 116009215262728) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1155085) (lf 3506559) (lf 720657313769357326) (lf 1155085)) (node (lf 59927477723173) (lf 7822131139562495524888) (lf 59927477723173) (lf 59927477723173)) (node (lf 15906480269) (lf 864783493874843688) (lf 15906480269) (lf 15906480269)) (node (lf 112434528969722038816768052) (lf 116008409235476) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 46732801155093) (lf 864780749256523806) (lf 846770199171924010) (lf 46732801155093)) (node (lf 93091568025198314593337364) (lf 7822338305145354944536) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 2023647) (lf 786490) (lf 2023647) (lf 2023647)) (node (lf 140204310388927) (lf 1004407181648838694) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10478164980977407000588) (lf 1144013272338382900) (lf 1098969576328593446) (lf 10478164980977407000588)) (node (lf 67623924949035) (lf 918834384642424860) (lf 67623924949035) (lf 67623924949035)) (node (lf 827459) (lf 9371846809433940754486) (lf 827459) (lf 827459)) (node (lf 3260709) (lf 950367286131720252) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355786375) (lf 3440987) (lf 765699906978791436) (lf 13355786375)) (node (lf 31339370061861) (lf 9664462864) (lf 31339370061861) (lf 31339370061861)) (node (lf 125908377215173) (lf 9371873817837565493278) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906726091) (lf 1044951121154342920) (lf 15906726091) (lf 15906726091))) (node (node (lf 774698310208405636) (lf 10939990040) (lf 8560136005003482988558) (lf 774698310208405636)) (node (lf 1062952877763674252) (lf 6641602569237720039448) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 13893214353) (lf 100067101294636) (lf 13893214353) (lf 13893214353)) (node (lf 7986896951) (lf 122606687879206) (lf 7986896951) (lf 7986896951))) (node (node (lf 954862087049461892) (lf 810740296400142376) (lf 1071960076145508412) (lf 954862087049461892)) (node (lf 1098981675319459988) (lf 810734797835190300) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 8120901657) (lf 13825212494) (lf 8120901657) (lf 8120901657)) (node (lf 3227907) (lf 950363986388828202) (lf 3227907) (lf 3227907))) (node (node (lf 8191210140627843104918) (lf 116559171977274) (lf 8707664936990316838954) (lf 8191210140627843104918)) (node (lf 4362575917) (lf 1144019866924613660) (lf 4362575917) (lf 4362575917)) (node (lf 1925315) (lf 109957605818426) (lf 1925315) (lf 1925315)) (node (lf 3211569) (lf 1062965523690389572) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227961) (lf 720657313366704136) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 1117009266760155220) (lf 134148203675696) (lf 1400995)) (node (lf 69823216705591) (lf 9150341752166807830558) (lf 69823216705591) (lf 69823216705591)) (node (lf 15906676933) (lf 9150512907644345892928) (lf 15906676933) (lf 15906676933))) (node (node (lf 84122371432581) (lf 3195245) (lf 7010528436916257636364) (lf 84122371432581)) (node (lf 1400875) (lf 9371846788543219826704) (lf 1400875) (lf 1400875)) (node (lf 12101532535098123534344) (lf 112161460944936) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1648378493627318350) (lf 1099000914021089292) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 26939175854093) (lf 98966985670684) (lf 6936741465019331723284) (lf 26939175854093)) (node (lf 133602945179827) (lf 810731499703140376) (lf 133602945179827) (lf 133602945179827)) (node (lf 102762974726248130400632852) (lf 7600923344060025405484) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905775554793) (lf 1004400584444756004) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 48932092846101) (lf 107213927219244) (lf 1098968476816900132) (lf 48932092846101)) (node (lf 31339772813353) (lf 810742494416699420) (lf 31339772813353) (lf 31339772813353)) (node (lf 2056403) (lf 7822320306140008218676) (lf 2056403) (lf 2056403)) (node (lf 3375377) (lf 129757338239024) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1089541) (lf 3260741) (lf 6936714436824497684488) (lf 1089541)) (node (lf 8412526040113757855906) (lf 79168729743376) (lf 855787287454646328) (lf 8412526040113757855906)) (node (lf 35738356228145) (lf 6715425577628246376478) (lf 35738356228145) (lf 35738356228145)) (node (lf 16040911015) (lf 9372062995410194464846) (lf 16040911015) (lf 16040911015))) (node (node (lf 5033271307) (lf 3187075) (lf 7010564465713276665868) (lf 5033271307)) (node (lf 24741897609229) (lf 918817891967795224) (lf 24741897609229) (lf 24741897609229)) (node (lf 42336231399437) (lf 7527091329569755938856) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846332147) (lf 1044951121556996110) (lf 16846332147) (lf 16846332147))) (node (node (lf 720655664502898824) (lf 756694358199435294) (lf 747687708834709540) (lf 720655664502898824)) (node (lf 64324987412501) (lf 83569326637080) (lf 64324987412501) (lf 64324987412501)) (node (lf 581655) (lf 105565196386356) (lf 581655) (lf 581655)) (node (lf 958573) (lf 950352991003951142) (lf 958573) (lf 958573))) (node (node (lf 972865490711134344) (lf 1597536) (lf 8707718976887310499876) (lf 972865490711134344)) (node (lf 66524816023577) (lf 786460) (lf 66524816023577) (lf 66524816023577)) (node (lf 14832795852) (lf 900819985864540214) (lf 14832795852) (lf 14832795852)) (node (lf 3473693) (lf 122608163455032) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11074117765) (lf 3424597) (lf 7010609499510527197192) (lf 11074117765)) (node (lf 1035927981061849222) (lf 7527028265980833103888) (lf 8781695117560772362300) (lf 1035927981061849222)) (node (lf 565315) (lf 86867861520414) (lf 565315) (lf 565315)) (node (lf 16712016073) (lf 1004393985495842824) (lf 16712016073) (lf 16712016073))) (node (node (lf 42334217707533) (lf 13087408144) (lf 882793497424855054) (lf 42334217707533)) (node (lf 95119232770189) (lf 6346436649659320827928) (lf 95119232770189) (lf 95119232770189)) (node (lf 61028197556295) (lf 9371846801737359360040) (lf 61028197556295) (lf 61028197556295)) (node (lf 136905641205973) (lf 122605479067668) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 83418980840616371454885892) (lf 918841536971112478) (lf 127554087092272) (lf 83418980840616371454885892)) (node (lf 134702859460787) (lf 7822347312344609701912) (lf 134702859460787) (lf 134702859460787)) (node (lf 2023575) (lf 116561118134336) (lf 2023575) (lf 2023575)) (node (lf 1148553160883421374) (lf 1062972118746890278) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10478164998020038557708) (lf 878307492667850806) (lf 8707709970787567370278) (lf 10478164998020038557708)) (node (lf 94905178124557991190806554) (lf 1144014369366392860) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 876611) (lf 954863183003811894) (lf 876611) (lf 876611)) (node (lf 3211559) (lf 1062972120223285308) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1122313) (lf 3375457) (lf 1044923083876270092) (lf 1122313)) (node (lf 57728185999397) (lf 810727104206766096) (lf 57728185999397) (lf 57728185999397)) (node (lf 8412670172896167502018) (lf 1116979577060327454) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040943787) (lf 1071972718918615048) (lf 16040943787) (lf 16040943787))) (node (node (lf 918828891447050372) (lf 878301993096364056) (lf 738678309751390228) (lf 918828891447050372)) (node (lf 35737416605713) (lf 7527046284777389129752) (lf 35737416605713) (lf 35737416605713)) (node (lf 13758963857) (lf 139649520484396) (lf 13758963857) (lf 13758963857)) (node (lf 17114800375) (lf 116010423418930) (lf 17114800375) (lf 17114800375))) (node (node (lf 3691192343) (lf 92369915953192) (lf 6936723459416915230756) (lf 3691192343)) (node (lf 31339772796951) (lf 86867861291036) (lf 31339772796951) (lf 31339772796951)) (node (lf 16711885001) (lf 136353669906516) (lf 16711885001) (lf 16711885001)) (node (lf 3293443) (lf 1044951123436044330) (lf 3293443) (lf 3293443))) (node (node (lf 88521357598865) (lf 900825489529700416) (lf 1062942977796014122) (lf 88521357598865)) (node (lf 4094074909) (lf 112156629106716) (lf 4094074909) (lf 4094074909)) (node (lf 1876069) (lf 113256140750906) (lf 1876069) (lf 1876069)) (node (lf 3326257) (lf 1062977069569114216) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 8707529810309797806088) (lf 1335429)) (node (lf 88255274414894044227608610) (lf 139651063988320) (lf 1062952873400696880) (lf 88255274414894044227608610)) (node (lf 140200686117047) (lf 6715389548831227346974) (lf 140200686117047) (lf 140200686117047)) (node (lf 15369543845) (lf 1144019866924875840) (lf 15369543845) (lf 15369543845))) (node (node (lf 110512261177481) (lf 3162479) (lf 8781415867995595816972) (lf 110512261177481)) (node (lf 90068884532266470469812234) (lf 1116971880478933008) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15638012101) (lf 136350717116456) (lf 15638012101) (lf 15638012101)) (node (lf 16040911055) (lf 1004392886386851854) (lf 16040911055) (lf 16040911055))) (node (node (lf 1225005488064806920) (lf 107214597963804) (lf 846758097833033748) (lf 1225005488064806920)) (node (lf 1089970077883973778) (lf 810731502253277208) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 134704470204565) (lf 9371810775139363586092) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905708437720) (lf 1004406082002976804) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 84628054252196339615170568) (lf 12215148598) (lf 9002812838871671652388) (lf 84628054252196339615170568)) (node (lf 35737953558553) (lf 918828887084204060) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956932425629850) (lf 918833286473154612) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3178773) (lf 116010422566962) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630585349) (lf 3408201) (lf 8560036922513145774088) (lf 4630585349)) (node (lf 1368103) (lf 1116971880478375952) (lf 1071960072789655608) (lf 1368103)) (node (lf 4362575929) (lf 9150395795362336374814) (lf 4362575929) (lf 4362575929)) (node (lf 1908841) (lf 1144050653250650208) (lf 1908841) (lf 1908841))) (node (node (lf 11476770955) (lf 3416479) (lf 1062926485121597452) (lf 11476770955)) (node (lf 59926403964941) (lf 1116976278524887064) (lf 59926403964941) (lf 59926403964941)) (node (lf 12249124504285601153092) (lf 9371765736944066543656) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 9224480056519836713138) (lf 1071979316391034894) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10403094675) (lf 10940039198) (lf 90170691354660) (lf 10403094675)) (node (lf 31339638464533) (lf 7527136356769936703512) (lf 31339638464533) (lf 31339638464533)) (node (lf 1827033) (lf 139650057355316) (lf 1827033) (lf 1827033)) (node (lf 14020074998952721350716) (lf 950357389050527782) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 3959660571) (lf 17047249022) (lf 91263223595046) (lf 3959660571)) (node (lf 94300641436780481776877592) (lf 98959939239964) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 778271) (lf 1144014369366425654) (lf 778271) (lf 778271)) (node (lf 3408159) (lf 127557509644344) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221798021) (lf 3359063) (lf 8781496930589865377800) (lf 13221798021)) (node (lf 22542605918217) (lf 6715389541134645952528) (lf 22542605918217) (lf 22542605918217)) (node (lf 1613893) (lf 864777996316704798) (lf 1613893) (lf 1613893)) (node (lf 9150634525732254580904) (lf 122604673695752) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 81000834017453136196747268) (lf 89619861815312) (lf 7010510423617259749390) (lf 81000834017453136196747268)) (node (lf 130303739125901) (lf 756688304174596120) (lf 130303739125901) (lf 130303739125901)) (node (lf 12322920488879339945998) (lf 9371864816135868874792) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1117027414004498644) (lf 1044951121959649300) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 117110136283283) (lf 89620801650718) (lf 1098976176351641650) (lf 117110136283283)) (node (lf 103915996881045) (lf 9150539907251877609496) (lf 103915996881045) (lf 103915996881045)) (node (lf 5973385289) (lf 116561655005256) (lf 5973385289) (lf 5973385289)) (node (lf 8523817057) (lf 1099000915765919782) (lf 8523817057) (lf 8523817057))) (node (node (lf 10551960982613777399822) (lf 954870335600754742) (lf 93462246850602) (lf 10551960982613777399822)) (node (lf 33539064504365) (lf 6442926108) (lf 33539064504365) (lf 33539064504365)) (node (lf 1925349) (lf 1144014369366736950) (lf 1925349) (lf 1925349)) (node (lf 3326247) (lf 950367286265937982) (lf 3326247) (lf 3326247)))) (node (node (node (lf 22541666230281) (lf 3539297) (lf 738667308461096972) (lf 22541666230281)) (node (lf 57727649128457) (lf 819734303461523472) (lf 57727649128457) (lf 57727649128457)) (node (lf 8412670172895966150788) (lf 6641602578033813061672) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1941613) (lf 87970326142988) (lf 1941613) (lf 1941613))) (node (node (lf 43432789811215) (lf 878307490654584856) (lf 846764700808478740) (lf 43432789811215)) (node (lf 1369121227708629008) (lf 9371720692151699734552) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1728595) (lf 7822230229749414133804) (lf 1728595) (lf 1728595)) (node (lf 16577880247) (lf 122608298491966) (lf 16577880247) (lf 16577880247))) (node (node (lf 10268893319) (lf 107213658783784) (lf 6567806592340562624548) (lf 10268893319)) (node (lf 65424633258023) (lf 11274616860) (lf 65424633258023) (lf 65424633258023)) (node (lf 1007709) (lf 139654620758136) (lf 1007709) (lf 1007709)) (node (lf 3178761) (lf 1099000916034355242) (lf 3178761) (lf 3178761))) (node (node (lf 864779649745617040) (lf 927847087293972544) (lf 8707709972986590625834) (lf 864779649745617040)) (node (lf 12886450356) (lf 116554675683356) (lf 12886450356) (lf 12886450356)) (node (lf 7047258149) (lf 1144030862041055290) (lf 7047258149) (lf 7047258149)) (node (lf 3277107) (lf 1099005867393450088) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1335431) (lf 3178813) (lf 87970057486344) (lf 1335431)) (node (lf 99517413531813) (lf 7084234350616960499728) (lf 1099005860212703280) (lf 99517413531813)) (node (lf 139650863194294) (lf 9150359766565317345310) (lf 139650863194294) (lf 139650863194294)) (node (lf 7047274535) (lf 1117002666804510792) (lf 7047274535) (lf 7047274535))) (node (node (lf 7379454313395251101828) (lf 3482023) (lf 846753699786522636) (lf 7379454313395251101828)) (node (lf 1053936882281627786) (lf 756688302966538264) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8560262138234951729288) (lf 7084360464600666636328) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1144045712696983758) (lf 122605076348942) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 9731956877) (lf 107215269134364) (lf 9002812830075578630164) (lf 9731956877)) (node (lf 31339638579237) (lf 7822239225953552613400) (lf 31339638579237) (lf 31339638579237)) (node (lf 9002984002601856041108) (lf 9150503889449974857772) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056315) (lf 1044951123033391140) (lf 2056315) (lf 2056315))) (node (node (lf 88520954929289) (lf 12886237248) (lf 1062939679261130788) (lf 88520954929289)) (node (lf 66524279136281) (lf 12080021532) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510321693) (lf 9371873829932193398836) (lf 6510321693) (lf 6510321693)) (node (lf 3293461) (lf 950363986925699122) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2483200005) (lf 3391821) (lf 846751500763267080) (lf 2483200005)) (node (lf 88859811120682653817520134) (lf 711647909854298128) (lf 1099005860212703288) (lf 88859811120682653817520134)) (node (lf 106115691421857) (lf 7822239229252087496734) (lf 106115691421857) (lf 106115691421857)) (node (lf 13282196222757367775272) (lf 1004379691844468744) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 13624270987) (lf 3359103) (lf 8707709956493916209164) (lf 13624270987)) (node (lf 33538393350157) (lf 86871619387416) (lf 33538393350157) (lf 33538393350157)) (node (lf 13758980237) (lf 1144006672785031208) (lf 13758980237) (lf 13758980237)) (node (lf 8121131093) (lf 1004392886789505044) (lf 8121131093) (lf 8121131093))) (node (node (lf 46730922074131) (lf 819744752982736926) (lf 91270202916902) (lf 46730922074131)) (node (lf 64325524299813) (lf 9371810764144247308312) (lf 64325524299813) (lf 64325524299813)) (node (lf 1728711) (lf 136351656640566) (lf 1728711) (lf 1728711)) (node (lf 115457101795695841518534718) (lf 950362886608748582) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10671579275) (lf 954862087988478004) (lf 6936777503711955402790) (lf 10671579275)) (node (lf 34638710399019) (lf 1116991671687872540) (lf 34638710399019) (lf 34638710399019)) (node (lf 1585320401457348696) (lf 9150449851752004452406) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3522847) (lf 130856044576824) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617368583) (lf 3490135) (lf 6272559594774731063308) (lf 2617368583)) (node (lf 57727649128487) (lf 105562780467216) (lf 57727649128487) (lf 57727649128487)) (node (lf 97926681079912863791333380) (lf 9371846796239801221150) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449960491) (lf 950362884595482632) (lf 7449960491) (lf 7449960491))) (node (node (lf 112711552835723) (lf 878288798956634136) (lf 846754799298215950) (lf 112711552835723)) (node (lf 130304812884109) (lf 756688306724732952) (lf 130304812884109) (lf 130304812884109)) (node (lf 131405532717199) (lf 9371900844932887904296) (lf 131405532717199) (lf 131405532717199)) (node (lf 1103514964915290292) (lf 1098994317488193556) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 810731505810817156) (lf 878296496611885096) (lf 855787294031331388) (lf 810731505810817156)) (node (lf 846776247694688404) (lf 9372062965723380514840) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 8120967257) (lf 13690994764) (lf 8120967257) (lf 8120967257)) (node (lf 794689) (lf 116009885696042) (lf 794689) (lf 794689))) (node (node (lf 105014166282391) (lf 105564055535674) (lf 1044928579018031146) (lf 105014166282391)) (node (lf 4094124077) (lf 918839882200645660) (lf 4094124077) (lf 4094124077)) (node (lf 1925351) (lf 105559559241786) (lf 1925351) (lf 1925351)) (node (lf 3260715) (lf 1071972722542493758) (lf 3260715) (lf 3260715)))) (node (node (node (lf 79790579942186610048679940) (lf 3342691) (lf 6272640659568023879692) (lf 79790579942186610048679940)) (node (lf 128104447402121) (lf 79171280125968) (lf 128104447402121) (lf 128104447402121)) (node (lf 8486430125394151096454) (lf 7822194198753371848744) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130307900154029) (lf 950352989259120652) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 711647915559436422) (lf 107212585041944) (lf 738671705970737172) (lf 711647915559436422)) (node (lf 1466419) (lf 105563317338136) (lf 1466419) (lf 1466419)) (node (lf 1990867) (lf 9150404810258172526636) (lf 1990867) (lf 1990867)) (node (lf 2039929) (lf 129757338665068) (lf 2039929) (lf 2039929))) (node (node (lf 10671546503) (lf 819749701120606252) (lf 8707628904894762926116) (lf 10671546503)) (node (lf 135802505322663) (lf 864783491727163420) (lf 135802505322663) (lf 135802505322663)) (node (lf 104576584825608356753915930) (lf 9371765743541136310324) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3326217) (lf 14965735472) (lf 3326217) (lf 3326217))) (node (node (lf 864779649745617040) (lf 107215269396544) (lf 9003074050948594499626) (lf 864779649745617040)) (node (lf 1564735) (lf 1144050653250650140) (lf 1564735) (lf 1564735)) (node (lf 7852564549) (lf 7822320312737077985344) (lf 7852564549) (lf 7852564549)) (node (lf 3391797) (lf 1099009165123027054) (lf 3391797) (lf 3391797)))))))
set_option maxRecDepth 524288 in
private def p35522 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x106c1c2495f8d961b442f6495da69a4dac64286ef0b7625743a7841918ee30024aed36b190a31ec63e86ef0b761ae44ae895f18ee300420c81f116ea32043a58acf0b5606dc1f086af0ac24d7c63f8c798d9e4dfa63bcb7518f606e41f0936918ee31fc3698c7898ef4dac6428c7b07c216ac0dc86b9190215549ae8149028a31dc56786cb0da24d629b4c5ab0d72154c2b9856b159e31fc9afc14526bb13e49ae4c79a6d6321463d87230dde16ec9af895d12be31dc9c2874b0b0a1abc9c18c7926d21c6c30386dea7070da42069382a70b06e42db83ff082e31e492d83010f7a06c443a881c98fb31f4640538386360c4c1ed9381860248a263ec75f18fa4d7c225537f8d224df634a85eca6f715cc0d5537987220de29bbc8c110dd4dd62b99350837f06fc07d81e4a6c7156c27c9362904b21d441253738de64dc62b7864f0e354dbe334829c917f230445f536d821a071a9afd35f18fe1b4c1fd536b8ea632029b4c6f30d9215ac20b871b0e961d3c3138595269d4d9e0dc87230b6e05c4180840d0792206445b87b703a922d645b88b4a6cb16dc20181b903a921361808346906f213445b8836a6af15cc9ab484f915a213a9afcc8126be1d4c64248c3916e230a9b1c50f032a4d8642688b70f454d7e5ba8c7b036e169427c83d10d720fec36586d126b22b3c2ad814526bb143c9adc84f115a1eb40e453598dde25744af857326a61c6a9abc1f102ea06aa9aac6270e914d4e37785bb0c8617b439486910e914d460bc81aaa69f13ec36792830bd94d363af8c7ca69721d43de5349a4e607229a3c8b70f554d160bc86fb07094d0e0d992632683072499fc7b511821ea299ec6ef26771b4c99cc56b0e2d4cde2b085be8433010c10c53358b5a119428d53338c6618c42a853318df61d2a997c5f30e0618ea452c20d0c66229298fc20f263d4cb63028688a65717f433d532988660bd2993c7a70f814c963ed88b10fce0be2991c7c311621f9c17b429f841e02dc169829ea583080c1e182b125814c86256867aa63f19a405b82d7053d31d663a8c8707ea322a98ed2c90f854c161b9862126094c563169314a6371c2c31d53198182165a97bc34f0e2903c610892f681db03b400980f0a62f15cc0d652a98c5e19bc954824ea62b01a41275313896a19ea986c21126194c4630986d8a61f197c98447cd80be080c3e6823d0b82172410b930126111f3610187cd0f9e22bc45887c10fb6085c2e19308a61b04e41aa929ea617080c2fb870b042e0ed43e188b110194c260588294a60f078420e53058406095411d5303889e12d42315301a5621f0297fc01101fd20c64368830a5fb4b0c3e052fb889e142423052f98422177c2f2824f003a0c6297bc01b0046093c2f08318a5eb080c300833f042d4bce054810f01a54bc602a851702cd4a1633e85ec914b01b4126477380aa4a1238ec77311491c5638a853b0e394bbe3f48885914e2212976c207077e10ac1f9478391621e0a975c7dd0ed24a3a3b1c763001d4ba6034829d0bbe093a973c10f05e54b96102836d060d4b8e3e688af0fca0bca970c6710b2d4b7e4538890a5bb4af417d447788a2132423b52db889e17fc2848462a5b3082c029835704694b5e383863e8fe30a8c22786890bfe1424256876508c51e9e45787f08eeb1dd43d352d588a211da969c06d0aa1228e44d88a2a5a30bd4417d2c9111d1db633486888ecb04cc3568209105220bc3b2876d0fe21e7445183090d8e0e7c0a652cf8416013c16c822ca58b197410380ad096a4b12966c06904954b2e3c192c991621f9a963c2470492006c2ef82a0a58b4a4c14a48958ee62252961c8af0f994a8610580570c2e08ca3e8c4ad25411da63b487d090ff174c3b9887ea583197414947d98fb21d943f282f4a57f0bd495ec7cd115e1f9295dc20b0c2a1ac411a801506294a561059294a57310bc17a52b78f9e4ad645887da903f04cc18247f78eda1fda1f9c1c3015a0acc1f982912562207a3c0d2b10f014ace22880570c2e11ca3cfc45100ae185c23a47718ee21e7a958c8af0fb11fce45887f2a55f0824004805906120da412652878412098c1b69286a55b4a3c955c7cd0eca220431d5287a50e002418452a980360a72953c8930f0f21b43c352a58f0a4a8e453882ca543223433d529f8d620c5a94ec20b00ae185c118529b8a122bc294cc8910f8b229c3e252978bfa00fc10e52958c2a1ac418b8015046921f63b4887d0ba54a4e33d87d9115e2232948c4b51c114a3e103805f0479041e46087b4820b041400d8106963b0e741d88b1ca51b017430f823c9f1302f433482a09077227c41d4f879f123e1c2a8528b837e00b2944c435063a0eca943c61f047d4a1622885170c2611da941c66d0cd6165a940c571035949fe2b881aea4fb21c4320c8b7109918fe32085c10c7d49ee0df80c4a4f3169428681c724ef213c45687aca4eb167c0e385bf24e71eac45b88708973128425c44a9895213823a1c5bb0aa21d0c2cb527182ba06b2937c6b5062d40c6818903d04c6410a936c66f054149ae0cc87a18f6a23043d052698df6108a933c573035d231e3de8875118d499637e85ec836306dc1ec83c8834f06c429e81a6a4c716dc0d9925ca4c30c041bc525f8132127a92ec40724b705c40ea40b9816a02e42cb52598406086292bc04d01d1) (ReplayFast.packedGroup 6 0x118a10bc203042d0876101821c89ab16cc26a450f89f2143a285c4f90a15076e2db81da83a716dc0e941d98b6e076239fc5b50e7d13662d984d889a716cc26944d78b66135a10dc203043508561018214900b209c402486390ea218a42cc87510b11ec643a87b08ecf229c3b3479b914e1e6a3bdc8a70ef5203e453880e90cf22c4433482b916220aa3ccc8b10f311f0e45887c290f322c44474841913e21023c9c89f0f25216e456885a90db22b44554801915a200242ec8b710b920fe45b883e8fff22dc3ff48619182218240bc8c1102d2086410889c90d720844454833904220ca3c6c86d0f191df6436877c9023226c408479d91361e722e9c8af0ba51d8e457876290d322bc44b478b915e1e2a2e9c8790ba5219e43d85d28aff21ac2bf486590ce15fa431c8690afd2186431857e90bb21942bf453390ba14ca42fc8610a65216e42d853290b3217c299476b90b214ca007c76b001d1d9e3b3800ea827187c11fc205047d50460b881d58b6e0752a07c561271511962b485ad08c950360ba81e6a4bb16dc92e53558b764d52a05c57327b54da61089368a5b7010496d5315841a4c52987c207261d4b3610692cc9f13083c7c4529f84224a7a94ac35325294aee1a992ba895316e4254526f842249ba936c20f24d908d610582348467082c119446f88a211ba23ac45108e91ade27f86b68277140409d422f841608ba118c20b046108b6105822c849b0834126424f841a093a14cc20f0531092e106824a849308341244247841a091a290c4fb0a41146e27d851a8a3f13ec28f44ab88aa12aa238c45108e1502605a925688e71144239447f88a611fa150c20f05410a6e107829a853b083c14e44e18b7213823a4c5bb0e911d362dd874c862f084418b431984220c6218ac21106290c46108831086270844189540782f2499a0f5c5bd03d507962de81e483cf16f40f341e98b7a07a23a5c5bb0e951d3e2dd874ea71f1bd49c754058e521c9c34a940398fa257c38a41ed8b7a07b2a00c3ff27bd4ffe23e8550a7fb074c2be84d482cb00740b2533782de2b3e2b085b103322b3c99b53fb8c9e1c4a9fcc04501354d5637c9354a7ef18a432b53f5a012420c13290bc93130cec1a19198930f15ac4c389890ea6345c9f9c6ef0e2e1c6c9f5c6c918f94fa69ce87b6a7cb06ac0d78155274906fe2de81bea5bf06041c24d03873605bc9b14cf18dde1c6a07ed3e31a22340c07e8d12905b19ec96f882c81fb15bc2aa898713121d4c68b86ef27ce03f467893e927c9340e68893e30f56342c9f585350a7615cc5768d031a254fc62d581b707c20722681c07d028a155c2d5898713121d4c68b8d03036e0f849f0935f074a0e6c35c871519e233ec321864918fa4e4418786b6a7d74fac68853ef8d8a4f9245dc85311754fb635c8714a7d7344c68593e30b56261c4c487531a2e1bbc07e93e719e20fbc2ab93cf27d306dc68153e78dde1c5c38d86cb18f903f635c871681f703ec07e802ca593159c2d592c8a7cb16ac1f793cea7c734543ad8d12a7c34d4c0c853df8b6e05b40ea53598b4a05149ac4c7f841631fa41cc56500fa49aa412c8ad10711ef63de882508794f7609e83648f67209c3d947f5914e1fd2461c3a519e120664618818a7b71bcc38d53d98e4a103c0d853318b7a106c99840e381c600b2286c4f90a194f5e06681caa6bb16949ae53d58ae61c5a9e9c20b06c14f4638d862b0aa14f3e0a4935ca79b1bbc38b53cb829207229e2c361278a0d8a3b7c00f10da1dba9e4c6050bd94f1e03b8198a4b716dc209925aa78b014c118536f812a069a3c8d3470f21214e43a88528f2b209c3ca48439182210a0cdc20f26dd06460cd852903214f0e389938f18f94f0627c855902921b0c2d2850e88cb13ec232533589f64cd29dfc479091d4ef629e854f0e2d4eee37886430e254ee62dd86ef0e954e362ad938ca76f05d42de81ef03ca06bc0d580fb276d40c68dd827920614ede0a993a4a76b05140e4451d89f614729d9c5ab02864dac9d6d34d03294b2627c8145275932060db83d9028607221c1c1490b4a1b0c9ae43818702153c1c147ab8f5632023edc7db25920bca9d8c1790ada06aa9d7c4f9275b1afc28753ab8b56159c35f935ea753137408253a7812a49fa9d2c08f011200b29d1c1b927430de41e4939f900e4e7645b8818a73713e422c850aa73311e442bc8c110ae14ca9cbc6f50df217b29cac325226d211e44f8846a72701e40cc538d828a0652930c6e507264982641c6bf26c51eae3d5875b190506c618081b08a3b057428e53898de61c5a9b5c14307de0722642c52f032531fe305822e8b7f15742df47ab8f564dac6424c7b85fe0e123dfc8270f7d2dd68ac9169067244e2567c8730f4b22b43d2495d8de21bb42f648a1914e22823d5cb7512ba1bbc38b8c810b6215cc567856b18fe166463d933710e222dc3d581b727124e340e453778b7610640f385950e951ed69bb87b4a7231ca439385eca71f13fc39386b6a71b0f8463d538b8b6216fa9c4c6ef12ba1c5c2b9856b159e051463f538789f616b428e451989f61472232c4650a314e1606381caa70713ec28c536982720c429acc1b707a607229a9c1c9269b4d1c3d15341836605b49a081d4814b1e840ca40a3814600440524c7d8c924d4a63bc6370e3525764ae8c809803)) (q (ReplayFast.packedGroup 6 0x1bcc0a28983131e263469484170e9634246824983828a16944c1943b2941260e37984170e961d3c39487270d2a05142d2844307f652c44c1497f971a348c4bf81450b4a260467e8d2702de0e7c6414981828a16943ad94b11a0d25fe07e8b8d1a4605142d2897f131e263467e8d291a0a26140db83e1183a2e549ae497f81fa2e346918a5703f2051452c897f13023404377841919f21d2c684c1b707c21c9c9ae8c7d27d929660a285a502de2614a508d090f5a4d1c0db83e10f4a213c438935d271a064c28685bf0d720e6c03784571a3629643d549858dde10643a7874b0d2a1a44393844302de05141e883fb130606dc9f8935d0f5a1ae43d28715271a1944a534983930a260ca0154b398fa1c52a57c62d049d295e0a285a5021607cc52b94af183252c69f8943ba68e50eaa57c1450b4a52c44bf89811a022e54a5754b1828a1694a5786b90e621c54a2d86510f5a1eac3d2839b271952be0d981450b4a143c4c4884b07a2041ca00d40108852e5637786b90e621c5458e86430c922e52a56c01301394db60b681b30ab605142d2906f0a1e212c42a81070f664db40e953e38aae4f8aa55d4890f5152a602780e6913b02f444e54a787361eaaa52c7b327e23412a51c16f028a16941f081b727e226243d686b90f4a213c9c681930a1a0e6c037807908ae1eac52c8d18a9434fc4684549f87c2103458e5427a84e13629b1c39126c54f1e1c8819487630ec49e3549d816e0a72a4dd37f0e91526622a85968dc3210c3705497820e21bca4754958ea2349aa49c75b15e952463779370a91f16649c5548d820e21bc2df464d8c9a1c52a45cd1115d552260838d10a90f1bcc9e684170e361d2c3a786d1290b189c9c854838e961d3c9e6871b0e521c9ca40c6270c0e17b2a3fd3910e9151f60278234a8f71834a3cc6630bd9343e07b8d0f09ad51de32a871aa8eb03dc08a5473882e4e443a55435837250d252bc16f02da295c0f98c169a4751cc57885611a4551ce2ad855515e551c603b92e8a8df20cc3e5546d80ee1674974469d8d3a1a6c2f6546b8c1e11ca424c7490e961a2c1ff884909b1496e0d9925aa8d306cc0ea485188fe154225ec50b10a212f2a33c72310c1212642487bf03ad51963d48107108650e6a1c81d2a8c7178436c54618c2611baa2fc177013d517605980e6a8b706cc0e454598d321d22a2bc4a110c14abe02884709a2f153c0d54d158c2611d2689c0f703ad03f668980fd0eb61d4c68a8d170dde51549574d0d88f23432a2ac57328a7194438d545180d2093aa27c7b52715513604981a6a8971bbc3a45449812606ba2a6c5390a9a06b2a23c64d0bd9511630b92d4a503026494054438a9e06baa20c175035d50f6a1e850ea87f1434a1ec641287721c49c554398a5e1352a1bc2250059344620681b92821343e2be81d2972b4e441ff874a930f019414240fd9a26343c68980fd130e3442576c41b03cd03f65ca8aed028a344c2cf856119f621c432080fd0a1d50d620893dea867014423940fd81fa1ae435f8d152863194438a506fa0de143aa17c14720de50b2642c82509191246248848f0a123212a16c5a3028e1b142874c0183021bec600542b84861bf431a535fa6be2052420c4bb10821ebaa14c0610139509e42387baa84b131c0755423809a039a0c8d36103211bde37b830f0d6d02e605c80eaa84314cc41d848ea83f196c2f8863d0cf621e4441541d808e0272a0dc02302bd20de24888370a1504ee0be813aa8330114075801b0139137e94184df0955505e0b7839f0331505631d886711054ff60258470a553060c95453e582da06cc0e953e388b2143425b885190822142462c17b00590c3642d88c50e7d04ee186813aa79f085c9b5c7cb26bf21ac31d534f8d724d0633b87368dc311e426c46db8dc2176436d5337a4b24c7417e530b8afa1352984c6fb0e954c0e3048472a0df4d840c94d0f8eb63452686c4a109a5342e1a8827d070d33ee2cf940e98ef152c38d4acf8de6093a52cc56f0caa127c2a5871891871d9c3c240fda6061eac5768c7714b201dc5ca85ab01fa13ec9f1856b159e342c05188c31a1a03b40669002918715942d684e51a26343ca07847910e620943d2848d08ae230a567ca5900ee193c2768d131a1a03b4a0792e9019a21dc67d900320de39e43ca86f3092604645678550a607080463bcb950b5603f49f1856b0f562bb42798d0b00fa15942758d0f1a2611e4a0792e910e633ec41286f318ee123a974c39b266d230e2b593831186146a963c0670aa14b162349382959f09d40b58acea55f344c5ca80fd130e4f8a461c13d0da6230c0c852a982fa00b23f8c3230fe14a5e364934ea51b16cc9fe52798ada4f9293ac57327cd49c62d293ce963b16dc9a049898b4a4d7a3b2c3230ec92306137930a916f083495743f3840e0fca458c4f924f122be2d89274915b16ac9b548ab856e4b12453c341131116fe2d885be8433180c10c489f841e4b1a44ec20f25d1226e1029308912f17ec981488f841e4aa2445c3ad1639207e104881e90f70994946487584064a5a413c56d24e1075e2db81d68473081411c430984120c22183c209060d0c2e104830a860b0824182423d840a08f211dc20504750a5610382948523081c1484297840e0a5a149c2070525117e227845e88c3113c2304463889e) (q (ReplayFast.packedGroup 6 0x3fa62dd85bd191232642088c029db739b476d8ffd1fd235ae28b94fa8fd7552473d95531ad61faaa99d2bf047535ae78495331e16556c6b58f289e37108c78d4d6b8b7616f42118f1b0cbe1cf42198d6aaab73c2ca998f090b7216ec2de86270d3e19642118f1b086635ac3a98d50aa670fd435382e2aa57188411e4d6b854635ac08595090162047c74b4d6b8b7216f40828e970b7216ec2de8c2d1ad603dc53547ebaa923c8473d82a3063654ac0c39533084e3c4c3f58f0aaab3197ca8447eb8e161fac1dd552b8b7a54ac771555788423c6aa99c5bd2a663b8a3f5c2f510221faaaaac43b1e25554eaa48e7b05ae3c9416987331e2d55462dc85bb2a7319bca9c554f8b7216ec33786270d3d553630e868caa93087caa4954b8b763262aa4c21f2a8f1d4c64a5545817a49b295ec6212579550e2098caa99cb33943a98ce0aa8304b40fe553f835a07eaa9ec86f291f1554a47553b8ea63042a9cc62f0d3d54de088953594aa1d4c5285533825607f2a98cb7f2a5f0f8465c552d80c20402a95c12b03f154a60589509aa120bcaa93c62f2599549601d8214aa4716e42de80bd00d20422a8ed51d1f723dfc1358f12aa4315cc38d551f86660cdc8d6551daa3a3e2c1378f0aaa3b099c13a8f20aa3715bc2b980a0aa3302f414e5517806a4962a8ac5fd2a22544e94c867aaa1702b4a85551180764962a87d2b308e6012c146550d89324acaa85c65f05ee54265ca8294aa0f017c30f92bd85ee4af411e48338b82172433d477f90661dfaa82c0ad0529540ea81911b067a4642a81c327064a440a1bcc39106f15406391840d0b5606cca0887b7268e4e7445a81cb079653fe15b8736a9fb153c3a4874b0c5e0df412754d1808a046ca6854fb893618240258474897b155c25e40bb826e02ec01654f98a4a14bc9c587b503a918e637286390e1906a62b6808f02b606a2a7bd09f230e0b2490b54f585360a8405b82eaa5cb1ab497254f38e3206b4a78c04b0c12126c23954ef859e013c07754ed874e0e4c1d48ad4a9d7005c01280e6a5ff4bfc07454e98cde5272a73c69909e95396008801d02c1538e12c825f230d53860d0809aa9bf0124a6ec6110461536e4eb89e91a222552a1ec555287952c638590b090ef1c2c8f447958f2a21da0f3c1f103cd525e2aa9496a4e30f6493853ad8c2a08ba402c6c3100926364c687b6a3670abc8c2518fa4e6072a402d3c1029221544028348a30346048d982ab231d4816337829aa3cf30dca588c42a32b05bc8c1c561275945de8bb9183240a0a948ca518385560ac48c15177a3ce475415e9176a44f489ca6d919706764402a6dc339066e447a913d22722360d0c8c843838ab20e0aa6cc611045d535e2d480d1039951463179450839f34140658a7e838b07142bc81ce89af135c2bac575271553563a6874f0df24e4207dc41901f5534e02894d1816603a2a67c0b701d1533626e86a88bd7177400b85eb02be1b6428c54cb87e2072a2bdc7bb108e1ee42db80f708f2216c2bd84d4a993159c0ca54c3a706530c28c54c7a69a4fc2359c3130d6a1acc3a554c58a324e0c09c94c380aa057aa60c7511b514cd6999824ea51715a499a40fb82f603ea0bfd24d0912492207dc0fb02f607ac0f4817f251552fe9cb874e81170244045802c9a0f013c68354bd8166040a6d5c7531b5552ee322864b0a9651faa5cc63d10d61f2aa5bc2bd22f94d9e1ed9366a96b4fa41e4417b837a05ec0f34b5f8ea62d7aa58c30118a1529ea37845ea94b1d445fe54a38bee4cda401d3c102920f641808802a94318f404094958efa22229d6c1430b3e4eb46405261808a03a2404d26110123442a49c16f02da30ba462c17f118902960a2855b03660292a45c16f02da2da2a13c53b0a7a4ddaa10c4190e954e662d99398a82f16cc23c9420a80b06cc9ef54038ace01e4a0b526182e24982429c14710a520269a58808a7db509c0ed44bd8b42116425e53c78eb63102930c40d24c102960b880a52821200e4018346a73f200c42650cba1964f1c9cf91d9058a421a9e3c2a505760ae4846539f855a0abc84f50cba196461c83a82b322e9432e8659073057e45ea9b1c2a5057a0ae48fb5353855a0ac490b50cb85520a9c83c50ab826a0612694d21b21560acc8f1416580220592693c0531a47185411a4d1b82da02949ef462b80aa4b52186c479061918a631586290aa134662cc850e9a1315542ad85571681341e30882dd046934062de85bb084933f60b781949907116428649859c621d4471948538b4626123fec8bf0ff9200e4298802909b0f6c426437982de0c0420786e927b24e7c1bc4b95a56a1f9a57bc1b70b560f840e54af3a0b6402c08990ca892312446744a5b87224eca52cc3fb0885295e0a193c6931b4d1c0e549818d161aa24bfd353032505a63d8881c82c705a400a816289232e3407e897f09221d4c57944919a4612444c0949489230514691898d0de64dc43a98d191a0a06dc1f093f113121eb435c88250f4a1c5431b86510f5601f4248498d828a16943a98cfd1a0a103c1f094a3163a296c0f98c1c930b05bc362936292ff348c5c680fd12fe2bcc57b949311ca238c2d28aeb036e4fbc573898308322af4a27841729162ba24c1c6ef0e9650143a7497f9a462e3407e897f130605144c08d272592529442a49839a46) (ReplayFast.packedGroup 6 0x1cc47fb43618a8a3d0a084c00502121ccc35182511f1e3ef4139827504b639b47f88f4f00ca189c12542d39d9e1cc41ae8fc2821309447c18faf04b609cc7a18e751cc1001600295472a9500163c58361000a0b4c06382a30636087c17582e10842042474b95250f9621ac7628eb71d4a3b8c3538eb09dc717dc30e931a9d8b3a5ca9287c30fce1f0496184271d8a4b9caa48f7f1e6a3c6c13f8f8b1a020da44604e979dc63a5a084d523017a04241414ee39e523c2c21392e7021e1fa43b495491e0a3b8c7878f1b8d4e0a32787cf130a8e14dc13f8f210e361c2c0968a689d8b3b147c94ef9821a016c03f48c7918e1cfa3c5c78b06c13bde5c58753170d3b9e3988f949d8b3ca475b9525263a4b9a75fc36d16f51fb63998f8e8fd7017c95e478b800a110a1b0c00525ea0d8476284299eee3e0c2148f7e86c3001416980c70fda0b8417587eb06c216ec2de89a30f1616042118ef68f1719a410885bd0f1607ec0498283051a181431685ed061e03c415044218d423e1a1b0c4211aa210842dd8753000a1fb42ce83610eb638621b0c35f06c204f435c86d3287a384a6b5cbe70ea62f8a210c0051ad6108475f84098b7a3b9c2058409080a30ea773c5bb0b7a3b9c6db840318893b9e2dd85bd0802101c6294ec5800a3afea5c8f849ad7151c2a492f50709350e21b84391efd1e2e2de81fc884316ec2de84208ee71e1c06942d79f5e10ec7c140058a8e16ec2a485bd07ea001416b821f06960d5c3f592f5070a1e2c3b98403080a30423c5c5b90b7615242de85370846041477b81fb024206b216bc2d707ea16ec2de8f1b07ea0b5c3c58f0a94ab104c2078c468f1755542c0c5bb0b7a350c61284111aa9001616982d714aa3a5c05483f505460c6c2dd85bd1e1616047738001000a00e475f955506b60d341798f2d1e1e1fa43f286ad0fea1e2c184830b01f20da4206955694ab0fd43f6c21f0fd61fb42dd875519c51fb63af87eb8b761de66658753198d16062c082d707ea16f472595411dc5160616b82d3054601bc52a80a9021a1fac3bc877d0f061fb406a85811e1655541794581895a0fd416985490b7a160429b822904560b6c1ac8357035a14640fd92d51dfe12d477c4a5585ae0fd42a485bd0a6e3a5c1ab81ad03f63a4a3f5c06f05ae0fd416980c70b7616f402d810d00fe061c0fd812f1dc6087c5268a510eb2295216bcfe91ad60a8c16983f505ae01bc18d95250f821e9c2a485bd0a6e3d6c76287eb2a7e3bb27f4cd6b06360a8c16995250f921df43e092c30076084c1fa82d71fd23e4c9608f352a9e548c74f554f8b7a016c086807f030e07ec77652c180ba54aa7f4c5bb0b7a3fa42118f849fd301bc7f452b9881a378a7f4cfe92a9e55441434ee78b7a042c08781fd1d253a2e063828f05c939d6032862f049535ae16b83f50b7a395caa08eec8fd70c6c1ad834d1efe3e547bd83c306d61ab4183443386e608ea16bc31b05460b4ca9287c30fce0fd416b9329054654943e187e71dcd0b5e1fa92f485a70a8c18d85bb0b7a1fac16b83f5086635ac16f82d31cea3b1474584231fb93b1697a8f849d170a8c16f8e8b0f861f9c3e588950f824ac41698ec50cba0a5405880a70bfa0bdc33d810b095a03a400880452582390a762c5bd1d8939d618d8e8b0f861f9c2de95531cea3b1617b810b03fa3baa73ac31b1d161f0c3f387c125623b1473a92b91cb93b1676292b91d493a2e1018219042a085c01f85f70c023a2a762c31b1d8a170c32e82170f861f9c95c8fbcaaa7395c7c78f5b1cea17f432e8e9f042e4c047624d6b85463a046b587c30fce554a960c5b90b7a029c0018101042a042c9914ec581620a52219c4331d0210cc3f582a305ae0fd416f82d31f1e3d6c97a8f850cba17f418d8035042a1f2c44a87c90efa1f0495885b9052a001c33d84ad25823dec1a68ec91efe0634041807f09023b12219c31b0fd60a8c01a82150f861f9c16b83f50b7616f4aa9843308463b9e2de82f7021607f477b4433863600d410a87c30fce1f0496184330b7216f4085811103fa3a4c059810100b201a4773823906e63bca219c43305e5554e15182f70b7a042c0fe8e78aa5b017411f54b988723f12995c0651d1f09fc746c49d013d39d62dc85bd01663a3a2a2c7331e9d04262dc85bd00c2042216bc2a30fd6151473a831b05ae3a349954e8b8bfa3a2a995c2a30fd6151473a831b05ae0bd42a285bd084e4cac21a81fd1de54cae2de81fd1de93dde215842f1f5d3db632d932a9db7197c14a4ec5821613d2747c11b2a593a3608582f68c5717dc30e94b9042d132630e863c85af080c15187e90fca1f149588219042a085c0018035007e17bc2e185f70c0217f474582d7052a3db47628f770992145c3154e8b9db63fc273ac5450fd60a8c73a4d6b842a35ac10b4e759d0e0c6caad8d6b2aa608526b5c6011d1e17dc74686031d1600d401f8e3f1ad639d2aadce870636085caa9c7c30fce10e417a554980be54aa798cf31261e3a6a97ac5bb0b7a108a2a2c7eb2a920a8c18d85b90b7a3a047c192f505c63d6c2a287c125864ac43518f93261e3a7c059810900d20164a958f34aa87019401652f59d020b5c7c787331f053e1eaa882848ee716ec2de8c092a8632fa2a2c2030a8a151c2a485370432085497a8f87007e3e5426487731d91)))) (q (q (ReplayFast.packedGroup 6 0x2496492892700593f8e48b89150059021e0ae944c810b021400080869fbb06e4a334fd582f251227e5c36706be1ac418c4fc5927e25040164c838b42320a315c26b0c553f0e16495148c730e7431c4fbd84be541a7dcc5a927ad3ece2ad942e94af05bc52b43b18ace0ec27ccc2a92a093e5602394e09f270fd42214f8f86464b927c5c59928793e1e19d951e9f0b0a949a94f7f8b3e516a7a9c5bb1ea5145e309851683cf05d40f34f7b80d653f27bbc0b729dd2bb60c08aec9ed3156ca1642198406086244bc03d112d3d862aa8599287d349e1ae8d2689bf1be437a939126fe1d32269c47909a502fe2cb80bf09bd3d6e1b3835f0d621b5a7abc1ef02ea06bc0df93a494031d7c3ad8a009ea713f422985730dde15427a7d235216212d49184f47881a266279dc5610ab6283279ac3f508953cc637795209e5b489c891831f22113ca622884530ae2127a792c65105153c8678d91ef057a475a78dc2a505624832789d4f505c53c3e2b8845108a6194c92f4efd8b7613f422986fb1df9344e2088d129e1716648c7948e9e1306dc2a34f058ad6146a77fc57309fa114c3798efd82f2154277ac17526f53bce1ec81b703913bb667d927319013a960a38143124d3a4ea4b81d49d1306041c44e7b882e4d1273cc21f051939a62b794769cc315cc9e645178a2e11d24c4d0ab026a00440af45498c8e511a2a3c55b13111516313866b0bd911de05e866f05391026008801b01d50b5e028860f08ed0ab600282d701fa102473d85451f063c2c15682c71eb64c7c7c74545800a0b5c07e84091cf6151478b82a705823c2498f8f248a8b001416b80fd081239ec15c82a51d4a4c7c7b244099de639e42048e691cc110261a88545000a0b5c07e85470a923a4c97a838508123f147448f688a8b0d7400285451dd719a414d4e79800a0b5c07e8eed1dea39e415382c11dd64c7c77f4e93800a0b5c07e92f50a8e15241c284091f0a3a4c7e24ef3800a0b5c07e8ef30462013c02980491cc239e67768ef5057e39e2779c6110c2a1512744c2b31d113b9e33a85ec90f7081443d4ee3a64e0c2a767c06501353b262ef829c9d63005c0774ea59f9e3e0c15e8f169d3f013ca6e4e9385820a9c7494e9b816e0a6274bc60b009e08c2749cfdd263e3da2743d3012a493a0e14187aa9d0318b41244e7d8d5a0c2a73dce7d1d023a1c15c8e7a9cfb39f478582bf1e2d39f615d82c51f050b5e16b8427000a0fe2738c6070cad39b60dc93de9cd316f40fe809303f539763058e5c9cc315242de85372a7d39761408e57809208c21b0c27f06c1394e3e4877d00fd393e154950a9c97393c7258f0b04da395a725c27304ce392a727cf7f1e2609a472e4bff97f61d4c5ff4e438eae2fca6a1ca3714721d5c51a4c598ea638525f3cbe317ca1d5c5f342d79a860b5a61ec7531bc5295650188ab8ea627fa3f6c62d049916062dd85bd13c2280c2088948885b03dc74944098b7616f4204842d14aa4ae462c442d881216ec2de8c3d1b8210446d644058bf622aa1b0c62d00ca0932084c65d052900162de85bb02120fd421180050fda10142a385490b0e0d841a58384827718bc1244109821204ec002442b80d2091a084c109000a10b4721842b1d36096c752442b8b7a16e4082842b0b02390c0028109085610b47278005021210b42a385bb0a9216f422187311ca60d4c1c384249ca73f0c12d8f569c870014084842b085a3cd47218e5704c23dfa721c5bd0b72042474f81050b030484225442d84a216e42de842d1d3e0414966862d1f163dfc13c8e5702423bb2216c251085a1604758862d0496019475282731c85160613a8ea4885b09442dc85bd020a4b34316842d02423bf413a8ef2885b39847298e6888574bd4216842b29721fb2215c42b0b01398613b82731f7110b697a8f85085a1fb2727ce4f04a609747254e4f9c9e09a47824a8d951a1d4c5444d4d9a9a03dc52f44298cb619ea202c5bb0b7a10146a5840b184510162dd85bd0806101461641098212398421484430b0139860848fc5000a39843988fe29cc3161c2a3854906a60e141b04e5384ea09dc72e436184a23e147d9825b04e609d41b08f469c7f1d7c3aa8d748fdb16ec3c5cd510ee71d4c6aa410982124bd22c5c03903861dca2c3d51d0b161e2c2c38f7e8b17547412887ed1e15042600282510212162ca8e878b0fdb3c4c12d82731e0a3b14725478b84a2094c13382691e763b1472e458b82123dfc78580050b0f095413682512a3a3cd47628e568843019412543618492091c31680651cd10b4e032824682130014084813b9f5e3e0c730825b1e8504261b08109084e0c6c3c582dd02763b9c7ad8e8106a60d747bd8ec907820fca09dc73106c20c6c09d8e8305a63d847e183f306a60f047cc413b86c2162c0798587018a08a400282510546096c1398275084204ec7a98e7d1e62043c992413b80ca04ea210ce3f1ce2394c0879325261d04ee105858b048e092c2f1862d005a10841ae813a8f1700142a385490a8a0d4c680878b070d0d8600282d11d2e0d84730878b8fda1e2c128827304ea39b4032824b0c5a1ccc7f84e6d8e6639b2730c2511f063ebc13982751cc23f2c762c0651d6f18b412545458a8a3f543978fce9d2f3a5c7c1825b1f5d3a5e3f6825b0f171ccc7de45458e661cc47fe44219f96) (ReplayFast.packedGroup 6 0x54b42e583088eff17d424480850efe117ab18c291256e08eab17d50705ce08b29bbc1f102ea1bbc9bb562ba6ee14ecb15562d8ae658ae0d781ab00c2011c05d46d584161b5411956298092589e3058232ac4b07c42244299817a0a62b11c50109f6059ab10cfb70e0a3fd2b0fc6b10625587620a8448ac3706e40b8840d03b558662d380cd28762bdaaa7c35d2a9d585e02d8031021a0202b0ac5f510f6117c41587ceac27044c81055d990aa1ecc0e254f7a9ee576228ec56d0a3910ce12d8432a37b0c041c791bcac23168c1f495e6a907105c37d856b290557de36f8f050db147fe1a582cd2bee0c5c01191feac1f00e40e180d2ac1b12d4b05c0a901a9582602f823cac0f019413d80a0ac0b46148ce825f22d944ee899913704ea44ea881d103065e4682a7bd60529ee0ae415d90bea9ef581485382c529ed581616382c9057a427aaecd6052bb241d416594f6abb30b04aec5605a31a41f415f91a8a29f453c135826722b5453e8a7826f2295580e9998850ac0319c414d55ff82862c72afec5b30b36515aafdc4fb09fe1b7a267c52b099e2172afcc6fb054219c43a441d990de0762afbc01500260b3414e85e5062d57d601885f1096a57ce244845eabe34484891833f220549c60db9270a76f4edc0de8f56abdf1bbca2a55ed83ea3f52af5d26f0e9557a60c18384abcf051458e4e138372100c0eb4e05939a37060bc86f321551eee3a98dc08af31d7c3a98e128aeb1d4c3af8e0483b307640eb85290af1149642181070ae9136600d82a089af1eec26b88470a4a1362ae8c75f2ba14b1636792c4ab8308441068381132d4b162b592c48c73158c31c4d198aaa3462a91c5552b81320e2ab8c829fe3046c7f852f98ce6548a078c37b01e24be415047f1807a1fc22f5c0290bd554061f8950094b705bc52d48378aae20daa39c6fb28e541be2ad906eabcb1b8c39f55e389821aa226ac55d01ee1352252c4a50ce957861a995df8d621b7a63bc53918ed54f6985953c89ab11e426a55dd8c921c62aedc1471f154a3607b855d0b7e11e443784d510864a32aecc2c320f1575e22a84510995575628084ff0629574e32185ecaba31d4c70c55cf8a920a320ccc077033157362b59386ab9701f4974419987360662ae4c6490e294c2e421810701ee14be0ec81d70a5e4c2a690cd21043e335aabec21f013255f2ae3c6790975526627e9498ab8b3d6c17455c383420a2a972c21125c957062cc850a88d711ac28d55bf9056220a2bac0f70ae9343e20b8afa8aeb343c29784d8822f01e408b44d58f76041c423886f0aea1352adec59b271621bc0838843287115e62bc938aab771bec20b874ea873128407b943889af1eec083884710de135aadcc3d11efd56de9c7937ea88714eca2155b5828a143aacec0c72b3956ce6ee840d1b7556c600b802902bd56be1ee9588ab5b146429085692565137e26f874aab57183c96a55a9998e1d5c66555a7806a17f410d55a580a6059aad1c0db025d145e02a85169a73101c69c55a190421f5a44cc8791131567e108820d0715567609780f309a9566e15c862aab3309749605365820e4d92acbc13d27e1565634282ea891b11e424655938c1e18349c15591809a0582ac7c41d0e95563620b8448a7d34fa41e5558b80c200b2957c4c3255d56262d480d103954a9e06a92a70cf51b562ed802c88d31b5423485208d9b1b3435b55878616171410e4d138372344a550caa1043e2a7aac2c0cb0395560e03480fea75f168c9d7558190122f2a642cc8510e54c4628d93110a31519607b84a128ca072aabfc4590ab21684285557d8ca60a329ffc6991acd1bf637e93feaaf70b3c075557982f24a02581c0f7160555de3b48784aaeb19cc25555738a821d22ab8c78f022d55be37d8748aadb21743db4fe989423fa2205c40b080e375aab5c2f119c53d6e1b3860d1eb555a67c08596aacf0a3c170556580fa0662ab1c6830c2a0b92ab0c04f2879518e2ea9462aabf48e419e91a0aa07540c8cc922306564482aaec5db0bd21b62aadc283262a0a32aabc39d1af5555603080fea88b126424b828d00af015ca22447188e211bc959804b0c120a32aa9c6a30e91219642d8864aa9f014c11943cf840e08241e7554b816603faaa3c5d70bb21caaaa0c139062d02364c3808d051954fe123824900d64ccaa91c0c30541547e105820f05c15476a8e8411081a375aa8ecdfb082636caa8ad207064e4802a85c21f05d54c0e24b9302a75f15649d755078c2208caa82c53b0a7a0e12357c6af0e5553f62eb85e50db153be030809aa9cf105c98454e18bae179436b54dd86f60c62a5cc381071205f418b54978c26014496a54678df61d3a29bc5370b2d516e35892f49fbb16dc7ee5447901232eaa1fc611046903ae05b80eaa87b1854119542f9aea10446a3542d8d720bfc1b153d78c3a21f24c3c98705194e9620b8442930f261c04e5353a9ce1aa2222c41708894c9e032809ea5eb185436c52e584160d7a95ec011002603fa95cc6450c964e42910d18d1f0a47828ffc29d0bae08d28f1c45309fa154206dc0db01c200b28c0d18123c60af415291fea3c7488415891e2a4bf175c2ef8656a3df14d42a181aa9a2f14ec68b50ab842208341c34ffd8a8213fc18b83869fef484c90d8509222d3fc60308045013d3fa627c85a110b9)) (q (ReplayFast.packedGroup 6 0x1adc5b148e399d61d7c07e96cd2dba5b84471897d12f6181ca42841918255b86303871101fa1bbc20b8c210e96521422485850056006422884912dbf146c369815e91c75b34b6e81d10e221bbc2dd88e30d9223944bd8c7c91cb0084015818523c5238eb668ceb11c61d7c07e8491089611241ff95e691c723944719680adbb5b345728ceb0ebe03f4b6686ef2672124422493cd284e112c1ff8c132bcf167467483d12bce2e329cfc6c5028e3da41c8939eadb7105c1c456d98ad61c6ab6bc56b2dab31f438d56d389e21a22b68d1c504d646dab66d6cd19d514a63ad8cec83a7074c437852927155b363ad96cd19d95b3e0fa958cad9b25f44bd96cbad023cc2a42c6ef2b0e52143a5569b8dde59bca90526b8b7604ecb4d953e99ef49aca1a4b9999ee2e645c74a578ac2295ab64c56102de0662b63c5ab07de57fab62c249027618c43a756c3a6963442b60c1eb03d2153c2ca9420ad7f009c01581c129315af6574817115795aee1f08b1cad7301dc9f04cf7828633da9b0d361032d5ade0f98aecad6b1694af356b38b52519267bc14519ed4e062009380a7470c049d153b3836605b49d9484d827a213268dc1b31a35149e29393a0ad631b249bf4b99828e050c5cc56af8b364e2ab56c05b09120204a4a863ead570c8cb2b56a999161d7c64a56a789864c0ab52c70b0c7d4ab630f826325595a7e3b2969f08c54bee02092faac6704ccb1956a38036039ab50c36906315a7e25680ec9cfb04cc73e4c178c3e305aadfc509007a1d9444b5131809651aa5a3c4b50a122d1a833d0670196033c5f850679526034451b5065a262419c1529064a2630aec1549130a8ef56fc31f5151910a1f728a4c3591a4545168a482c3056e45128a4d14905524542933c09324cd211694e851e8a5f21143db852ea8df15bc3799476a27f180c230946f0431406e89f913304ae406ab4ecaed0b2a4cc2052c407072e02921e9c5a5028a100c1e98b1cab3b1bec1c444b988f21284ace84b8ad37163ca2553c38dde4f0a799cf7d1ef20db4799450d828a1432b4cc13d2c9556d62d295b4ad2f1b4c28c5475819a50e43c79474ac971b4cae6444187ea1102af9c01b01d1071e2d28145038d4ede2b993b6abbf1b4c28e546583660334a3254cb8196532aaa7c2c320a9534e04981aca80315bc38d52ab83665002947c4c329a549fe30a954e984308441068380983f17d4af94c1d8016001c1b683091837172c11f4c198c42197cb25489ba5864ac494785c91135305e955823c95372a6c3a98a96982b1d4c51c4a598de615cca0587170c0e577a49ac09924fd054e0b9815326f524ce7a98a028d6f307452c893512661d4c3ad8c21183e1bbc60c93e7130606dc1f0856b07fe306c0a2854727e21ae43d48715102e59bc63e96750e8a0bfc35b4a5994b21d7c07e4a59982a29642b087531842105c60c8c17036e296ab2ec10d0325470e8cd90e123d6470cb2e923a8ac7007c012810283b71b940b8840d0ac603dc0dc857b03b55a5636086c518d541a6834810d20354b1e0bb92c69a73100c69c5691ad2244cab49c2b722e95a468a282af20d15a3e249806708fd5a360bc817508395a2e34c944aad131bcca2a56878de64ceab42c7b310bd45eeb0092050e913e168bd93631f0a47628bdd18723520aac8bd5683883257c63a88d74aabf028c80f48a7abe2229caaf55eb882e1becaf59344a7db11e407b93eca79754843038e60a6cb0f8c0d993ef279614a49b287a8a79716949e556818d4a59bab3fc6f3070959f69ba9407008e059ab3dc5d50c5a1b7c38c567987e25622ab3c1b707c22bdc1e580c72acd59de57b83cb018e0a3c173562b883207c40ba81e72c5607aab16d62d03d559d639183e1036e0f22b39c2e706ae0b92b38c06d049559be63e8727289559b60b7839f032959ae3b787e08f7b0e343de9410acd3150c29a81ac990b157423c8c852715599e3028714accb0bd43f487692a914bae975889aab0f1bbc3a74ee38b861734771821ca1f718b49664ee789fa13fc2c6858f1dcd0d061a090f722d20cec8ac4341868243d419a90fa86830ccc1a0915ca457182423a51ad892e11ba8cbc7dd0f8a1fd4ac3519382f215c437e4a15914a09340358550940328044ff875d142944068808d730eba3542880c75f0eb6354a64bcc970eb632521a1c01b0026027a192d101068648ac19f8325223d44068809197235a0cbc8c95197864e0d048cb5101a20244141949108a4570d0c88e832d22550d0e1a1833d065648aab31cc6f0ea231c2b30cb5d0ea22d6a5afc75b16bd597e3ad8751153159762fe821d0f824ac432e889aacb7596c01f8043224d596e882804123495966099814cacaf1ab418456558c020d0c01f821aaca7006c12556518bee086ab19c36d2c65593e12a821aac9b1f5c3f1964b847a001c14a56498b2a07b267ec39719f9591e34c939728fd4e4e2b29392ac8b166ca074f5780c252f20f2c175035e3d5c09181bd837a07920c8c14703223da2a1cc843020e06cca1c545f8356517c0d3564385b23a5a0a5c1330295129e25384e0ac8300740118102ac7f07d42244c738ea631cab1ec20b041a0a0ab1dc9ed13b628544e1880912b158e605e82a0ac6f351c4048d32ac6b1d6c614536f83ea4dba8a7c28d050a0194127513ba29e44eab19d2c30f4e) (q (ReplayFast.packedGroup 6 0xc8419591a0a77f0a04b1453618dbe4ef29a7c5bf263f21c49a393f0a47707ccb0e501380fa404a8f1c6f30b7a06048f145898b1e16242a850a18aba4efa847d08f05760abc8ed508fa1420a9484752098cd254628f5d19b24120aec15282bd216647ac98f923aa50b1afcb71479587ba561208bc795022d49961fa8528a43f167c7764e179c2e574471b51b18ace0ea49d94e178eba1d6c70b50c5825603b285cd0b90e061c14905919d057642d285cd21f218a1c2c8d082bb217143168d882bb2189487e90f870b241d46ce3419284a3071e1c3c680d5000203e2116c05306ae08b283bc6152bc140a6358961f253e52e40159264a03b110c225812120330784aaa50038cba3e626bbd3472acd12ee2d984a110c212ea675c55726c2320a646c10f20052c0680c901d07824082458d09d20ee0a948454847836e159422c80cd028a22c23d1c35928791b5636a8ad100f2323236ac07700f62c020d4d0290e5e40aa0ccc1a9082a10640cb81f1087e1b5469e8d471aea299c5838baf1ab61d446b983e1033235b436994310e2a35dc64a419987c206dc0b781450ab64fc49ae87ad0d721e94a18819919291b560cb8419108e1d5c0f8841927a6105420c86d508325c1421f81f10352106467587a30ea6460c36983e128621c5464c8d778c9e01dc1cd80a3208d33ae0d484190f4610643a981b70ac235c40a283e127e24d743d686b90f4a50c4b648c98832f065c6754d5b9a7a5bf46ba4cebad0610643ab476b8eae26d46ba4197832e112c3b58419108f1d4c6a5476b88325c1420a84190ed63bd49e981b707a2211c1fa86d50ea65bfa423d7030da91dae1ff8419082a1daa3d1c75314d51dae391813d0b3e4fc43d49347102e21c42df876b0a520fd43a98d41036234da3b5c2a307f60d6c3a987150c9e356a0cbc1a9082a10641ff8d3d1a8e35d453387250dd21dac79a844b19d60f445d785ab01962bdc3d487ad0f6622fc3d288bd0e7e1a2c24686510c9e3a040cb8c95160e0bb40ba857326f606bc0ac83570686039c840909d04aa41d23b5c4191aea351c39284151a7a0ffc699876b160e05d49bd813d175e06c440e87b11a8e4fc45d7476b9a8e105469e8d3308325be46ba448d8e2a4d3c35441a9882a10641ff81f31aee06a469e8d471aea1dac6b996fb1a8e1ba42da872502de3cd42258baf2be246cc3d181970e2a1b4c27984eb09e235b46ac8d671abe156c2464197836e0f440b786510c9e32546ac839b00fa15949d09701032e0bfc09e8145108e0d928d9c1b70b560f446759347273a22d4b3a83cb0e6e0bfc35c87152862193c64a8d59073601f4b808365027a073415491b2ae03397480f55f199d619e442bc4f11abd211e3698d6c8ed710646bb95f0891b11e427c85a108b21dac42b8533107e20d4423848c835306a45838d77883206a46bb97012e065c163a98bb2ae074f4c3a9918382de352c69b839123055c066bb81a903e6105420c93c507ea0f449e987570ea6352c5d981b72dff5bfc35c86d30a8e35c2b7fc7152862193c64c8e811ab60e6c8a0807d2296094c80f8e5d226d4f4e3a98b0aa78b07cc22553b7a7a64f126bbc41508321b563a98d40835335dc3a9841903521b546bbc4191aea06a44dac7511ae506a620c81a9136a1d4c4d681a9835210649db89b713631d4c4d741a98352140c0ba81f3136235dc2b9937b035e023c0f2802b02cd35de20c8d771a961d446a44d77882a10646bb8d410ea234fa6bbc4192dfe35dc3a98d72adff1064b7f87511a6d5bfe0d484190d8648063a88bb2936310644da89b10052005c0d4850302ea07cc0b3937a8eaf1d4c36ac75b1aed06a6b7f8419035235c436a85730eae35ba36ad6ff035226a44d581f303c906a60f98175037e105420c85bd09f606a42b686b7035606bca9f815d02aa4da404486d52e0249e44cb899b12c248044c95191871e4642b80c753136d5bfe0f98175037e26b44d792791ad95a0eb418d7290ff0814310887eadfb2c1cb7dcd332df30de45d749b18ea226c2a57c283295e0a32933c17524cd5bde1cb839915e95bd606684bcade7095490540b98b2e12fc05c537982de0c049bc56f182ba147ab72c15d2c9512ee41e84ba89734bf4a8b448d891a01bc25c54538de6514aa32c41b28cd50e62d384a128720334a32883d2dc95bbe106820b050949762d293b490bf13e442f498d8b5203340d9898d24b95bb60f08104add73decb01d2d32c055ba6352944aadcf1a9438d56e58e6612eab71c1b30a8d48061c78301237a46468c8825324015b860a48f8aa7b306cc7bf933f03a92066374872527b2206439f56dd84fe3b12b66c42508915af60bc930d070d13560bc8421035d076607b84d526160762af3c6f10c861c6a9d6c359275951ce30a914e99df5154a1886510de2349c8a745298a5233ac3a98cee83274d340c9502da07a40cc129902ca89310542215195872246529cad153272a45629acc31707094a660f98448900707d422546c38d860e4c4014c1fa53208625b1c39122a52bae0b79359269a4e3255ec1dd0e8525f601b8c1e8d6f07d4a24452999d61adc294497b882e519c34a947291c71bec99881810712519c2ca952703d91ade675875f01fa1bbcb6688e30e3615ac2489427089611241ff84170d6e579c5758af12d7a06e474946b7957a) (ReplayFast.packedGroup 6 0x25408084ef003200ac0b08f3b132a00ac2f48319036e0f8441ac0190bb64d7435c83650e2a0d8c1fa865104611ec64dc949f12791bae20c929889df025408080190bd200ac18d831702be146c3d888e91d4a13bc29689da89df040418d802b0bd20c5c04a801902be146c3d88ea509de1baa3d8c6ef0bd2176c20b936107091bae01585e906360c5c00c802700423f8c296c3910602446a28dc6ef0b7611442b5851b0b0a1d2ca10841711c913be2c08eec89474d1c4388cfa865b3cb49138323065a440a080c0952c3a23dc4ff891f0b0211442518cfb1dda15ac43889bd268e1b4c08044cf90de5aba251c9fb028a4c7c67d442d828a4d24a4743cf83e607660cc8448832f1ba40b6841103721c942d9943526ce1edc3df89c3268e232439f84cf032e3cec42f8a0c832f11442b586d312560406acb851e812b076408081f1012a065c2514101879e10b408084ef03b10dde1bb892a89df0da422ec425088510b604a81010a5a16040ec8573134e3cc43778f5302d6193c221844b07fe067449c89af119e114407b928d1d2653e442487b11409040604a8019085a117479886eb02020fec1ad85732bde193ca2f4101803210b43759149012a009c073845d1ea60764798802102020f3c21f819f2b0e1a841fd831b0bce009c14e802b0bd20da418c8021295e13bc20689388f63161428d46eb83b20f3c1fa893926ce265222ec42d0b0207641e78369012a269c22e96cc8dcf193c04f445d8bd2179c395872308ba0f44013802b038214b41b483190b66176c21f86eb07ea1b7c37383011f420f247ce9499103a218c2d6934b094234444a746eb8032179c013829d01ce452429486b7a11e46248be82a920f510b60ec93bd0e2a025435b843f08591ade0ec8e610e460f3c22e83d10a5a160401585e906d20c6435b83f50dce0c041e49225245a207419d87b12696072468889048dcf27243a989c28d6f3984013802b0e2a0f3c22e8021012a04042f48369063200642f3829d01ce0fec18d86510c9e027c35384ee8a5f044c72744ef86d2178c010824d0032176c118852f0a5213bc8bb452fa09247ac8e18035233513be00c85db04620da42f18021049a0db4294908f22e11176206840f12b510b62b9801900421944327809f035d0766b0e89a7079e025446c81d9129205d4455893283b327fc2b9845108a610340ec89f10c9e13b424f89f5123e01bca3a43cf812a15ccb0e89a7004e00841e788d9139e3bfc8f18949020207f421643cf812a0f3c22e968913b623544d383ff0032179c01580270bc6008432895ef1e1e27440ec8fc503e23bd4225914f0d3e33bc16d86a888bb0f3c04a89a7003200ac01380212d12276c46a95ef1e1e128c4ee89d11f8a10440ec43cf812a15cc00c85e9005600841e784a308ba05e4379937327120e1404f831706aa06b222ec5e3004225b4126845c8947009c01081f102ea040c0f5445d91aa269c00c802b004e00840808fc51e8e03dc87090d72616098412d9570879f02544d380190056009c01083ff079e276c46a845d0a9e05d49b88fc503b2274222ec095079e23544ed83ff134e0064015802700423d4c4ee872508ba027c27689d3094606647e244a38b3612842d981b901ee14bcade852310b911762b980190056009c01081af03e23f140ec89d10c9e3ca21e7c5730032178c01081790de64dcc9c4809f04965af40d64095ac3a269c2778581135e025435b963f07fe07d400c802b004e178c01084f309aa27447f1855d079e05ac0ba8fc5089b513ca3443cf9ea61d4c4ee4095934e587427781f5089226bc4d3961d09de07d422880190056009c010809513621adc1e78f352b0a262c50989251cc24ddc35c950112a90f3e00c85db0466265422583d106d2178c010824d005617a418c8301079e25e48c891bc879f0c041ff802b0bd20da418c93771ea605ac49c890d27b244d419b9152812b26bc4d3961d09de02540db852d26ee0dde3a9892c812b26bc3a983ff135e269cb0e84ef03ea15cc04a9441035e069c0b5813d06ee24b44ad83e127b10dde2818019005607d40d381671cc20d6c2254095934e587427789af0b0202544d28503079e18dc1ff837702d605c47a9819912b50f3e0fa80190056548438a844b1a2e0d6c0b3437786d2178c0108093049a01bc2aa84f903ea042c22680192142505c41a86e327aa1ae4225883707a21e8c22e8723102e1bac37385b310c20f3c1e583c90946174c1b883770fca46dc8b682a505f113562b986f326ea1354b5e93888d6f15cca2a854f0d6d16062ce85ab125514b60dc81b7120913be4ff852d13ea13bc4f8855d123e5b244a4859d0b02513c2ce938b1a2221c44e793472b2e4dd22c0c59d03de4e2c4a4886f020e34444e781791c7114b64ff859d0942247cb6f883d03de5abc4a4886f020e3f74688852d139e51a42c08efeadbf27fc2ae84f313e120f641e89492d9305d471cc753126520f6250859d2d5e21bc0838fdd1a2238e477f89ce8a171bbcac744b78b4e13e422c85571fba20f442584b70e5e142a73bc10b0b6612b425085a91f72033407487a91cee2182933c1ef24cd5a0e0ba8f52ac530c0488e561d8ebe26baaf8c451003200ac2b585ad2dbe4e0aaf0c56b23c557462b586d30a3d56163699584aa170fd4a8555858ada5bc2796d2271e5a))))) (q (q (q (ReplayFast.packedGroup 6 0x17f47b58f7105ae39fca9282bb1eb13d9e18287cf0f8615042a1823707120ef460dd64f005e00d401f8e511d8617068008ee8860b15042a1823707120ef47b3837304aa13ec18287a70f82306ca09823f1ede1704b278043006a3daca7d8e509837095427d800100ba593cb288e510c063dbca7d8f6a877b0c6c18f95d51eb90c167b3837304aa08ec1828f631ece0dcc12a85cb077a3d74184800904710ef630f8f6f1ece4c147b983730a82150c11b838904aa13fc2808211062a0d341a78ec31eea1a84b2a8f710f9220c411c84fb00be017474e8e5129f6403c7b58e7f096a4b6a182cf6706e615042a182370712095427f850106620c647ae83bd060a0c1c0048c1aa01f011427e85010166562a800c4fb0a023ff60d081609fc713ec28095909fbb3b4c0c68e629f8b3b440c68e5e9f4339340c68ec09ca73b1c0c68e548a6f14d429b425784ae00d419b818d1ca6593a7ced5a10d1d3e1e15390be9e8f3d1c7c39087056a427a7c3c2cb056e47627a3d0a723c20acc90b4f3b9e760aec16182a922fd3cee79d907d054a425279dc2ab057a41ca796c2bb05863c8a794c60d2bf53c3eb10870b1f813a96010802701fd385e37f87511c2d38662ab939a98b33a9462c8e189d4b1d5470b48a7914e3a947c39105067244aa77cce090eb6381a77ac01d004603fa776c6070db93a964538f8706620cd48844e9f8ed22242211c41d2ade108a4dbd269083926ce10c88df249123ee25a88fa9363197c96092b7052922c645889b1230a0aa48bc49b185760abc8eb49afa0ca5a4226bc9af09ae1d6c4d944d7812a13ac4d7845508a6009c01089b1136e1a64270958701fe106426b4e7d8d7e55fa73bc0b3023e1374034810281f707cc07d4e39806e58523bfc0370efd23ee02188fa9a3700c477c4d138ace59b240cc40f103134362cd94709a031064b604cef808644fa504c1792b3914362ad850c940f1bec8bd4a058dde4f2a4d3c501134d2676301899c81630aac058432f865e39f2501c11f251d27c62ad95b493bb17fc97d49d78092581a4e9c2dd1d3d030e061957493a316b496249c989d602524dcd2cd0bbe5462046c0110119169e2d395c69357511423849a78a863ff24d2c5a127c5268e0729594933b010c231499593262654b6549998d4a3cc24c7cd01049e01ac969498b8de218b4a9049798baa1784378864712c75b6436f495b8bbe093a226c59f0899253e0d994ca92730114a2e4933963605145e0492da9ee24961758528921b011405b812901cd24060c68082908b4eb442248fb8c06529c10c48e9883e1f6e0cc84248527197c3ed829291bf17f492c40b18162042246ad19d0e064682467d01b11aa233c89748d584ba096c816446b8b5a11aa467c2672281231e46388cf206209d41399036919f231c81991b704ee4712463c8c7119e097412f904a919f231c81e82652415231e12d826304c2410a12cc8c704b2581412d82632315231e46396d104ce09bc8dd48c7a2da45ac13a917284b3094c12c96f2915717f4a8b4863899613d242fcca510831d4c654483d977a1d4c5e048378ae607c4a20457782ce00b40bb92788a4f0f64180840d037205c41c895ff1a3615dc2934835855247a23d8d55d02be14820ebc1b303ad104e20986e9118e496a04ac09513391cee0a195b92555133e2ae8d0d1086133a370c54f28a91ade1ff94688a4b16b478244d78ebe268a1b5c75f0ea6280a0e9c59f036603dc26b852503a5025604a836b136517a62518580896f128425b45818b3e4ed228dc41908910dae3ad89ae83cf10640f34197894216a4ac480d11081040620d93310302592204ad61d1346025447480950202065c4d7836b0a3616040858019004202742f185e9049e3c922f4c6ef0bd200ac20b8385062e110c1a794308b031bbc2f1802104965b6c4b1946d1331146e04a81970dde14f4b73851a8af71b84437451b80560084add874f083206121b5d491032d0a760db859f19f6032c1ee918e832f065c04a875306d5065e04a88ff0a36269c080836b0e4a042c00c80270b0224ac0db83e1053a07e40cb8e770aca3cec5048a070da6119214ed61d012a040428d892b07c215ec14e91e313b515ee47f892b13fe042c00c802b004e00842b5856f141a058404e8a07028a01e480a900f07ea124407380cb20010a76495809511fe040428d961d13fe0dac08580190bce17a4015802706d2103c18c819908860fd414e80e7131e032c85990af07360db435b8977210a0d6413e8714832f025447f8101134e25640dc841102da344c0cb89db26e6281c9f6873b0af5146e4d3809502020dac3a988ff138624ac0db8379115a276c3d487ad020e213c6898f6912b25784506436b9202285c496859f06d5040604a89b10b0204044808a17125a0dae67d8eed10e227249a393f108a204f40a295d1142504064868101012a13bc1b58417036e160422183d111d226bc21689aa89df0064015851b267a057a1b5c1b7012a040446789af06d623ec37588ef11be05c42068e9286d7040446789af06d6051437594db020e21bc67d436b812a04042c088cf09de006401581611e7617a418c81b706d643cc0f983e103921ea408387b1106a536a1b5c0950202233c00c802b02c23cec41b93f113ae05bc3d487ad020e1e94a6d8195083207cc1b590f8906f) (ReplayFast.packedGroup 6 0x502098c04b09f634549fe84751eea12b430787071ee220cc31d40f59ede3d6413380db042613ec280853f0a8214d40c380f51ca20a340c68ec306b605847ba871900aa1c1c7b5849f0912333207ac1871cfe020c797820d0b22163427e850100ca095c761818901ea04c47b5804b005a03140908499285104c612b8ec30bee39fc01d81bb04ce0aec10a87cb10d61f2441887c711461e7406d8e3b09ee13ec677889708c6120c7b8812d14ca03340a786a3026604c47b98f5d0c3a0d3c5ea863b1eea1aec0c740f584ae3b0c0c385f7007606ec13382bb042a1f0c3f387cb10d61f243c380db01063cbc0a292f31d3a048407a804b1ed614247ba834f027e3dcc30e863b075e0bd209fc5410a8651441c281e1257903d601d81bb04ce0aec10a87c90f0e4bcc74e80831e5e019410684fd0a0200b4a1480a70902035c3158f7309321a8c7b584b51ee1036e0dd80831e5e13ec2a08535046e3b0c0a88e5107723d6413383bd1ede036c7ba87190e0e368c0a28bbe81b708dc761803f07723ba47ac82670376084c0418f2f02a239441de8f6f2ca21f2441887c10bee036c0c38065041a080c27e84fb0a023ca47b882bd08e201148078127005a261c74e8b99014e120406f80f5292e11847b540f5828a04fc51584e9177603d4488876288e33ca417443bd89f609fc651814516f10ee60a88e51046e3b0c01f81bb01063cbc27f84fb1eb2099c1de827f29f60d846518f6b06d2180c284821b1eea1f1c303881107721b721dec2371eb2099c761803f03763dbcb2887c710223d64182cf6f02831c2c21d83ba81b708dc761803f1eb2099c0dd8f6f2ca21f040418f2f02a23944032820d0426080c27e84fb0a02259c65183551e523dc415e87ab05ca036c022900f149600b404f8e9d16f2029c2748141060a32821aacf6f0a8214d47ba87190e0e329a182c0f50ec5054611b8ec30376020c797820d09fe13f427d85430a6a01bc136818d035a2b4c58a81511eea595428487c91ed61df4182862d0c123d6419c85ed06aa39fc08982bb010a2b9c240867f08e10d567ac82131ee20af41728ae686730144b5343059eea150429a8f6f0e321c1c58c4151837614d411b854300de06b4761818d04da2b4c01f80831e5e084c7948f712b4e1f243be83051cfe0ce474e805b02a201fa19cc06f041a163c2c68e770cea13fc27e84fb051a573c77643059e523dc410980c705920ba61728528846f13ec28082c502ce01541748f29046e3dd2174cf6b037639fc109858d0b063dc426582c9096a0b9467a4237837613ec0b181870a8614d42808167008e06bc728826d00aa3dac30182c51cfe00ec10d87c710220ba43e4877d0f0e08dc1fe42e9884e1c141dd42379a363a7427d82a31eb2044c03f8085000e035422c8f6683770c6c19b8339063e3b0c7ba8f5d03763dbc13782c51cfe140497883551ed608dc72842c5809a588a11bcf291ee206ec7b78489059223ea0ddc6072bf5020e11b80830636269c1de408384aa13ec60d87c90efa020c30185fd0c0217dc7b58f711eea3dbc16b94fb1cfe394401d805d1202020403f8481031a145c761408381060db47ae84ff06d2140418c415182223d62041c0831cfe306c3e087a7258609540a88e5100ba08e20a8c23b0472172c004805f06123a747ae8211201d020e60d80831ed6010c3e487c710221e743e087a725860c1412a8203037605441628f7505d20da421b870507690ba677481bb040609541828c1b0f921f0496187a70f8e1e740418f6b008605441e88213058a140427f848f1eba0c541b3804709f63ff2162c21304aa0c1460d87c125861e9c3e480831ed6010c0dd82030f8e1e740a8848f1eba13fc28096a1042609541828c1b0f824b0c3d387c901063dac02181bb04061f1c3ce881102a20b142478f5d018e13ec1aa8ec303860ba4774843707a2084c1da83b30dfe061cae2849085d30f4427f8583171e0ba430695f686ab13ec280804706aa059a247c23709f614042a0854305fe0db41c3848f1d86011c299c1610967068477444af808e588a247c3d10a0204f40e18fcb176905467b181511dd10ee637f83b8831f118c25784b30d8e1c8c380870910c90546037844f106238ec27f84f70a0210fc12b8ec3183a269418c8f7506d24b6c2848859019a05440a78189031e002411f94130c4a188c299883b091e277260ec2370a82150c1c38f5d183a04cc3b7805f260e3a724d2c4ff0a020d3c18b485989f614240968a6484af13ec28080471ff906ee60d80831ed6010c3e4877d0f821e9c961830507fe095411b8e3b09ee13ec728805d1202095c03f80811d86061c2b2818b090a26941e8816306b60d347ba8f5d06da5aac7c7823f0376188c42c881d0e460f2a4d2c0c704263d8c16282e11d05034e27d80d301b202a405784b5134a3a747b3c12514c9020e3e4877d010639fc7b387cb10d6095427d901b1ca253ec24c8f6f1a2a187c9978f74a03700ec12a84fb0a020174480825700fe3b0c0c381609ecf012c02a8e511d86017412b890182263d62041c7cb10d61f243be825509f601447b38f6f29f648ac7288481006a01740418901030e3f8e7f18ec29ecf13ec028861f0c7a18ec24087071a2a3dd260dcc1b04aa13ec80d430584aa08dc27d85410a860e241de83050f9e1f0c7b3901b8c06)) (q (ReplayFast.packedGroup 6 0x4b0c3d387990612052c2e58001047d050610b825103163d747618f5f027e0c6c7ac800b1e0e09ec13e8e511ede00cc0a587711026050210bcf6300163c1c10b8150831705447b1800b1e0e062c10bc9d3042d062e0058f07027e087c7618f631eba3d7c0a885430a6a14a41ee818b06da3cbc13d827d1ca206b47b781bb031a020c594418b80163c1c09f821f04a23d7c213831b1ec63d6440f87a710160ed4944870b031a3dbc72e8e5082a30ae40058f0702a23d647b18e7f057e082c27f84fd1ebe0c1417383550772096c0c543b982a213ec1aa94fb1ed63d7c15c8e7f027e3d8c0058f070a82150c1de8ec303862e142848f7506a60ee47ae43bd80163c1c0a880490b810ee6b6e8f2f070e3afa1aac00b1e0e054402484fb0a0214cc7ac8f5f1ede09d415c8e7f1ec6150429a8ec303861c6c3858b88860b3d640058f071cba1eac13a8f6e857305447ac8f631cfe0afc09f800b1e0e150429a821f04f60a047af8f6f05723b0c0e1830506a63dd438c870717390c167978f5f0a82150c7ae838706da2e4215ccf6f1e5e3d7c0058f070a82150c29a835d06a23dd438c8f5d070e1c1c1b68cfe82a33d647b18e7f057e04fc0058f0702a2062610f852882a339fc7288f59022605442138f63057e04fc0058f0709f614042a0853505720b9c1148f5f04e60c141ae8f7503123dbc38c87071dd2294c0fa816083133d641398188860b39447ac8f5f04e63d8c73f82bf027e002c78385430a6a3b0c0d681c3031a2a820c4cf5900163c1c10586a103123dcc79792e32b31062627f84fd03110ae67ac87ab04e63d7a0a8cf591ec639fc15f813f00163c1c0a8822901fa080e21a8f5e82a313ec280815102c2080a11bc12129dd080e0a88f591ec639fc15f813f00163c1c10585910b1a13f42808ec303863d7c21a80fd1556087c0c68b7f1ca23ba412d8f2f00ca00b404d8121018905467b18e7f02a23b0c0e18f59057e04fc0058f07041613fc27e8f5f086a03f4173821f16fe09d412d8f6f03173cbc0c4c62d2365054673f84b300163c1c09f8f591ec60afc7af843501fa087c72882732a6104fe27f8501062e062409f8f5f1cfe3d747b1800b1e0e15042a1831d070e0544728804904f658ba09fcf5d1ec6002c78385410a86013c09f8f5f070e0c740c5827d2c4d062e0058f07009e080c0c54189831239fc7b1800b1e0e341c10bc7331ee1080e7288f5900163c1c6838f7105823dbc04181bb19e6088cafd87351ee906ee27d853f0a6a127c2618056827f3d647b1800b1e0e341c7b882c1009e4efc7b7813f1ebe10d413a818b04f63cbc30f836d2a65062e7ac8f6f04ea002c783943d06a9062627f8501062e3d747b1800b1e0e031c0c48e51009258bc13d8f2f1ebe0db418e8f63095e3b0c0e18bb4831313fc28083171eba3d8c09f815180de3d8c0058f070a8614d47af81511d8606b40e1818d1549054627d85012b4904fe18e8f5e8263187cb0440f5809656aa06dc62701b5020e27d80f480ab142425a8d1c8087385c62c403f891238e2005cf5f01063cbc0dd800b1ec63d6421a82b904ce00fc02187c70f8620443f3805505e5036e27f84fd0c0a51e202acf5901b63a740348f63086a015206dc10b021e044473f8e51008a4caa02ac62d0496093c13f83691ca20ecc0898187031a3f8c73f40439eb2099c0058f63057206ec10a8217008617f47b8403f9eb2002c7b182b9042600fc1718528807f00fc774404389f6010c01d8f6b05ae39fa01fc03f1ca23d6413381bb00163d8c15c8f6f0bee085c3e5886b112a015424c813080ab00fc7288f5900163d8c15c8f6f04263dac02a82e10a5101560418f2f00ca3d6413381bb00163d8c15c85f7042e1f1c4088045024e4004761805509020274055c187028101567ac82670376002c7b182b90bee085c3e4883101063cbc10684ff09fa566c4ee8f731eea18bca3d403f9ede3d64133800b1ec60ae410984fb00de0a343d580db05c2122416b8f6a80173ba47ac800b00aa049c01f82a3057a03b42638f70807f095c761803f024e020c797804500ca099c0dd82150f9621ac055813f1d1e3dba09fc2672d4902ae12b8ec3007e06ec13382150f8e20440418f2f00ca01140938481013e027413f8187060901560058f59042613ec72880ab00aa3dbc14680db01eb120424492af1ed5036e01a81bb04ce08543e4877d01063cbc31580d31ee6549c74e40ab857a02ac7b840d380b60444040405581b60154761835b1eea02ac3978f7080ab39440418f2f0c5a036c10685430a6a04f40c681ad00aa044474e8e7701563dc477386070e5e3dd2055c2df098e431202ac12b14360fd4100400b9eb2099c06d81bb01063cbc27d8e7f00760aec10a87c10f921e9c3c3877d01ea04fc728811302a212040058f6b0c1248ac2378055095a3b0c06a818d000e01fa005c03b037608543e4877d10621e1c3e3879d0f821e9c06d800b031a01fc003800901aa11640a6400b87a238ec27b8ec301a60d6c1a68f751eba002c44b86a71ee1002e24284870a0a116406a8007001602ac03f96570392062c1b8968482a3044cb0b808501023a740c680091d860d6c1a68f751eba595c1b49314827f18b47ac8e7f0576083410984ff09fa09fc3d591b305c903d673f803b03763d6413382bb042a1f1c4088f6f01ea) (q (ReplayFast.packedGroup 6 0x132c27d82310f56014c1398ecd00aa3eea09fc00b043e02ae154852880e7002c15480410bfe113c056820b09f6150c29a80db00e6094413e821f015604fc09e8509035a2bc40c68fa11cde391c3108edb09221f741cb8769047504fe13e825100160aa4056813f06ae3b7472289b11d8104fe13e825100160aa405681410cbe3b6c3f1813f1c8a39341a8887f0d5a396209fc2a9015a044c09f4141843e09f400585410a863b747e88f511a160d447d483c1028104fe4d89559086a3cfa055ce5b1f7e26c479c40738416036c00582a9008217fc22780ad0c16081c27f84fd00e604fc7668fbf00a60d4432f8edb046202ac7cb413f8082002c154820b01b601cc10b80ad046e095c089813f06a23b4476e84352ab104fe020820b01b6002c03982a9042e08dc12b81130f5602b41628435027d0b16305820b09fe13f42a085432ab23f447d483c12a1219642f6862d070e3d441b68caa84af002c7228e5f06a239641e08c88846f082c30584ff09fa09cc12d8e451c9a014c31691b30461085e1ab82db1d9a391413987aa80e70aa435c803d089e02b427d85430a6a04f428481ad042e0d2c16d8af10f5601cc13983ab0922391a039c2071cb63e5c7df8073026659ac76d42178a6a150c09e81ad055202b418d84fb06c6085c0e192ed170a2acc11b8e5b1f7e044c76d87812c1d08de27d82731fba096c1cd8e4d06f62f2210bc5350a8606b427d8fad1cbe3f141398adc8407142427d81c3175906ee0c3823680831a9c02041518216043c04f80611d2104fe10580db054617fc227820709fe13f47688fd106a2197c7cd829501571ab4041c7dd10fa186c8d940418082397406382e680830a0472e8457018e163427d858306ae0d2c16d84cb0082020c7cb8fa71d963cdc7bc84b50a12096c66840838a82150c0208387018e160c22b858d09960a0404185091d9a3b1c76c84b51d82096c1b68cae81073974151803d001602b40418033080a3b62041c28109f615042a184b51f1a3eec02083871e9a096c1b68cb080830a0476240338bfe4b6c4148765256204247dd400b89f6002c78380ab0066010472e93bf29f60b6416d835906ae0d2c7b58e7f1ee23dd47af8ec31eba17fcadf404180163c1c055803303763dd409f80831ed601040a883571d862164774404180163c1c05581bb1eea3dbc7af87071eb209d429a85410e32010473f80831ed616342c186111ee2132c16184b519aa088c68f415180163c1c055803303763dd47b78f5f0e0e14d42a08719008239fc0418f6b009216342c1823505b63dc42658151096a3d741918d98837713fc27d85410a6a18541ac8202827f002c78384ff09f6150429a813f03763dd430a82038e361b720ddc0831ed600cc77482571d86142435c813f1ede13ec2a085351ebe1c640dd413f806602ac7ac80411cfe3ba412b8ec301063dac01e8f6f0bea002c78384fb0a8214d41ac834b1eea3d7c38c8f5d0a1209d4383876519ba4b6c10f80cf1a4901067b780831ed617d40058f070066012405582d922923dd41018357069604fc7af8ec31eba042c28480412d3d080e0058f070066012405582d922923dd40418f6b1ede13ec2a08535058a3b0c7af87190a1206ee19d87071b4504fe0058f070066012405582d922923dd40418f6b09f60d5c761850902522992041c00b1e0e00cc27d84990f3d00ce7af8e510156002c78385430a6a080c76181ad031a00cc7b7813f042e39fc02782d90376020c8a48b1306763dd210bc00b1e0e13ec10b82d780ae13b43cf42179eb23944089813f00663dbc0058f070156080c761818d0a6a150c0d682730a7e3dac24f877f091212d45898f7106763ca47ba413f80663dbc728800b1e0e02ac1018ec3031a14d42a181ad1eb209cc27d854106b23dd438c870716ae2b84284821f1ed62bd402b879f037639fc26082c31ee100ce728800b1e0e02ac1018ec3031a14d42a181ad1eb209cc27d80331cfe04fc13e8add042e0d647ba85091ed608fe24b879e842f39fc055800b1e0e16342c18c7f25420b6c7b584cb1ee212d456d420389f61404029835702cd04fe797805d00623d640898273031a01fc3bb813f02a23d74190963282a313fc2808316827f3d6413980ab00163c1c18d834b2c663d72019c00b1e0e182c7288f5904e602ac2a085430a6a013c16c9643046a4b6413e831b06963b0c0d68f2f070e3d74019818d2c6601741b6877710162ba403f82ef076502ae0058f07027e02ac1ae823e82830db467c40ab9ec63d641018f630282002c783813f042e087c07e83df1d86150c29a8f5f01563dbc72e8e51035a063459340ab9ebe054427d8f591ec605040058f07027e085c10f80fd05823dc416b8f6b04a2082c2fa8305201e09ec74e8f2f0c3e04c43eb886b0156120431e40ab842e09447ac800b1e0e082c0a8900f1d3a09ec79781310fa620447b18141027e087c07e82c11ee20c6c09484c701565062182c6371ebe3b0c0058f070a8614d472881ad037606340418b34857312b402b414180163c1c09f814106a608fe7ba87311ec5062e1f8852882833b0c7ae8217028209447af842702a204fc18d800b1e0e082c0c68e51201e09ec1408e9d1e5e3dbc1b681310fa6204438583b48283085c128818b1d863d740998f5f084e04fc18d81411e5e0db41d9880b101a) (ReplayFast.packedGroup 6 0x1f7c08482951e023fe4330843f03c20b6c07e8c1319d2384c283956c801f0d641e182ff055202b41038e911d6a3aac75c8039026618bc18b83692d561fdc3ef800f02120a5412086590609003e74885430a6a092c2108059035a39040078273031a23821dcc2a90312549a197c32f062e3f44a288ea6865f3aaca288fde862f0c5ca28830b1e010c5e75a818902750c2e21f9306847303e417f85410a860e1c006831b0616096c1b68317065e0e643fb9657001204cc11c8ed90f9e4ad480143998fa61f7c1abc2970b923e62197c31706da0aa414780c706360cbc1ac82e719cd0cbe1b68edf1ff604cc80187dd0fea1da418485cb052d0c5e1b6820b05fe0aa418d84ff09fa184418b832f0cc617b430d82970f9e1fcc95a8f990b9a0c240998ed106b23b7a197cfd106b23ffa18bc20b0d720d8c16d831701b6397476e96691cde063457443178d72150429a871919fe1c1cb10430b8552089479f8317055217e405681090fc6225432e84fb0615003607c82a9015a13ec32f8edb0fba1f8c3b48895001a0bbc1128f3f060e3d342fc830b880a19ec15cc2b91e910bbe12d836d058b188411d429784b60db411d429384561a2c105828f0a7e150431a830b05b63b9a006c0ad05523b6c3f0868b001a0a5c1158229058a18b4185835905b60bbc05682a91db61f8c44a87e10fba197c27d82931fea3fbc02b85f926410bbe05682a91db64ac43f282ee861702b41548edb25621f947e482ef8876085a162c20b015a0a3c10384ff09fa13ec2f68ee70cfe0b6cad58ed11f8e00e4099844f0ede01641254297801a02b41548edb0fc21f7432f828f0f564a7413a82730526397472f8e6506b201d47394293815a081c18d8ed71f923f9401c813306b20a5c7fa400d84a209f410f827b2cd200341ac852f1cbd003615480ad1db64ac43f282930fba197c10385410a6a1c64b7b800d0a5e39ca006c7f50d5a5aac00681331dae17cc9eb429389f6124410b8efa81f30aa40568207063603e478882930cbe3b6c3ee87e10fc622547668fad007204cc1ac8fc1031213ec14b8fb500ae4a7425682db1f7617e433d42978d5a1fd422785ff0ede21f430d88b685270aa4056820706363b347d68fbf007204cc1ac862f1f820624125824900b20da4b2b87f90fee1dbc3ef85cf0529095e32f8edb0c3a1f8c410868c849b163cab940f99e2204fc1e182ff055202b42a085431f5a0e1c79c8fb101f204241838fba81f33eb405687e10f1a3bc421f841d03a20784751810f00be03e209fc2a9015a04fc1268f111d9a3eb41ac82931f81093609f82a9015a0c6c01d824d02663b32126cee3232e0a5a062c20d0b22163427e85010c5e514412680c5286d04fe15480ad040e0c6c09f82c50f8208dc17780390266095c197830b103e17442e6836906da0a5c3ee876700b208941aac62f049d0c5e7a6830785b614a2182c4ff09fa0834317824b0bda089c1b2860d1e450bbe18d82a9015a04fc16287c1046e3b4475e835904ae3b7c356831b055202b416287c1046e3af43f285410a6a3e3c1838ec106d2514409d8e9104a209f410f92e70e320e6467642c5a5620a4209fc13f055202b418d8edd1fa204cc1628f27046e1f0495887a7052e173418542c5855202b41ac8fff05270cbc12bc7f70fbe0a420a0c2750e0e18ea09fc2a9015a0a3c18d84fb1db61f7495887c50fca10ec0a0813f1da208dc75e83591dbe00cc11f8ed4846f00ec1338214827f1fd43e282a9015a081c18d803902660cbc40f830b06d20db42e285d1043a1d9c02c813f04a21fb4112cf3f1eaa0d64781413fa5ce04fc74a93151e05050615480ad1db64ac43f2843b042e1f743fa87c50cbe081c18d81411dae3f247fa803902660d641858f1f0b8a099c92c421784ea0bd20a0c6ad065e0c2c76b800d04ea18742f98707282904fe09f827d043e089479f91491ea904fe3d587ed04523cfc3d18f54810710d42a18535035a020c1f98e4481070aa4089827315ae0a4c0c68edc80eb182c00585410a860104019807504fa087c04192d91a160d447c08f791e660acc1e08cf881073df427d85410a8614d40d681411d8e394c1a585091e660e1c58f40758066010400580ad0c16081c04182a30462014c29a8543035a17fc01e844f063613ec72a8f7d02823b1c0c6834b0a122b747bc81330eca59644ee879700ea1d8a041c0330082002c305813f010608c402985350a8606b427d8f7d1d8e394c94d40838416036c2ff844f015a081c27f84fd05b63e047c8865f02820d447bc83c10d5a020c14b41419efa3e0427d85430a6a06b47638e530a12070c559413f808200cc063858308ae163426584fb0a8614d409f81ad1d8e3df47c68e53168d04fe0208033027e031cb39413f8c16150c29a823100a606b402a8ec700e7031c2c184570b1a132c27d850915e234740c684b51f750156063858308ae163426584fb1cd6015472240338082115c063860b0016163427d8583055201cc265813f028239ac25a80330462347402985091c8900ce73584b5018e00f400580ad05ce59cc1a58e45006639620a0c0c700160aa42ff84fb0a8614d4089814105ce59cc1a581ad042e09cc11b8ed90a12063456e4237855200f405684b50cba4a9a10bc03d015a3eec7668f97096a00ce28480328283031c2c184570b1a)))) (q (q (ReplayFast.packedGroup 6 0xaa40568edb0fba1da427f85010c42096c020414186a60aa4056828f09f63cfc7e88fd31f5a096c0a089b11f92397c01994fb1f8d063e7e085091f6904fe007800d063604fc15480ad1f523cdc7868edb04a63a1a09fc2a9015a0c6c27f8501027e3c9c7888f031db6096c31087dd0ed2010209fc2a9007604fc3e08237052e085209fc2a9015a13fc28092c325623b6c7df8f5104ce3e642e48041ad4208ea007c00d055202b418d800f00823b447658edd1d9a0d2c76d82071d790106006800f027e0aa4056831b0082063c14a834f1ffe3f041488f2a852b0aa40568fd11f5a3c54148cedb040f4c0411b418f86a60d2c7e94041801a003c09f820d051e13fc27e84fb031e01041a58fc90c5a09f430580331dce17b47e380570cfe4a72020c00d001e063c01c813f055202b418d82071db61f743e2880f05220104788429184720834154828f018e0c6c27f8501046e3b8478f862d1e3210bc29482e52d421c1427f84fd09f60edc0c391b3092108e627f850129b9081e10682a9015a13fc27e8fbf1e4e3fcc11b862d0f824ac414a86590cba17b43028ff8831f00e409f82a9015a0c6c0a0834b031e3efc7938275046e1f043e592b110d64cbc2e48294831f17cc76d87dd0f8a221410e80831e2105062f98fd11f5a3b6c8a88082827f0aa4056828f06363ea47cd8edb0fba1f144428f97046e3c341ac8fab027e3e9430e85f3028104fe1ac8fab041a18b413e860b00663b9c7d182db2539020e30e8140801f003400784351d9a3e5c21a8fbf038600e421a83d1055202b414780c709f63b6c3f0878701ae12b4041835300ae3f041018fb481070b845c640418c020872007c00d055202b4007862d00823b7476b8edb25621f9410b8ecc80830aa4056831b25da020c76d804125623e943f282171f2d020e27f8501027d003e0068083001d04fe7d494dd1fbd020e0e183d1055202b414780c700823ea476d87e10f0e583c0898e59171a0904170404183860c6c9768039055202b414784ff09f6140418c837b1f623f7c76d87dd0fc24ac43e287870fca08dcb0780d7042e3c6408984ad1fb20d4c73180571fc201047eb400f801a13fc2808ecb0632003c1bd83bf1da5003e05682a91dba3b6c95887e50fba1f140068ecb051e0c6c27d8ecd046e085c75e8ed706a609f476f8083006653ec76a400d855202b4147831b09fe13f417f800d07a20f040078ecd06be0d8c97284350c2a04fc76e8edb0fba4ac43b487e505de085c7608ed70c5a09f477380832366397209fc00d0782031c1e8828f05fe003c76692e506c60aa4056813f0c36189c3178ed71d8209d41b69630827f03e4062c2e70a51003e1e882a9051e031c18d81c317260b8410f8b7d055202b414883f30fc20bc42c5400d801e003410982ff055202b414780c706363b341b282370f824b0c9588edb1dba0d5c760820d031d003e006803b055202b4103831b0266003c0628edb0fba1f843e287f5042a0874128826b04a617142e383090ede0da402c8f390fda3eda062c00f001a04fc06283c305fe15042a182391f5a3ec47788ea3070e0c2a11cc239052f094c79c423985520c6c3e68f38818b003c09f83c31f62003c006831b1f7e0a5c11c8ef1018a3a8a14bc62f04a209a42108e5a8473043c15493232a49003e099800d0076084c09f83c305fe0aa40568207063613fc27e84fb0a8214d4133823706be0d943e087c325864ac43d387e71db6003c1068109052a19642e785cd0ec60c2402c836906aa3fe430686d70bda18b438d418f8c5e0ba407cc4ff09fa51ea062c12503c24ea2007c2ff0a82150c1c380ad05520a542e482971e8a3b94007810f06163a62007c2a905ed003618d80f9001a3af4099800f1e060db41cc87f7061217342e58f99256e0a5a007c00d1d7a00e407c82ff06ca04fc15480ad063613ec0078f271db61f743f0877b0f361e1c0628e49022609cc0c6808501aa596424084ad08b2518478e40c5855202b409980c707863c64147831b09fe13ec29482e50c1a1b5c37f80c52dba3c7a062cedb0fba22143fa827504ae187431d87390b8a23a41b48308801f0834154828f018e003c062806505d219dc3318304818b3c7c13a8ebd0a8614d472481ad051a0634568400f81b60ba2006c0f905fe0aa414780c709fe13f42a185350416003411c800f06c63f4430a862f0bda090433181ad1f8a0b9c572400f81f2003411c813f0636150c29a8359001e063c3178241035a0312120c27b0841031618d813f06b2063c17f85410a8603141c283690c5e0aa4120830705e6063475d843f087614a410f8c8a85e7043c15480ad1ce63914356803902660c243fc87fb0f4e1fdc3c3871d0fca1f7c97982f3052a05141d785c30d8d0c1e1ac80ad040e0c6c128827504e60eac1258e731c8a399c00880590d5a00e4099860b04620c241fa87f913421dba120cae507ea10ec57f40c585520a3c06385430a6a031403281ad0a8214d409d827d043e1c645728ce7073e33b20c7c10f078a0aa4056820709ee13ec71e8edd1ffe00e409986ad04820a543ee87e10fea4a8c45087872cae03541b784ad00ae3fac22785ff13ba142443e847b031d090632e83071ff1003e1ac80f9001a08e409f83c3078a0f1c15480ad09ee13ec00783b91c7a3b747ef8fff02660cbc1b496ab0fee) (ReplayFast.packedGroup 6 0x3c9c74a821d11263c8c32d82371e3a53ec06d4237846e08ee2fd867a8067083c27f84fd0065087608780a90072083c27f84fd0f0e20c410e8f1d046e4b6c06a8f2b1e5a183433485ec846f12d43538f22843b1e1c08780a9041e13fc27e84fb0c1217b43348f2d01aa12b48d6404180aa08740208f1e843b099c1358fb681b739241398f1080e73c541338fac80ab036c120821d0012002c06d81f704a208dc0398e5f1cd639cc16682c3253a01547324073843a08dc004800b01b607dc03a82510a8614d41398fad059a4a747e081ad1f763ed41618072846f0d6472f82731f590876004800b01b607dc03a8251041e031c2c6858303860874b2982371cd6396c13a8e670406132c7328239896a2ea211bc4fd0a020124aa142279fde1cd47fa421d83ee09441398277043a070c15f803906a63e5c7db8209026643ec1018ea3044e3ed210ec21d1f81089e054805b25e6113c461421d8e6a3eea101c4fb047d07de10784ff09fa19a430885ec81b718b406d827304ee3eda07cc5091fc9036e31680db1cce09d472d40db8012002c02484fd0a02083c032802d017a18b406d8eaf04ea3a8a06dc2510012002c2ea80490462227c166862d00ea14d408780db1f92070c514812d09e64d444eb40db821e0944004800b0baa012411882cd00ea09d47d681c3145204b427991ef13ad01d603a862d1dae09d47664075863600240058075048239141398ecc80eb094410784ff09fa13ec02b8ebd057609ac1348ed71c8a43ec31694fb1d223b54054810f0c0608743e4878701aa02ac019c6692791003e019800f1d9900ce004800b2a8a07dc1e881c30406089c03a80090016031c06d82eb0065036e10780db06ce03e43178f0304d63d2a113c2bf00ea015c007831b1d464bcc3c287c52a4a3c42101c00f00ea015c15f80090016083c1018253063608543e187e7040e3a8a10bc2bf0a51080e15f80c71d2a4bcc3c2876904063c7c098c25f0261080e1e880db124907de03a8057001e0c6c019820303ed081e08782f684070a8c7888ea304a6043c991821483ef00cc151807500ae003c004800b063613ec7d682d51e223a8c79c8fbb0152043c317887524da1f2400d87870496035425684b513563ed203ac0090016083c3378075001e3edc76684ff09fa07dc7d681c3240a087c11585ed0c5e3ce412f8b7683ef0b34902407589fe13f4313860b0bd9003e004800b001e0a8c902400f801e00240058075059a14a203ac00f0012002c337820f09fe13f403a862f0bda08ac9024075801e0024005866f041e13fc27e80750bda089c115860b03ee1eaa03ac62703ee003c004800b2a8a481410f8203040e01d475380d71f91081e74880d71dad080e0fb8f3f1d823a6421a803903864bcc96592e683ef096c13a8f4a801f0024005820f0cde003c1b3800d0066031c17580f90c5e0964142861b0546015c18d85012a8a3f2c1b481f7046e1f043e492c30f0e080cb0492f31e7e070c76042039d4e3abc21a88c083ef3c5475e807583862dda007c00f04a2096c13982671e0639d4724400f8012002c01982a300ea13fc337820f09fa003c142862703ed003e019800900160a8c16a800f06ca01d4337820f09fe13f431782390bda080c30c858f09f615043a5869f09ca26aa101c66f041e13f427f862f03ef192c2f6414d8c5e0506125813f803649b203ac31b087631d2007c009001600ccaa283f505aa0a8c02b866f041e0c6c1a7800d001e0a1412c80751d2a3c0c78f80d7821e3ef203ac5410a860e1c005820f0cde0034aa282370f821f24961878701ae02a408780d500ea04fc79b81311f4904fe25684fb06da3d3425a8f4924da184c00992d481af15042a183871d423a641b68075887632b2007c0090016083c337834f0066551416a82a300ae0c6c27f84fd0c5e17b493685ef0c26006c053824b049e09441b48075046e1f043d3800f1d423a447598ead026612d418485cd1f8502ae76c84b51da9003e087800b0cde083c27e84ff0bda17bc007407580ae3af474a8f231e1a3c740878133096a03543c287890fea225418485cd0cf500ce00492050015003627f84fd29010026063800d00120a3c03a80aa801b0034004834b05520a3c01940858a6a150438c827517121c1c78740758d460b9a02bc03b00723af2020c2751e21003e21d9336801b00347658009001e0aa414780c70d460312007c28f015a0aa40078033818e1a8c174400f89f6150429a83591f2e3eac0078fa300ea142438c8fa504ea1c1c66e821f1a49003e01c84fb00ae1e7c2568481001e03543c288850ef600cc72c8273031a0212019c48109f653ec7d2827525ad003e08984991cb1002600682a9015a0c6c27d8543001e04fc01983d106960d647d48ecb1e6e3e5c7d5865f1db600e4310825b0fba26c497587690f36396475084332a563e7c0048eef087e04840f081f7030e05342848fa30f3e53ec94082930f5500ce007800d055202b40198fa91f363cdc76d92b10fca3e5c21a825b05e900ce09f800f055202b427d8353028200cc7668fbf1f8200e40e18edb0fc21e1c06b84ad0406015c7da4033801e04fc0a080ab043e00cc76e8f510386096c5bb4033801e04fc0a0843506a60aa4056828f09f63b6c3f092b10f0e1f9410b80411d823d547a58039038600cc15c80d68083)) (q (ReplayFast.packedGroup 6 0xf54019c3012445003e0f0812503f9002601c8083018e003c492800f0636010401c8057010600cc10a87c30fce002400580db08723e241038ea681b700e402b831b0082020c0198215010b1f0c3f382f4801f020c004800b043a0214007858f0a821d2404186a90a520fd4054c65100850216007808300660c6c020803900ae08543e588950012002c3d582d507ea1aa43e187e70f824b0c3e4820f09f6036c9948fdb015212b40428fe701f20bf421d8fba81f3044c06682391cd502a67fc858f0a821d24211841f03a20da41628f4d21f63acc054810f2305036e27f84fd09f617f406d80f90cf619643978fff0c0e574c36b40f989f612b425a80851fd5036e2fe87ab07ea13ec32d80551f8612b40428fb508762dfc06682fc810b18248d640338106003c004800b006614a404282d50d51021604180390a523af402b80410012002c06382eb1e2a070c0428f891d2902160878150806700e40418033001e02140208f230a52036c1fa858f0a821d2427f84fb0c0e1b5c788865108761de206dc72f1e5502ae21d8b7e810b031c492403380723af404180410012002c10e8f1503862ddc3228032810700e4004800b1e5a01d61518eea8073003c004800b0a7e150429a80750106021401c821f01560afc07e81f70c6a09ec07c96691f8a579c58440ab831200e6007804100ea020c0428009001600e43d582d10d5100e629f854105460afc07e929d1da23f2430881f71f8e00e41188635009226e472f8ea702265ab2042c0830012002c06d80850546063c07e40858082036c3d5822b0012002c16886ff010601d427f84fb0dae021476b8edf0e0e3b32042c6ff09f613fc36b80ab03862e1435f8227010a3f0206dc083043e036c07e852882a34bcc96582f681fb0afc1618fcc81f33b347d681c3057e2e3206dc21f010601d40078009001614fc2a085430a6a07dc31a942b04f606b406d82171f59036e27d80db057e1c2c7e440db8dfe03e407e8491089502ae7e48fad0e0e3f4a041c0750012002c16683590156020c77580db1fdd020e055853500ea0d642a087190012002c166804109f6020c94e8cdd02a2063e30882310026066a0a8ced91ff614247f3408381560d6427f8009001647fc16680750082003c18d81511fde3b647fc8fa71ff63eec09986ad0be6020c440888925861e9c3be9657250e0da47a6889d04f63acc735818d1a350546004800b059a3baa07cc3af2dee2ba206dcffb0e0e3eea055c4fb05ae0b0c33b853500ea0d642a0871909fe002400591ff059a0f44020800f018e16342c184cb0156036c25a8feb1fca3e8c7f68fb50cb618742f882090d5a1c1c4c8941481b71eac29a85410e32084c27d8d1d1a3e063c06d8fff1fea3fb47d5865b0c3a17c4a0f867b0912223473992c304f60bbc11240db8e0e03e2055c0c70b06163426585350a821c6476b80ab1dbe3b343838d1e80eb010400780090016031c18d858d09fe150c2c185350d4e080c26580db059a47fc1ac8e5d035a054416187ab04fa01d476e8e451daa02ac32d8237047501d62a08543070e06ec7328fa31f6a01d47a441bb89f612d468e8aef0a12063c0c68e7282a314d42a181ad040613ec76c8e6b1fce3e9c7fd8fbb007214240c6965915ba1e5c13e96331e99036e06385830d4e163410184cb0082003c27d80db0502397415181511f9a3b447e88fc70bf6015425a88910376334440781451f5a0c6c2c785410e92348421d87510775054606d82810d4e080c02081510156070c148823989f62e1422c849d1701054672e82a30502012406385830d4e163410184cb0082003c0dd81c31dba3b6476a8ebb0bf6015401e889111264a8c3c3845f0902054452780d5024202a474840db818e160c353858d0406132c020800f01b60afc11c8e451cca39ac0e184b5037508e615f86a70406010408982390156070c11f82918e663f9a11fc4fb0a52087c5c28a2708b213cc5c04239857e031c2c186a70b1a080c2658041001e06ec0e18edd1db208dc76a85fb00a908de0188113111a224c96187872b32035476080a904fa18b49668e9083772e0c10f8b9681b73f3472f8ed11fa23f1c1618113006217ec25a80551122224c951877b0f0e225c06a80d9000e051403f4075831a0db457440418012002c03a81bb01b6010210ec2d50a510106020825304b63c420ddc04104a6096c788804104be096c063858d0b0606ec7668fbb1f6e070c10184cb04723ed20ddc04104be097412d80090016396c7d682cd1cba3eda03ac04104b60b0c7dd82a300820974129825b04a23c44a6f8e5a808301041288009001613fc7608075042606ec15182bf05864a7479f82251e9a3d248ff86690c223cdc3f88f38837701d402084fb03761e7c1018f4b093209dc72641bb808208747a6807504263b0401c800f1ea20944063831b0b1a160c7a484cb0bf612d402a889111264a8c3cd878725b608947aa81c306a64bcc06c8b971e6e3a640898229029639340dd8ee4843b01d4004800b01b70b44294407580823c0c1338f3880ab196c989404184a2003c004800b063613ec03a803900aa010487d862d00663cb406d826704d2396ca7d8fbb10ea08743e48eb51fd61e1c054810f096a035210ec4fb29f60c6c2fe88750cb61f2c44a867b096a3ed206dc62d00663cb412890fb09f6) (q (ReplayFast.packedGroup 6 0xb5c1dec75b1a910e8e2b083578b560c9652b87a510e64e2a16bc2d7032a34b439386ef0ad60d5c0c3814309de5b540c3856b2b621c6c00b801f030e1944327896f01420c944f143578b0a1bbc2b5819d0e4e164c1ab83a31e620ee44cd8c7c8773114c04a89c91d4a1a6427043a38dde15ac39388f111e65b521abc72708324ddc479958711e24dfa16bc1951a5a0b5c1d58d4485af1d6c16b83178d8a5b8216bc7271bea27a44f381c31659067618386cf0e2506560ca819d15522f5c48d89190e4e1d6c0e18bd8833b0e8c2ca8357077206740f383bd05ae242c18b43bd922e4d9c48242d785ae0ef43ad83c1a6ce2dc216bcbfb2b022dba0cec3a3032a0d5c55a83b9154e1d6c55b819d2b0e10649b38a9c833b0e8c0ce82d687730e8c20b819d08910d5e5de8357032a2a94489890f062d067639383b9033a243c48981c3033a0d5c5de43bd979a1d6c5e5419d87720ef49b3819d07310efe3ad8bae86174ae4125419d8e4e16147308f310c0e1b7c0ce83bf0616370448a43bf8b0a0e8c73087271e62181c36f819d082e1d1448a969a877b16541d183b903ce1c9c5b78903120a1d6c0e18b708773065455143b78446453a1d1c03907460ebe5f2875b17c50e8e01c81951556247c48e83178e4e070a179c6ef0e4e16ec1898a5905e65a6a0cac039032a0e645cf8be30dde0c5c38d87150ad61ae4aed8be0862f00e40ca8399123e24741134033872200ca0f4cb6126ce2dea0cacbaf032a0e645cf81e91786214c5ea856b123624641d141e9832a246c48c8399173e520c1d58bd4832b0e645cf8195082e56ec61086ef0b76135c17983ab175906564858399173e1c9c0f48317273e10641c88bad0ad6061c1d7816f2b0e15842ce8585281e21cc3d28195027a31e428c43af89de249a18bc3990832561c3938313173e245418b83ab8d8a576a0f4c1e9273e2e820f4c3ab0dde061c39381e909de5b5a18bcbc9122e15ac18b43ab92064d9c48a41e996da4d9c5e440fb8e4e0dbc18984192b0e4dfc394859503e603ec0f49427088e58e49e183fb01c2558a1d1c6ef0e4e5b521ccc32f175d0dbeadd8699082e1bec2ca96b703024b7c0f6964124dd0d5e3ad8bbe865f1d6c5d84325874a404a14ac29527110c5e9bf86cf27850c2e39395871e6228142a24309ab261aa4183c6090c0e4e0a182c3010dca4e8206dc40d01b606c2179c5950b0a15ac99c871b0c4e4a5a0cec4511ea6067478242d78e8a112215dc5d50b1e1614a619383003a04d4233885085730ea4a644117822e07da10ac015013d081e0fa8179274d07de2cf85be807300e43af8d3281f3017c60b4039884e0fdc10380f904ca00e43938215062607dc20d81fa83ef0f940fb922e842b109c1fb820701f2099401c86ef042a07ec20d92de844f1c9c63e4215884e0fdc10380f904ca00e43938585044e08542ed801908a257dc19294310465085621383f7040e03e41328039044e1d7c37787270572085410583250576258a15cc2b90e2a1854a81838d07462c8215cc60b05750a56303871a842b109c1fb820701f2099401c821503f61c9c39485ed0dde163c2dd958703be4f442b586df2965089e37787270e52163c2c285bb02c656c42b5821d26721b3c2f6871b0c5252140ef898880731bbc1f287270b1e16ec2b982b90e8a0a541898227033a4f54a908f530c52181c9c8875f13b200e44f542278e4e1d1414a83130dde1ca42c28e612a42181cafb84510576082c11342bbaa060e341d08c7d0ca225aa15cc2b9224a0aec922833b245d0aee39387290b1e16ec15d42c58c2a4e4215dc573245e0cdc19091a32452082c30a831320523bfc0bc93330bd90ae63939541245248bc191831f248a468caf7927e85274df4a5f4169a7e205a4b3a40f981f209963af875d1ae508ee3af826481f303e411cc75f175d03e621383f70472074411d80f88473109c1fb83e5040e1d7c393915f0e8a0a4c11d93652d8e4d9c11c829511fa23fc5aa8c7d0ad633c214ac5bb1b823bfcb4d4239a2be1d1411c42938ebe1bbc39389eb189e27b4b638c7d2a422cba07cc59515da0f943af80f91b6508ee103842707ee0a5c14987270b2a2bb418983e522be45543a283010ebe08e64ec8b2113b65a6a103c42707ee1654103823904762bb414a82978ebe30a214ac40305261d7c597429387ca0e8c8ac429195961d6c564423f8eb62dba11dc3ff040e08ec0c0859503da08e42138125040108ee21381fb0473081c37d83ff07ca109c1fb87270b0a08e411d823f046e1b6c89582910ebe1d7471842918ebe0524132c75d17f508fe39383ff040e1bec11c81792b3e109c1fb87290b1e16ec2b98eff29724d140d693330bda08fc3678a58847f08fc38c423b8e4e0ffc37d823902f21ae411d85730e3206b411fd3bf114d08ee36286c10e4e0ffc37d82390b0a08dc3af8e30847305e4aa08384846f15b498842258d821b146e84207884e0fdc1f2872706260ffc10393810449089e2a492a0844b1d7c69e421d80560064228815f1e09085e3af89d8842b1c9c9bf42098ebe313a103c75f1a8d080e3af8db283ef10ec90841c38ae606ee63e8cf083370b84865852882a30b8c7c2852881fb088c17082e30d0e03a207cc38d22b1036eb61881c810740fc132921480af0fa41ea8bb6808315cc9c44039871a) (ReplayFast.packedGroup 6 0x119a09ac02b003211443d8404b843a057c0be83fb032a0b5c1f085ab0e4e161409a85390a7615a40ce82bb0db20c1c58e8309027a0b6c342852108e6004400b804b26fe4e44a5782470d4e18d2184c1b70e4e1c7c2c28b1d1cda04f43db8521268e4e740e583cb018e0a3c172820b2b5a4a849bf92b92bc50aee1f085ab05761a0c18381b70e3e161458e8e6d027a1edc2909347273a185c0e58e8b07950aee2ea872725ea181c8a7824904b2329c3ad8ca4826b070c10e815f02fa0fec16b81950e4e1ca438f85850b764c4409e8403054204d418487410d320aec35c92f527e2111c3d68c2f186e1e9468941358b0a1c9c98881c30bd61ca42ca85930b1e16ec9cb86d926fe4e44a6193830e9e005409a87430c5211f4af18472843b05f41fd872702be070c16b81950e3e161437783c7043a15ac1a381bb0052082c10788eb29861ae449d844787c206dc2d583071cda1edc9a388b503961cdc063867705c90d1e3938347052a0f160a185272d8e0ffcac395c126fd0d1e3778727088e1c6a14ac34719e105f61fd872702be0c4c0e1819505ae0f842d5816302fa0a541e28abf07c206dc0a1852d187e1b142a343c587c211840a18527078a34ea230d36715f50d1e39388e718f90a5614a8af9060e164c1dc8727036e1c7c73696b50f6e26fc9a3939d18fa072c1e580c7051e1c54ab186de860f103469542958b260ee40db8727127630cc560823798fa1c5435c854682fb1b6c0be8237185e30cc5608c37073e1afc0a29122846f0f8423384711afa368c112c40d2d6905f61f0872706261b6c0be832d042608dc11282950d8220244778b1f02922014a76870b257244b2112c3e1036e050c8d885271ba208942a3429596462d5c18081490d8a447a11bc6db2d2a08dc5658ac70d862b0a11bc143223e448c1d491e682fb082c196817c82bf00e420b8c2102bd05f647589c512764a144df415f807256ec34a85930772105c37d87270b0a4dfc11b853d03060a540af93110db60d1c01c95bb0e4e4dfc20b81c308864ae422483fb0d06088c30c828d135611b409684990139057e01c95bb0e4e164c1dc937f0df608dc29e829502fa1a640e185850b76058c15d815f060e4bd4023828d007256ec39386fb046e060c34a8417068f092ca5c42378b260ee41a3823708c2070c16b819508f646c4241d21f1ae511ee58484758eb62c1a238c3e1036e4eac3ad8da088cf2c5c3ad8b1888c30d1c219cd350eb634ca11bc23703390d1e01c95bb0e4e4dfc34a84170df6070c3948585078e4dccb3f8c7d24de52e438a801d002a41dc12595cf130e04b422442378072070c0ca82d707c206dc11b84170df61d6c56486c102860ea445687ad100231ec1a3430b82860e94b5c423785ae06540e18acb243e31ba0e1c0390b2a164c0f381c30df6105c0bc959f07720c2a0e1c19505ae08dc01c81c3086611843ad859503ce30aa230c59503ce1c9c2c98f310772111e49b8c7c886716540f385930e3e036c3ad83b91a7e1c7c06d87271e62265c63e4237838600e42ca81e705ae0654219802b127a57ac11b4433832a0b5c01c859503ce070c4ca8433061608dc3ad8c36846f26541f081b70e4e161421a840d02e21d6c9ec813d046e3a4c6d1430b8072163c2dd86fb082e05e4add95eb12f6112450493450d2a1a6400e81390616092c221957907f6580c11181a5051910d63ad8d7c88671d6c4e243c382e211320e1cd33007216140ca8727038604f40a483c3046e35b21e1c59503ce1c9c2c98f31077226b463e41c3807216540f38727078625644ab81c30b2a079c637859503ce58d21e1c2d726ce00e42c2819505ae0f840db85ab0e4e0f0c69e86fb082e05e41c29541046e07243d6884f1ae64f046b643c38b2a079c39385931e620ee463e83739b822762179c75b14e1067661b875b186900e61e19101033a1bbc0ca82d7036e00e439387290b0a0dcc70282f31b7a273c2178dbb078e17b42b995e686e70f0c880819d07ee065416b83e1007210ccb4183730e8a267cb4d437382ea1c9c1b4831306021654ac3922903da51448df8373244510ce16b83c3033a440401c93670e4e1bbc4a3894908650bce2dd8eff05e50f0e01c910107860672219cc7d2a410bce179969b0e8a4d121e1c727137626f40e1419d80720f0c588819505ae0f840db8d8b033a17a46c4419d878600e44dd89bd22021bbc39387290b0a06721e1d101032a0b5c0db80390e4e1ca41e188f711ea2cec21784331672111c2f6443380720f0c59d91010dde065416b81b70b0a10bc1e38b38885f15549f743c3a202065416b81b7007222b41e187ad109e3da490f86ef0b0a0f1c70843c3832a0b5c0db88ad0f5a213c7b4803907c20fdc217814307861c9c3948585220210cc2f68435088f15acaf3443582c636ec87b937f28ca07ea219c9ff043a15849f789fa8787084410789cd2b62443c87b911d078607ec20d9124885f0b5c217872706d20c4c1fb819507c200e42198033167510ce8ca8afe885f1c9c88086ef032a0b5c1f081b700721ca42c28b11137a26ec6c585e91b1206762b5819d2bce17b2201c01328350fce3ad8d5085af00e416b83f31bc21d6c6ef43f380720b5c4f0872713be31f43778d812a421c6c38a8b270ad61ae46ee95db1bbd0f1e2b5819c878b1b14b7142d79a8e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bbc99d8c0b287616020f4c1e905ae32ec3ad8cbc85af0dbc0b881d103d21c8c0dc840d05ae25d44bb8b8719c21d741f083070dca331c3a88ce3086604f41e38adf1cda5ad41cf87b719b64e849a3939d116a0bfc57b83cb018e0a3c22386b9271e117c3d583f52ace0b9c115868523664dfcad686f90b0a1d2222fc3e10b5606e4ac4894f19a613c4528444787c216ac3918446878f1d7466383e10b5610340dc872302e20f1a219c75d198e0f842d5840d03721c8c0b88b1d15be0f1e1e394891166111a1e3c6e50e461ae435f870519b64e840ae82ff0ada10ca16bc36f081a06e40b881e905ae3a4c3ad8cdc85af1674206872302e2074416b8d110f6e22d43ad8b8907c21d7c66483c70d72111e9a08470878f0f849ec813d0eb616740dc87230b6e11342a985230aba4e1c42e8ccd19aa13a42508cd886df07a4659875b196907a60f48b7b196625b44b58cab03661d4c65b86ef078e326c019842f28961d2c65883ff2d8e0dbc56a43c78ea632dc1f0896b12da4cf44c1927519620ffcb5a8ad483d307a4644436f9cc22814b5841e983a207a41b783c7088e117c230872301b6210222fc45f07c210340d985ab08e634443db9347273a0724b3a813d05fe11b2239c5732bce25dc4ba86b90d96540423891b30f5511c61f0840d0e4606cc68895010f6e1eac9a3939d07ea59da22fc3e1081a06cc0b893d90ea604f422f8e9319bd11b638a93bd06c60d94324931707ea395a22fd5850da6592c38a93bd29e24c5a223c3e1081a1c8c0d985ab02e2398435c845f1a22036ca8087b70f564d1c9ce88b515ee0f2c39b80c7051e19dc22383f505cd111e4b484471d26328a22fc45f08c34d9c652445f92ea25dc93a44038e4606cc1f0840d07960a3c2d58d110f6e4d1c45a8af70e6e031c33b82e6878f0f1c20144478ad61bbc9e6933d0e361b244b28c7c88070f84206872302e2100c68880db27b21d4c3db885f027a2b8c9ce96b52cea337c17f856b0da610ce1b1836507ea2112201c3e1081a16ac56f8e6d2d8e5ad458e87b7194a336c09e939d0ad61b4cb25851f2cea1c5417f864f25660d921e3c3e1081a1c8c06d8ad1190e5ad499e8c9283d32df45c3840d03d22a7c9b38e6d0ea62de40838b8b267a21bca478b8483d3241c48481e90ea62de493a8b8a87071d4c5c5436f86de32cc3af8cac86df0dbc1c183c5970e1d7c5bf43838b560e0c4ba89771976331c1f09343027a1d5467186ef2b1e49d42c28adf07a60f1466d438387061d4c0b8840d07c24f6409e875f12e625c466586ef2b1e49d42c28ad92d6a33141e2c56b2d2d0dbe1b78ca5193e1d641a38ca886df0dbc9b383b799760e0e3af8cb886df0c6c6598cad0eb232dc1a3c0330a150c4e79893eb1cc10c1e37f82d7060d0c2699f9468860f0c1c65242d78eb60b5a183ccb3288e303216bcc0f194e32f49b38cb485773cec8c691e1055e429a15cd603070d0ade2b786ef27f50a562a0928312b90a4e03084dd0246040a148c353287908de2fd803d08bd040e05e8102843b17dc13892588387354464a8d471a7a35b45838baf072a2baa0ddc56b0aa106763ad8d34832b0aac08880b1172a0bda0c1c3a5276505f69cf8c40826b1c9c37d94b92b7618bc125801d03064d6207dd1650e5e45a2025d0590e5e4152019c04b038600cc584803302fa012c0ca848305ad00ce0be803900660dbc0e1819505ae0f840db875b07062c1c2b38a5b1b9e05f416b81950072070c019841906de1d6c583814301f6012c2c281350dd6057c2ea875b0d820f840db85ab27e21eb4400886d0f4a2c1c2b38d1307520ae453b83490a620c2c109870d196618dc8a7417d809610ca0afc7270e520a4a07dc727007200cc1b783130096070c2ee820b2b621b6419689c50eb62702025c0390066070c0ca82d706de012c07d88e702be487c4ec415fa32a26b207dc5850dde00e401984192b0e1c9c34c809526fe0f1c07d8c7d00961a541b781c3032a0b5c1f081b70b5605f40af88ad0f5a213c7b48a65061632c48ca8cda82fb51cca18415f836e2c142178b06818b34249f7404b83862be401c80330832110c0e185850dde00e401984192b0e1c9c34c809513264dfc1e380fb18fa0dbc34a819505ae0f840db83fb076e04ec9b8871501461ae44638547194500ce0e1819505ae1c9c2c9815f009605f41dc819d0ad600cc10e9493018a24ec0dd40c587c206dc2d5871f0b0a0c1ca348b1d0f6e04f49a3939d116a14640e583cb0d72031c14787370cee0adc062421d8b260ee439388eb037500ce0be819d0ad6164c1dc81c3052a16140be86ef033a0f1c2c983b900961c9c0af8313032a0b5c1f083c5006615ac2c983b90e4e24fc0dd419d80961c9c0af83130386065416b83e1036e058c0ce821d0286447418088ad0f5a34ec4278f68843b0f842308ac715860524b14419d82be070c16b821d162a0674083886f291e2c5a10ec17d02be065416b83e1043a0c1cb5a8d30843b164c1dc81b70e4e24ec11b8c32833b2b046888b0c82fb012c0af80390386065416b81b70e4e10cc0be819d115a1ea408392aa833b0a440be831307c200ca025c15f03860b5c0ca821d009605f40a1819d2362149c69f419d833a0a469e38c42833b4654b1a8c6e82fb0a449b38b230eb62c82025c585038605f410e81350096) (ReplayFast.packedGroup 6 0x344469d82d70bf235ba157c2d703ea172c15787530ea238c426a96cc855f1c8c6368e330ba213546e980db055e184a2e5cc270e460b5c0fa89c92d9e1c246ae8d6d0eb635bc377844926e20ffc2e5817101b60abc226855d1b1d172e4ea8dc32d361a2c34c84cf1ac9142e0fa8f3489470044af942d7975a35145828d6d0bd60b5c28584a30bb2185c30c450b8ac21c246ae8cfb10e24d1c38e85291e6a07ccb0c8a6485af35b42f582d70946142c3a985cb078e0ffc19444a38e661b1a16bc62705ae1aec30c42d78c4e1c246ae84a30a520fd431583ff0c7a1bbc9b885a90dfe1c8c1948c5b19f6572c437887105ae205c10f8d768c7b0ca461f46278e123574313863d19f60ca443883ff268e3e4c38e85288c4f1c246ae86270a52128e251871c8e6b06647c947338066539a38ec1b72b5d17ae2f58d6c8e2703dc23c88488e1312b43848d6c89bf13b470d415f82be137a08cc79102311c36b00944a8e130c8c5d64627882e18aa2bdc57b03ed0c8e19186268573296415c45f380260a822e6c3f705210c8e2e68d4506463572236ca13142200b2191c5eb0bba4ddc23685f9064617ca2fcc5731b823bf42fc432389e2299469d859f1a221edc9a386dd0a520c8c7c9446d8bba4ddc37780332896516434584f114ca35940e98c26855f34443db939d268e10340db859f08963cd41e88529088e3dfc0e583c90dba0abc154813d05fe2994899854306b211b2383c8e9089105ee391813d0b3e184c0b38ef302f61ea41ff8701902e06c226ad40b0ca215ccaf384d48dbb06dc3ca46c7a43e184a35dc63d0d6f103419446ad83f2112a315cf93078d173631585cc8d0f106c0af93308cff07e479a462b8c56189a33ac3f721ed18ae2f584d713521d4c3158d708cc31d4c70e463d8ea631b2315c4170b8d17362e686268c534e3ca5946278ebe353a2e6c5cd0bd5189620c84428b9b35746a284f114ca06dc2cf85cd0bba1bbc9b886250a520f7406581cb268e21c40fb8d568c4b3e4c79a8623883207e230cc7531ba517763a98d708b9b13c453286190bba1bbc01994590e92508434585cd232a142c0e98d9c8c332c7c90f8d788bbb177430bd1950c271d4c6d246098eb6283a300c033289517fe9bb87531bed17e620b8573290e0f1a2f9c95312aa49d22f7c4e1012917ae3ad8d6e8bd31d6c63545d18ea617422eec75316b1038e06e80e28bb725749b845d988320f1a2e8c75b1c69173e3ad8df48b9b2acc56381d3169d172e5ac8dd318da2fe46d285c98ac206cc52d45c793060f1a2e2c37d06fe580a2e1c5c312320fa44ef45c387aa0f8448e458f80ae163a2e0c253238116de3af8b168b43013cb13459187d22a922c7cd8107c22ee22c5c75517f9160e3bc87550ebe338a2b4cb3f0ea62cea2b3c5791c211516ad48cc88a8707d4a26454188560b4c097453f825644e2299c011003603ba298c05d0c3e5282297c127089514b629c853b0c69149e8309007031a4272290c0372d59147e90990a305664772163d2ef05f50b06095844a856b14a47c282c7056a0a9c160917e856b463415a9174858f3e149b182c7244112be25785288597147c165909d058242da165c2cb057e483228fd20721620b0c91a43ebaa3a3104627840f18e10f5e1f583d907ae2e6a1f5cd0507d62f5a28cc30116c5142e61f8c33232a3132283c16d13e2212c22181070d6d14162d08e1889fb005c014816125c913de0128eb0899750bc61444a1960e132c6b684f913e216944258107280a31946308c4f18e216cc25081b70e4a2182265cbd709962fda26ec7b503ad132e5fa8b6f17fa06e4a1a87250f6e2fbc2d98fe8896734a425990c3055247ea259c2bf054e4262199c4b306664452259d515066712cc1998321240512ce88b831d222512be7a384af09660aa47c344b3895e47dc15f9094895f0b0416182ab2119123e24790fe893f050c2934499802e00a40b3434189320d02230c5731faa13521a0c34123091106220846085633cec15842c980923974691871485771044b5a42b185760ac41649692856341d4158908688c311848c444999e4245e4155919e891f0cfc1559106890f1c940dc8411296a50d2242d3472709120e314865688e7562493996ae88e34dc40514461a43a0ac48ed445f82f259fa223c1b927d23442220c441235e0a948fe4441855652da201c4591ec10e06158911886833c6c8eb433fa222443415e90fc867b11041e343318dde5002194c16d0ac21132193c1ab02e63f2a191cd110f6e4e749a383ff07ea4fc4b3a8403027a50b218fc3810c5e0d02148c31f05220cfc986833c85230a4418fc327063e45542238331066a44d493f9156863f0c7c191831d064245a489c927f21ed0c9e8ac9153272a0c9c19490f524fe4572223d15322aa0ccc879433d867a456489c833721ed0cf62239137067a43d2223c331066643ba19fcb75088e0cfc19a9136888f4574198913c8683092412586fb2bd10a462238341253e0054148444780a655042ec8232826b04d498444338ea632621e3c6ef00661d2a047c1f5011e069a1b7c5930e8a1382183c1f102ea58b4a0641e983d230346048b61180e1d6c16bc2d71576303c2b98753182206dc498892f1e620c1c9e68c05085e4fac6054307926224bc93a42d787c206dc2ce9195180a1d6c607953b0ac2)) (q (ReplayFast.packedGroup 6 0x79c2ff8d3c83cf079c1f486ef080205d4af785d9055e0bc41e383ff087a208c40b8d470e4606c4699440186d2351c200933d0b6e00ccb4580948bb315ac369815d0bb256122eed4f10e31079e0f38a668bb35b94a7944df8f4a4e4c26f4441adca0574ac2931729e21c520f3c75503ce11022e8c4eb1c590e862bc8e3283cf173c99e875f0bfe0f1c1ff81e7084e0fdc4e485b724ce07bc1d091588b6f15ac9e686cf0b6d173e3af800d1ad916de019944b0ad64f34364937f138223f44f589d90602050c0b443958b4a0e522d9c0932881162625a8a9289a71b842b994d303fa4dea24cc6f10dda46ca237d4612b9211ba1d0c2af19660e846bd448d896a472a236c0d1152100363aa800c88831d7c6ba400d8ebe00346ba42f185e232520dec7550ebe389a0d7c7550ebe375a08cc3fd070d024608c86dc811305dc04481ae811704bc93d8091011623140de43fd8aa24cccb3843d3829224ca1cad35b19050e363af8d7285d313ac715400d801a099215cc5d50c96453a15ac75f152d08be37d841b1d11070e1b7874882f70244a5740a5808a0d0c07440398bea03e2006c0a5084e05ec01c944b0d221a6437785bb0a06070c9b8952127aa15cc0bc8dc1001a0ae20e1c6ef26e2109c01c944b0d2a1a4434c83c72bde15cc2dd958f2d1a070c00f8017093206b49bd81ef013d070ea9086a10c924dc49ea8573001a070c1fb8551039604fc23f4227803a05cc42842178b6645620e5c2e32ac20b9a0e1c3fd045e080c29494e929ed05ee21381c302f607441dc92750b86070c0bd81d1077249d410b8171039508260fe945e8397109c37793d52a42070c0bd81d12b1e0ee493a820f041600a438f81b30d721694104874f07fe51a43db9347116a07240e5813d018e3f2c1fc934105c908260d987450d4234e422094690a521edc24282e484070b8c15a41c38b76370477f927482f757bc377937102f607a40e1846d24e9070e2138021003227244668941129a07f404f807b072a407a0bdc5732bce1bbc9b895212d0649d400f8025002e082c10781c308fe13ac27280e90d4e05ea0e1c1750dde54842b985892dd105ee15882e8814b109c281817b02160804052816300720f1ca2583ff0d32070c0e89611020a16dc0a48b03218d070e213810b0402070cb4e85dc8387042c21382010ba20e32052c17b0a06070c0e880a50772186435c936d0bf1029621381c303a21bbcac7872702f6029410482270b9e1bbc9b8810b01460fa42138201203e080c31e807b11f1089e36884270ca25bbc1dc841d02bd0826281848d0c1102960e886ef084e140c1e980a526da1ae41b287152b1e272c11341c387d2070a101c75f15bd070e213817b021608041048203038512363af88fe8407109c0bd810b0402082437793711a12080c2d294310ca21ae426985b307f2059c34a944b0d521c7c33b86850bb24e2c43888b5091917665a096f5169116ce21d914c89a71944128831b22b2456c1fc8359054644dc0b385f70c364f3a104c5032d3a0822101c3e904061ae42ec42038ab6080a0bdc5b309a6140c0b183c707fe109c0e881fb2c2205ec57c81490ce9134e2d983c709a6106c2eec42703f6184c2e8c50302c6051487a843b21e1134e2d981e709a60e360f3842707ee17443af8b17071a2c822e8c50302c644840a485b689a7051437793711a12109c01c944b0d321a2c2d285d90d72143c9ae884b10aa15f40db88430eea33f46d884d31b5d16ce2ee83e90a0616cc0e883b90c321ae4b7185f88b67189c35c83e90ba21b2c36885b30d725b8c0e8842703f618f42e7c75f0b9e2c8231ec6cb22b20d643af88fd15be31f489d462783a21bbc21385032b1e1744393860986ca52ca2eec5030bba1824104c3b90c321ae41f482088c330d9430b43b988aa0ee230bc7150c86192463e93910ded082610486138ebe2b22104c547036e0822304c427083a11b42e889828bbb17fc1f485dc8bff1bbc0c0841b2b3e51942e38699012917e63af8b068bd313ac5a845dd8bb21ae436886cb038616ce2e886512dde4dfc37793711a12080c3af944b0e3e19442d284f9165e28840db84eb091a2d4427888b30b66515c5a44203828a151c4f881b710aa1dd467e82028bb350c40e145d193921d7c46d41c38ebe109c28181c28b9f0e5456f43658422005c014820b02c20d922e5c0a1119d16460a28d0288db1d7c4ab43e3a9ea054216bd39128950abe1ca838d1949079e21383e30b1d079617f93dc82f70f8c2c84047808e2eb20b3c651043e453a0a9c21f2a16533c1714047808e0b5c1578df30bfe173a023c1b705ae0abc0f887091aba079c2e58d6d0b9e4d5c41b813d008e054c53280cd115e157430c8661089605ec327835b0e29054e16b9357106e011c2b981f102a6059c014802b03c9054e0f89357106e011c0448175037e054c3a9846c8b9f35b416b82af03ce1742047c159011d172e16b82af03ce16f420a8c210b961744183ceff060d172e20a8c21141a0c1c4c241e7a6ee079c20c85950e9a1a6404a85cb0c1258aa2e5ca0b2c550abe1578df313d2279c16b87091aba173c3a98df70dde5a6c9b8868b0d3237942678dec855f0abc2ee8d6c855f0abc53287091aba033416b8af7268e21c46b681f70b9617a462d864f1e61172e3ad87091aba033457b87a9020e) (q (ReplayFast.packedGroup 6 0x4cc0a7845909921e9c82940eb8a5203ac02287e3a05e0af482a47e18c3a18848e647bda1d24924aa492fd04311ec68e582190f861f9c17a843b23811e9e19c877720a208643e187e705ea10ec82347998cb61f043e188690fce1e9a2f7c6210f4d108e0a8892d08461e642569187242e486432d87a305463a6a229c4530bdd1e8e2fe951311551e6621187990f461ec4869811109e228a23d8c5290f6224b429482bd0f7a044451447a3853205423ccc423125a131426184ad02a202dc15180e505ee49448d585fd11561f2c44a867b0cb20a821c0c79921d50bde1518151125a02dc3d18f171e2a46a48d2865b0bf619ec446889525861fbcacc82f7265245bc869838123451e8e1518151125a02dc01a89b30f821f2c3e192c3112a1f9cacc82f726521e8c7b68fcd1f9e473c9208381ab06078e0f1838081a7122406944238d52108c49647aba4a20af48d545e78672179c3d547df8c423e7496047d78cb61dc22f3c2a30f92179c3e690eb23560bdc01a931d13651f36acc87cf25861f0c3f288ab05ee434a3e4d2512352566401a92fd1365179e15185e72356196c31095990fae4b0c41087e50f4f1a343aa82f48bcf0a8c0a8803513661f043e192c30fce566499492430bce459a29fc7a722dd052e0c6814a8847108c3e4853f01d91f2621187b50a520af407687bd825645923dad0c522991ec686d82bd21d11eae08f80ec8f4f46e415e91ce8847108c5bb47a3a1ca43ac874860308511e5e8dc916f239e43543cb88aa8f2b485c3c6c72f24351e1ea6781508f0b0a8c0a890fb237245bc8e788ab0f861f9c99491c92286179e08f80b703c24bfa211c06f0506192c32882a30672054405b878503bf077c8c391a52332434c088803705ee016c3f4877b00fe06348829139009a04ac07441df8546108c0ef812b219a1e648a64423806a4924918921321ca17f421d878c83bf00d415181510c060f8c0ef8427088603c42f3878d1f06485c7c0872f0846486a2f3cea91d4e43a439790ed08475384a7e835f281214541c041df82a219c42f382a304321f0c3f387c90efa00d405b820f0f2a016c3c3842303be01fc3cc9207031a495c88b479984321e5e3e187e705ed1e4621d923683bf01bc0889217229a077c397921b29c21e44a7e478782be1e1a3cac1510ce20a8c03790db21d24ca439790e321da433421194e129fa077c3c8c82704011e3608893368f0f0bdc218d2072432484439e84311aa91e163288151016e047c034931501fe57e4a2480428ecb01843b2477780ca09fc3bb4781905a25f23bfc2dd025203b23bcc4972565000e76d800324b1034e01b85f501a652542644777808a04a47464771ab3256842d942f782220bda3b7d2c305dd1d9e01e82c3096a08dc95280d88ecb048c04f460f8c1e50ca0e1c69903851d6633896388e97287c59a807b15b11d0e530807d14911d066a68c248e3f288403d8b4081ef03dc5d5471997e611645f6470997622a8c1cf8ba0891f4c64150438185c63c4c97c92e0867f123c19f82a50701161e022898681c7161c1fe40dd81ba49e40b9817701c51bde25a92468dc3584c83646cf8d8e293403e8a848d8f01e403b8cc08d7704f40a28221ab9a011a0bdc011044205ea183c415184216f4183468f84460ae233ac60b0681198607b93fe8c9340fc08690da8c7b197c02e86278c4208f4ad0868c8c2752c485e446d819611b2304c6a50e9117e610f82848bc301e403d8ad68b67188434743e583de16ca02bc3e500ad08b6116884488830c8422045dd869a4da210ec035043908de25a82368bb3046c49c45cf86a6516a286c5a50a1917360238be082b715b40ad45b78d2a1a4434c80950bd9137e20693a289a71784b3d446b817a4072220c2612c65102e2d5894e880f2bcc834811119190fa6945835b08c90d1ea288284801b1d7400642f18dea563a175c2eb05c219f415042af8d725402006c75f00190a5e9cb9552801b00346b942918d0611020f3c45308aa17ba0d7c6ef0bb21b4c36486ef0066526a006c1e7001a0a440d7875f052e35b42b5842703fa34cc21394530b990a5e3af96871ad906be14881e7001a0abc3af829703660d1c1f482f1081606bc20381b3084e16ac3aa93431b5204f43de84d32ad5101e3aa8a9885e357bc1e383ff1a66299c17887bd1a790d1e23583470ebe101c0d789d909bd101e0d9840724c61edc9a385cf0b6e137e2b585bb0dde18049e688e509bd173e47e88ad13810d1e235875f0ad60d1c4ab89590dde18049e684df8bb25ac2235c3e909be1772157c1e7084e0a440fe800d055e173c3aa875f1c6628345059274855f0fa43aa846b09be1d7c99e8b5d1bae102c54c85ab131a0abc58e44df94ca1d7c6e78b5502e2498c1cb898d0f72137c6ae446b8bba1d7c369856b084e0d1c4ab89590dde17649dd846a8bbb1d7c63445cf8ae61b4c0ae96e52b0a069c68b85dc8523079c2e787550ebe0a446ba4485890a1eda2ecc56b0d9e57722dbc7551b525b1c5ae44018da610021a3c75518e10a462b589c9267a0d1c1488dc100824faca0542918ebe109c1fb81fb28a60a446994347884e4cf41a3446ba722563a0adc15b08d510069de8400888308ac172443d92be50c21d0c7550741079e3aa81e688031b4c22041e78ebe173c0f38d74855f5a6471341e78ebe) (ReplayFast.packedGroup 6 0x112a025c051009639749df800505020124305820b00e202ac0968f34815712743b281e7013e028c225806700c6069427a84a709c21634963895d090501c6028807100960a04024849d0eca079c30582e7041602ac0968709042e0eba055c49d0eca079c04f80670e1212749fb81e709ea203c021406d8aea380202ad083091a473a025c04b05960144038860b00da082c4e482e709e64acc3b3966f0f96200c3cc84eb0186042c02a8443089607cc05580532c4e08c400287eb0b5e05840118501026e165c33882a08fd75a1c21247cb97de1d4c5f94799956a1d4c55c47898c16594c1258011003a589c11881c10542001433885970013002474247678c16195c31687988597014402584f3139201b410582cb0e1359bc2c5cd6b0ebe162a165c0510c16195c31683af0f961d7206cd0bb2496414492490e5058609743f54055a1620b2c8239237246a3d3c918803101b217ec3c4889500a9151670587531c0d02ae055818d101502ae8949063096a449a036c65300a209f4025810b00e24acc03680ab089619440fa84af2b761c22257d20117fd02ae32880710096042c028827d256602ac036c06d208d02ae21d83ae80db42c416592371e9e470401895992aee0362025c06d092e02ac225844300da120402580710a8a12bc3b38273144d1f5e3eb900920aa415c3fd9051206a196c2fd85b311320152036c051256602ac02580710886112c40684f500e20b9c02580ab0886112c25786430fe243ec125806d25f21382257c29921f612ba406d2b30c16195c31684af0fe3289c3f88273102512be14c96ed099a1f5c3e5900920aa414425a8c8e815712bc32780512566012c038881d25660a6487d80ab1019207640e900920aa411c828843b096a2a1a40ec81f08763d3c53144af8096014403884ae8a8b402482a90570ff6414411b865b096a17ec41644af8c16082c2578095103a120424b8821053243ec4068113210642c4836825d08765bb40af854490431d9c21d8a308ecf42c491a87672461207e5268a8704e63d3a40ec60b2566195c316880d0156204c139843b1499204e8e08f4f04ba293a055c113210642c412e80aa895f182c26684e92566195c316880d0fae289c13984ae901f057c3a48759038520368049055206a411c828825b087612d4661404b8ca2012a405d00920aa12d4828480588763d3a025c05100e2012c17347d78226430485f87d721050a663fb9009021e4032025c653256612bc21d864504fa0944305820b09ea133402585cf100a087c14c82ef946e1d6c51a429985320bba402d55d29fa591cb1c8d4305df1fdc3fd82ee8ee314442a8404b8ee21c140258a36895f42c48238f4f022628ca173c2e7095d1feeaa790088ff3597c54d42ef85ea1fa43b482ef0fef0444089905c8ee3494c92a865b20b249543b891d28097012c3978113217d01c603886a88feb1c6c29c86348fe71c54a2586ef0e4e258a038c071025201c40288281093a0292211c09f014615cc963407180e204ac21147998f962dda211c44b042e2e92038c051009e55ec21180ed01d20a8c0598a290d521f2c5bb8653174e1e643ce82f5022201c43f490eb21aa1da4a95427784ee09748e647cb8f961fc681a87ef84b6411a3e5c25d0f7b09cc8e041ff83c207fa3aec75d0ebe33823d5cadf0ea62b8a3ced03b20ae40d417a87e90fca1da49588c1885df415c823903505de41123ccc43b208e48dc8e091e90eaa18f23c8d2bf2b31108e028804f084603a400d84e304a23ada3c3c11120410ad63ae82b48bdf2a2c3ad8a888ae3492487280b123e5138e271905304e648ca271c27704ea411a211cb7700a209f4354432ba0764154058900c84d3300c5248c95192254f464941e3a08e437c91a819523d103ae8fa9053249a0654873405180a2078c8c3826901d646e412a920684d309a40f1832b125903ae134806501d624b402281e31f023e0c028825102a202dc107809b013e15c42718095005a05cc999842081d709a40f1892d065624b4075826983c6461c028903f04da481a0f1c051125a09a40f1842322de170612d91988847099c2e0426980a209a48178273233109a60288269029f099c82340518846014481f814f054624b448681508657049c8a6414f925a108c028903f008a485c90c865b230e054405b812901d204ce2fe84ad098619ec60f921281d701143c340e5a6524722028c92d00a212b426180e524a246ac3d5924b0bfa08643e5889510d620cc075924f0c761c2c91b40e5925a108c0a880e5054604cc486902e82670a8c4968151057a243482a40e5925a014426284c3095a108c0a880b70a5203940998f171e2a46a481791a50cb617ec33d888d112a4b0c3f793292346053c869954922de078e3bb86a8829f078caaa413380a2108c08140019eda223444892c30f8a086446f91cb000254aa081c4ad125a130c099852902a21aa4272877702061ec43de86211eda1e64446821925865524872410381ca01840814133a0aa414460f8f6c80a3108c0a8892d016e014482b8045025203a2075c339249608643e187e70f220bd2028c423125a01440958129204101462118151125a02dc07582a301d200bc026804500a240bc82a901520a226cc32d85fd0f821f1c3e587c310d21e7444a886b0fce3db4994904f0bde40d407890450656)))) (q (q (ReplayFast.packedGroup 6 0x48cc1389046848f092412385d5002208c22b3c04904820194a8d95e687430e842b342c58dde512c38a8c770c6a0b123acc75928951d569b98c7709c213d23a7c2470492006c764472bac021d22253c54b094d17deaf3824e8aeb15d43aa8e20843b17dc138936b04390dbe27a809f00ce0dba37cd03b261e40322ffce3f0f1506ee27d81ba8387229412486f90385162e12685bb28ce1d3c29d953e872f3fc42748f5686671e6c22c83a080ab013c7bb80ed01d2476415180b30cba4bac86d404b873201547c08f8309b2012c1cb881d07c60eb43e58332875b1a543488699012a112c21e9431088600cc0d786230256123c17343978b161f2c39583970667015490a839900961a5434884d90d32025437792070e2a54843b081af12be49fc83b83ad06662de21cbc72b00aa162c1cc804b0d2a1a4426c8699012a57bc21e88290bfe57bc9039431035e41dc0b18333176a2a941cb8bb8905307ec8a648279cd213a404a895c8c93192484f4823a42a098c903475d8d32025434a8691272225ec15092f9240a008c060821f0622165cadb85ad0db5072ea1e85f30395154655c807917d9078e075870b03c5067e0d2819f0aa11366105820f02a108e60958f3480ab1364411839900961cac02a87cb0ec1015639588230472136402584f309d613c4959805505820b9a02acef70eba54e402a47cb8d4a012a02ac4f10f963d3c12d80548ec3082c4e486950d321a442dd871519e21d844af81af0a6a0b9c019848f89e216bc24746c98d924ce226cc823073213ac04a8651009608e422594312dde04ac09683e305ce3c9430a866f0c5e54e44bd84d9049d123e061848e9047207402582390732110c2258419133207e2311d5ef0c452086a24881fa81607e240ecbb30ea62eba11cc23917491dc64e486950d3216ec337820b0dd6110c22593a50e8e1d140fa82a125f2481400d80230182087c111818508fe0c442db95b709fe1b6c3b8859690271a543ae804f0416093c00d801d295203f40e085370e110ebe105871704461c2211dc23b075d1cae02583e382a219bc1f146b58516110c80c844a8d5f1abc129825f234d1abe8b7826b23990d8e39586af2a8e1ad41b1947c901f25e438a480d94d61d4c5334805a2c6450c7de90cc8fe32cdc3af8b488fd728943a98a208fbb15bcaf3479b80da11642b34795a48e43947de91ca8d2f24b495982e70cde02ac27a94cd0d2e082c1b587150c2a17b4364880500da159c54684590f0f42ec08790e48ecf1d0486647618416257cab0436b86d6285c3aa8a548ebb0b3ca7445ef8e164a4215ac2b50bdd1c5e503888e8e131a6404a86950d2216ec2db9397272213fcb7546d79f9e0aac7b2400b9f9a0aac005458d89c6078c075843b0e1633222c3c2850c5e453a2a2c7872199140e2c3828c8a03094418d835307760ed4901818d06da40fc13d91b8875b09e4131903f2372029e0248ece814b4aa41c34051896a1de4909404b8096485c90c805104161aa405380a509ca13c404a966f09be162c1d6909f0c9e19447c08f830896110cb7690db021a40fc02493bf0146027c0d281a1003a4b1c3878500875b12b4321864f0ca2196c74b84c305460b3c909920723b217ec33d888d25624c3c86d92cd2372052e310814a814b014402580a7242e1aa43bc92130416029484f84b5124659bc3e540a580a2029c35486510c9e082c02781bd2cde162c2258443025613d405280e9016612a429c854b0e2e066493f854d03f106f601389c901d102ae0de8544814f029c27884e5009602ac22584432dda436c0cc8b6501ee28a20a5c4ad0cb63a5c26182a3059e484c8ec85fb0cf6223444a92b12c9a4c3c13090db1fe240fa055c04b240e014435492172432196c1d68251050209f481f91b900ba140a053c58d0096014435487792426029c90b92070156427c25a8b8317e20e745e393a51c862fba055c58d0896012c90380510d521de490980a70c1648647c1820b009e16847bb8e97025602ac074831b23b20a8c81f80b3006e436c98787dd0f361e5493f85cf222e052c901458d814e012c90383ad875e1d741d6875f17f5029e02886a90c16012c90b92190cb60944329828104fa481c959903f2372484c31085fb0b1a112c053909f096a2fc438284632435029e09580a68b1b012c02886a90ca609f48dc8281207e094490c858d242d029e0278f7701da03a48ec82a3014e26c22c6d2b32426196c2c6909f096a2fc45ef876117dd16367bb91d90c7a1ce43ef8be7099a085c09584f48a07162c39c862688c700dc22782050b9e480c1b6952d0f9e20ac43384630d56140c36b42278eba331c3ae875b1991012e02584f10d52014410584e5012a0e64b37864309be162c32884ed0896110c11396ed0532012472e93bf014601c404f968f03420694002801d0a021c3c00485508a034f5402083630dda0c6226fcc151469089e35480510416012c2728095073259bc30586430b16110c225865109e213b402785a11d2e001406f82cf1dce06640fc857309be1c3c93f8227005a05dc963931689bf0144354804b09ca0e6410580952cde162c221844b033213c40fc80410849090e3949391297e090c20e448d94d21d6c533404b80961aa2165c17109bd0206018808082c314e429d81378c6a51fa04dc0bd2b0501c6031809b033e) (ReplayFast.packedGroup 6 0x481c90a90db0be21c2c07c4509925a012c006950d0a1214c43c38545021e033487390df0e1638222a2d0bd20ba52c401c4531950e2a2c7a7870b249a1bdc85e4509a42e481c90a909f0bde484a25cc38109350e8e0068a8914da287c1d18a74894b1aa49a98696847b196c3ef406780ce0e04094849a80cf012c006800104a20e04241806705460b3c2528109026353347ab4109857a0bd43f487e50ed24ac4098889b21d2439c084861f000e08f2098d1f502624362252c04f0096003420f80350166280c07484ad00aa017417a87e90fce1da443c887b047a20cc9264055a42e476490a92130be219743c04035809e107c01a921721b6476490a80550be2226c32e87d0806b00d40754055a42e015430f921480cf0e04241804f000203b407384ed0036126c033809c89370a2c0004483850a0002220c749094a4e5a20fd03f20aa40ec17a87e90fca1f9c3b492b110f20cac08480b3000e03a411e84ad10650e06000865122010d0e1418000866f15148a642678fc640fa10dc54f2a410446244947712f9019e2ff95ef2201013608895288003000410d8237009a107c000883104cd0136352841f00ce1364025800d086210cc026958685ef0124a1e42bda42e46e490a920721b647642f886f8805b3e0c7c08342800300b40008067083e0af4219876107c50af610d8067005a1a2c02582670d32292464a8c9103a61894601426780ce10ca10dc0670096003464541d7a28e003c8f84177a42e40fc90a9213029717c424480370a61040e672875b05ed03bea6696ec806b4afc43d402d8d5200063528035206a019c26c80010c16107c321802d13920b5c219402d80ce00d48dc9035000200b420f4001a3a2473c496853f22de0ce42948797000212b43c240358d4a00d2042d27503f100d620f806709b200d44e4966f086500d601a841f00ce0214016c0670096003426c84310896110c0269535005a0a640f096ed257a133427293030fad00b622183ff08960034063804f0b42086c088819903f21004023802d027a07143d49347020e21c40eb948f181900b698b854d02ee05cc19b802d01d2139404a40858096003426c8431242e40fc90c805d04ce4844219804dad0210641dc4035883e019c26c892d006a2724095966f0896160a01ac067083e012c00684d9086201344968151016e112c2218085006a040c0f380ef2cde54da081c92d0702179a077d0d321d60af43e64085925a054405b804b001a41543f18103010a03a2026c92d02a202dc81f9187009a13c407780e10f69013690b91870bfa0544496804b001a481c0a5804d0f1910c64b9966f0b05107e0338c9687031394b764337816612a4134421b9d2e0a8c167879c806b46a401a804b24a20ce4acc92490f921f3c30182a30f8620ac0769423043612b4894814913390bde3a88ce281df485c2fe921909e2047c07790db054612e4aa442678cb61cf43134085805e40bc3f185fd010a4962131c2a3095a112c221892d0672131427282f72dda46ac1c0924a820740bc0819056829702dc07480e7095a0a8c3d1865b24da4862026c035002a013488b818d066e086c3e087c70882204490183b30d625a82041c08304be0974829406780ce052c131812d2285098e0a591b90f7a40d20a5c26700ce052c12d812d22b108de096844a829704b48a6406784aa052c11b903500923d0c79f91b9239e470413a91cd00ce193c211870f04c5019e12a814b046e40d48e091b904ea019c8e642638e5e474a033c60b00923d0c79f849d0146027c9fb914300ce067a11bc14b0f7a46e20a5c255083e052c133823704be096c024844b1f5a3ebc91993bf0c9e028c211840103421c3c02394fb224248e42849230846f3e047c182670092112c9038263242a4efc32780a3084610040d0870f008e53ec7fb414b883e0954133814b0b82097c12d923305ce0124038860b1cba4efc1518005046d0be6861810f21d908de025800d0886112c85892351f5a11ac86f810f03320be40fc87e9034a4a8c2418481093608dc918414b883e099c12a814b04be096c919804900e23a5c30585a1000a110c2258fad033207e40d2849d0905107e12a84d9009600343f782671076107c12f825b246601249df864f0146027c2b9802100c242c49f390df021e2a3220fc2e704ce13644118f811f060124305864f013e108c01086f30dde2574337841f086120ee3f7825504ce136441d825f04b648cc02485a10c9e028c04f857300424f9c2ff483b90463e047c180490c9e108c37785fe8fdf095413387ef04be096c91980490c1639749df849d000a028c04f93f700ce3eb40cf91588fdf099c2e0c8231f023e0c024860b093a028c04f93f700ce0d0e0cf914c8297485c903804904c648541a186a5093a03a40a5921884cf099c12e87ee84cf40fc130920684ab09548dc916f04ce470212ac2550b82461a12ac25504a6481a040c05d010120c63778f310ae920b630a87148f97420c858826120111e7e2b5856f0f3d1e2e2dd80492922108a219c433192911c6a9084708e8735440068bae851302741444343893a0d0a2bac71b0ade028a036c57500d90b1610582c48df31c2c95646d58daa1d0c50e463580be189a138d24f261e439a137c6f920ad0876919821d208d09b613691a7205e09e48cc426d84e209b4137905284e3)) (q (ReplayFast.packedGroup 6 0x18fc31d8481004e20ca02fc00b000201141458007a39e46e484182c3125a3cf47a0804b001a094414090352382044c17e87e90fce1dec3c18007096a009c24b91ca800f00c406a8007036a02bc2d5872d00fe15fc0c687b30391014609380c100be02cc35a40458016473c025800d00020944022805102520a1404cc0c10262017e8dc91b5055643543ec80b080a3002c8dc800104a20a048b7853f06721ec2022c0010516002c81a803900020a0c225812b0002013c00591cf2372012c0068251018246d4155819521aa02cc07484ad06721a948e591d10bf64b442144039801646e48e7804b001a000425c803905ce24b48418281239a1aa48e082930e1643540878a8b09e613c40138e08807312e400591cf2372012c0068001070247340948483007247048da870b055614a410f91431b1a0804ae1910b06760c848e985cf237d00e67bb84f10181009e25684b52566472a005c039004e112c09680011e4a009c01c823700020a2c01c800b125a00042258027009600341288125021613c43528779008a142406c854d05f61f9c3c18051201a1e448754051807a5994b0584b524a101163058205242e40fc903909f21b6484c90c80510bf6113c31095490cb61f3c231882b10ce486c35e8896804f00e40008027001624b417384d9008a012414087150c2a112c41084430c461aa43378827084a07c409f809c808b00047928027804e002c17380010d520264013804509ca002c17386a90cde24b401c84d900960004128805f01f2123408780cb1d5243a475385290446542c3ae869f28c61cbc17c405f85ce094490b9207242a436c30f870b0be2017c31d88812586504c1b4836d240649b401192052a160c42022c00b05ce009c3548001008a0266149828a808b009c005892d0072012c00082510516543402280f901321e1c066810f0196439c87490df0a52187c38585f12a16389431d8d99110620ac44b872f2dc10266221844b03321fe40fc809926a5016687390e921be43943858588808b485c9039215213e484c38584b51ac100fe14c8648804f00e4221844b004e5bb4272800b05ce009c05e8039125a0004225844303c203fc02c96ed099a3bd4079865307fe0a0402592b3008a00fc35287d6807f298c5348a67147616a42af803e808b194c49692b3050208141289217207e427c90980510062113c2fd86a52432188432d80450192032c294867b2a16223496187630ba654b4355830306d20c54901404595262a44520855f0b3e00fe26e938a804f000401c800b125a0a04013803f0532123201fc4d9125a182c14082e704a23e0c7c09217207e427c86d805d021a1fe439c875d2432196c31340278002194c005892d05020944013800b000224b414082990ca6191430584d90d4a13d40f387f92572591c2539458804f485c81f86a509ea4864266823c801700040138045050200e42258127088603bc0008251009600340138045050200e4005844b024e00fc2728095098a1aa438a86150182110c26c8109057a0a8c36b8199295207e405a829528a90116000800b0ca20a12013c0011e4a002e01c80270a5e009c00080e7050a002c167890c801700e4000802700960034073828504a200fc00582a301be1ad4084400b898a13b4000844b0d52011429485d929520af400d80b500161b5c04e80b92506570c22186a90e8a0d8a073c0450072012c006800104a20a040a8844b088602dc235926101ce0a8c3528339006a066417a81f90fd206843e2965b1366434cb3291aa806b485c8c392190cb604ca013c001051600d42788343004e030605b82cf2951009e0008343009e00d4256804b001a094401382a3083e0ce4151804b001a000412886a501821e44928924b23f217ec32e82f5105e19ea060d2172426476490c85fb0cba4b0474f867a804f000426c94a9004e1a94325876b2572110201ac04b001a000412880c1050e3ddc01a810b09e6047c959817705f603ac3f487e50ed24ac443d832a806b3ddc02780ed01d20a8c0598034818300e4225812b0181052e2ae844c818300041a1804f0ca61364074802701661a9427a84a929761daa040d2b90e91019e2cb80c124d900fe0768f7729a20a8c084403980960004128806705ce24b4252810b09e6440437f86510d5213c4959803f025a048c8a680f9010249348748039249102061618804807f042c0068177029600fc092847705460bf43f4888525461dec2a7808102fe15ec923861f0be218ea2bdd5f522c5153e82990510c3e035e2fa863a807f052c006803f0f2a0bf401e87e90fce1dec3c180d701021224926960d21cd035e82980d7201900fe3fd82c301a2493401f9248829742f485f9009029642ea2a6d2dd0a99142696e85088a9b14243fd82c32b324942284d0092b324302252c067125a0b9c26c804b000209441c086a90cde12e4149850928621ae430a84a509ca02544ae871b28aa15ac100914d01f214c408790cc8a6300345448a1f14ca05147c544a5925a094428494310c2a1aa417382930cde012c00684d92a1a14c407c84a512ba236406689f4894b4dc425245318096003490b909f242612d44fa895d229a515410045098d520b9c149868b0096003428484ed09ca14c415a80f9021e439c86f870b1c2a380c2bd8e0e81f342f485f905d296217c407c4531a42e) (q (ReplayFast.packedGroup 6 0x474018400385ea1fa43f287c52562000a01ec6e1229900de3168631131600d67348502806301a40f0954a800f138c90a920704f240fa000c001041a014401a800700620b9c4969551029a13cc27592052a72088c38487710a6a0eb2018c0510582001e00080350c5e0144106805f00d6112c221800705ce55443379205044600c427280952a7217b431184ff0eb900c602f806b0002014401a8443000e0b9c902822300ce18bc106803108a2543c4d5849509d213eca9c897b0e8e263a018c00100a200d402f806b0886001c1739205054609ec033844b01de00fc128804b001a032417e87e70f0600c4804900d20a2202c01e960a8063012c006806b04a2017c000827b00ce01442218035089603bc003803f05ce481415180c905fa1fa43bd862f01aa00c42259449104207e40c3807f00b6016482e4031806e00c485d400780a2112c003806710424e943b5400780be03040338051000201ac2218035089603bc13d82510c5e012c006824f000e128c151821f095a13b427284bf0986131402684190066204a026c05501d61a7c32c876b0dfe01cc08890e5009a47ca039d055065641442fd929280ab015481f406b800200d4317806b02820b9a035c067000200d4317824b094613142728007003a006c124805f0482013c028844b274a5124410869f0382175c119800502064a0c2718f8080cf017c000827d006a0144225844302765b7420b841506fe0df40fc876b262e49fc9ea405f87c600d602880010d5218b401a827d0c16019c02f84eb09e613c405a8657100601ac173812f018607cc000827d0c1618b4b2984431d6e3a04008801d06fe589c11881c105424cec00286710b5e53943c4956880d73a5c11c85a080cf09f487d405f80021aa401a805f0c1609f402880670132030401f860b04fa18b42258eb71d0201aca2481f900e6195c020927f262d01ce32787f880cf00d4354800104fa0b9c74b85a1000a182c106862d1dce014422584431d6e3a0403584a328920dfc1bd811909da07e42b98656806b014449682c102a2014400080670896110c01a81e1013500d649681511d360944039892d0d520a8c01a40738d52192c328825102a224b405b8339016203b2033c6a9000224b40288eb71d0201ac00384a3054613b4033844b0de651240fc857300e600d60578263006901ce07180731f01019e0a8925f29e90146000820d00a218bc05e85ff0b761a643488095017213cc278807b0e2e030c05483af044614d49c8815f01e2019cadb8511091d02a605480b9017a24b4094828c80f702a405c84f109e6042c02885ff0d32025434880bd04a20004317804b001a08340a882e704f6013c9598e77019203ac0f19101087a50c469182a300f60bf43f487e5110a4ac431f84890ae1032681f90db240e484c90a870b0a4102e602885ff0d320004317804b001a0324aa280b90202035609f824e819301442ff8699012a02f4000862f00960034106815105ce09ec0278e7701720404127801b000e128c07e821f09da12fc262939102be1c2429b81dd066e0ad4af783a2817b02a400080510c5e012c006820d2a4e17fc34c80950842092c124814d0022006c00e810102a20b9c05c84f309e204ac29980bd04561d842c688290aee069a05ec62f0496006c34c869109560074a9382490202070437d8011012a083411985ed27221c2418785370d9a16ba05cc1fd0ecd02a6352805180960034000820d0d5218b4028892d04fa182c04c80a909e613c432b8779086202d475b8e810022589cb4380ab0f363d3c4058273242502d613e862d0c16195c1b093bf025a275c9ba835d008102a6000892d04fa43ec025800d00be00fc546405f84fa1274024932680a30004354820d06721ddc02f80b700a22724278811f1eee17fcb4080a904a2192c95c956f295e14cc058c2a303be02be3bb903f0f4e40ba054c0510d5200042ff80990c0e04ac07d405180be02dc00086a90eee030402880a9015e57e4aad40af80021aa4054805f01821ddc325865100a2093410681e72572057cab78f7b0e9214ec2a59397295e19cc25189b7056a131455e83368153014400086a90eee083487d81e72d020ad419b81fd02023a0204cd0fb03ce18b410693912ade3a02028c6a901521aa402f80010096003404c805109463ada028c4ed0b060144546409981821ddc81f8267205e053c3d3405f80021aa43bb862d00960034106815104fa013c74b860b2c4e0a8c77382ad00be042c4e484f30256047c32b966f086201b404c856900fa01ea04cd4070ae6510c50a407ba07e4c94195405f8d5200040a8827d009e182c2ff805f012a13940de405f8c5a08349c884412ade128c3f6405180f601b2022d40b0ae900e60248065014e464c04f4027aa361c6a005d40b1316093a003c0112d45000600082510096003400591cf2372001c37f804500724734145828500a20b9c841846b0586435401392e680a30a14145844b04a20142022c0070dfe002c8e791b9009600340008251008a24b484182c30072473401392e721aa450c00780e4804f17c40134045808a00e400591cf009600340008251025202642414045893600e600386510001001e00591cf2372012c006800104a200e402282e7125a420c1618007239a17c402f91c108d61c2c86a92e7004f1fa43f3888510f2) (ReplayFast.packedGroup 6 0x466205cccc7198633042018cc4815b012c000803b0d4e025cb5491010ace001a02dc5df0d11014604b803b0002014403d84f1015a066c334805b008502b6000861104620124003858280a3025c05781e70076012c10680010d0a010c2c180ab09324dc4036807b2a42001c38d89d7226215ac19980512425025e057803b0096000435380972b760b4c2a080070171025e01d800108961a9c096805f800e10ca028d24704d6469201dc05102520004025820d139202bc01d8051018e01ec14684f109e6341c095844b00be094408586112a1e032410b82fb0fca21a402186890e72196404b9167219a458c0699020812f492caa6924680bf184433b94310da61a2435c85df018202ac03684bd0741014601d8529015e012c000809700a209ec865866909e21a2402c8043140e0ae2028c001015e00ec2948251021613c435384f3051a4acc308876d0192014402a80d50e1610ec163805e812f112c09684270a52094408584f10d4e13cc14692b30c220324344866900a20bec3f4888500aa017ca58870b1069017e2fa863f0c76122430e905680ab035c85d403b815e2724128810b0096083400082a30d0619f4342805f04f609fc04b9131025204b40cd844b042e00ec04d93970e924e4412182a10c3606fc019853d27ce3be402a8e010eb6380a02ac03b08b601543f482fd229901563e2888500aa02b4a88863b0e16466204dc685008602ac24c96d90f3500ee85d91a5248e00ec909405f800219f434180af1392012c106809b05ba0a3402f86510ed5026e34282a304a2042c35384f3051a4acc16880c9013610ec06ad2372162393c8f4409b84a2042c0cd827d09e64acc06482fd0fd21f94442877b2562026c13780d501ae17d424484c92c2e43aa06bd24b1c9e47ca06ac27123e9030e58d8753162d00ee01d94a28183016416b40bdad52340422281e8817307cc9d281e8809b013449440b782363d5a05ac19f03f1012e02580af8d460002056d1a70432491a02ad079043242ea028d1f5055242f2026c00d13f9012e02880011f120004028866900aa0a6c168820f03ce02b400080510cd20154026820f05361a0c0f394d508320b44add86a7009607a2026c05100020134168861100aa19a41078f8903ce4e5c395404d80a200047c4804d0002014402a820f0cd2079c056c2850107181402f404d8002014402a820f1f12079c026966f00965aa2026c04d044d01ce180848680ab0004028866900aa184416896d300f60144000805505a21844334820f01061a24272809500e601ec00080510cd201541688611010602bc34484c72bc6094429487f9051611ac05e80ac815f020c03d80510002015416886110cd2083c021836b00e72574145804900e608d2056d0830a8a42ea041c05100020154040c2d1031d01ce3fa843c8037006ca56405580f60a1402a406399ae1d4c669405180f6014400080810092020c0398611041602b4225844318ee04b405786850cfa087c41384f50b72018c058945526ae126422a8ea508a502c60cc81f880c7570c04e802100c6059424c81ba815f0204028800100e6020c03d80ad2862109c37f85290592349c36980af0162130407a40b186a6094405a80b1237248549039213222e187c2fa935f0a0102c615480b9236a47e48f480b123c902d684f90c1210642c405b90ad01631dbc44040ad809218441058231089604b4238849900420254274809e8103020c039805104160204ac38419077202c2040c0731e4a01ec0408432804f0124013408380a2020c039820b0bfe02b44e480b1acde0b12056d44b0b261bbc12680490f160a04af782c5066250a422940a98ca21b9a04cc21f0065020e039805100f602041458583078a00344b982c48103020c8dc8083013101ce8808073046e020204dd0c1211a4c3c82e408180f60a2c040409984ee40d2040d1010ed6014410580010c2201cc4e4815f083256ec04c81e880e7000402891010ed61ce406180730d4e0204128844b088610641dc80a901e6026cb76852909ca123406080b48153123405880a9021e439c87590d9015a0aa412b40a9a182420c84680a920b902c68dc91d92432436c054c65f0c6902060248611041608c4342867d01021d9404d84e9012902060f3815f272e02043a4849306dd01ce06191010ed61ce4213807b016202a4039848d022640ec154879c816302c424640c380020144057800100a2274c353828a8183014400086110a52440422183ff00de1a24a8686590172220443480c10552033c8fc91f523d21f84346870b0ea63892060d0c12106045485e87e10d1a16cc3c794b10ea64c2c63740bd819612ba05cc0b7055247e48f991f523d21f842fa931a816f430485d90bd0fc252c406b40b5a13e4854903870b20cd02c604193f5206a044c8dc40af898e1dfa054d0c12106423431e900880e701cc8dc409b8c22082c342867d272e02043a484db272211f427a404f809e0b740599424813301ec463405180a201ec1424081a72e04da03dc6a7000101ce8ec92190c7a40fa035ca5f00cf1d7c533405fa72e020202ac2550865014612a80510002325c02f86830866561c20c83b912c259bc02a405f84aa066c64b80010866512c33284c700b71a2402cc60d2ccd01564b0843302c233c2028c2552d510136353804b8d5e46e4a7192148063))))) (q (q (q (ReplayFast.packedGroup 6 0xe7c223934722960aa457b40ad8bae42dc91e829f0ce900f61fa8529007a16a406880b3015a2cc45ad8a232c3206dc39186790a46157425d8b4309d22d4a059c03d015a16a40598a9715021c749a38871281d02ce06883d11ae659144389347107e3ee42be85a6815b00f41fa84ad01da02b4057c75b1a8d02b633c80d10b5212b41e8871d0e461ecc45e87370e0a1c0c83580a7887e42dc85a86a10c0a1d343948688807b0fd4294803d014e28843ad8a22814f00f41e880cb014e11d45988b5b036e167ca65934710e207dc5a183e91e160c8a053cb490eb62d2a01ec03d091902862d68468807b00f43ad829d1a9100f66af8d730142351c1e880cb007a011c1f48d5915ee1ea43d681070f4a500c22483ff082e10647368c40814335cc0fc80cb07a216ac01e804707d235646a380790dba1eb43d787a50f26500c065811501e6040469e409ba6ce371204cca8126ce29e204bd34d1a25024618f95ba80bf2ae44298fb300be2f3a03dc701109501c639181b710c101ae36e933f24b501a63d2839b2ac9017e55c855100ee51bc5c5405980ee0e940c840558cf2065a027c459028a143493b94d68097090c0b0404582da01e47d9403f836605b401c403d828a07143d6884f259100ee0b780398ab649740a28192806f032c048403193e60034490402d94fa00345174027830e222c1cd8dbe801f05142d581b700124f840b780791b7100260a294c72719001e1a68384800b4d9c6e5400391761412000c04b006e00040018007000a00240918397007d0026966863100d23adc21595270092009ca8382ad008609340918038800b4b342158069089604847ca80450c6218cc2ea89d30092395c0539507264e01c40d2802d000a002437e4007809600dc001952700d2083401892cd08563adc2ea85e3000e09b411385830eb21a1c0cd811f2a95001e02580370006549c0348eb7259a178c2ea842b0062083400089d3015a00ec2c5868707fe001c113940b001e20a40eb803d20da393c8b3403b809600dc00180691d6e017a018c04b006e000ca9380691d6e10acadd805e8017166cae54003809600dc000800304f63e240cd80b709ca5342001c00b009600dc034820d000200ec02a804f1f12066caa594bd0086280434c84e909ca5194307824f0baa177ca6a868900620a8c128823b001a44e48a3914d22ce45843018002809f015401d804b006e01a402c804f2a95016601d8037007e000202ac03b006e00047c4811f0335013ea24955a807700dc000803b05ba02cc08f94a880770004308800b009600dc034820d0076015415a8043140200f40af86a303c2028412185df009d015601d8001009600dc308800b00d2112c22196ed09ca1dac9d2824f0bbe18c434480992aa500ee02580010c22002c01b806900aa010c50080af09e200ec34485df0cca013eab7824e80770834308867d043e4e5c01995528017012c01b80690ca200ec13d800b00f615bc027811b0a05013e000804b006e00ec13d803f9f12066a01dc06b0ca200dc000828d007602bc02c804f007d00ee01b811f007501eea2985f6807f194401d94310d72012c01b8069001601ac0ff803f00f50166ac385fe8077000402580370ca20a34056805900d60944034820d021602bc4e484f109e60494a8782170076025c04d86890ad6177ca29824e815b0b44904409b80b2025c34485df01821e6c055409780b2194410f87f3013501ee01e82170a6228c2035c651009600dc034844b0016110c0f081f900ab00dc092844a808b110c235844b0062066a01fc7150ad61b4c9ed880f049d00ee02a9212806f01ac880804b007e00dc210863100ca3adc169803b008901ae025803f006e108431782d3007656ec3b58051884218c40328eb7001615d201bc037220200dc025803f04fe02bc13d803b0886112c3b581990b7609349d2914f0c6618c405a4037815e079c01f804b0076000413d827f00ca01440cd8037159e00d2028c06504fe002c106866900f6006c150403f80a2025c000806b007e274c353826d192d01ae01d80510919016e2ea805a80a302bc0f380970076012c1068001015a162cb3783ff00d60144b5493a5083249ac0e1856b04d101ae057804b000200ec04b80ad00d608340f3966f274a3cc4935856f0ad6292452e8a67143a1b5453285a325d102b640686a700a210ca04bc03b0096000405680af01721dac88095bb0d4e131c14682dd012e10244ad40b9800202b4057803b00961944263828d05ba025c20485df0cce1d5412740ad807600fc24680af03ce00fc01d804b041a0004056944b0cca1c9c2a4806b2b0e1bbca9084190d5902b601f803b101902861068243052d025e30882dd0d1101ee02c85da80a300fc4e9826c806b515401a403b800200ec02889d300f604a4095826d017a10ca028c0af0076012c00084f100a2025c050819b140e1d3a050c611048e1a24332956e812f02bc01d804b00a2162c1268001041a079c2dd86a709d613cc04b86830cfa4e5c3a49391015a066c44f82a10b8a091400980b9044e09b4050856d03463d6c01940b9815e0004025803b0d4e13c4279867d00a208340f38683272e02b40cd82a1002651ac3a49391113e09142dd858b09d609342e2837d01e218cc30d82a3012e042c37f87f30376546c1af826d027a032405c843b043a) (ReplayFast.packedGroup 6 0x86368864c8033194401c400f8ebe000e0018021010e003c00c89eb13da49d200cc00300420fd40438e61001e1ae49bb8529077249d41b989292a02255a007c021010e000c20080471cc20d641ad937707ea166400c83b924ea266c06986ef26e251547988573004e517ca75843f0a52003cac3402781a64ddc1e881f52c7e4dec1ff852902d624dc48581b703aa12144d740218042000caf785730dde4dc49ea835b004e006410489c924ea00c44ef4019802e006493a403180061bbc9ea835b004e4dc420089c909e213ac93a803113ee251c4fc84b713dd009e37793712bde15cc0ba9683035606b493a81ef003e005c04f400f8d420ac2001c003001e00f401383b9009602f420b834f0121012e007803d004e012c57e83b9267a011c1e8899b13060ffc61196b51745012e007803d004e0fd4001852900d2012c5834069809600f455183b9267a011c37793711a1201a44c183ff157e0f0c687406991ba0d9415788ec809700f41dc933d008e1bbc9b88d0907a207a4025898307fe02dca458b651cda2e845d380690f7102de784814501a1012e1b286b91e12242a013c3f501a64cf4377942108321bac2ca95870d3202544c1820b0ac653ac68081ed092214f415886a119e1003e00180b707a2003c05c8e1513fa27fc59d86172d0e009c35c804b1c2102f637d8617277a42aa05cc00f0df6000c05b83d1017237849b89687004e2f445938cb9188e377401f8dd88173003c00180b707f202f459e88f711ea2b6406a93e701720d6438881fb227502f600783d100425a1c5d280bd19f50356b438618817b21c49a380bd1a9d00fe03e803e804f009c11740c989f615ac1fe4027a8ca549c080400f8192377c0648dbd1676000c663839b004e1bbc1e8933d26e2384406a8a89001e2f8a06accc71c0201f46de839b02de38047088be309e205146758e0681a7481438640c995fe009c3778003267a4dc45d2859d019237646d695cb197103261e881b72d5203246dd8db90b024d1c43881f6819316740b7839b00120322068c1690d720bfc31440c9ab9637fa013c003016e385459e8dbf199216740b7802717ca378400485eb2b96380c1f48ef91a1a13cc54540038006032401e80d1082e1bec38a871b069e5412068c0d10193032401080d3007350c4b778cf10d961b441dc85b70071034e01080c900064bdc60040cb817a0c8a064c651004302dc6a9400387a2000c010803d267a011c06887150d720d6406480cb12ae24a4b7188fc81830f4406040cb807a034438a83590da21b2c1fa85290b6e453c35495870e1a032a068c6510079012e62b96e317c500e6025944a8043000c05b8e1500421c5435c933d1c22377c59d83d11e122f8a010c003016e38546ef86551c024cf47088dbd167600e45f1400380060fd401e85290dde39a432894312dde1b2c3688359004216dc8a789830e1a1aa4065c5df087e1a2426389ae81931bbc38d853d284210642ca9587068e07b2001c00322024cf46ee8b271b5a05bc32894310d720d642cc8bd1051a0514037906e8007000c1fc40218042178c00c89c9049e0a22001d1010dde087c00180c911ee23d432894311306563c14286d10e8a090a064c21f267a1bbc1e894310d721b2c36880c91e12247448f85b70ca2563c12182848193173462a95b30651000e10f9101267a1bbc1e880c916721674391865128624dc42c386a90d722cd433b86850e6e000c3f840c9843e4cf437783d128621ae436586d1019224742e6859d0e4616dc32893710d522f7433b86850e6e000c5ef40c98ac20f440db854713f227ec19185b72c321944a258a65051a1aa42c98129025a048c16a808a81832f5c59796e3189d00e60db814502de0f4401c8395018201e47038e0d09ce2a22060c1b70e46051427c856502de00249f887a9102e4e641b88375079102f60db8580816f1bfc04380b70dfe021c1f940b9845e519408086871cee55141484097812e4fc2041c67d010502de006823a81430574050408787ea14a40438bb1010e3524043803d07ea0f446b980b70dd607d4b67963f07fe30ac39181b71a7e34440b884470f6e4f641479347027a2bdcac4944d034e031c8a28d61135e1a0472b40b7815e02e46158a69016e34fa05cd5bb0d161a646158a6903a635a2043c3bf007a02bc3ad8086815f1064b124087985202bc3ad81d1007a0fd42dd80b9139207d4b6780bd09f605742b6808726de54fc0f4822d04b2497c14d89ad1a7a0e74458834101ba4cb205ec03d017258fc1ff81f52d9e06cc0e883d1008e13e42ac86bf1a7a05c437280bd027a4dbca2681e91ab218e4454939909d6359a05ec6bf0e4616ac9d7884b10aa213c40b87b311720f2ca7f81cc817300f405c81b30b5634f468887b7268e532c53340b987ea105c73d8c2129ce56ec503834f06960c3c2c285b70a3a011c35f91810d021a8407690b8816f52ac205403d807a0e6205acbd701671d6c5ec403d87ea14a401e847a814f1d6c584403d814e1d6c6a483d1007a029c3ad81b70ac213c42398d60815b10b402340a79a8e35cc05a803d0e4619e406884ad139216ac1fa83d10e3a1ecc45e87370d721c1438180a708920ffc20b8419016630a2053c43f014e13dc0af85d7015a0a7c3028611241647b415288d4816b215c01e40b38e460f447368d3d0f6e)) (q (ReplayFast.packedGroup 6 0x2ae26a804103ea1ae49388a3c811f023c052c3c707fe00241dc81b707c210bc560893b016d023e0db80090ea610bc61c403da4fe0bdc0d34037801230dc5659195188500ae001808f03ea142c2a182310079008e2b981f5011257b46e0967d0de64dd40118015005604e405280370495002600480f901e200343ad8de0801303e407880fb001a378c4f089df001249d405540fb8e7203e4078800d187903e607880d9015503d63a98d8681e300240f881d881db1d4c54140e58ca25bbc00540cd8ea629ea065c75314e5029e0018f3501ad002e0ba81f1126a4d5c22580d10ca25154a188069229e1bb428b861509320b642f686df0d5219b428a869310c50026066800b001210641e38033014e539c0ce85610eb6487c1ab8db480c31d6c540919514f1002605385610012002c2cf875300f20394065806081cb1d6c3a9921f1bf9032e06e83ab008d01e63a985610b3e003c6c38a732c320f846cd84ed1b2a01e42df8871268e4fc4065813d0a4a139422b8c851b3d029e9e9800b08320f1c05340dd830210542de856b0de6514c064c0c90711002606686eb0012033600580ab80aa00041f7858e801348ec00493d30ac2167c3a98061864a010e90f8db68013002c061800f247613ac04a87531b0e367c1f0800100d2271c6c38d7f0b3e0024023856b010e579c8d984f31b2a572c42f86510d5213c434584cf1b3500261f0816f00123c241cd86b92862217a007c75b1b55002e06e80e5001603d402180030002003c99e80f0801f000c00080e70086051407680610d0a003c35c8f8a801f000c00080e7001a0804a1882b70d9e003a021c043001a08042b48a8d01f202acb2280cd10e2190407d89f10af21b4ca1890710b06128c9fc8077205503ee0018731000103e60068569151a080434280f90af21b4ca1884650d8e003a07cc145000600043988f8a8017002c06e80f5800600043ad80eb801a0f846f0400b81d6000c00080dd00161bbc278806101da4cec078c00d07c23772077c00d2a5d03b6377814508064dc4036c00d07c23762030c00d07c2376a005c0eb01ba003403085790da65a1ca18858309e202ac279806d00161eea030c14509e202ac201806081d7000c00080dd01cf00341f08b2681cb000c06b40e380064f1206fc13b1d021aa206ec00301be106406e40df800600043a983e11a9503767c980d681b3000c06940d78316000206ac41911c501ae35c813d00d5034e1f0800080e316ac03840d18c8e203a05cc0031f9502b600193b68153000c27e409f80064e92048c0030885021e37686c880d7000c1b3406980060fea02ac00307ed013e00192ce8097132c250403f8006054a01ed351064d00ee0fa84608073105c09a40378de2134a018c0032891009e1f88000800f07d426a84252c7d000e01e80031aea001c01e89b4800f001c01e8742800f00f46a383f50a5200f45d7803d000e00c45338401008e168c01380371a7a01ac614403783e205d4025819903d500c601380030fb658fa003c007007a2eba003c03d000e1d0a007c0a30351001e2d5803d00060fd42948039000e00c401b800f189e29fc0d9840b2a3a4cfc9ef400f807a16ac1fa85290072001c018803703f2000c1e8800f28621c5432780a30996109436a9022806f2cbc5108ac900d62c82018c03d07ea14a401c800707a22c1c0188db3039e00dc35c86d3008e0514aec89f0806f29fca1887151976193c1cd82ed00ee028c81e4031807a0fd42948039000e2c1c1e8800f033250c438a864f0146000c69e880d08661b5420782ed2081001e01e800307a25a1c023800709962c1cb5a8c28800f00f401c9687008e4dcc37983f50a5216ac0c084152cfe001c17f834f069650c438a80a3006e051401d8de7197629fc2f080308077051439083d1036e4fc43d48817079a0a3c353833e806f4dcc0c084152cfe0d3ca1883f50a52000c5978a210f561c7c176803680730fd4294803d07a20f3c01f803900761ae4369800f0182011a01dc03d28621c540f4864f0076313c6d98de702da496c1cd883880771c54327943103d20fd42d5803d07a206dc01d80470ad608b4275804f0822121c0f28b1c809f0f446328055010d00ee0db83d105763174620807d007500e62d58721165e2b2459084111a2254043db86b9268e1c749f88039169204f4110403f879e00f41e89687008e01a401f86b9001e030201fc0692d0e011c9b983cf07ea14a401e83d12862013c6278de7007e32ea027c3d1036e0aec62e804f010f13c46304069807a2c1a01cc7150c9e34245a085e902e21ba427c85b500720c32013c02709a900f63a9803d0006352a01ec0031c7e000c01e877280c313cc036403da4ca0a8c1fc80030eae01a43a9803d00061004013804703e207d42ce948f10de21c40839347176630b436e8d1114f5012e41b9357009601840ac80a880d301a4001870680d300f426a80030ead012ea90871506b6345a01ec2a307f20f440018753009600f45d981b70eae003c03480870f524fc4b3c86bb1ac5021e0838c2d1a223502034cbb3036e1674b4380ac807b1d4c01e404b85460fe43a98003007a0f3c5d9829d14d500f60018b0a807305c427c81b90aae11e442d88650f721344b0d403185da4042013c43f00820d3c22f400f8d721b4c78480468007000c006800f175d) (q (ReplayFast.packedGroup 6 0x14011856b09f61bcc01d803702f24dcca2995e709aa4e240fa804308be0e1c0288119084210fc93f8e4b00020fbc64e4043a61a4a7c04281ac806f00ec0028037004615aca2987531666361c0308cbe80775a1c0114037801200ae3a98c52800b06dc01483e10ea60004001803b00c600140158fb92c325acc3d4855d020e34446e684e91b8d00ae01d875300c60f840008003008600ac004803726ce001c0664043805200ec3a983e10002000c03180050ac2586402180790195010e031803b0ea64d9c021407987c200040318753000600ec279816d243e35fc6ca840d0295018e1f080010006008c2b59389010e018c085807926e61354050843f002a4a7c22f407980c6042c01d83e10002000c053807880c7008c2b586f30e3618dc9c486b900761d4c014806326e613540fa8a95011e2a3a031c0230ad61bcc38d863727121ae41f0800100061d4c9b9945300c6023c6ca8b4500c2333a047c72307c2167c2d8855d271621bc4388873268e22d44128af70e6e12d4258848b0a5601c2031c7531b362d3403180618ac2060a01dc3e10002000c3a98723036e00a4011800918c630e401d8c45232a2b340308a471f7258643d485230aba57f404784e918cd01860048c39188a46540038acc8077008c2b5800926e6579c62f855d2c32487c523803b159900de5398d7f081a05c4279814b1b2900ae5929367163500160028d9a805300a404c83bc8053026401b80610056008c00480a50066512c34581d30b5a16ec01996bf0dde00a4a2c89e506250296011856b013200dc030802b0216167c3a980f507de13b40008de90b7e21bc4388107268e1cec599815b09ca021c6f880a1251a05c46db4099806e018439180990eb61dac01994e71a6a036c69f409987c200dc030802b0216008c27d80090ad60004276809902b6579c04380a1014a16ec1e386ef1cc257bc21f898f084600f446781e8814b1d4c39180a501b6350204cc061005600dc011800900520264053c009021607e43a983e10b3e11241ff95ff16150266030802b021601e603c80c2806f002401b80ff001200dc4a2894300c2008c3a98c53062600a201bc009006e03b43ad8c2b0ea6008c2b685ad0012167c34284ed011e16fc4388873268e209457b93f1018e04f4aeb84e50a4a115c04c8c6712a20c4a04cc55d08f23214245806f0c6e086c0d6408f929a252c1898c5e806f018400487530132023c39980368133008c0048029159a487c61c40618056000c00080090046042c030875b07c23522030c5ad015a577c33f402b89e200ac03080230b5a00243ad80a70b7600cca7396bf016e0c4c1798099148902de00488d11196234c9b388d6814f1d4c01584f1004601840ad856d00121fe40658a47150613b41ec9367010e000406680a182f21bcc9c4945309aa10fc22f94b9261a4c9c0d6402b804601842b680032dca02840ae800100561d6c1f08a8080c3029c278875b016e29c451187f90e66018205bc753016e029c2788023001213b401480f9150500a6af880330dde539ca2c802881f30f84011856b0ea606cc2cf80cb144a4d9c2b0816d028603344bf94530da9029e00484f103f2029a056c9d12d0e1b4cb259431015a021c0ab8318816f008c2d680090ea61d6c2788a451196233452389d1267a02da014c6010d2a1bbc4e885bb0b5a02dc00f80292b620614945847f037502de300856b035e5314adb409b8136364a028c57326e61bcc020817928a606b40288387253e021600e82148047011c18b8023010a02dc3ad89951a6902de04280a58ea634da042c023000600043ad83e1010a352400483b9133649d2042c7530006035c00083e100121d6c04280a5008e15546db81711f260ffc22640a59a96105c7c9408598a631444a1894524e9008e0528023008e155404280b719f5021604280a5008e030c58780f908cd03b603480d6816f21cc3d28871268e21bc08381b3028a05b49f2965d038d0296011810b008e00240428ac118621d6c61b80a500f1021601180030012042c3564023808e008c07e8085016e06cc217875b1b0902de0768085008e008c07e83c7008e02ac0d9842f016e2c3c1e887310a0d0216023802301fa0214080875b15010406001880300021d6c3988507166102160768047004603f400483b90202235c04280a682031bbc9b88003008e200c000873109e2141c595807b165103b60768047004603f40d98047085e03d2076c047004603f40768003100600043a987310a0e2cca07ec009147e1d4c62980fd186200cc0a486c529ce346461d88550eea295c56280ab01fd03f600480fd01ff1d6c62840fd80121d4c6298945128649d43778ac526e20514624840309e2312a011c0d90046011c3ad81b7085e34d207dc009185500de3ad8036811f1d6c639402381b2023c055802280f7523c93e85048047023c06c807b036e011c011842f0aaa032cb1f83ff0ea60f0c6bf4023808e155402080230d7249c4065408f81b201ec023808f01f30f1c0db842f07c202de1ff96b515f1023e06c807b008e02dc04781b707c21d4c2178b1b044a35fa05bc1b7085e032a047d373008e03640db8753085e0f4c6ca840309e2366a03dc04701b2023c03d80ab9332180203dc08f0012155405585550012167c3918753148e30e462281490d8a58fc28783ff00f5) (ReplayFast.packedGroup 6 0x1edc27286990c822fbc1268e7d008e05742b680b9003a00540b99335007e020c2fc40418b3a1d6c5b88beb291a0092014c029083218ac1cc40298066026c00f83b9022a57bc32886ef286203440fc96ef19e2453ca2c81af2c3e112c3cf82cd05b60b64082804701b603d401480f7219e4324868840520b500a65b48b670a322a72012cba11a222e8a00fc04300c2026c00f8025008216f402c80f1082a060408184431f2600a465d83d1194a011c3628f088083010c030801f004a07e403b8041001e036465d4077803e018404d810280c3007c012806100ee03c464a4077803e07a2030cb871dee1d6c5c481e90192189202cc1f101e22b7a00fc043004a007c0fc80f100c2028420a80d526e6110c7c980a307a203740238163016e01640db80c50186364403b81451e12211c3978d970d0a405a02ccb2f00b2360a05bca7f14de06dc06240a1804a007c0fc8735004a010c00f81f900c202840788d5b1a8d02862d580f108320f1c064933d0002011c05083e10e62164459740618086009400f81f901e2018400180010c4a02da030c043003e00940fc80f114ce351c0db8b0700c234ca00fc043004a0384007801f008203ee001806380c60002020c00f010e10fc020401f803e1daa070c043003e00940f8800f084a3e4c08c40d38e2a231c17b8258803f00940f880430136003c1dc801f0ae60324000801727ce01e200fc00f1852003c027801f00c60004001843f00665b143a686990cc2041486b90dd04b64382031c3e11a8d007e052801f00c5032e07c8bd716de4d9c5e54043903a00941cc80430193000c21f83c680870094021862503f1010e1cc802503e239847988017077231f4b3792750bca1a840e58f12808315cc0bc845f00824dcc021409f9aea103c69e404f81c2351a012c025009e027c2248f3507fe105420b885f0f563bdc00780c7ad8e303204fc04f004a027c063800f0896000c22483ff082a2c1c06493730146032c03b901f074a34ca065ca432d8e29ba064c0ad01a61fe2063c09f009e0094225800309be12bc3cc883d00ee0e949b9955e813f5634027409b813e1cca027c025009e026c0638adf19662e1c6718cbb07c20de400f885e818f003c04d804f0705026e027851b03d1013e012804f018e026c5e58b2114ee3cd46bd8db3036e018204dc00f0135031e02780c7004a032407d8f35160e0e6c0658077203e028c327913b05ee1c52065c0cb14fd03f66ba840f1a8d03ee064804f004a2ad45eb8bfd0736112c79a83d108922ef407e819916dd0326027800f01923cd4224819901f5013e0278d3d001e2e82027c025018e0cf420c86ef021e3cd422593710066180405194590276233c082804f080e299a087c0c7067a10640078ba31e6a2d949b38b9e818f009408780c7095e02b43fc8f3501a706dc069410f8a36009479a844907fe045400780630226351c0db8c29021e2c1a08ac32f0109009601284d5022904666a38c291a7a4d9c69940f98ea603e45ed41158e0e0094798844b000600ccb744025804a112420b876a804b0454012800f089206646144115804a12bc057823f16e1009601281139762003c6b94025804a003c79a96371a7904461d39556804b074479a8024821f05b41d887a103a9018e0318a96821b2cbc5648b2110122d6a084cc4f1bf246c459741019baa127c63740ff810a02cc01283c1179903f639280fc81c334f42068c288027000c009822901c20baa07ec6e9059503ee3a980f881d3025c71b40258eb6021200bc025002e082c107951f01d21a1417140f996e62f049b38bce81eb2aa45e18853176d036e51780db143103b69cf8b6881b728b49cf8a2a81a7598403080cda982369a065c7eb153229bc1bc8a7681931d4c5ed40c7801e12ba05bc3e1015b37ec3a88df8814f27ac4f6815e814b0f8453f40a187c236ca04dc753179d02665d1840f1765023e5eb83db1779021e03c8000810b2dbc5e58bd7177a20245fd407987de0f846c1406394fe29bc521880914ed01862d583ef061500ae0158dd480a31d445fd403b800200de1f78da880571d446eb40298de60322007c75b001e001407d401f80060002007c005003e1d6c007803b00520014015801f0eb6003c01b83e1036610d42068d1102e21edc0a5934701363ee427982f2806f36649b38dc8801f007c01580050eb6003c3a980290e6638a401b87f928725864717855d09d2388a01bc0230b3e07d410393b11c4604f49a7400f803e0014007875b006e00ee9b38d3e806f007c01580050eb6003c21a86b71631003e00f802b000a1ccc5af921f001d00ae00180d3003f0ef4002c023000a002400f8037077224dc189401f800a008c99e80330ad61bbc1e3802b0e364d5407683ff289616ec00480370772516418993710d42007c105820f08fe0b940dd80c702d60c2457b4037804613ec002933d0066539c37783c70ad600ac1f080010e364d544c793cd087e00242779371035e194400f80170416172c0f4402b804600142b580090056250c4a293f28057008c99e83c707fe00cca25832913322bf2002c005001200ac0148005006e00ec028859f03661d4c07a8deb1b6e0fbc0b88061150650e47dc8df1268e13a443885bf1bd10186279963f1bd20ffc0a5405180121d4c07a8c53166617246db403b800600dc004845c806f)))) (q (q (ReplayFast.packedGroup 6 0x16d4390801728a615ac02384f90b463da40a3884b10aa213c3d988b900520fbc04396e30e6e03040db8071039a13c42588c608053041c5b7943517ad005e1f5802907de16ac00b803080532dbc5eb808f00e62f2a00ec007007a19440158033006a2ff401d8029006e0fac379801c807b00ac01c8033006a010401e805080832ff463891b11c6d00ae01c8033006a001c00589c90136013c020865128625bbc0d78047005616941f796c702fa00c2020c0ff07de5b1c0848c6f18821c8c0db83a902de0c1201cc033006a2c1a019c035000e002c0fa80930066510c278945509e600e43a88e251c3e31bc6fc8449008238c42b695ed0849010625b82e88073002c00381f50126510ca2a84f309e200cc01a8e371bf631c47138e211012375caf6856d008e12dc2e84035801e2e7c0078035000e00e4a1886b90082010ca29856b008e576c3cc40438082001c00580390ca25bbc068800f01f207cc275844b012a453c16682db05b21aa434f866d0116048ca288f248083001c00580390ca25bbca18800f006a1bac4e4809b035e011c0208a9d01da2daa020c00b000e00e4328860109e25bbc4e49431035e011c34c83310d72003c01a95db15522ac455684b7155d00e600784af0016003c375809b01fd00d6005800f000e07d4049944328aa12bc019c007001607d4049944328aa58f427885430b761bac1dc96cf0066112c3a4868f02f61774b1195b70db6145428981550112568c05d80be802f5b1c1bc8c40800f00e469980350072026c01f84cb000e005c56f80c7170d005e01c80350136132c00b80412d8e30a2020c039000e2c1a014c5ab16ba050c0144017802e00d49b9809b000e00e455a8bd716de2ff45f483a502da159403e8cf6806b00e4699800b079e001c01c804f006a2eba003c00b2c7e066400b800b0156001a01cc00f103a002c00b86010dd600e40f4813b0d4a034a01ec0cd2cc65984a1796c6802f1dac022804300161bac01c80171a66013c01ac0790069005e00586eb007207a4022801703ea13cc4018041007a35cc3608d328083037c16f8540807b0104a31803d1ce20962022c00f00870cbc5fd804301365292021c32f010a002c37584ae8083471c907825304ba097c8d0904d277e48fa01fd23b001500d62d58c292bfe2c1a018cb2f2bfe313a015cbbd17ae2ad49cf8bca80532d746fd96bb18e10096903870b2429007e282806b0805005e0888da7071e375200acbc3073e2f62005c017002a007c012800b00621bcc0c08415070a51bc32880dd007e50c2005c0250016005c00a86f3003e07e479a800f00f2021c328801c804b005c00a86f328aa007a00ac029003e009410f8017005619440b38e79011a1f74a0e809d002a02e2015c1f11e6900a6012800308ba007c01280030016003c00b86ef1e6a008473481f91e62398432380010dde02941f089eb13da313c6f3895f27220b5c0d987130d3637ba012c00b001e01e400b801f004a00a4328943101a2453c35c961f04260104021808705b610fc354868b1a6616ac0158db31bae2c84391809f006900ae07e802b06022064912839116b9010e20c862a8083076401240359e12320402387a90ad622fcaf2871a805737ec59787210dd2050c1c8873f0ffa0d22014c0250016003c03c8017003e4ddc00080d10ca203948a789ed142e276c4e182db13022062012c00b001e01e400b801f0ca203448a7802503f2112c224801d0dde1092012c651009e01e4af7945500021b8c16d86a90d1634f40128d83186a36a43918412804b0094627881918e100960d9941126ce1efc6fd88c90e421cfa00ec7150e361ae42a9856b008e03047849271162d005e00b80030016006e0078062802f1dac399800b0036003c06680ad0056005c9b3966303e259840a1837901d1005e00780ad0056033422483ff0332003c03c9367002e009200dc00b003e00cc007868f003600740fc841928421d3435986f50b6e1b6410595b1065a270200ec07908920ffc20c801d1a6600962d5810d2bfe04040a18097188100760848d82803701e4057963b00360094014803526ce270400e403593b20072014c07912ae007600e815e804b029c00ec43f0001006e057804f002e34cc6a393671a79005e03c8c6f189e30d462086c107261b9436181b70e4606c418093a1008e206c0b5856d100221340d5400b803e00740058003043e009432894310896008473c82850da61b2c0328047002e0d54018881e802f50c435c8651050a005c35486850cfa209c014892b236612644c5803500360a841704029a91e21c432095230ea61c62005c01f0052009432894310016060420a9373060e0374b3f803fa53e41dc00a89868017007c01294310d721944b7780d10052007401f892b17fa2ef45eb808f1796002c180840f0dd22ad49bc8391100e1ffc1a28213229d00fe0148025003e50c4b0f86512dde00743a98377107a2f3c5ed800b07b60c043cc80010722146421f8099244900a600e801f004a19440148b6f146a2ef401f945326e6502c2b58be9156a0114023403f81962ef2014c01f004a194400e802928a6502c2b580470ea628e45b98bc1157205b402f4029803a03e2012c4af003b007c2dd809b0052000c79a8f93043e005c31281f90c460ee4177957d00822fa45e58b6f17ae2fec0ed802517ea) (ReplayFast.packedGroup 6 0x2aa01bc001013d00d6000809c803b000400e401980020062019c0010b8500be00081fa805b00045e84025800228c2010c0010839007e000809a802f00042ff400980020e345f280eb001d00160168001000e002411d8001000e002448e859d005e02940028029001a00acae58024800f00043a14005800200140168001001e026c2e18007006a0624010809d0012003401280170b3a503c43886410eb600cc377933b003e173201ac18907ca024c29d828d008a1822003c001001e0274004809b0312170c11d802b0ca2140c4c380070be602da017c02f001d00ce0008265014d00be0008033005e0274004823a8063000408580a30402409a016c0010ebe1d0a006c00d005900be013841b008500b60008bdd00da003a006c75f00020034700402b807e009a014c00f00020edc07783d516fd001e03b8006802f00045ef8009002d00360068be8804f0004002c005001d001e02a800680470154056402180aa023200ac0550045002e02a8b0080030154005800080231c9c178400f80aa0002003c01505cd000e02a80030002170c028400380224ee439380070006013c01c80a1105a003a001c011041600c4001800e80234ee4393958700aa004402a8001000e170c34a804c80230f1c00080910135003e9dc95870cd6080c04c892c8017001c1f883df016a015400784430002112ca18865117ae001c48c875300162f6c01086cb0c4616dc2788010801f2f5c0078bc3000e24645be805500021d4c2ce800b17b61bbc01f93711552572c5e940259556002459d401b87c200b2002c057000a0f6c1f78bd0802b19bc35440118d5200ac0088075006a023c00380030336184401280730cca009c01b801b002a512c00087990d4e04b438a808500d5005600d808f00ea004401280070006066c30880730cca009c01b8007000212bc01495bb07be005200dc0030035009e0018007008e419ca25802f004e1d4c5f980cf09bd011e003875b005f11b45f780cf146900a615f82b323ad009604780750006066c3088025000d004600380bb002200963318072802300a40088251017201d4047800700d2014c012800f005e1944044827d00b60004310805d00c601c43828083096500be00080bb0172082c0128047001e001c03a808f006a004403480af28920254002806328621b4ca0586b903f213ac0254025800e023c03a8053006a02e4008806904a2109c22180010d4e0094017861d00de0194024950d025a022c02c831b0bea18ec44388110776061c058406f800e01a4213806f00f201c418e87310966021403583bb102a21ac31f848109124acc02c4079800e109c03d84b3265e0cd4443800510220d4403583ba80bb001c0328427063a0db4a9687d310220ecc1da806b0e0a0214259405b80ba41fa02cc51f054e4242029c059212d00be84980b32179004605d8007017201e4043800300b6025c0298075006a023c00380690022092c05f8059005e017684082a7210500be0038069005e1f2c130806480b302f4854402f805e001c5bb83f1213e418c8049599031a01743ea8ad100b21df401b92bd0fee01fa05fd08d200a41fc13083f116ed02f615390c08177184405cc075011e02de02a819a80eb01d4003408f800e0154047844a80a71844029807880d3422c84e82a72161009601280b7057e0acc034870b23ad00960128613055221dc8fa40b7815e4274153908a815f02bc38580b3854e4292057c70b212500ae003805500160002002cd33005606740028b9e815b10dc00040a9815200c2055c0a3020a1d0480586cf0e9500ee01d8714814f2f940048e14814b36f40048bc48143000c1e340558052015204fc0e71555027604e8be307aa2f5a04dc3f10135027600683e11bbd005600a8aa881370f9c1ef8bd081330a8ca4e4013802614a2003c0070a51016e151805a812f0a8c72b409585460f5a026c04d0a51023e15190c4811b268c294408b854650fa044c2a31cb9021e15194d8810b0a8c693408385464a5203dc2a3257501e6151823080ef19f4294407385461a22038c07121360a9c8444071857e0acc8ea406b80d6019603282bf054e4012035c071057e0acc03540718a4e0a9c845818d20bd01ae8eb818d221901a685282b323bd019680382b32071018e6fc83dd17f5018626b80bc80bf135c16b405189ae171a027c4d702bd013626b91b2808f135c4bd404589ae4ae2021c4d71305010626b869c807f135c93a403d89ae4f9a01dc4d712bd00e626b8c7c806f07d401ac00700d2112a005c3f1001500c601a8031133d00d63af8031009900ce37d820d0422106c0c0838a806300a401880070a520fb40004031800e035c487402b973e00346974029800e01a2011c439000100766ee8dd908b2376a00bce07001a2fba007c0070a521d4c00780170006035c00083df17b5005e00380170a51003e0038529082e1ccc6108003001e00041ef80b31236171a00bc00f00d20004005c3ed07be2eda003c00b002e03ec0034017975e002e003800b01c6001c001800b002e1d4c0008731003a026cb4393730046011c2788bed00f62fca00ec00f000e0244212800700060004398800b002e4cf4377804726e213c45d3807b1751005e007832e800f00d46998007001607cc3758449007e23a2003c035000e002c0198039005600f4a1886b9003a)) (q (ReplayFast.packedGroup 2 0x841bd82450026004401f80a30062006cb1c901f001603cc13a81170059004e27880130d5244ec237951b01024094005801c8057009c38a86d100761a4402f4001804e1c4401c80610001009600b800f006600aa00dc04109c1004603380250036003a004c75b0011000600080108037000400d403f8002) (q (ReplayFast.packedGroup 1 0x452a000c017004a1bbc9b8800d004e4cf4001800f006a007c0548005005e00dc01e80190a7200a403e80010e2a1b2c368802b0b6e177c296944b0b26) (ReplayFast.packedGroup 0 0x38009004a005c3779371000200540118005005e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35522 : (runProg 6 (evenMask 217) (s35522,get4 s35522 0) p35522).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [15] [40, 46] 0 1 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [54] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6365 := (m.poolC false [18, 29] [40] 0 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6367 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 30] [40] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  intro h16 h23 h62 h64 h78 h87 h88 h92 h93 h104 h112 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35522 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3566,Z6714,(R u1 Z3 1)⟩,⟨(R (R Z829 u78 78) u112 112),Z4580,(R (R Z7633 u88 88) u92 92),(R (R Z829 u78 78) u112 112)⟩,⟨Z1573,Z5193,Z1573,Z1573⟩,⟨(R u49 Z2531 49),(R Z5756 u112 112),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z164,Z3793,(R Z6947 u88 88),Z164⟩,⟨Z1031,(R Z4856 u93 93),Z1031,Z1031⟩,⟨Z1837,(R Z5322 u112 112),Z1837,Z1837⟩,⟨(R u120 Z2772 120),(R Z6056 u88 88),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z348,Z4120,Z7191,Z348⟩,⟨Z1255,(R (R Z4970 u23 23) u87 87),Z1255,Z1255⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5453,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3056,(R Z6282 u16 16),Z3056,Z3056⟩⟩,⟨⟨(R u107 Z557 107),Z4324,Z7421,(R u107 Z557 107)⟩,⟨(R Z1407 u92 92),(R Z5079 u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2313 109),(R Z5598 u93 93),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3372,(R Z6458 u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3613,(R Z6770 u16 16),(R u65 Z27 65)⟩,⟨Z921,(R Z4746 u112 112),(R Z7683 u88 88),Z921⟩,⟨(R Z1621 u93 93),Z5221,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u49 Z2588 49),(R Z5810 u112 112),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z191,Z3845,(R Z6974 u88 88),Z191⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z4906 u78 78),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u45 Z1892 45),Z5345,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u120 Z2867 120),Z6126,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z384,(R Z4158 u78 78),(R Z7248 u92 92),Z384⟩,⟨Z1310,(R Z4997 u112 112),Z1310,Z1310⟩,⟨Z2206,Z5487,Z2206,Z2206⟩,⟨(R u62 (R u45 Z3108 45) 62),Z6332,(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨Z602,(R (R Z4383 u23 23) u87 87),(R Z7451 u92 92),Z602⟩,⟨Z1424,(R (R (R Z5103 u23 23) u78 78) u87 87),Z1424,Z1424⟩,⟨(R u45 Z2334 45),(R Z5638 u112 112),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3432,Z6504,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3675,(R Z6821 u88 88),(R u1 Z44 1)⟩,⟨Z970,Z4776,Z7772,Z970⟩,⟨(R (R Z1672 u88 88) u92 92),(R Z5253 u112 112),(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,⟨(R Z2654 u56 56),Z5958,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R u65 Z237 65),Z3881,Z7006,(R u65 Z237 65)⟩,⟨Z1110,Z4924,Z1110,Z1110⟩,⟨(R u104 Z1981 104),Z5373,(R u104 Z1981 104),(R u104 Z1981 104)⟩,⟨(R u62 Z2959 62),Z6178,(R u62 Z2959 62),(R u62 Z2959 62)⟩⟩,⟨⟨Z466,Z4208,(R (R Z7310 u16 16) u92 92),Z466⟩,⟨Z1326,(R Z5024 u112 112),Z1326,Z1326⟩,⟨(R u107 Z2233 107),(R (R Z5531 u23 23) u87 87),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3248,Z6367,Z3248,Z3248⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z4450 u112 112),(R Z7522 u92 92),(R (R Z665 u78 78) u93 93)⟩,⟨Z1471,(R Z5126 u78 78),Z1471,Z1471⟩,⟨(R u49 Z2490 49),Z5671,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3488,(R Z6562 u92 92),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3724,(R Z6905 u88 88),(R u65 Z115 65)⟩,⟨Z997,(R (R Z4817 u23 23) u87 87),Z997,Z997⟩,⟨Z1755,(R Z5287 u112 112),Z1755,Z1755⟩,⟨(R u49 Z2700 49),Z5996,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z285,Z4059,(R Z7129 u92 92),Z285⟩,⟨(R Z1142 u88 88),Z4949,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2048,(R Z5409 u112 112),Z2048,Z2048⟩,⟨(R Z2998 u126 126),(R Z6234 u16 16),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4258 u23 23) u87 87),(R Z7363 u16 16),(R Z507 u78 78)⟩,⟨(R Z1355 u92 92),(R Z5057 u78 78),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u43 Z2249 43),(R (R Z5563 u23 23) u87 87),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u64 Z3283 64),(R Z6412 u92 92),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨Z758,(R Z4516 u93 93),(R Z7574 u88 88),Z758⟩,⟨(R u62 Z1529 62),(R Z5151 u78 78),(R u62 Z1529 62),(R u62 Z1529 62)⟩,⟨(R u113 Z2512 113),(R Z5714 u93 93),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3524,Z6622,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3578,Z6722,(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4632 u112 112),(R (R Z7644 u88 88) u92 92),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1579,(R Z5197 u93 93),Z1579,Z1579⟩,⟨(R u113 Z2551 113),Z5765,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z172,Z3799,Z6960,Z172⟩,⟨(R Z1039 u92 92),(R Z4863 u112 112),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1853,(R (R (R Z5329 u23 23) u87 87) u93 93),Z1853,Z1853⟩,⟨(R Z2785 u126 126),Z6072,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z352 u87 87),(R Z4128 u78 78),Z7200,(R Z352 u87 87)⟩,⟨Z1278,(R (R Z4976 u23 23) u87 87),Z1278,Z1278⟩,⟨Z2175,(R Z5463 u93 93),Z2175,Z2175⟩,⟨Z3068,Z6300,Z3068,Z3068⟩⟩,⟨⟨Z568,Z4332,(R Z7426 u88 88),Z568⟩,⟨(R Z1411 u92 92),(R Z5085 u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2320 109),Z5611,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3380,(R Z6468 u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3632,(R Z6775 u16 16),(R u65 Z31 65)⟩,⟨Z926,(R (R (R Z4754 u23 23) u78 78) u87 87),Z7697,Z926⟩,⟨Z1626,(R (R (R Z5230 u23 23) u87 87) u112 112),Z1626,Z1626⟩,⟨(R u113 Z2603 113),Z5836,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3858,(R Z6979 u88 88),(R u1 Z195 1)⟩,⟨Z1098,(R (R Z4910 u78 78) u93 93),Z1098,Z1098⟩,⟨(R u109 Z1931 109),Z5351,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),Z6136,(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4170 u78 78) u112 112),Z7261,(R u104 Z392 104)⟩,⟨Z1314,(R Z5003 u93 93),Z1314,Z1314⟩,⟨(R u43 Z2214 43),(R Z5502 u112 112),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u109 Z3145 109),Z6340,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z613,(R (R Z4398 u23 23) u87 87),Z7457,Z613⟩,⟨Z1429,(R (R (R Z5107 u23 23) u78 78) u87 87),Z1429,Z1429⟩,⟨(R u45 Z2338 45),(R Z5646 u112 112),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3451,Z6522,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3688,(R Z6840 u92 92),(R u65 Z64 65)⟩,⟨(R Z984 u87 87),(R (R Z4785 u23 23) u87 87),Z7778,(R Z984 u87 87)⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),(R Z5259 u93 93),(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨(R u120 Z2665 120),Z5970,(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z249,Z3886,(R Z7055 u16 16),Z249⟩,⟨Z1114,(R Z4932 u112 112),Z1114,Z1114⟩,⟨Z1988,Z5379,Z1988,Z1988⟩,⟨Z2975,(R Z6188 u88 88),Z2975,Z2975⟩⟩,⟨⟨Z478,Z4216,(R Z7328 u16 16),Z478⟩,⟨Z1333,(R Z5031 u112 112),Z1333,Z1333⟩,⟨(R u107 Z2237 107),(R (R (R Z5539 u23 23) u87 87) u93 93),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3258 u128 128),Z6374,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z694 u16 16),Z4468,Z7531,(R Z694 u16 16)⟩,⟨Z1489,(R Z5132 u78 78),Z1489,Z1489⟩,⟨(R u49 Z2495 49),Z5684,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3495,Z6582,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3739,(R (R Z6920 u16 16) u88 88),(R u65 Z126 65)⟩,⟨Z1001,(R (R Z4823 u23 23) u87 87),Z1001,Z1001⟩,⟨Z1774,(R Z5298 u112 112),Z1774,Z1774⟩,⟨(R u113 Z2714 113),Z6012,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4068 u23 23) u87 87),Z7141,(R Z295 u78 78)⟩,⟨Z1146,Z4954,Z1146,Z1146⟩,⟨(R u120 (R u104 Z2081 104) 120),(R (R Z5425 u23 23) u87 87),(R u120 (R u104 Z2081 104) 120),(R u120 (R u104 Z2081 104) 120)⟩,⟨(R u43 Z3018 43),(R Z6242 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z511 u78 78),Z4264,(R Z7368 u16 16),(R Z511 u78 78)⟩,⟨Z1360,(R Z5061 u78 78),Z1360,Z1360⟩,⟨(R u107 Z2270 107),(R (R Z5569 u23 23) u87 87),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3322,Z6420,Z3322,Z3322⟩⟩,⟨⟨Z774,(R Z4532 u93 93),(R Z7588 u92 92),Z774⟩,⟨(R u62 Z1535 62),(R (R Z5160 u78 78) u112 112),(R u62 Z1535 62),(R u62 Z1535 62)⟩,⟨(R u113 Z2518 113),(R Z5724 u93 93),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3547,Z6640,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3585,(R Z6752 u88 88),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4690,(R Z7652 u88 88),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1588,Z5207,Z1588,Z1588⟩,⟨(R u113 Z2555 113),(R Z5774 u112 112),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z179,Z3813,Z6964,Z179⟩,⟨(R Z1063 u23 23),(R Z4878 u112 112),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R Z1863 u40 40),(R (R Z5333 u23 23) u87 87),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u120 Z2815 120),Z6102,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z359,(R Z4139 u78 78),Z7223,Z359⟩,⟨(R Z1301 u93 93),Z4981,(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2193,Z5467,Z2193,Z2193⟩,⟨Z3092,(R Z6310 u92 92),Z3092,Z3092⟩⟩,⟨⟨(R Z586 u16 16),Z4359,(R Z7434 u92 92),(R Z586 u16 16)⟩,⟨Z1416,(R Z5090 u78 78),Z1416,Z1416⟩,⟨(R u109 Z2324 109),(R Z5620 u112 112),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3393,(R Z6482 u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3639,(R Z6794 u88 88),(R u1 Z36 1)⟩,⟨Z932,(R Z4758 u78 78),(R Z7734 u92 92),Z932⟩,⟨(R u64 Z1632 64),(R Z5236 u93 93),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u113 Z2616 113),(R Z5854 u112 112),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3868,(R Z6992 u92 92),(R u1 Z206 1)⟩,⟨Z1102,(R Z4914 u78 78),Z1102,Z1102⟩,⟨Z1953,Z5357,Z1953,Z1953⟩,⟨(R u113 Z2928 113),Z6152,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u1 Z411 1),Z4192,(R Z7294 u16 16),(R u1 Z411 1)⟩,⟨Z1318,(R Z5009 u93 93),Z1318,Z1318⟩,⟨(R u43 Z2224 43),(R (R Z5515 u23 23) u87 87),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u64 (R u62 Z3171 62) 64),Z6352,(R u64 (R u62 Z3171 62) 64),(R u64 (R u62 Z3171 62) 64)⟩⟩,⟨⟨(R Z617 u92 92),(R (R Z4410 u23 23) u87 87),Z7481,(R Z617 u92 92)⟩,⟨Z1433,(R (R (R Z5112 u23 23) u78 78) u87 87),Z1433,Z1433⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5656 u93 93),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3456,(R Z6538 u92 92),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3712,Z6849,(R u65 Z68 65)⟩,⟨Z989,(R Z4794 u112 112),Z7791,Z989⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5265 u93 93),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u120 Z2672 120),Z5978,(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z267,Z3998,(R Z7064 u16 16),Z267⟩,⟨Z1128,(R (R Z4938 u23 23) u87 87),Z1128,Z1128⟩,⟨Z2012,Z5391,Z2012,Z2012⟩,⟨Z2987,Z6198,Z2987,Z2987⟩⟩,⟨⟨Z485,Z4226,(R (R Z7339 u16 16) u88 88),Z485⟩,⟨Z1341,(R Z5037 u112 112),Z1341,Z1341⟩,⟨(R u107 Z2241 107),(R (R (R Z5546 u23 23) u87 87) u112 112),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6390,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z724,Z4480,Z7536,Z724⟩,⟨Z1519,(R (R Z5138 u78 78) u93 93),Z1519,Z1519⟩,⟨(R u49 Z2502 49),Z5695,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3501,Z6590,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z148,Z3759,(R Z6930 u16 16),Z148⟩,⟨Z1005,Z4835,Z1005,Z1005⟩,⟨Z1779,(R Z5306 u112 112),Z1779,Z1779⟩,⟨(R u113 Z2725 113),Z6020,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z299 u78 78),(R Z4078 u93 93),(R (R Z7176 u16 16) u88 88),(R Z299 u78 78)⟩,⟨Z1218,Z4960,Z1218,Z1218⟩,⟨(R u120 (R u104 Z2091 104) 120),Z5433,(R u120 (R u104 Z2091 104) 120),(R u120 (R u104 Z2091 104) 120)⟩,⟨(R u107 Z3033 107),(R (R Z6254 u16 16) u92 92),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u43 Z531 43),Z4274,Z7403,(R u43 Z531 43)⟩,⟨Z1364,(R Z5070 u78 78),Z1364,Z1364⟩,⟨(R u107 Z2277 107),(R (R Z5576 u23 23) u87 87),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3326,Z6434,Z3326,Z3326⟩⟩,⟨⟨Z809,Z4556,Z7597,Z809⟩,⟨(R u62 Z1539 62),(R Z5169 u78 78),(R u62 Z1539 62),(R u62 Z1539 62)⟩,⟨(R u49 Z2523 49),(R Z5737 u93 93),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3553,Z6676,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,(R Z6766 u16 16),(R u65 Z23 65)⟩,⟨Z906,(R Z4733 u78 78),(R Z7657 u88 88),Z906⟩,⟨Z1608,(R Z5211 u93 93),Z1608,Z1608⟩,⟨Z2574,Z5787,Z2574,Z2574⟩⟩,⟨⟨Z187,Z3820,Z6969,Z187⟩,⟨(R (R Z1089 u87 87) u93 93),(R Z4897 u112 112),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨(R u104 Z1876 104),(R (R Z5339 u23 23) u87 87),(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨(R u120 Z2821 120),Z6114,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R (R Z4146 u78 78) u93 93),(R Z7234 u88 88),(R (R Z379 u16 16) u40 40)⟩,⟨(R Z1306 u93 93),Z4988,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2202,(R Z5476 u112 112),Z2202,Z2202⟩,⟨(R Z3102 u92 92),Z6318,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4376 u23 23) u87 87),(R Z7444 u92 92),(R Z590 u16 16)⟩,⟨Z1420,(R Z5096 u78 78),Z1420,Z1420⟩,⟨(R u45 Z2330 45),Z5629,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3413,(R Z6496 u92 92),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3654,(R Z6806 u88 88),(R u1 Z40 1)⟩,⟨(R Z957 u23 23),(R Z4767 u78 78),(R Z7739 u92 92),(R Z957 u23 23)⟩,⟨(R u64 Z1640 64),Z5246,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨Z2648,(R Z5890 u16 16),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z227 65),Z3876,(R Z6999 u92 92),(R u65 Z227 65)⟩,⟨Z1106,(R Z4920 u78 78),Z1106,Z1106⟩,⟨(R Z1965 u40 40),(R Z5363 u93 93),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨Z2946,Z6162,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4200 u23 23) u87 87),(R Z7298 u16 16),(R u65 Z440 65)⟩,⟨Z1322,Z5015,Z1322,Z1322⟩,⟨(R u107 Z2228 107),(R (R (R Z5521 u23 23) u87 87) u93 93),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3211,(R Z6362 u92 92),Z3211,Z3211⟩⟩,⟨⟨(R u45 Z634 45),Z4424,(R Z7503 u88 88),(R u45 Z634 45)⟩,⟨Z1437,(R Z5117 u78 78),Z1437,Z1437⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5663,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3463,(R Z6552 u92 92),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z88,Z3718,Z6854,Z88⟩,⟨Z993,Z4803,Z993,Z993⟩,⟨Z1742,Z5276,Z1742,Z1742⟩,⟨Z2681,Z5986,Z2681,Z2681⟩⟩,⟨⟨Z273,Z4012,Z7098,Z273⟩,⟨Z1138,Z4942,Z1138,Z1138⟩,⟨(R Z2021 u40 40),Z5400,(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨(R Z2994 u126 126),Z6218,(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨Z499,(R Z4236 u112 112),(R (R Z7353 u16 16) u92 92),Z499⟩,⟨Z1351,Z5046,Z1351,Z1351⟩,⟨(R u43 Z2245 43),(R (R (R Z5554 u23 23) u87 87) u112 112),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u64 Z3274 64),(R Z6402 u88 88),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4494 u112 112),(R Z7569 u88 88),(R Z749 u16 16)⟩,⟨Z1525,(R (R Z5145 u78 78) u93 93),Z1525,Z1525⟩,⟨(R u113 Z2508 113),(R Z5708 u93 93),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3517,Z6610,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z159,Z3765,Z6937,Z159⟩,⟨Z1009,Z4846,Z1009,Z1009⟩,⟨(R u43 Z1789 43),Z5315,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u62 Z2754 62),(R Z6040 u16 16),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R Z321 u23 23),Z4088,(R Z7180 u16 16),(R Z321 u23 23)⟩,⟨(R (R Z1225 u23 23) u56 56),(R (R Z4966 u23 23) u87 87),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5443 u93 93),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u107 Z3042 107),(R Z6268 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u107 Z548 107),Z4312,(R Z7413 u92 92),(R u107 Z548 107)⟩,⟨Z1383,(R Z5075 u78 78),Z1383,Z1383⟩,⟨(R u45 Z2301 45),Z5592,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3352,(R Z6450 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R (R Z825 u78 78) u112 112),Z4566,Z7602,(R (R Z825 u78 78) u112 112)⟩,⟨(R (R (R Z1569 u78 78) u93 93) u126 126),(R Z5182 u78 78),(R (R (R Z1569 u78 78) u93 93) u126 126),(R (R (R Z1569 u78 78) u93 93) u126 126)⟩,⟨(R u49 Z2527 49),(R (R Z5744 u93 93) u112 112),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3560,Z6690,Z3560,Z3560⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3569,(R Z6715 u16 16),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4588,(R Z7634 u88 88),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1575,(R (R Z5194 u23 23) u87 87),Z1575,Z1575⟩,⟨(R u49 Z2532 49),Z5758,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z165,Z3794,Z6950,Z165⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z4858 u93 93),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1840,Z5324,Z1840,Z1840⟩,⟨(R u120 Z2773 120),(R Z6064 u92 92),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4122 u78 78),(R Z7192 u92 92),(R Z349 u87 87)⟩,⟨Z1270,(R (R Z4972 u23 23) u87 87),Z1270,Z1270⟩,⟨Z2155,(R Z5454 u93 93),Z2155,Z2155⟩,⟨(R u64 Z3063 64),Z6294,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4326 u93 93),(R Z7423 u88 88),(R u107 Z558 107)⟩,⟨(R Z1408 u92 92),(R Z5080 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2314 109),(R (R Z5603 u93 93) u112 112),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3373,(R Z6460 u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3614,(R Z6771 u16 16),(R u65 Z28 65)⟩,⟨Z922,Z4748,(R Z7688 u92 92),Z922⟩,⟨(R (R Z1622 u87 87) u93 93),(R (R (R Z5224 u23 23) u87 87) u93 93),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u49 Z2590 49),Z5815,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z192,Z3847,(R Z6975 u88 88),Z192⟩,⟨Z1095,(R (R (R Z4907 u23 23) u78 78) u87 87),Z1095,Z1095⟩,⟨(R u45 Z1904 45),Z5346,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u120 (R u104 Z2869 104) 120),(R Z6130 u92 92),(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4160 u78 78),(R Z7255 u92 92),(R u104 Z386 104)⟩,⟨Z1311,Z4999,Z1311,Z1311⟩,⟨(R u43 Z2210 43),(R Z5494 u112 112),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u62 (R u45 Z3115 45) 62),Z6334,(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨Z606,(R (R Z4384 u23 23) u87 87),Z7453,Z606⟩,⟨Z1425,(R (R (R (R Z5104 u23 23) u78 78) u87 87) u93 93),Z1425,Z1425⟩,⟨(R u62 (R u45 Z2335 45) 62),Z5640,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3433,Z6506,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3680,(R Z6824 u88 88),(R u1 Z45 1)⟩,⟨Z971,(R Z4779 u112 112),Z7773,Z971⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),Z5255,(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨(R u120 Z2659 120),Z5960,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R u65 Z239 65),Z3882,Z7007,(R u65 Z239 65)⟩,⟨Z1111,Z4925,Z1111,Z1111⟩,⟨(R u104 Z1982 104),Z5374,(R u104 Z1982 104),(R u104 Z1982 104)⟩,⟨Z2962,Z6182,Z2962,Z2962⟩⟩,⟨⟨Z471,(R Z4210 u93 93),(R Z7311 u16 16),Z471⟩,⟨Z1327,Z5026,Z1327,Z1327⟩,⟨(R u107 Z2234 107),(R (R (R Z5532 u23 23) u87 87) u93 93),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3250,Z6368,Z3250,Z3250⟩⟩,⟨⟨Z688,(R Z4452 u112 112),(R Z7523 u92 92),Z688⟩,⟨Z1477,(R (R Z5127 u78 78) u93 93),Z1477,Z1477⟩,⟨(R u49 Z2491 49),Z5674,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3489,(R Z6564 u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3733,Z6908,(R u65 Z116 65)⟩,⟨Z998,(R (R Z4818 u23 23) u87 87),Z998,Z998⟩,⟨Z1756,Z5291,Z1756,Z1756⟩,⟨(R u113 Z2708 113),Z5998,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z286,Z4062,Z7137,Z286⟩,⟨(R Z1143 u88 88),Z4951,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u104 Z2076 104),(R Z5411 u112 112),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2999,(R Z6236 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4260 u23 23) u87 87),(R Z7365 u16 16),(R Z508 u78 78)⟩,⟨(R Z1356 u92 92),(R Z5058 u78 78),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u43 Z2250 43),(R (R Z5565 u23 23) u87 87),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3317,Z6414,Z3317,Z3317⟩⟩,⟨⟨Z764,(R Z4518 u93 93),(R Z7576 u88 88),Z764⟩,⟨Z1531,(R (R Z5152 u78 78) u112 112),Z1531,Z1531⟩,⟨(R u113 Z2513 113),(R Z5716 u93 93),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3525,Z6624,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3581,(R Z6732 u16 16),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4674 u112 112),(R (R Z7647 u88 88) u92 92),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1582,Z5202,Z1582,Z1582⟩,⟨(R u113 Z2552 113),Z5767,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z173,Z3800,(R Z6961 u92 92),Z173⟩,⟨(R (R Z1040 u88 88) u92 92),Z4865,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R Z1858 u40 40),(R (R Z5330 u23 23) u87 87),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2787,Z6076,Z2787,Z2787⟩⟩,⟨⟨Z353,(R (R (R Z4134 u23 23) u78 78) u87 87),Z7206,Z353⟩,⟨Z1279,(R (R Z4978 u23 23) u87 87),Z1279,Z1279⟩,⟨Z2176,Z5464,Z2176,Z2176⟩,⟨(R u64 Z3070 64),(R Z6304 u88 88),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z573,Z4348,(R Z7429 u88 88),Z573⟩,⟨Z1412,(R Z5087 u78 78),Z1412,Z1412⟩,⟨(R u109 Z2321 109),(R Z5612 u112 112),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3382,(R Z6476 u88 88),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3633,(R Z6777 u16 16),(R u65 Z32 65)⟩,⟨Z927,(R Z4755 u78 78),Z7703,Z927⟩,⟨Z1627,(R (R Z5232 u23 23) u87 87),Z1627,Z1627⟩,⟨(R u113 Z2604 113),(R Z5844 u112 112),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3860,(R Z6980 u88 88),(R u1 Z199 1)⟩,⟨Z1099,(R Z4911 u78 78),Z1099,Z1099⟩,⟨Z1939,(R Z5352 u93 93),Z1939,Z1939⟩,⟨Z2893,Z6138,Z2893,Z2893⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z4172 u78 78) u112 112),Z7263,(R u104 Z394 104)⟩,⟨Z1315,(R Z5004 u93 93),Z1315,Z1315⟩,⟨(R u43 Z2216 43),(R (R Z5509 u23 23) u87 87),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R (R Z3153 u93 93) u126 126),Z6342,(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z4400 u23 23) u87 87),Z7458,(R Z614 u92 92)⟩,⟨Z1430,(R (R (R Z5108 u23 23) u78 78) u87 87),Z1430,Z1430⟩,⟨(R u62 (R u45 Z2339 45) 62),Z5651,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3452,Z6526,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3707,(R Z6843 u92 92),(R u65 Z65 65)⟩,⟨(R Z985 u87 87),Z4786,Z7779,(R Z985 u87 87)⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),(R Z5260 u93 93),(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨(R u120 Z2667 120),Z5972,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z261,Z3982,(R (R Z7056 u16 16) u88 88),Z261⟩,⟨Z1115,Z4934,Z1115,Z1115⟩,⟨Z1994,Z5381,Z1994,Z1994⟩,⟨Z2976,Z6190,Z2976,Z2976⟩⟩,⟨⟨Z480,Z4218,(R (R (R Z7333 u16 16) u88 88) u92 92),Z480⟩,⟨Z1338,Z5033,Z1338,Z1338⟩,⟨(R u107 Z2238 107),(R (R (R Z5541 u23 23) u87 87) u93 93),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3260 u128 128),Z6382,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4472 u93 93),Z7532,(R Z695 u16 16)⟩,⟨Z1490,(R (R Z5133 u78 78) u112 112),Z1490,Z1490⟩,⟨(R u49 Z2496 49),Z5686,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3496,Z6584,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3741,(R (R Z6922 u16 16) u92 92),(R u65 Z128 65)⟩,⟨Z1002,(R (R Z4825 u23 23) u87 87),Z1002,Z1002⟩,⟨Z1775,Z5300,Z1775,Z1775⟩,⟨(R u113 Z2718 113),Z6014,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z296,Z4070,Z7142,Z296⟩,⟨(R Z1147 u88 88),(R Z4955 u93 93),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u120 (R u104 Z2085 104) 120),(R (R (R Z5426 u23 23) u87 87) u112 112),(R u120 (R u104 Z2085 104) 120),(R u120 (R u104 Z2085 104) 120)⟩,⟨(R u43 Z3019 43),(R Z6244 u16 16),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z512,Z4266,(R Z7399 u88 88),Z512⟩,⟨Z1361,(R (R Z5062 u78 78) u93 93),Z1361,Z1361⟩,⟨(R u107 Z2271 107),(R (R Z5571 u23 23) u87 87),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3323,Z6422,Z3323,Z3323⟩⟩,⟨⟨Z775,(R (R Z4534 u93 93) u112 112),(R Z7589 u92 92),Z775⟩,⟨Z1536,(R Z5162 u78 78),Z1536,Z1536⟩,⟨(R u113 Z2519 113),(R Z5731 u93 93),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3548,Z6642,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3586,(R Z6754 u92 92),(R u65 Z20 65)⟩,⟨Z883,Z4692,(R Z7653 u88 88),Z883⟩,⟨Z1591,(R (R Z5208 u23 23) u87 87),Z1591,Z1591⟩,⟨(R u113 Z2556 113),Z5778,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z184,Z3816,Z6966,Z184⟩,⟨(R Z1064 u23 23),Z4880,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u104 Z1870 104),(R (R Z5334 u23 23) u87 87),(R u104 Z1870 104),(R u104 Z1870 104)⟩,⟨(R u120 Z2816 120),(R Z6108 u16 16),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z365,(R Z4140 u78 78),(R Z7227 u88 88),Z365⟩,⟨(R Z1302 u93 93),Z4982,(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2197,(R Z5468 u112 112),Z2197,Z2197⟩,⟨(R Z3099 u128 128),(R Z6312 u92 92),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4370 u23 23) u87 87),Z7435,(R Z587 u16 16)⟩,⟨Z1417,(R (R Z5091 u78 78) u93 93),Z1417,Z1417⟩,⟨(R u109 Z2325 109),Z5622,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3395,(R Z6484 u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3641,(R Z6796 u92 92),(R u1 Z37 1)⟩,⟨Z933,(R Z4760 u78 78),(R Z7736 u92 92),Z933⟩,⟨(R u64 Z1634 64),Z5241,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2617 113),(R Z5856 u112 112),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3873,(R Z6993 u92 92),(R u65 Z221 65)⟩,⟨Z1103,(R Z4915 u78 78),Z1103,Z1103⟩,⟨Z1961,(R Z5358 u112 112),Z1961,Z1961⟩,⟨(R u113 Z2934 113),Z6154,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4194,(R (R Z7295 u16 16) u88 88),(R u1 Z414 1)⟩,⟨Z1319,(R Z5011 u93 93),Z1319,Z1319⟩,⟨(R u43 Z2225 43),(R (R (R Z5516 u23 23) u87 87) u112 112),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u64 (R u62 Z3173 62) 64),(R Z6354 u88 88),(R u64 (R u62 Z3173 62) 64),(R u64 (R u62 Z3173 62) 64)⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4412 u23 23) u87 87),Z7484,(R u45 Z622 45)⟩,⟨Z1434,(R (R (R Z5114 u23 23) u78 78) u87 87),Z1434,Z1434⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z5658 u93 93) u112 112),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3458,(R Z6540 u92 92),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3713,Z6851,(R u65 Z69 65)⟩,⟨Z990,Z4796,Z7792,Z990⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5267 u93 93),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u120 Z2673 120),Z5980,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z268,Z4002,Z7073,Z268⟩,⟨Z1129,Z4939,Z1129,Z1129⟩,⟨(R Z2017 u40 40),(R Z5392 u112 112),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2988,Z6202,Z2988,Z2988⟩⟩,⟨⟨Z488,Z4230,(R (R Z7343 u16 16) u92 92),Z488⟩,⟨Z1342,Z5039,Z1342,Z1342⟩,⟨Z2242,(R (R Z5548 u23 23) u87 87),Z2242,Z2242⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6392,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4484,Z7537,(R Z746 u16 16)⟩,⟨Z1522,(R (R Z5139 u78 78) u93 93),Z1522,Z1522⟩,⟨(R u49 Z2505 49),Z5697,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3503,Z6594,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z149,Z3760,Z6933,Z149⟩,⟨Z1006,Z4837,Z1006,Z1006⟩,⟨Z1780,Z5311,Z1780,Z1780⟩,⟨(R u113 Z2726 113),Z6022,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z300,(R Z4080 u93 93),(R Z7177 u16 16),Z300⟩,⟨(R Z1222 u23 23),(R Z4961 u112 112),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u120 (R u104 Z2094 104) 120),Z5434,(R u120 (R u104 Z2094 104) 120),(R u120 (R u104 Z2094 104) 120)⟩,⟨(R u107 Z3035 107),(R (R Z6256 u16 16) u92 92),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u107 Z542 107),Z4276,Z7406,(R u107 Z542 107)⟩,⟨Z1365,(R Z5072 u78 78),Z1365,Z1365⟩,⟨(R u107 Z2278 107),(R (R (R Z5578 u23 23) u87 87) u112 112),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3328,Z6438,Z3328,Z3328⟩⟩,⟨⟨Z811,Z4558,Z7598,Z811⟩,⟨Z1540,(R Z5171 u78 78),Z1540,Z1540⟩,⟨(R u49 Z2524 49),(R (R Z5738 u93 93) u112 112),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3555,Z6678,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3593,(R (R Z6767 u16 16) u88 88),(R u65 Z24 65)⟩,⟨Z907,Z4736,(R Z7658 u88 88),Z907⟩,⟨Z1617,Z5216,Z1617,Z1617⟩,⟨Z2575,(R Z5802 u112 112),Z2575,Z2575⟩⟩,⟨⟨Z188,Z3823,(R Z6971 u88 88),Z188⟩,⟨(R (R Z1090 u87 87) u93 93),Z4902,(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1879,Z5340,Z1879,Z1879⟩,⟨Z2827,Z6116,Z2827,Z2827⟩⟩,⟨⟨Z380,(R (R Z4148 u78 78) u93 93),(R Z7238 u92 92),Z380⟩,⟨Z1307,Z4990,Z1307,Z1307⟩,⟨Z2203,Z5480,Z2203,Z2203⟩,⟨(R (R Z3103 u92 92) u128 128),Z6320,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R Z591 u16 16),(R (R (R Z4378 u23 23) u87 87) u93 93),(R Z7445 u92 92),(R Z591 u16 16)⟩,⟨Z1421,(R (R Z5097 u78 78) u112 112),Z1421,Z1421⟩,⟨(R u45 Z2331 45),Z5631,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3415,Z6498,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3656,Z6809,(R u1 Z41 1)⟩,⟨(R Z958 u23 23),(R (R Z4770 u23 23) u87 87),(R Z7744 u92 92),(R Z958 u23 23)⟩,⟨(R u64 Z1643 64),(R Z5247 u93 93),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R Z2650 u56 56),Z5903,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R u65 Z231 65),Z3878,Z7002,(R u65 Z231 65)⟩,⟨Z1107,Z4921,Z1107,Z1107⟩,⟨(R Z1967 u40 40),(R (R Z5368 u93 93) u112 112),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R u62 Z2947 62),(R Z6170 u16 16),(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩,⟨⟨Z455,Z4202,(R Z7302 u16 16),Z455⟩,⟨Z1323,(R Z5016 u112 112),Z1323,Z1323⟩,⟨(R u107 Z2229 107),(R (R Z5526 u23 23) u87 87),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u64 Z3216 64),(R Z6364 u92 92),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u45 Z637 45),Z4430,(R Z7507 u88 88),(R u45 Z637 45)⟩,⟨Z1439,(R Z5120 u78 78),Z1439,Z1439⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5666,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3464,(R Z6554 u92 92),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3719,(R Z6885 u16 16),(R u1 Z89 1)⟩,⟨Z994,(R Z4808 u112 112),Z994,Z994⟩,⟨Z1743,Z5279,Z1743,Z1743⟩,⟨(R u49 Z2682 49),(R Z5990 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z276,(R Z4032 u112 112),(R Z7109 u88 88),Z276⟩,⟨Z1139,Z4944,Z1139,Z1139⟩,⟨(R u104 Z2029 104),(R Z5403 u112 112),(R u104 Z2029 104),(R u104 Z2029 104)⟩,⟨(R Z2995 u126 126),Z6220,(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨Z500,Z4252,(R (R Z7357 u16 16) u92 92),Z500⟩,⟨Z1352,(R Z5048 u112 112),Z1352,Z1352⟩,⟨(R u43 Z2246 43),(R (R Z5558 u23 23) u87 87),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z6404 u88 88),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z750,(R Z4496 u112 112),(R Z7570 u88 88),Z750⟩,⟨(R u62 Z1526 62),(R (R Z5147 u78 78) u93 93),(R u62 Z1526 62),(R u62 Z1526 62)⟩,⟨(R u113 Z2509 113),(R Z5709 u93 93),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3519,Z6614,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z160,Z3767,Z6938,Z160⟩,⟨Z1018,Z4848,Z1018,Z1018⟩,⟨(R u43 Z1792 43),(R Z5316 u93 93),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R Z2757 u56 56),Z6044,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z328,Z4100,(R Z7186 u16 16),Z328⟩,⟨(R (R Z1226 u23 23) u56 56),(R (R Z4967 u23 23) u87 87),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5444,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3044 107),(R Z6274 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4314 u23 23) u87 87),Z7414,(R u107 Z551 107)⟩,⟨Z1397,(R Z5076 u78 78),Z1397,Z1397⟩,⟨(R u45 Z2306 45),(R Z5593 u112 112),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3353,(R Z6452 u88 88),Z3353,Z3353⟩⟩,⟨⟨(R (R Z826 u78 78) u112 112),Z4568,Z7603,(R (R Z826 u78 78) u112 112)⟩,⟨(R (R (R Z1570 u78 78) u93 93) u126 126),(R (R Z5184 u78 78) u112 112),(R (R (R Z1570 u78 78) u93 93) u126 126),(R (R (R Z1570 u78 78) u93 93) u126 126)⟩,⟨(R u49 Z2528 49),(R (R Z5746 u93 93) u112 112),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3561,Z6694,Z3561,Z3561⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3570,Z6718,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4600,(R Z7639 u88 88),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1576,Z5195,Z1576,Z1576⟩,⟨(R u113 Z2549 113),Z5760,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z166,Z3795,Z6951,Z166⟩,⟨(R (R Z1037 u88 88) u92 92),Z4859,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1841,Z5326,Z1841,Z1841⟩,⟨(R u120 Z2776 120),Z6066,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4124 u78 78),Z7193,(R Z350 u87 87)⟩,⟨Z1275,(R (R Z4973 u23 23) u87 87),Z1275,Z1275⟩,⟨Z2172,(R (R Z5459 u93 93) u112 112),Z2172,Z2172⟩,⟨(R u64 Z3065 64),Z6296,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z559,(R Z4328 u93 93),(R (R Z7424 u88 88) u92 92),Z559⟩,⟨(R Z1409 u92 92),(R Z5082 u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2316 109),(R Z5605 u93 93),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3375,(R Z6464 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3618,(R Z6772 u16 16),(R u65 Z29 65)⟩,⟨Z923,Z4750,(R Z7689 u92 92),Z923⟩,⟨(R (R Z1624 u87 87) u93 93),(R (R Z5225 u23 23) u87 87),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u49 Z2591 49),(R Z5829 u112 112),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z193,Z3849,(R Z6977 u88 88),Z193⟩,⟨Z1096,(R Z4908 u78 78),Z1096,Z1096⟩,⟨(R u109 Z1924 109),(R Z5347 u112 112),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u120 (R u104 Z2872 104) 120),(R Z6132 u92 92),(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩⟩,⟨⟨(R u104 Z388 104),(R Z4166 u78 78),Z7257,(R u104 Z388 104)⟩,⟨Z1312,Z5001,Z1312,Z1312⟩,⟨(R u43 Z2212 43),Z5496,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u45 Z3121 45),Z6336,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z609,(R (R Z4388 u23 23) u87 87),Z7454,Z609⟩,⟨Z1427,(R (R (R Z5105 u23 23) u78 78) u87 87),Z1427,Z1427⟩,⟨(R u45 Z2336 45),Z5642,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3434,Z6514,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3682,Z6830,(R u65 Z62 65)⟩,⟨Z982,Z4781,Z7774,Z982⟩,⟨(R (R Z1674 u92 92) u128 128),Z5257,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u120 Z2661 120),Z5962,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z244,Z3883,Z7029,Z244⟩,⟨Z1112,(R Z4926 u93 93),Z1112,Z1112⟩,⟨(R u104 Z1984 104),Z5376,(R u104 Z1984 104),(R u104 Z1984 104)⟩,⟨(R u62 Z2965 62),Z6184,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z472,(R Z4212 u93 93),(R (R Z7320 u16 16) u88 88),Z472⟩,⟨Z1329,Z5028,Z1329,Z1329⟩,⟨(R u107 Z2235 107),(R (R (R Z5536 u23 23) u87 87) u93 93),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3252,Z6370,Z3252,Z3252⟩⟩,⟨⟨(R Z692 u16 16),Z4458,(R Z7526 u92 92),(R Z692 u16 16)⟩,⟨Z1483,(R Z5128 u78 78),Z1483,Z1483⟩,⟨(R u49 Z2492 49),Z5677,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3491,Z6572,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3735,(R Z6917 u16 16),(R u65 Z117 65)⟩,⟨Z999,(R (R Z4820 u23 23) u87 87),Z999,Z999⟩,⟨Z1768,(R Z5293 u112 112),Z1768,Z1768⟩,⟨(R u113 Z2712 113),Z6002,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z289,Z4064,Z7138,Z289⟩,⟨(R Z1144 u88 88),(R (R Z4952 u23 23) u87 87),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u120 (R u104 Z2078 104) 120),Z5416,(R u120 (R u104 Z2078 104) 120),(R u120 (R u104 Z2078 104) 120)⟩,⟨(R u43 Z3009 43),(R Z6238 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z509,Z4262,(R Z7366 u16 16),Z509⟩,⟨(R Z1357 u92 92),(R (R (R Z5059 u23 23) u78 78) u87 87),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u43 Z2251 43),(R (R Z5566 u23 23) u87 87),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3318,Z6416,Z3318,Z3318⟩⟩,⟨⟨Z772,(R Z4526 u93 93),Z7579,Z772⟩,⟨(R u62 Z1532 62),(R Z5154 u78 78),(R u62 Z1532 62),(R u62 Z1532 62)⟩,⟨(R u113 Z2515 113),(R Z5719 u93 93),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3545,Z6634,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3582,Z6739,(R u1 Z16 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4676 u112 112),(R (R Z7648 u88 88) u92 92),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1584,(R Z5203 u112 112),Z1584,Z1584⟩,⟨(R u113 Z2553 113),(R Z5769 u112 112),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z177,Z3810,Z6962,Z177⟩,⟨(R (R Z1041 u88 88) u92 92),Z4867,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R Z1859 u40 40),(R (R Z5331 u23 23) u87 87),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R (R Z2809 u23 23) u56 56),Z6084,(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z354,(R (R (R Z4136 u23 23) u78 78) u87 87),(R Z7215 u88 88),Z354⟩,⟨Z1283,Z4979,Z1283,Z1283⟩,⟨Z2177,Z5465,Z2177,Z2177⟩,⟨Z3076,Z6306,Z3076,Z3076⟩⟩,⟨⟨Z579,(R Z4350 u112 112),(R Z7430 u88 88),Z579⟩,⟨Z1414,(R (R (R Z5088 u23 23) u78 78) u87 87),Z1414,Z1414⟩,⟨(R u109 Z2322 109),Z5614,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3388,(R Z6478 u88 88),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3635,(R Z6783 u92 92),(R u65 Z34 65)⟩,⟨Z930,(R Z4756 u78 78),Z7710,Z930⟩,⟨(R u64 Z1629 64),(R (R Z5234 u23 23) u87 87),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u113 Z2605 113),(R Z5846 u112 112),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3861,Z6983,(R u1 Z200 1)⟩,⟨Z1100,(R Z4912 u78 78),Z1100,Z1100⟩,⟨Z1943,Z5353,Z1943,Z1943⟩,⟨(R u49 Z2902 49),Z6142,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u104 Z397 104),(R Z4188 u78 78),Z7285,(R u104 Z397 104)⟩,⟨Z1316,(R Z5006 u93 93),Z1316,Z1316⟩,⟨(R u43 Z2218 43),(R (R (R Z5510 u23 23) u87 87) u93 93),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u64 (R u62 Z3160 62) 64),Z6344,(R u64 (R u62 Z3160 62) 64),(R u64 (R u62 Z3160 62) 64)⟩⟩,⟨⟨(R Z615 u92 92),(R (R (R Z4402 u23 23) u87 87) u112 112),Z7459,(R Z615 u92 92)⟩,⟨Z1431,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1431,Z1431⟩,⟨(R u109 Z2360 109),(R Z5653 u93 93),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3454,(R Z6534 u92 92),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3708,(R Z6846 u92 92),(R u65 Z66 65)⟩,⟨Z986,Z4789,Z7787,Z986⟩,⟨Z1678,(R Z5262 u93 93),Z1678,Z1678⟩,⟨Z2669,Z5974,Z2669,Z2669⟩⟩,⟨⟨Z262,Z3984,(R Z7059 u16 16),Z262⟩,⟨Z1126,Z4936,Z1126,Z1126⟩,⟨Z1996,Z5387,Z1996,Z1996⟩,⟨Z2982,(R Z6194 u92 92),Z2982,Z2982⟩⟩,⟨⟨Z483,Z4220,(R (R Z7334 u16 16) u88 88),Z483⟩,⟨Z1339,Z5035,Z1339,Z1339⟩,⟨(R u107 Z2239 107),(R (R Z5544 u23 23) u87 87),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3261 u128 128),Z6386,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z696,Z4474,Z7534,Z696⟩,⟨Z1491,(R Z5135 u78 78),Z1491,Z1491⟩,⟨(R u49 Z2499 49),Z5692,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3498,Z6586,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3756,(R Z6923 u16 16),(R u65 Z130 65)⟩,⟨Z1003,Z4828,Z1003,Z1003⟩,⟨Z1776,Z5302,Z1776,Z1776⟩,⟨(R u113 Z2719 113),Z6016,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z297 u78 78),Z4074,Z7143,(R Z297 u78 78)⟩,⟨Z1213,Z4956,Z1213,Z1213⟩,⟨(R u120 (R u104 Z2087 104) 120),(R (R Z5428 u23 23) u87 87),(R u120 (R u104 Z2087 104) 120),(R u120 (R u104 Z2087 104) 120)⟩,⟨(R u107 Z3028 107),(R (R Z6248 u16 16) u88 88),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u43 Z519 43),Z4268,(R Z7401 u92 92),(R u43 Z519 43)⟩,⟨Z1362,(R Z5067 u78 78),Z1362,Z1362⟩,⟨(R u107 Z2272 107),(R (R (R Z5572 u23 23) u87 87) u112 112),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3324,Z6424,Z3324,Z3324⟩⟩,⟨⟨Z776,(R (R Z4536 u93 93) u112 112),(R Z7592 u92 92),Z776⟩,⟨(R u62 Z1537 62),(R Z5164 u78 78),(R u62 Z1537 62),(R u62 Z1537 62)⟩,⟨(R u113 Z2521 113),(R Z5732 u93 93),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3550,Z6646,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3587,Z6755,(R u65 Z21 65)⟩,⟨Z904,(R Z4700 u112 112),(R Z7655 u88 88),Z904⟩,⟨Z1604,Z5209,Z1604,Z1604⟩,⟨(R u113 Z2557 113),(R Z5780 u112 112),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z185,Z3817,Z6967,Z185⟩,⟨(R Z1065 u23 23),Z4882,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u104 Z1874 104),(R (R (R Z5335 u23 23) u87 87) u112 112),(R u104 Z1874 104),(R u104 Z1874 104)⟩,⟨(R u120 Z2818 120),Z6110,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z4142 u78 78),(R (R Z7228 u88 88) u92 92),(R (R Z375 u16 16) u40 40)⟩,⟨Z1304,Z4985,Z1304,Z1304⟩,⟨Z2200,Z5470,Z2200,Z2200⟩,⟨(R (R Z3100 u92 92) u128 128),Z6314,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4372 u23 23) u87 87),Z7440,(R Z588 u16 16)⟩,⟨Z1418,(R Z5092 u78 78),Z1418,Z1418⟩,⟨(R u109 Z2327 109),Z5624,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3399,(R Z6488 u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3652,Z6797,(R u1 Z38 1)⟩,⟨Z934,(R (R Z4763 u78 78) u112 112),(R Z7737 u92 92),Z934⟩,⟨Z1636,(R Z5242 u112 112),Z1636,Z1636⟩,⟨Z2626,Z5861,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z225 65),Z3874,(R Z6996 u92 92),(R u65 Z225 65)⟩,⟨Z1104,(R (R Z4916 u78 78) u112 112),Z1104,Z1104⟩,⟨Z1962,Z5360,Z1962,Z1962⟩,⟨(R u113 Z2937 113),Z6158,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4196,(R Z7296 u16 16),(R u65 Z434 65)⟩,⟨Z1320,Z5012,Z1320,Z1320⟩,⟨(R u107 Z2226 107),(R (R Z5518 u23 23) u87 87),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u62 Z3176 62),(R Z6356 u88 88),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨(R u45 Z627 45),(R (R Z4418 u23 23) u87 87),Z7492,(R u45 Z627 45)⟩,⟨Z1435,(R Z5115 u78 78),Z1435,Z1435⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5660 u93 93),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3460,(R Z6542 u92 92),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3715,Z6852,(R u65 Z70 65)⟩,⟨Z991,Z4798,Z7794,Z991⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5271,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2674,(R Z5982 u88 88),Z2674,Z2674⟩⟩,⟨⟨Z270,Z4004,Z7086,Z270⟩,⟨Z1130,Z4940,Z1130,Z1130⟩,⟨(R Z2018 u40 40),Z5394,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2992,Z6206,Z2992,Z2992⟩⟩,⟨⟨Z489,Z4232,(R Z7344 u16 16),Z489⟩,⟨Z1343,(R Z5042 u112 112),Z1343,Z1343⟩,⟨(R u43 Z2243 43),(R (R Z5550 u23 23) u87 87),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6394,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4490,(R Z7567 u88 88),(R Z747 u16 16)⟩,⟨(R u62 Z1523 62),(R (R Z5142 u78 78) u93 93),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u113 Z2506 113),(R Z5699 u112 112),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3505,Z6596,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z151,Z3763,(R Z6934 u88 88),Z151⟩,⟨Z1007,Z4839,Z1007,Z1007⟩,⟨Z1781,(R (R Z5313 u23 23) u87 87),Z1781,Z1781⟩,⟨Z2731,Z6036,Z2731,Z2731⟩⟩,⟨⟨Z307,Z4082,(R (R Z7178 u16 16) u92 92),Z307⟩,⟨(R (R Z1223 u23 23) u56 56),Z4963,(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨(R (R u104 Z2097 104) u112 112),Z5435,(R (R u104 Z2097 104) u112 112),(R (R u104 Z2097 104) u112 112)⟩,⟨(R u107 Z3037 107),(R Z6260 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4294 u112 112),(R Z7411 u88 88),(R u107 Z545 107)⟩,⟨Z1367,(R Z5073 u78 78),Z1367,Z1367⟩,⟨(R u45 Z2299 45),(R (R (R Z5580 u23 23) u87 87) u112 112),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3339,Z6442,Z3339,Z3339⟩⟩,⟨⟨Z820,Z4560,Z7600,Z820⟩,⟨Z1556,(R (R Z5173 u78 78) u112 112),Z1556,Z1556⟩,⟨(R u49 Z2525 49),(R Z5740 u93 93),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3557,Z6682,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3595,(R Z6768 u16 16),(R u65 Z25 65)⟩,⟨Z908,(R (R Z4737 u23 23) u87 87),(R Z7663 u88 88),Z908⟩,⟨(R (R Z1619 u87 87) u93 93),(R Z5217 u112 112),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u49 Z2576 49),Z5806,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z189,Z3825,(R (R Z6972 u88 88) u92 92),Z189⟩,⟨(R Z1091 u87 87),(R Z4904 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u104 Z1882 104),(R Z5341 u93 93),(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨Z2830,Z6118,Z2830,Z2830⟩⟩,⟨⟨Z381,(R Z4150 u78 78),Z7239,Z381⟩,⟨Z1308,Z4992,Z1308,Z1308⟩,⟨Z2204,Z5482,Z2204,Z2204⟩,⟨(R (R Z3104 u92 92) u128 128),Z6322,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z592,(R (R (R Z4380 u23 23) u87 87) u93 93),(R Z7448 u92 92),Z592⟩,⟨Z1422,(R Z5099 u78 78),Z1422,Z1422⟩,⟨(R u62 (R u45 Z2332 45) 62),Z5632,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3417,Z6501,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3671,(R (R Z6819 u88 88) u92 92),(R u1 Z42 1)⟩,⟨(R Z959 u23 23),Z4771,(R Z7759 u92 92),(R Z959 u23 23)⟩,⟨(R Z1646 u16 16),Z5248,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R Z2651 u56 56),Z5943,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u65 Z232 65),Z3879,Z7004,(R u65 Z232 65)⟩,⟨Z1108,Z4922,Z1108,Z1108⟩,⟨(R Z1969 u40 40),(R Z5370 u93 93),(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨(R u62 Z2952 62),Z6174,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z459,Z4204,(R Z7305 u16 16),Z459⟩,⟨Z1324,Z5018,Z1324,Z1324⟩,⟨(R u107 Z2230 107),(R (R (R Z5527 u23 23) u87 87) u112 112),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u64 Z3220 64),Z6365,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u109 Z657 109),Z4432,(R Z7512 u92 92),(R u109 Z657 109)⟩,⟨Z1467,(R (R Z5122 u78 78) u112 112),Z1467,Z1467⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5667 u112 112),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3465,(R Z6556 u92 92),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3721,Z6892,(R u1 Z91 1)⟩,⟨Z995,(R (R Z4814 u23 23) u87 87),Z995,Z995⟩,⟨Z1745,(R Z5280 u112 112),Z1745,Z1745⟩,⟨(R u49 Z2688 49),(R Z5992 u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z277,Z4054,(R Z7110 u88 88),Z277⟩,⟨Z1140,Z4946,Z1140,Z1140⟩,⟨(R u104 Z2032 104),Z5405,(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨Z2996,Z6222,Z2996,Z2996⟩⟩,⟨⟨Z501,Z4254,(R (R Z7360 u16 16) u92 92),Z501⟩,⟨Z1353,(R Z5050 u112 112),Z1353,Z1353⟩,⟨(R u43 Z2247 43),(R (R Z5560 u23 23) u87 87),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6406,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z753,Z4512,(R Z7571 u88 88),Z753⟩,⟨Z1527,(R Z5148 u78 78),Z1527,Z1527⟩,⟨(R u113 Z2510 113),(R Z5711 u93 93),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3521,Z6616,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z161,Z3769,Z6942,Z161⟩,⟨Z1019,(R Z4849 u93 93),Z1019,Z1019⟩,⟨(R u107 Z1818 107),Z5317,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u120 Z2764 120),Z6048,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z331,(R Z4102 u112 112),Z7189,Z331⟩,⟨(R Z1227 u56 56),(R (R (R Z4968 u23 23) u87 87) u93 93),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5449 u112 112),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3045 107),(R Z6276 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4316 u23 23) u87 87),Z7415,(R u107 Z554 107)⟩,⟨Z1403,(R (R Z5077 u78 78) u93 93),Z1403,Z1403⟩,⟨(R u45 Z2310 45),Z5595,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3357,(R (R Z6454 u88 88) u92 92),Z3357,Z3357⟩⟩,⟨⟨(R (R Z827 u78 78) u112 112),(R Z4570 u112 112),Z7608,(R (R Z827 u78 78) u112 112)⟩,⟨(R (R Z1571 u78 78) u126 126),(R (R Z5186 u78 78) u112 112),(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨(R u49 Z2529 49),(R Z5751 u93 93),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3563,Z6696,Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3574,(R Z6719 u88 88),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4604 u112 112),(R (R Z7643 u88 88) u92 92),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1578,Z5196,Z1578,Z1578⟩,⟨(R u113 Z2550 113),(R Z5763 u112 112),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z167,Z3797,(R Z6959 u88 88),Z167⟩,⟨(R Z1038 u88 88),Z4860,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1852,(R (R Z5327 u23 23) u87 87),Z1852,Z1852⟩,⟨Z2779,Z6068,Z2779,Z2779⟩⟩,⟨⟨(R Z351 u87 87),(R Z4126 u78 78),Z7198,(R Z351 u87 87)⟩,⟨Z1276,(R (R (R Z4974 u23 23) u87 87) u112 112),Z1276,Z1276⟩,⟨Z2174,(R Z5461 u93 93),Z2174,Z2174⟩,⟨Z3067,Z6298,Z3067,Z3067⟩⟩,⟨⟨Z565,Z4330,(R Z7425 u88 88),Z565⟩,⟨(R Z1410 u92 92),(R (R Z5083 u78 78) u112 112),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2319 109),(R Z5607 u93 93),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3378,(R Z6466 u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3620,(R Z6774 u16 16),(R u65 Z30 65)⟩,⟨Z924,(R Z4752 u78 78),(R Z7695 u92 92),Z924⟩,⟨Z1625,(R (R Z5229 u23 23) u87 87),Z1625,Z1625⟩,⟨(R u113 Z2602 113),(R Z5831 u112 112),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z194,Z3854,(R Z6978 u88 88),Z194⟩,⟨Z1097,(R Z4909 u78 78),Z1097,Z1097⟩,⟨(R u109 Z1930 109),Z5349,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 (R u104 Z2878 104) 120),Z6134,(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩⟩,⟨⟨Z390,(R Z4168 u78 78),Z7258,Z390⟩,⟨Z1313,(R Z5002 u93 93),Z1313,Z1313⟩,⟨(R u43 Z2213 43),(R Z5500 u112 112),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u109 Z3143 109),Z6338,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4396 u23 23) u87 87),Z7456,(R Z612 u92 92)⟩,⟨Z1428,(R (R (R Z5106 u23 23) u78 78) u87 87),Z1428,Z1428⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z5644 u112 112),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3439,Z6518,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3684,(R Z6839 u92 92),(R u65 Z63 65)⟩,⟨(R Z983 u87 87),Z4783,Z7777,(R Z983 u87 87)⟩,⟨(R (R Z1675 u88 88) u128 128),(R Z5258 u93 93),(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨Z2663,(R Z5966 u16 16),Z2663,Z2663⟩⟩,⟨⟨Z247,Z3885,(R Z7037 u16 16),Z247⟩,⟨Z1113,Z4931,Z1113,Z1113⟩,⟨(R u104 Z1985 104),(R Z5377 u112 112),(R u104 Z1985 104),(R u104 Z1985 104)⟩,⟨Z2970,(R Z6186 u88 88),Z2970,Z2970⟩⟩,⟨⟨Z475,Z4214,(R Z7323 u16 16),Z475⟩,⟨Z1330,Z5030,Z1330,Z1330⟩,⟨(R u107 Z2236 107),(R (R (R (R Z5537 u23 23) u87 87) u93 93) u112 112),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3255,Z6372,Z3255,Z3255⟩⟩,⟨⟨(R Z693 u16 16),Z4466,(R Z7529 u92 92),(R Z693 u16 16)⟩,⟨Z1484,(R Z5130 u78 78),Z1484,Z1484⟩,⟨(R u49 Z2493 49),Z5679,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3493,Z6574,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3737,(R Z6919 u16 16),(R u65 Z118 65)⟩,⟨Z1000,(R (R (R Z4821 u23 23) u87 87) u112 112),Z1000,Z1000⟩,⟨Z1771,Z5297,Z1771,Z1771⟩,⟨(R u113 Z2713 113),Z6010,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4066 u23 23) u87 87),Z7140,(R Z294 u78 78)⟩,⟨(R Z1145 u88 88),Z4953,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u104 Z2079 104),(R (R Z5419 u23 23) u87 87),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u43 Z3015 43),(R Z6240 u16 16),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R Z510 u78 78),Z4263,(R Z7367 u16 16),(R Z510 u78 78)⟩,⟨(R Z1359 u92 92),(R Z5060 u78 78),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u43 Z2252 43),(R (R (R Z5567 u23 23) u87 87) u112 112),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3321,Z6418,Z3321,Z3321⟩⟩,⟨⟨Z773,(R Z4530 u93 93),Z7584,Z773⟩,⟨(R u62 Z1534 62),(R Z5156 u78 78),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u113 Z2516 113),(R (R Z5720 u93 93) u112 112),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3546,Z6638,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3583,(R Z6748 u16 16),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4682,(R (R Z7650 u88 88) u92 92),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1585,Z5205,Z1585,Z1585⟩,⟨(R u113 Z2554 113),Z5771,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z178,Z3811,Z6963,Z178⟩,⟨Z1042,Z4875,Z1042,Z1042⟩,⟨(R Z1862 u40 40),(R (R Z5332 u23 23) u87 87),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R (R Z2810 u23 23) u56 56),Z6096,(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨Z356,(R Z4138 u78 78),Z7218,Z356⟩,⟨Z1284,(R Z4980 u93 93),Z1284,Z1284⟩,⟨Z2178,Z5466,Z2178,Z2178⟩,⟨Z3080,Z6308,Z3080,Z3080⟩⟩,⟨⟨Z581,(R Z4352 u112 112),(R Z7432 u88 88),Z581⟩,⟨Z1415,(R Z5089 u78 78),Z1415,Z1415⟩,⟨(R u109 Z2323 109),Z5619,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3392,(R Z6480 u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z35,Z3637,Z6784,Z35⟩,⟨Z931,(R (R Z4757 u78 78) u93 93),(R Z7733 u92 92),Z931⟩,⟨Z1630,Z5235,Z1630,Z1630⟩,⟨(R u113 Z2614 113),Z5851,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3866,Z6984,(R u1 Z201 1)⟩,⟨Z1101,(R Z4913 u78 78),Z1101,Z1101⟩,⟨Z1950,Z5355,Z1950,Z1950⟩,⟨(R u113 Z2924 113),Z6150,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z400 u88 88),Z4190,(R Z7293 u16 16),(R Z400 u88 88)⟩,⟨Z1317,(R (R Z5007 u93 93) u112 112),Z1317,Z1317⟩,⟨(R u43 Z2223 43),(R (R Z5511 u23 23) u87 87),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u64 (R u62 Z3169 62) 64),Z6350,(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩,⟨⟨(R Z616 u92 92),(R (R (R Z4404 u23 23) u87 87) u112 112),Z7464,(R Z616 u92 92)⟩,⟨Z1432,(R (R (R (R Z5110 u23 23) u78 78) u87 87) u112 112),Z1432,Z1432⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),(R Z5654 u93 93),(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩,⟨Z3455,(R Z6536 u92 92),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3710,Z6848,(R u65 Z67 65)⟩,⟨(R Z988 u87 87),Z4791,Z7788,(R Z988 u87 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5263 u93 93) u112 112),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u120 Z2671 120),Z5976,(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z263,(R (R Z3996 u23 23) u87 87),(R Z7061 u16 16),Z263⟩,⟨Z1127,Z4937,Z1127,Z1127⟩,⟨Z2008,Z5389,Z2008,Z2008⟩,⟨Z2986,(R Z6196 u92 92),Z2986,Z2986⟩⟩,⟨⟨Z484,Z4224,(R (R Z7338 u16 16) u88 88),Z484⟩,⟨Z1340,Z5036,Z1340,Z1340⟩,⟨(R u107 Z2240 107),(R (R Z5545 u23 23) u87 87),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3262 u128 128),Z6388,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R Z697 u16 16),Z4476,Z7535,(R Z697 u16 16)⟩,⟨Z1492,(R Z5137 u78 78),Z1492,Z1492⟩,⟨(R u49 Z2500 49),(R Z5693 u112 112),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3500,Z6588,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z141,Z3758,(R Z6927 u16 16),Z141⟩,⟨Z1004,(R Z4833 u112 112),Z1004,Z1004⟩,⟨Z1778,(R Z5304 u112 112),Z1778,Z1778⟩,⟨(R u113 Z2720 113),Z6018,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z298 u78 78),Z4076,(R Z7173 u16 16),(R Z298 u78 78)⟩,⟨Z1215,Z4958,Z1215,Z1215⟩,⟨(R u104 Z2088 104),(R (R Z5430 u23 23) u87 87),(R u104 Z2088 104),(R u104 Z2088 104)⟩,⟨(R u107 Z3031 107),(R Z6250 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4270 u93 93),Z7402,(R u43 Z522 43)⟩,⟨Z1363,(R (R Z5068 u78 78) u112 112),Z1363,Z1363⟩,⟨(R u107 Z2276 107),(R (R Z5574 u23 23) u87 87),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3325,Z6430,Z3325,Z3325⟩⟩,⟨⟨Z808,Z4554,(R Z7593 u92 92),Z808⟩,⟨(R u62 Z1538 62),(R (R Z5167 u78 78) u112 112),(R u62 Z1538 62),(R u62 Z1538 62)⟩,⟨Z2522,(R (R Z5733 u93 93) u112 112),Z2522,Z2522⟩,⟨Z3551,Z6674,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,Z6760,(R u65 Z22 65)⟩,⟨Z905,(R Z4708 u112 112),(R Z7656 u88 88),Z905⟩,⟨Z1605,Z5210,Z1605,Z1605⟩,⟨(R u113 Z2558 113),(R Z5782 u112 112),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z186,Z3818,Z6968,Z186⟩,⟨Z1067,(R Z4895 u112 112),Z1067,Z1067⟩,⟨(R u104 Z1875 104),(R (R Z5337 u23 23) u87 87),(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨(R u120 Z2819 120),Z6112,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R Z4144 u78 78),(R Z7229 u88 88),(R (R Z378 u16 16) u40 40)⟩,⟨(R Z1305 u93 93),(R Z4986 u112 112),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2201,Z5472,Z2201,Z2201⟩,⟨(R (R Z3101 u92 92) u128 128),Z6316,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z589,(R (R Z4374 u23 23) u87 87),Z7442,Z589⟩,⟨Z1419,(R Z5094 u78 78),Z1419,Z1419⟩,⟨(R u109 Z2328 109),(R Z5627 u112 112),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3412,(R Z6494 u92 92),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3653,Z6801,(R u1 Z39 1)⟩,⟨Z936,(R Z4765 u78 78),(R Z7738 u92 92),Z936⟩,⟨(R u64 Z1638 64),Z5244,(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨Z2628,(R Z5867 u112 112),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z226 65),Z3875,(R Z6997 u92 92),(R u65 Z226 65)⟩,⟨Z1105,(R Z4918 u78 78),Z1105,Z1105⟩,⟨(R Z1964 u40 40),Z5362,(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨Z2942,Z6160,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4198 u23 23) u87 87),(R (R Z7297 u16 16) u92 92),(R u65 Z437 65)⟩,⟨Z1321,Z5013,Z1321,Z1321⟩,⟨(R u107 Z2227 107),(R (R Z5520 u23 23) u87 87),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u62 Z3183 62),Z6358,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4420 u23 23) u87 87),(R (R Z7502 u88 88) u92 92),(R u45 Z628 45)⟩,⟨Z1436,(R (R Z5116 u78 78) u93 93),Z1436,Z1436⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5662 u93 93),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3462,(R Z6550 u92 92),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3716,Z6853,(R u65 Z71 65)⟩,⟨Z992,Z4801,Z992,Z992⟩,⟨Z1731,(R Z5272 u112 112),Z1731,Z1731⟩,⟨Z2678,(R Z5984 u88 88),Z2678,Z2678⟩⟩,⟨⟨Z272,(R Z4006 u93 93),Z7087,Z272⟩,⟨Z1131,(R Z4941 u93 93),Z1131,Z1131⟩,⟨(R Z2020 u40 40),Z5396,(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨(R Z2993 u126 126),Z6214,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z495,(R Z4234 u112 112),(R Z7351 u16 16),Z495⟩,⟨Z1350,Z5044,Z1350,Z1350⟩,⟨(R u43 Z2244 43),(R (R Z5553 u23 23) u87 87),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u64 Z3270 64),Z6396,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4492,(R (R Z7568 u88 88) u92 92),(R Z748 u16 16)⟩,⟨Z1524,(R (R (R Z5143 u78 78) u93 93) u112 112),Z1524,Z1524⟩,⟨(R u113 Z2507 113),(R Z5701 u112 112),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3506,Z6602,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z158,Z3764,(R Z6936 u92 92),Z158⟩,⟨Z1008,(R Z4844 u112 112),Z1008,Z1008⟩,⟨Z1782,Z5314,Z1782,Z1782⟩,⟨Z2734,(R Z6037 u16 16),Z2734,Z2734⟩⟩,⟨⟨Z309,Z4084,(R Z7179 u16 16),Z309⟩,⟨(R (R Z1224 u23 23) u56 56),Z4965,(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z2102,Z5437,Z2102,Z2102⟩,⟨(R u107 Z3041 107),(R Z6264 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4296 u112 112),Z7412,(R u107 Z547 107)⟩,⟨Z1375,(R (R (R Z5074 u23 23) u78 78) u87 87),Z1375,Z1375⟩,⟨(R u45 Z2300 45),(R (R Z5585 u23 23) u87 87),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3351,Z6444,Z3351,Z3351⟩⟩,⟨⟨(R Z824 u78 78),Z4562,Z7601,(R Z824 u78 78)⟩,⟨(R (R (R Z1568 u78 78) u93 93) u126 126),(R (R Z5178 u78 78) u112 112),(R (R (R Z1568 u78 78) u93 93) u126 126),(R (R (R Z1568 u78 78) u93 93) u126 126)⟩,⟨(R u49 Z2526 49),(R Z5742 u93 93),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3559,Z6684,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3598,(R (R Z6769 u16 16) u92 92),(R u65 Z26 65)⟩,⟨Z920,Z4741,(R Z7680 u88 88),Z920⟩,⟨(R (R Z1620 u87 87) u93 93),Z5219,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u49 Z2579 49),(R Z5808 u112 112),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z190,Z3830,(R Z6973 u88 88),Z190⟩,⟨(R Z1093 u93 93),(R Z4905 u78 78),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1887,Z5342,Z1887,Z1887⟩,⟨(R Z2839 u87 87),(R Z6124 u88 88),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u104 Z383 104),(R Z4152 u78 78),Z7246,(R u104 Z383 104)⟩,⟨Z1309,Z4996,Z1309,Z1309⟩,⟨Z2205,Z5485,Z2205,Z2205⟩,⟨Z3105,Z6330,Z3105,Z3105⟩⟩,⟨⟨Z596,(R (R Z4382 u23 23) u87 87),(R Z7449 u92 92),Z596⟩,⟨Z1423,(R (R (R Z5102 u23 23) u78 78) u87 87),Z1423,Z1423⟩,⟨(R u45 Z2333 45),Z5637,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3418,Z6502,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3672,(R Z6820 u88 88),(R u1 Z43 1)⟩,⟨Z960,(R Z4773 u93 93),(R Z7761 u92 92),Z960⟩,⟨Z1654,Z5252,Z1654,Z1654⟩,⟨(R Z2653 u56 56),Z5956,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R u65 Z233 65),Z3880,Z7005,(R u65 Z233 65)⟩,⟨Z1109,(R (R Z4923 u23 23) u87 87),Z1109,Z1109⟩,⟨(R u104 Z1973 104),(R Z5372 u93 93),(R u104 Z1973 104),(R u104 Z1973 104)⟩,⟨(R u62 Z2958 62),Z6176,(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨Z463,Z4206,(R (R Z7308 u16 16) u88 88),Z463⟩,⟨Z1325,Z5020,Z1325,Z1325⟩,⟨(R u107 Z2232 107),(R (R Z5529 u23 23) u87 87),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3237,Z6366,Z3237,Z3237⟩⟩,⟨⟨(R u109 Z659 109),Z4446,Z7513,(R u109 Z659 109)⟩,⟨Z1468,(R Z5124 u78 78),Z1468,Z1468⟩,⟨(R (R Z2457 u16 16) u40 40),Z5669,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3467,(R Z6558 u92 92),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3722,Z6904,(R u1 Z100 1)⟩,⟨Z996,(R (R Z4816 u23 23) u87 87),Z996,Z996⟩,⟨Z1754,Z5284,Z1754,Z1754⟩,⟨(R u49 Z2694 49),Z5994,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z283,Z4056,(R Z7128 u92 92),Z283⟩,⟨Z1141,(R Z4947 u112 112),Z1141,Z1141⟩,⟨Z2038,Z5407,Z2038,Z2038⟩,⟨(R Z2997 u126 126),Z6226,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z506 u78 78),Z4256,(R Z7362 u16 16),(R Z506 u78 78)⟩,⟨(R Z1354 u92 92),Z5055,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u43 Z2248 43),(R (R (R Z5561 u23 23) u87 87) u112 112),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z6410 u92 92),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z756,(R Z4514 u93 93),(R Z7573 u88 88),Z756⟩,⟨(R u62 Z1528 62),(R Z5149 u78 78),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u113 Z2511 113),(R (R Z5712 u93 93) u112 112),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3522,Z6618,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z162,Z3774,Z6946,Z162⟩,⟨Z1025,(R (R Z4854 u93 93) u112 112),Z1025,Z1025⟩,⟨Z1833,Z5321,Z1833,Z1833⟩,⟨Z2770,Z6050,Z2770,Z2770⟩⟩,⟨⟨(R Z347 u87 87),(R Z4104 u112 112),(R Z7190 u88 88),(R Z347 u87 87)⟩,⟨Z1254,(R (R Z4969 u23 23) u87 87),Z1254,Z1254⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5451,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3052,(R Z6280 u16 16),Z3052,Z3052⟩⟩,⟨⟨(R u107 Z556 107),Z4322,Z7419,(R u107 Z556 107)⟩,⟨Z1404,(R Z5078 u78 78),Z1404,Z1404⟩,⟨(R u45 Z2312 45),Z5597,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3359,(R (R Z6456 u88 88) u92 92),Z3359,Z3359⟩⟩,⟨⟨(R Z828 u112 112),(R Z4572 u112 112),Z7628,(R Z828 u112 112)⟩,⟨Z1572,(R Z5191 u78 78),Z1572,Z1572⟩,⟨(R u49 Z2530 49),Z5755,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3564,Z6702,Z3564,Z3564⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35522 ok35522)
