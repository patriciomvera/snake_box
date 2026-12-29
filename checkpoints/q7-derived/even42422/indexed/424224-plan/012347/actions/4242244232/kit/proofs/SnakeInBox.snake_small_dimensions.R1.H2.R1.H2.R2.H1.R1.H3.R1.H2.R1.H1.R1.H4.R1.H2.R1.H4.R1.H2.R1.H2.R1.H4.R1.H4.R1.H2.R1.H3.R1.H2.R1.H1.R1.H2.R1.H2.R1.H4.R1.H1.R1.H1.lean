import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s29071 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 218445) (lf 3589) (lf 3589)) (node (lf 22051) (lf 25802866716) (lf 22051) (lf 22051)) (node (lf 8740695599) (lf 25268615176) (lf 8740695599) (lf 8740695599)) (lf 27576901)) (node (node (lf 20573393541) (lf 13422886408216) (lf 20573393541) (lf 20573393541)) (node (lf 87595) (lf 14178793856040) (lf 87595) (lf 87595)) (node (lf 11547632701048840) (lf 16376747580430) (lf 11547632701048840) (lf 11547632701048840)) (lf 121453)) (node (node (lf 27829026447) (lf 26220231734) (lf 27829026447) (lf 27829026447)) (node (lf 16378768215182) (lf 17066890948662) (lf 16378768215182) (lf 16378768215182)) (node (lf 27702431888) (lf 25274906680) (lf 27702431888) (lf 27702431888)) (lf 127609)) (node (node (lf 48053911) (lf 14175564766224) (lf 48053911) (lf 48053911)) (node (lf 24608853655) (lf 29977296946) (lf 24608853655) (lf 24608853655)) (node (lf 63069) (lf 31722100786) (lf 63069) (lf 63069)) (lf 217373))) (node (node (node (lf 99987) (lf 212315) (lf 99987) (lf 99987)) (node (lf 30783394469) (lf 11566103679006) (lf 30783394469) (lf 30783394469)) (node (lf 50163359) (lf 6694807669316620) (lf 50163359) (lf 50163359)) (lf 64342693)) (node (node (lf 19682827) (lf 28496930844) (lf 19682827) (lf 19682827)) (node (lf 14641550885) (lf 14041883908140) (lf 14641550885) (lf 14641550885)) (node (lf 61710027) (lf 6274108103346196) (lf 61710027) (lf 61710027)) (lf 12886153763527726)) (node (node (lf 38084237) (lf 27691630670) (lf 38084237) (lf 38084237)) (node (lf 8527149196461202) (lf 14595397822536) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 32941386389) (lf 25275955236) (lf 32941386389) (lf 32941386389)) (lf 63037)) (node (node (lf 29167530645) (lf 11565306236952) (lf 29167530645) (lf 29167530645)) (node (lf 16255315497) (lf 58545194) (lf 16255315497) (lf 16255315497)) (node (lf 128723) (lf 31725246526) (lf 128723) (lf 128723)) (lf 200999))) (node (node (node (lf 51712645) (lf 199021) (lf 51712645) (lf 51712645)) (node (lf 24606232199) (lf 14040012724254) (lf 24606232199) (lf 24606232199)) (node (lf 35395) (lf 11288799365132) (lf 35395) (lf 35395)) (lf 12674634408839240)) (node (node (lf 4829408839209325572) (lf 26216546344) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 31859235493) (lf 14179599162414) (lf 31859235493) (lf 31859235493)) (node (lf 62233285) (lf 32787982356) (lf 62233285) (lf 62233285)) (lf 65923827)) (node (node (lf 7121154581) (lf 14038120544272) (lf 7121154581) (lf 7121154581)) (node (lf 15718443557) (lf 28487237716) (lf 15718443557) (lf 15718443557)) (node (lf 114393) (lf 8597928093448228) (lf 114393) (lf 114393)) (lf 62017)) (node (node (lf 79507) (lf 13214573690904) (lf 79507) (lf 79507)) (node (lf 49637035) (lf 15349722937394) (lf 49637035) (lf 49637035)) (node (lf 58042572) (lf 8386962519522364) (lf 58042572) (lf 58042572)) (lf 220469))) (node (node (node (lf 39657095) (lf 215421) (lf 39657095) (lf 39657095)) (node (lf 14107824679) (lf 12392087447592) (lf 14107824679) (lf 14107824679)) (node (lf 7473132551373956) (lf 31175266316) (lf 7473132551373956) (lf 7473132551373956)) (lf 33481396905)) (node (node (lf 10615529999) (lf 14044991363118) (lf 10615529999) (lf 10615529999)) (node (lf 14910508559) (lf 14180396604468) (lf 14910508559) (lf 14910508559)) (node (lf 6020685853350202382) (lf 43597862) (lf 6020685853350202382) (lf 6020685853350202382)) (lf 33484556981)) (node (node (lf 7471476828873860) (lf 7259819748120592) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 32932981397) (lf 29972569102) (lf 32932981397) (lf 32932981397)) (node (lf 23374409) (lf 8386822127777830) (lf 23374409) (lf 23374409)) (lf 206095)) (node (node (lf 7821947101064334) (lf 13216704909340) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 17205417301146) (lf 21510516744) (lf 17205417301146) (lf 17205417301146)) (lf 124645) (lf 217409)))) (node (node (node (node (lf 71301) (lf 215375) (lf 71301) (lf 71301)) (node (lf 87715) (lf 17069842143260) (lf 87715) (lf 87715)) (node (lf 8470158879) (lf 31979527176) (lf 8470158879) (lf 8470158879)) (lf 28625445)) (node (node (lf 27017945737) (lf 14044985595928) (lf 27017945737) (lf 27017945737)) (node (lf 10492233332311050) (lf 17065011900456) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 61182661) (lf 25270188046) (lf 61182661) (lf 61182661)) (lf 62248653)) (node (node (lf 7259959083474570) (lf 25812582464) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 15449482771) (lf 14044568262720) (lf 15449482771) (lf 15449482771)) (node (lf 108227) (lf 32791128120) (lf 108227) (lf 108227)) (lf 31773241)) (node (node (lf 7656975893) (lf 19360432144) (lf 7656975893) (lf 7656975893)) (node (lf 16930540709030) (lf 55396388) (lf 16930540709030) (lf 16930540709030)) (node (lf 42523) (lf 51415096) (lf 42523) (lf 42523)) (lf 213279))) (node (node (node (lf 5509637) (lf 213345) (lf 5509637) (lf 5509637)) (node (lf 8034429471640226) (lf 11840981587998) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 98881) (lf 6273007517968396) (lf 98881) (lf 98881)) (lf 27577895)) (node (node (lf 53287563) (lf 42794012) (lf 53287563) (lf 53287563)) (node (lf 8199096845) (lf 14591647590444) (lf 8199096845) (lf 8199096845)) (node (lf 105037) (lf 8314801699702804) (lf 105037) (lf 105037)) (lf 62770863)) (node (node (lf 21647137417) (lf 28505325652) (lf 21647137417) (lf 21647137417)) (node (lf 7664330261) (lf 17069306867784) (lf 7664330261) (lf 7664330261)) (node (lf 8600134121530516) (lf 31718430756) (lf 8600134121530516) (lf 8600134121530516)) (lf 47677)) (node (node (lf 7610840062175368) (lf 7048852026711064) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 7664325145) (lf 55408700) (lf 7664325145) (lf 7664325145)) (node (lf 8811378329097370) (lf 31736256616) (lf 8811378329097370) (lf 8811378329097370)) (lf 214313))) (node (node (node (lf 43330181) (lf 205711) (lf 43330181) (lf 43330181)) (node (lf 31050256007) (lf 14589768542238) (lf 31050256007) (lf 31050256007)) (node (lf 104131) (lf 8596275604768780) (lf 104131) (lf 104131)) (lf 12674634408824872)) (node (node (lf 23257750149) (lf 13424770706476) (lf 23257750149) (lf 23257750149)) (node (lf 16243074880676) (lf 23386964014) (lf 16243074880676) (lf 16243074880676)) (node (lf 62233229) (lf 8597238751192084) (lf 62233229) (lf 62233229)) (lf 65922739)) (node (node (lf 4974933052512019460) (lf 6062589015505936) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 15719492117) (lf 14518904167432) (lf 15719492117) (lf 15719492117)) (node (lf 108231) (lf 25276479526) (lf 108231) (lf 108231)) (lf 199555)) (node (node (lf 9998687764228108) (lf 14176638508056) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 65895083) (lf 15350799304764) (lf 65895083) (lf 65895083)) (lf 65119) (lf 220471))) (node (node (node (lf 52252295) (lf 211867) (lf 52252295) (lf 52252295)) (node (lf 14103628297) (lf 7050091124785192) (lf 14103628297) (lf 14103628297)) (node (lf 101959) (lf 12250872046604) (lf 101959) (lf 101959)) (lf 28628523)) (node (node (lf 21378702987) (lf 13424772803636) (lf 21378702987) (lf 21378702987)) (node (lf 25681548967) (lf 17066620928052) (lf 25681548967) (lf 25681548967)) (node (lf 62758599) (lf 44646442) (lf 62758599) (lf 62758599)) (lf 17075377129652)) (node (node (lf 8139287) (lf 11976541494288) (lf 8139287) (lf 8139287)) (node (lf 16792832795796) (lf 15349713500174) (lf 16792832795796) (lf 16792832795796)) (node (lf 31769177) (lf 25277528106) (lf 31769177) (lf 31769177)) (lf 216337)) (node (node (lf 7824008685366414) (lf 23118501916) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 17070621) (lf 22047377416) (lf 17070621) (lf 17070621)) (lf 124647) (lf 200005)))) (node (node (node (node (lf 71303) (lf 212309) (lf 71303) (lf 71303)) (node (lf 5262036981152760836) (lf 28479367196) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 11197297584794670) (lf 15961199505416) (lf 11197297584794670) (lf 11197297584794670)) (lf 62247653)) (node (node (lf 7048438653193348) (lf 26213891100) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 61692587) (lf 12392616454188) (lf 61692587) (lf 61692587)) (node (lf 61190857) (lf 42018836) (lf 61190857) (lf 61190857)) (lf 62245549)) (node (node (lf 2285640201) (lf 26222853184) (lf 2285640201) (lf 2285640201)) (node (lf 48065203) (lf 8739906291539008) (lf 48065203) (lf 48065203)) (node (lf 15725791765) (lf 16380778830910) (lf 15725791765) (lf 15725791765)) (lf 33484826856)) (node (node (lf 9857679021583380) (lf 20426274840) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 8668436843023510) (lf 15349719267364) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 114397) (lf 64022584) (lf 114397) (lf 114397)) (lf 220447))) (node (node (node (lf 9705989) (lf 221537) (lf 9705989) (lf 9705989)) (node (lf 85543) (lf 12390737405982) (lf 85543) (lf 85543)) (node (lf 17070649) (lf 8384069859026956) (lf 17070649) (lf 17070649)) (lf 61198023)) (node (node (lf 7118946179815563) (lf 14044987168798) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 10562741395018764) (lf 12392884889646) (lf 10562741395018764) (lf 10562741395018764)) (node (lf 11687544079550476) (lf 23929578516) (lf 11687544079550476) (lf 11687544079550476)) (lf 122605)) (node (node (lf 11014615144584) (lf 42794080) (lf 11014615144584) (lf 11014615144584)) (node (lf 15719492147) (lf 27413495884) (lf 15719492147) (lf 15719492147)) (node (lf 61017) (lf 6626916047021092) (lf 61017) (lf 61017)) (lf 6885977045520137278)) (node (node (lf 14864921995400) (lf 7190001832978456) (lf 14864921995400) (lf 14864921995400)) (node (lf 5624718865320142888) (lf 58558532) (lf 5624718865320142888) (lf 5624718865320142888)) (node (lf 25475613) (lf 32811575406) (lf 25475613) (lf 25475613)) (lf 207147))) (node (node (node (lf 69127) (lf 205173) (lf 69127) (lf 69127)) (node (lf 8104385361822854) (lf 11842323765288) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 5840189336398889988) (lf 6626088192068620) (lf 5840189336398889988) (lf 5840189336398889988)) (lf 61197993)) (node (node (lf 14038137640068) (lf 23110649388) (lf 14038137640068) (lf 14038137640068)) (node (lf 89647) (lf 12531137014836) (lf 89647) (lf 89647)) (node (lf 31867640461) (lf 8597925945964564) (lf 31867640461) (lf 31867640461)) (lf 31779413)) (node (node (lf 28635900563) (lf 10877029858320) (lf 28635900563) (lf 28635900563)) (node (lf 5552520258781464596) (lf 15346491738124) (lf 5552520258781464596) (lf 5552520258781464596)) (node (lf 126687) (lf 32792700966) (lf 126687) (lf 126687)) (lf 208131)) (node (node (lf 9998691925764108) (lf 17062862831640) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 50157211) (lf 16799286225004) (lf 50157211) (lf 50157211)) (lf 24202299619416) (lf 198973))) (node (node (node (lf 9808650761) (lf 219519) (lf 9808650761) (lf 9808650761)) (node (lf 31317118629) (lf 13216721174568) (lf 31317118629) (lf 31317118629)) (node (lf 60661447) (lf 12938067865612) (lf 60661447) (lf 60661447)) (lf 62248651)) (node (node (lf 23529857679) (lf 24201969716) (lf 23529857679) (lf 23529857679)) (node (lf 32128196267) (lf 13218592358454) (lf 32128196267) (lf 32128196267)) (node (lf 8389164117101710) (lf 49365052) (lf 8389164117101710) (lf 8389164117101710)) (lf 126583)) (node (node (lf 14429703) (lf 12526297312272) (lf 14429703) (lf 14429703)) (node (lf 8470687283) (lf 29972572180) (lf 8470687283) (lf 8470687283)) (node (lf 56994505) (lf 31720003626) (lf 56994505) (lf 56994505)) (lf 211225)) (node (node (lf 25946305169) (lf 12531118139420) (lf 25946305169) (lf 25946305169)) (node (lf 16013853) (lf 22315813896) (lf 16013853) (lf 16013853)) (lf 120515) (lf 209221)))) (node (node (node (node (lf 75403) (lf 221525) (lf 75403) (lf 75403)) (node (lf 24338846373) (lf 33319088156) (lf 24338846373) (lf 24338846373)) (node (lf 25954184879) (lf 8316449356544008) (lf 25954184879) (lf 25954184879)) (lf 64346853)) (node (node (lf 71179) (lf 24201947164) (lf 71179) (lf 71179)) (node (lf 8245123388097674) (lf 13217250181164) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 20748875) (lf 15964432289812) (lf 20748875) (lf 20748875)) (lf 17074804271)) (node (node (lf 36511685640) (lf 26886339656) (lf 36511685640) (lf 36511685640)) (node (lf 63793843) (lf 17068231540800) (lf 63793843) (lf 63793843)) (node (lf 6128983214008076308) (lf 8596416264948772) (lf 6128983214008076308) (lf 6128983214008076308)) (lf 33484296408)) (node (node (lf 21649239701) (lf 6133646028722200) (lf 21649239701) (lf 21649239701)) (node (lf 16255315509) (lf 55397414) (lf 16255315509) (lf 16255315509)) (node (lf 114379) (lf 31724722236) (lf 114379) (lf 114379)) (lf 204069))) (node (node (node (lf 18106885) (lf 201065) (lf 18106885) (lf 18106885)) (node (lf 5299825683971458054) (lf 7050089782607902) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 50691260) (lf 16239308101644) (lf 50691260) (lf 50691260)) (lf 64868007)) (node (node (lf 6047408653) (lf 26213940254) (lf 6047408653) (lf 6047408653)) (node (lf 25412589197) (lf 12530331708462) (lf 25412589197) (lf 25412589197)) (node (lf 53843597) (lf 26345506836) (lf 53843597) (lf 53843597)) (lf 124531)) (node (node (lf 40708755) (lf 10464712994832) (lf 40708755) (lf 40708755)) (node (lf 8202250789) (lf 17070110589006) (lf 8202250789) (lf 8202250789)) (node (lf 36375) (lf 15964957601828) (lf 36375) (lf 36375)) (lf 33354337)) (node (node (lf 7616011) (lf 12527371054104) (lf 7616011) (lf 7616011)) (node (lf 50166451) (lf 62504558) (lf 50166451) (lf 50166451)) (node (lf 47693) (lf 15968178829368) (lf 47693) (lf 47693)) (lf 197939))) (node (node (node (lf 37556871) (lf 199555) (lf 37556871) (lf 37556871)) (node (lf 7661178405) (lf 7048854174194728) (lf 7661178405) (lf 7661178405)) (node (lf 28641168005) (lf 36728844) (lf 28641168005) (lf 28641168005)) (lf 33481411241)) (node (node (lf 14041896524420) (lf 13424502794286) (lf 14041896524420) (lf 14041896524420)) (node (lf 8468059663) (lf 13768087605300) (lf 8468059663) (lf 8468059663)) (node (lf 11759152057324614) (lf 22053679140) (lf 11759152057324614) (lf 11759152057324614)) (lf 33484564181)) (node (node (lf 28635900549) (lf 11564232495120) (lf 28635900549) (lf 28635900549)) (node (lf 32930883237) (lf 28356669452) (lf 32930883237) (lf 32930883237)) (node (lf 126615) (lf 16240104992806) (lf 126615) (lf 126615)) (lf 200969)) (node (node (lf 10069198377858062) (lf 21231582236) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 17205419926698) (lf 6624438387743752) (lf 17205419926698) (lf 17205419926698)) (lf 58983) (lf 209815))) (node (node (node (lf 4758337233298133510) (lf 26210254864) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 31182900388) (lf 14041347037224) (lf 31182900388) (lf 31182900388)) (node (lf 102985) (lf 8600948529221644) (lf 102985) (lf 102985)) (lf 62772907)) (node (node (lf 27824823947) (lf 14044993460278) (lf 27824823947) (lf 27824823947)) (node (lf 32123997839) (lf 14592981903414) (lf 32123997839) (lf 32123997839)) (node (lf 106129) (lf 61948012) (lf 106129) (lf 106129)) (lf 65400551)) (node (node (lf 48050839) (lf 13213499949072) (lf 48050839) (lf 48050839)) (node (lf 5588619561984091158) (lf 16797521733652) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 56988313) (lf 46690354) (lf 56988313) (lf 56988313)) (lf 220441)) (node (node (lf 13215790084240) (lf 24452819996) (lf 13215790084240) (lf 13215790084240)) (node (lf 49638061) (lf 6626362533106696) (lf 49638061) (lf 49638061)) (lf 100003) (lf 206155))))) (node (node (node (node (node (lf 5639) (lf 221517) (lf 5639) (lf 5639)) (node (lf 26147) (lf 26868748316) (lf 26147) (lf 26147)) (node (lf 8740695583) (lf 25537051656) (lf 8740695583) (lf 8740695583)) (lf 27576869)) (node (node (lf 22722974341) (lf 13423423281176) (lf 22722974341) (lf 22722974341)) (node (lf 10488109895271434) (lf 14591102855208) (lf 10488109895271434) (lf 10488109895271434)) (node (lf 27030030985) (lf 22317386766) (lf 27030030985) (lf 27030030985)) (lf 28625485)) (node (node (lf 6132957785691270) (lf 13770118172736) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 16380782793870) (lf 7472856570040384) (lf 16380782793870) (lf 16380782793870)) (node (lf 108115) (lf 25543343160) (lf 108115) (lf 108115)) (lf 31779433)) (node (node (lf 48049799) (lf 14587881629712) (lf 48049799) (lf 48049799)) (node (lf 25683644055) (lf 55394360) (lf 25683644055) (lf 25683644055)) (node (lf 47643) (lf 32795846706) (lf 47643) (lf 47643)) (lf 218397))) (node (node (node (lf 6836920372497540) (lf 221531) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 24338844293) (lf 11566111543326) (lf 24338844293) (lf 24338844293)) (node (lf 50159263) (lf 11015017211916) (lf 50159263) (lf 50159263)) (lf 60132005)) (node (node (lf 37558923) (lf 28505319452) (lf 37558923) (lf 37558923)) (node (lf 8199099917) (lf 14041891772460) (lf 8199099917) (lf 8199099917)) (node (lf 54367883) (lf 11289873106964) (lf 54367883) (lf 54367883)) (lf 62772943)) (node (node (lf 21647138441) (lf 27700019278) (lf 21647138441) (lf 21647138441)) (node (lf 92725) (lf 14595405686856) (lf 92725) (lf 92725)) (node (lf 32939281045) (lf 25544391716) (lf 32939281045) (lf 32939281045)) (lf 60013)) (node (node (lf 29165431433) (lf 7470927055968280) (lf 29165431433) (lf 29165431433)) (node (lf 16255315481) (lf 16247771682858) (lf 16255315481) (lf 16255315481)) (node (lf 128715) (lf 32798992446) (lf 128715) (lf 128715)) (lf 202023))) (node (node (node (lf 39131781) (lf 200045) (lf 39131781) (lf 39131781)) (node (lf 31052354215) (lf 14177443814430) (lf 31052354215) (lf 31052354215)) (node (lf 38467) (lf 6625950753114124) (lf 38467) (lf 38467)) (lf 12674634408839208)) (node (node (lf 4830535838627795972) (lf 22591372328) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 31855037069) (lf 14591908161582) (lf 31855037069) (lf 31855037069)) (node (lf 53840525) (lf 12251945788436) (lf 53840525) (lf 53840525)) (lf 64349875)) (node (node (lf 11416121877) (lf 19352533008) (lf 11416121877) (lf 11416121877)) (node (lf 15718443541) (lf 17070917480532) (lf 15718443541) (lf 15718443541)) (node (lf 111303) (lf 8316590553594916) (lf 111303) (lf 111303)) (lf 49729)) (node (node (lf 79499) (lf 13764329508888) (lf 79499) (lf 79499)) (node (lf 49637019) (lf 15349991373874) (lf 49637019) (lf 49637019)) (node (lf 114271) (lf 8317006091683900) (lf 114271) (lf 114271)) (lf 210231))) (node (node (node (lf 43851399) (lf 217469) (lf 43851399) (lf 43851399)) (node (lf 14103629321) (lf 6767928951204904) (lf 14103629321) (lf 14103629321)) (node (lf 8036082504795268) (lf 31712139276) (lf 8036082504795268) (lf 8036082504795268)) (lf 8741766846058664)) (node (node (lf 10615537167) (lf 23396663342) (lf 10615537167) (lf 10615537167)) (node (lf 14914706959) (lf 14180404468788) (lf 14914706959) (lf 14914706959)) (node (lf 54367943) (lf 12254388970534) (lf 54367943) (lf 54367943)) (lf 33484548789)) (node (node (lf 14592727393412) (lf 11839102539792) (lf 14592727393412) (lf 14592727393412)) (node (lf 32930876053) (lf 15346492262414) (lf 32930876053) (lf 32930876053)) (node (lf 31765077) (lf 8601226896791590) (lf 31765077) (lf 31765077)) (lf 211217)) (node (node (lf 7824008820896918) (lf 22573764636) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 96829) (lf 13490527963144) (lf 96829) (lf 96829)) (lf 117443) (lf 219457)))) (node (node (node (node (lf 75397) (lf 216399) (lf 75397) (lf 75397)) (node (lf 91811) (lf 27413485596) (lf 91811) (lf 91811)) (node (lf 17062194735) (lf 32784836616) (lf 17062194735) (lf 17062194735)) (lf 30722629)) (node (node (lf 27022144137) (lf 26212352024) (lf 27022144137) (lf 27022144137)) (node (lf 45963947) (lf 6415536008748076) (lf 45963947) (lf 45963947)) (node (lf 52791945) (lf 31712663566) (lf 52791945) (lf 52791945)) (lf 62248621)) (node (node (lf 7259959083474566) (lf 25795003968) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 10770135703634962) (lf 8739768852584512) (lf 10770135703634962) (lf 10770135703634962)) (node (lf 124627) (lf 13081975487548) (lf 124627) (lf 124627)) (lf 33485089513)) (node (node (lf 7656974857) (lf 17061790674960) (lf 7656974857) (lf 7656974857)) (node (lf 16930540709014) (lf 58542116) (lf 16930540709014) (lf 16930540709014)) (node (lf 38427) (lf 60870712) (lf 38427) (lf 38427)) (lf 215327))) (node (node (node (lf 9703941) (lf 215393) (lf 9703941) (lf 9703941)) (node (lf 8033879178167428) (lf 11840989452318) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 8740698681) (lf 10189287729164) (lf 8740698681) (lf 8740698681)) (lf 29150759)) (node (node (lf 44899979) (lf 51182620) (lf 44899979) (lf 44899979)) (node (lf 14645746213) (lf 17065547186220) (lf 14645746213) (lf 14645746213)) (node (lf 10354461197) (lf 8596276678510612) (lf 10354461197) (lf 10354461197)) (lf 62758575)) (node (node (lf 38083209) (lf 28505341012) (lf 38083209) (lf 38083209)) (node (lf 15718443571) (lf 14595934693452) (lf 15718443571) (lf 15718443571)) (node (lf 8599858840176788) (lf 31986867236) (lf 8599858840176788) (lf 8599858840176788)) (lf 30726717)) (node (node (lf 14864921996436) (lf 11977615236120) (lf 14864921996436) (lf 14864921996436)) (node (lf 16255314473) (lf 58554428) (lf 16255314473) (lf 16255314473)) (node (lf 25475669) (lf 32004693096) (lf 25475669) (lf 25475669)) (lf 197931))) (node (node (node (lf 51718789) (lf 209263) (lf 51718789) (lf 51718789)) (node (lf 31052353159) (lf 17063668138014) (lf 31052353159) (lf 31052353159)) (node (lf 100933) (lf 22316862476) (lf 100933) (lf 100933)) (lf 12674634408300584)) (node (node (lf 27560059533) (lf 14044990838828) (lf 27560059533) (lf 27560059533)) (node (lf 16241060825228) (lf 17065817206830) (lf 16241060825228) (lf 16241060825228)) (node (lf 31867640517) (lf 12939141607444) (lf 31867640517) (lf 31867640517)) (lf 8813030826419378)) (node (node (lf 4974933053048890372) (lf 6132957760207888) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 15717386773) (lf 15343537888264) (lf 15717386773) (lf 15717386773)) (node (lf 126675) (lf 25544916006) (lf 126675) (lf 126675)) (lf 203659)) (node (node (lf 9998691925767188) (lf 14176646372376) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 50161323) (lf 16247776401468) (lf 50161323) (lf 50161323)) (lf 48671) (lf 202041))) (node (node (node (lf 70153) (lf 213375) (lf 70153) (lf 70153)) (node (lf 14107824649) (lf 7261197358891048) (lf 14107824649) (lf 14107824649)) (node (lf 20746823) (lf 6697281570497548) (lf 20746823) (lf 20746823)) (lf 29152811)) (node (node (lf 23526186635) (lf 13770115026996) (lf 23526186635) (lf 23526186635)) (node (lf 23533014671) (lf 24192270388) (lf 23533014671) (lf 23533014671)) (node (lf 62758543) (lf 16240655521834) (lf 62758543) (lf 62758543)) (lf 17075377121460)) (node (node (lf 6565383) (lf 11976549358608) (lf 6565383) (lf 6565383)) (node (lf 16791892478100) (lf 15972886433806) (lf 16791892478100) (lf 16791892478100)) (node (lf 25473561) (lf 25545964586) (lf 25473561) (lf 25473561)) (lf 218385)) (node (node (lf 21650813585) (lf 13217510218780) (lf 21650813585) (lf 21650813585)) (node (lf 8201198109) (lf 11288262494216) (lf 8201198109) (lf 8201198109)) (lf 118467) (lf 202053)))) (node (node (node (node (lf 75399) (lf 214357) (lf 75399) (lf 75399)) (node (lf 5263726381306497570) (lf 28487231516) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 50691767) (lf 16785836371976) (lf 50691767) (lf 50691767)) (lf 64344805)) (node (node (lf 7048439726935172) (lf 26216517660) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 45962891) (lf 12392624318508) (lf 45962891) (lf 45962891)) (node (lf 61182601) (lf 12253580518420) (lf 61182601) (lf 61182601)) (lf 62233261)) (node (node (lf 18693983049736) (lf 14045667956808) (lf 18693983049736) (lf 18693983049736)) (node (lf 24609384083) (lf 14182015081536) (lf 24609384083) (lf 24609384083)) (node (lf 6128983214411523140) (lf 22323153956) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 33484826840)) (node (node (lf 5047131659050690568) (lf 20434139160) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 8739122741) (lf 15349987703844) (lf 8739122741) (lf 8739122741)) (node (lf 113355) (lf 25550683196) (lf 113355) (lf 113355)) (lf 198949))) (node (node (node (lf 18094597) (lf 197987) (lf 18094597) (lf 18094597)) (node (lf 7394316839) (lf 12390745270302) (lf 7394316839) (lf 7394316839)) (node (lf 21998972991544) (lf 8595176093132812) (lf 21998972991544) (lf 21998972991544)) (lf 61197991)) (node (node (lf 72205) (lf 14594742986782) (lf 72205) (lf 72205)) (node (lf 25412589221) (lf 12392892753966) (lf 25412589221) (lf 25412589221)) (node (lf 11688645605233676) (lf 38826004) (lf 11688645605233676) (lf 11688645605233676)) (lf 122601)) (node (node (lf 13380115) (lf 33079363) (lf 13380115) (lf 13380115)) (node (lf 7126927893) (lf 17069843738700) (lf 7126927893) (lf 7126927893)) (node (lf 45591) (lf 8597240898675748) (lf 45591) (lf 45591)) (lf 65145)) (node (node (lf 79387) (lf 12389932099608) (lf 79387) (lf 79387)) (node (lf 5624718865320142872) (lf 60931688) (lf 5624718865320142872) (lf 5624718865320142872)) (node (lf 24422989) (lf 12943168139314) (lf 24422989) (lf 24422989)) (lf 208171))) (node (node (node (lf 3936775) (lf 207221) (lf 3936775) (lf 3936775)) (node (lf 8104935117636742) (lf 11842331629608) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 5840189336935760900) (lf 8314938064915468) (lf 5840189336935760900) (lf 5840189336935760900)) (lf 33481412265)) (node (node (lf 7189451020506244) (lf 26217594924) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 8468059687) (lf 13218323922996) (lf 8468059687) (lf 8468059687)) (node (lf 8318657665534092) (lf 11429486808100) (lf 8318657665534092) (lf 8318657665534092)) (lf 31779381)) (node (node (lf 24333593221) (lf 10877037722640) (lf 24333593221) (lf 24333593221)) (node (lf 25414690469) (lf 15347297047564) (lf 25414690469) (lf 25414690469)) (node (lf 114327) (lf 12254361707558) (lf 114327) (lf 114327)) (lf 209815)) (node (node (lf 81439) (lf 20434173976) (lf 81439) (lf 81439)) (node (lf 65896107) (lf 18826139656) (lf 65896107) (lf 65896107)) (lf 52837) (lf 205117))) (node (node (node (lf 9808654857) (lf 221567) (lf 9808654857) (lf 9808654857)) (node (lf 31317118601) (lf 7191378370007080) (lf 31317118601) (lf 31317118601)) (node (lf 54365831) (lf 15961736376332) (lf 54365831) (lf 54365831)) (lf 62248619)) (node (node (lf 27824824975) (lf 26219692084) (lf 27824824975) (lf 27824824975)) (node (lf 32123999887) (lf 13218600222774) (lf 32123999887) (lf 32123999887)) (node (lf 54368969) (lf 49889342) (lf 54368969) (lf 54368969)) (lf 31780407)) (node (node (lf 40185491) (lf 12526305176592) (lf 40185491) (lf 40185491)) (node (lf 7664854567) (lf 55388180) (lf 7664854567) (lf 7664854567)) (node (lf 65385173) (lf 32793749546) (lf 65385173) (lf 65385173)) (lf 213273)) (node (node (lf 21650550928) (lf 24184383516) (lf 21650550928) (lf 21650550928)) (node (lf 11122667827517468) (lf 11425701448712) (lf 11122667827517468) (lf 11122667827517468)) (lf 120483) (lf 213321)))) (node (node (node (node (lf 83595) (lf 210263) (lf 83595) (lf 83595)) (node (lf 23264053893) (lf 6133646834028574) (lf 23264053893) (lf 23264053893)) (node (lf 25954184863) (lf 8386818101245960) (lf 25954184863) (lf 25954184863)) (lf 62245573)) (node (node (lf 3938827) (lf 26222821404) (lf 3938827) (lf 3938827)) (node (lf 88621) (lf 13217258045484) (lf 88621) (lf 88621)) (node (lf 5948486421909898250) (lf 16239310198804) (lf 5948486421909898250) (lf 5948486421909898250)) (lf 17074789935)) (node (node (lf 36511684616) (lf 26894728264) (lf 36511684616) (lf 36511684616)) (node (lf 48064147) (lf 25802883136) (lf 48064147) (lf 48064147)) (node (lf 32940337861) (lf 22860026916) (lf 32940337861) (lf 32940337861)) (lf 65147)) (node (node (lf 20574972553) (lf 6415121007530008) (lf 20574972553) (lf 20574972553)) (node (lf 8739122729) (lf 58543142) (lf 8739122729) (lf 8739122729)) (node (lf 128735) (lf 31993158716) (lf 128735) (lf 128735)) (lf 207141))) (node (node (node (lf 37032581) (lf 204137) (lf 37032581) (lf 37032581)) (node (lf 24607806119) (lf 13215371132958) (lf 24607806119) (lf 24607806119)) (node (lf 25953925280) (lf 16789063919628) (lf 25953925280) (lf 25953925280)) (lf 60657319)) (node (node (lf 10342375949) (lf 13424501221416) (lf 10342375949) (lf 10342375949)) (node (lf 31859235499) (lf 13217518616622) (lf 31859235499) (lf 31859235499)) (node (lf 31863445189) (lf 31177363476) (lf 31863445189) (lf 31863445189)) (lf 30729779)) (node (node (lf 47000211) (lf 10464720859152) (lf 47000211) (lf 47000211)) (node (lf 8202250773) (lf 27681931342) (lf 8202250773) (lf 8202250773)) (node (lf 60951) (lf 16239836557348) (lf 60951) (lf 60951)) (lf 33354305)) (node (node (lf 41760403) (lf 12527378918424) (lf 41760403) (lf 41760403)) (node (lf 50166443) (lf 64071284) (lf 50166443) (lf 50166443)) (node (lf 24418845) (lf 16792815695928) (lf 24418845) (lf 24418845)) (lf 212277))) (node (node (node (lf 39654023) (lf 201607) (lf 39654023) (lf 39654023)) (node (lf 5513169417) (lf 11979762719784) (lf 5513169417) (lf 5513169417)) (node (lf 30791801541) (lf 25269663756) (lf 30791801541) (lf 30791801541)) (lf 65393353)) (node (node (lf 73231) (lf 13424771230766) (lf 73231) (lf 73231)) (node (lf 14914706987) (lf 7473129837336628) (lf 14914706987) (lf 14914706987)) (node (lf 11758050531118094) (lf 12941315307556) (lf 11758050531118094) (lf 11758050531118094)) (lf 33484564149)) (node (node (lf 12389946041476) (lf 6133919832889360) (lf 12389946041476) (lf 12389946041476)) (node (lf 32930883221) (lf 16247763818508) (lf 32930883221) (lf 32930883221)) (node (lf 8670640303869078) (lf 16789862903846) (lf 8670640303869078) (lf 8670640303869078)) (lf 204041)) (node (node (lf 10069198377856014) (lf 21239446556) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 17205419926682) (lf 11015016163336) (lf 17205419926682) (lf 17205419926682)) (lf 6381115388755739682) (lf 211265))) (node (node (node (lf 4758337233298133508) (lf 21915302928) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 15965644998792) (lf 8739765631359016) (lf 15965644998792) (lf 15965644998792)) (node (lf 14112033289) (lf 11428945218574) (lf 14112033289) (lf 14112033289)) (lf 65918635)) (node (node (lf 27829018251) (lf 24470405174) (lf 27829018251) (lf 27829018251)) (node (lf 32128196239) (lf 14592989767734) (lf 32128196239) (lf 32128196239)) (node (lf 105161) (lf 62472302) (lf 105161) (lf 105161)) (lf 65400503)) (node (node (lf 41758355) (lf 14038125811728) (lf 41758355) (lf 41758355)) (node (lf 5588619561984085014) (lf 29973626916) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 65385113) (lf 25279625266) (lf 65385113) (lf 65385113)) (lf 211229)) (node (node (lf 25812086928) (lf 24460684316) (lf 25812086928) (lf 25812086928)) (node (lf 25953659565) (lf 6907837511914504) (lf 25953659565) (lf 25953659565)) (lf 8530729332999330) (lf 211277))))) (node (node (node (node (node (lf 4650039322884967428) (lf 210255) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 84643) (lf 26876612636) (lf 84643) (lf 84643)) (node (lf 8740691487) (lf 31174217736) (lf 8740691487) (lf 8740691487)) (lf 30726757)) (node (node (lf 27017941637) (lf 13423691717656) (lf 27017941637) (lf 27017941637)) (node (lf 5372023466279846922) (lf 17065010315304) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 61182663) (lf 22854259726) (lf 61182663) (lf 61182663)) (lf 28613165)) (node (node (lf 7258857692533894) (lf 14044996081728) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 16380782791822) (lf 13769690353728) (lf 16380782791822) (lf 16380782791822)) (node (lf 43603) (lf 26348652600) (lf 43603) (lf 43603)) (lf 31779385)) (node (node (lf 6414433838244998) (lf 14587889494032) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 33201942183) (lf 58540088) (lf 33201942183) (lf 33201942183)) (node (lf 48667) (lf 49313848) (lf 48667) (lf 48667)) (lf 220445))) (node (node (node (lf 68101) (lf 207763) (lf 68101) (lf 68101)) (node (lf 30783396517) (lf 6133921711937566) (lf 30783396517) (lf 30783396517)) (node (lf 25683648159) (lf 5850795049756684) (lf 25683648159) (lf 25683648159)) (lf 118375)) (node (node (lf 40704651) (lf 42778652) (lf 40704651) (lf 40704651)) (node (lf 14645746219) (lf 14179330726956) (lf 14645746219) (lf 14645746219)) (node (lf 61707915) (lf 6625951826855956) (lf 61707915) (lf 61707915)) (lf 62772911)) (node (node (lf 38084233) (lf 27700034638) (lf 38084233) (lf 38084233)) (node (lf 8202250803) (lf 17069305282632) (lf 8202250803) (lf 8202250803)) (node (lf 8600134121530564) (lf 26349701156) (lf 8600134121530564) (lf 8600134121530564)) (lf 59965)) (node (node (lf 29167530633) (lf 11840176281624) (lf 29167530633) (lf 29167530633)) (node (lf 8739121705) (lf 58549298) (lf 8739121705) (lf 8739121705)) (node (lf 104091) (lf 31189946436) (lf 104091) (lf 104091)) (lf 207143))) (node (node (node (lf 43326085) (lf 203117) (lf 43326085) (lf 43326085)) (node (lf 24607805063) (lf 14177451678750) (lf 24607805063) (lf 24607805063)) (node (lf 101059) (lf 8314800625960972) (lf 101059) (lf 101059)) (lf 12673603213496360)) (node (node (lf 23257750155) (lf 26216561704) (lf 23257750155) (lf 23257750155)) (node (lf 31859235469) (lf 14591916025902) (lf 31859235469) (lf 31859235469)) (node (lf 62241485) (lf 6626913899537428) (lf 62241485) (lf 62241485)) (lf 65924851)) (node (node (lf 11422413333) (lf 17061789054992) (lf 11422413333) (lf 11422413333)) (node (lf 8201194005) (lf 33319088224) (lf 8201194005) (lf 8201194005)) (node (lf 126681) (lf 6626366559638566) (lf 126681) (lf 126681)) (lf 31769153)) (node (node (lf 8194894349) (lf 14039199553560) (lf 8194894349) (lf 8194894349)) (node (lf 65895091) (lf 16247773780018) (lf 65895091) (lf 65895091)) (lf 49759) (lf 214327))) (node (node (node (lf 52240007) (lf 219517) (lf 52240007) (lf 52240007)) (node (lf 7661177353) (lf 12529518537768) (lf 7661177353) (lf 7661177353)) (node (lf 8036632260609156) (lf 31980575756) (lf 8036632260609156) (lf 8036632260609156)) (lf 120427)) (node (node (lf 4865508142411944966) (lf 26218119214) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 10629947297647630) (lf 14592713467956) (lf 10629947297647630) (lf 10629947297647630)) (node (lf 62758603) (lf 22322114598) (lf 62758603) (lf 62758603)) (lf 32943483573)) (node (node (lf 14592728181380) (lf 11839110404112) (lf 14592728181380) (lf 14592728181380)) (node (lf 12943601780884) (lf 58530830) (lf 12943601780884) (lf 12943601780884)) (node (lf 23374361) (lf 23935345706) (lf 23374361) (lf 23374361)) (lf 213265)) (node (node (lf 7824008820896910) (lf 22581628956) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 8740170269) (lf 16239307053064) (lf 8740170269) (lf 8740170269)) (lf 117411) (lf 222127)))) (node (node (node (node (lf 83589) (lf 221519) (lf 83589) (lf 83589)) (node (lf 84517) (lf 27674057756) (lf 84517) (lf 84517)) (node (lf 17062194719) (lf 12937530994696) (lf 17062194719) (lf 17062194719)) (lf 30722597)) (node (node (lf 5921439234722948) (lf 21917400088) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 31587130027) (lf 11980299590700) (lf 31587130027) (lf 31587130027)) (node (lf 29178038921) (lf 11291507836948) (lf 29178038921) (lf 29178038921)) (lf 31871310509)) (node (node (lf 7259959083209862) (lf 26222837824) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 10774259140945442) (lf 14044576127040) (lf 10774259140945442) (lf 10774259140945442)) (node (lf 108179) (lf 13494292351036) (lf 108179) (lf 108179)) (lf 33484559065)) (node (node (lf 9855475836790792) (lf 12527360030744) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 16929599868054) (lf 28362960932) (lf 16929599868054) (lf 16929599868054)) (node (lf 63003) (lf 61921336) (lf 63003) (lf 63003)) (lf 217375))) (node (node (node (lf 18092549) (lf 217441) (lf 18092549) (lf 18092549)) (node (lf 8034428933981316) (lf 11978420542494) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 17071677) (lf 6695219986180108) (lf 17071677) (lf 17071677)) (lf 62771943)) (node (node (lf 53288587) (lf 13423693290526) (lf 53288587) (lf 53288587)) (node (lf 14641547789) (lf 23118528556) (lf 14641547789) (lf 14641547789)) (node (lf 14649952781) (lf 22855832596) (lf 14649952781) (lf 14649952781)) (lf 16455422287022)) (node (node (lf 42279565) (lf 33337176160) (lf 42279565) (lf 42279565)) (node (lf 8201201189) (lf 14595942557772) (lf 8201201189) (lf 8201201189)) (node (lf 8600133718083732) (lf 32792176676) (lf 8600133718083732) (lf 8600133718083732)) (lf 13378460767533116)) (node (node (lf 14863981684872) (lf 11977623100440) (lf 14863981684872) (lf 14863981684872)) (node (lf 16255314457) (lf 58555454) (lf 16255314457) (lf 16255314457)) (node (lf 25475661) (lf 32005741676) (lf 25475661) (lf 25475661)) (lf 199979))) (node (node (node (lf 51726981) (lf 218023) (lf 51726981) (lf 51726981)) (node (lf 6415535501558918) (lf 21239480350) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 11428729413) (lf 6274244468558860) (lf 11428729413) (lf 11428729413)) (lf 65393383)) (node (node (lf 27560057477) (lf 23110637603) (lf 27560057477) (lf 27560057477)) (node (lf 16243074880652) (lf 7190143030029364) (lf 16243074880652) (lf 16243074880652)) (node (lf 29715958413) (lf 13488899518484) (lf 29715958413) (lf 29715958413)) (lf 125557)) (node (node (lf 24333593235) (lf 6414432739015696) (lf 24333593235) (lf 24333593235)) (node (lf 5552520258781471764) (lf 58527752) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 108183) (lf 31182082086) (lf 108183) (lf 108183)) (lf 205711)) (node (node (lf 9998691925767180) (lf 14588955371544) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 50161307) (lf 16797532219452) (lf 50161307) (lf 50161307)) (lf 114383) (lf 205113))) (node (node (node (lf 5509489161) (lf 215423) (lf 5509489161) (lf 5509489161)) (node (lf 10421726476781576) (lf 13216713310248) (lf 10421726476781576) (lf 10421726476781576)) (node (lf 20745735) (lf 8315762698642444) (lf 20745735) (lf 20745735)) (lf 62773995)) (node (node (lf 21378702983) (lf 14044992935988) (lf 21378702983) (lf 21378702983)) (node (lf 32123999911) (lf 17066622513204) (lf 32123999911) (lf 32123999911)) (node (lf 27836386959) (lf 46743602) (lf 27836386959) (lf 27836386959)) (lf 16868812368052)) (node (node (lf 14430743) (lf 12388858357776) (lf 14430743) (lf 14430743)) (node (lf 16792832788628) (lf 16385203297294) (lf 16792832788628) (lf 16792832788628)) (node (lf 23368217) (lf 26351274026) (lf 23368217) (lf 23368217)) (lf 220433)) (node (node (lf 25946308249) (lf 23379074076) (lf 25946308249) (lf 25946308249)) (node (lf 16017965) (lf 6625950216243208) (lf 16017965) (lf 16017965)) (lf 118435) (lf 204101)))) (node (node (node (node (lf 83591) (lf 217429) (lf 83591) (lf 83591)) (node (lf 5263725831013024772) (lf 33317503004) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 50691759) (lf 6909074462504968) (lf 50691759) (lf 50691759)) (lf 61196997)) (node (node (lf 7048439728771718) (lf 26217568284) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 61693611) (lf 12530055408684) (lf 61693611) (lf 61693611)) (node (lf 8177644761352328) (lf 21513662484) (lf 8177644761352328) (lf 8177644761352328)) (lf 16317982808236)) (node (node (lf 18693983049736) (lf 14595423774792) (lf 18693983049736) (lf 18693983049736)) (node (lf 32662973107) (lf 14594324080704) (lf 32662973107) (lf 32662973107)) (node (lf 6128138514200037396) (lf 11429459545124) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 17144231350488)) (node (node (lf 9857679021583368) (lf 10878103600152) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 7664855593) (lf 16247770109988) (lf 7664855593) (lf 7664855593)) (node (lf 128733) (lf 26355992636) (lf 128733) (lf 128733)) (lf 199973))) (node (node (node (lf 9710085) (lf 200035) (lf 9710085) (lf 9710085)) (node (lf 7394315783) (lf 12528176360478) (lf 7394315783) (lf 7394315783)) (node (lf 25954187937) (lf 42014732) (lf 25954187937) (lf 25954187937)) (lf 62770887)) (node (node (lf 3896777227) (lf 26213924894) (lf 3896777227) (lf 3896777227)) (node (lf 23264578189) (lf 6767929756511278) (lf 23264578189) (lf 23264578189)) (node (lf 11688645605230604) (lf 25271760916) (lf 11688645605230604) (lf 11688645605230604)) (lf 121577)) (node (node (lf 13383187) (lf 51182688) (lf 13383187) (lf 13383187)) (node (lf 15717393957) (lf 14596203128910) (lf 15717393957) (lf 15717393957)) (node (lf 42567) (lf 12941289091108) (lf 42567) (lf 42567)) (lf 65121)) (node (node (lf 8141339) (lf 12389939963928) (lf 8141339) (lf 8141339)) (node (lf 5624718865320136728) (lf 61974124) (lf 5624718865320136728) (lf 5624718865320136728)) (node (lf 47701) (lf 16791473516594) (lf 47701) (lf 47701)) (lf 219437))) (node (node (node (lf 10228231) (lf 203659) (lf 10228231) (lf 10228231)) (node (lf 8104935922943110) (lf 6415535471877160) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 28642218693) (lf 22853735436) (lf 28642218693) (lf 28642218693)) (lf 65393381)) (node (node (lf 14041896524426) (lf 23128243244) (lf 14041896524426) (lf 14041896524426)) (node (lf 6319525391) (lf 13218331787316) (lf 6319525391) (lf 6319525391)) (node (lf 106063) (lf 43073572) (lf 106063) (lf 106063)) (lf 30714421)) (node (node (lf 28628560517) (lf 11564224630800) (lf 28628560517) (lf 28628560517)) (node (lf 32932981427) (lf 55384076) (lf 32932981427) (lf 32932981427)) (node (lf 126663) (lf 13078997004326) (lf 126663) (lf 126663)) (lf 222127)) (node (node (lf 10069194215795726) (lf 17062864416792) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 47011483) (lf 6624300948789256) (lf 47011483) (lf 47011483)) (lf 54885) (lf 203071))) (node (node (node (lf 4757210232804084740) (lf 13422884311056) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 31317117577) (lf 13766469128232) (lf 31317117577) (lf 31317117577)) (node (lf 60657287) (lf 16236615331852) (lf 60657287) (lf 60657287)) (lf 65920747)) (node (node (lf 27829019279) (lf 24201985076) (lf 27829019279) (lf 27829019279)) (node (lf 25681546895) (lf 13768356040758) (lf 25681546895) (lf 25681546895)) (node (lf 106189) (lf 51462212) (lf 106189) (lf 106189)) (lf 33353271)) (node (node (lf 41759383) (lf 13213492084752) (lf 41759383) (lf 41759383)) (node (lf 8470687271) (lf 58533908) (lf 8470687271) (lf 8470687271)) (node (lf 56994457) (lf 6697972791801898) (lf 56994457) (lf 56994457)) (lf 214297)) (node (node (lf 25812090008) (lf 24192247836) (lf 25812090008) (lf 25812090008)) (node (lf 50690741) (lf 8174200038640648) (lf 50690741) (lf 50690741)) (lf 124611) (lf 214345)))) (node (node (node (node (lf 99979) (lf 221527) (lf 99979) (lf 99979)) (node (lf 30781297317) (lf 6415121812836382) (lf 30781297317) (lf 30781297317)) (node (lf 25954180767) (lf 8316999112361992) (lf 25954180767) (lf 25954180767)) (lf 62245541)) (node (node (lf 11278859) (lf 26894700572) (lf 11278859) (lf 11278859)) (node (lf 8199099941) (lf 13767005999148) (lf 8199099941) (lf 8199099941)) (node (lf 61709003) (lf 16789066016788) (lf 61709003) (lf 61709003)) (lf 12886153764588590)) (node (node (lf 19499129481) (lf 27431583820) (lf 19499129481) (lf 19499129481)) (node (lf 63794867) (lf 17068233125952) (lf 63794867) (lf 63794867)) (node (lf 32940337813) (lf 23933772836) (lf 32940337813) (lf 32940337813)) (lf 128755)) (node (node (lf 21649239689) (lf 6766964731039768) (lf 21649239689) (lf 21649239689)) (node (lf 8739122713) (lf 22301929510) (lf 8739122713) (lf 8739122713)) (node (lf 114331) (lf 32798468156) (lf 114331) (lf 114331)) (lf 208165))) (node (node (node (lf 39129733) (lf 207209) (lf 39129733) (lf 39129733)) (node (lf 23532490375) (lf 13215378997278) (lf 23532490375) (lf 23532490375)) (node (lf 50691232) (lf 22048425996) (lf 50691232) (lf 50691232)) (lf 8671741968485542)) (node (node (lf 10346570253) (lf 13770111881256) (lf 10346570253) (lf 10346570253)) (node (lf 31855040141) (lf 13217526480942) (lf 31855040141) (lf 31855040141)) (node (lf 27567950477) (lf 31714236436) (lf 27567950477) (lf 27567950477)) (lf 32302643)) (node (node (lf 7400970914441363) (lf 11839088900112) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 15719494197) (lf 17070112174158) (lf 15719494197) (lf 15719494197)) (node (lf 6165082517612825622) (lf 16789594468388) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 33342017)) (node (node (lf 41760395) (lf 7472301445513240) (lf 41760395) (lf 41760395)) (node (lf 50166427) (lf 64077428) (lf 50166427) (lf 50166427)) (node (lf 47645) (lf 16380765699128) (lf 47645) (lf 47645)) (lf 214325))) (node (node (node (lf 43848327) (lf 212349) (lf 43848327) (lf 43848327)) (node (lf 14103629349) (lf 11979770584104) (lf 14103629349) (lf 14103629349)) (node (lf 28642216581) (lf 25538100236) (lf 28642216581) (lf 28642216581)) (lf 65393321)) (node (node (lf 6316368399) (lf 13426113413166) (lf 6316368399) (lf 6316368399)) (node (lf 14910510607) (lf 14042957649972) (lf 14910510607) (lf 14910510607)) (node (lf 11759152057324558) (lf 16239850215460) (lf 11759152057324558) (lf 11759152057324558)) (lf 32947153589)) (node (node (lf 14588969297028) (lf 6415394811697168) (lf 14588969297028) (lf 14588969297028)) (node (lf 25414683285) (lf 16795909023756) (lf 25414683285) (lf 25414683285)) (node (lf 111193) (lf 6697972254930982) (lf 111193) (lf 111193)) (lf 206089)) (node (node (lf 21650812559) (lf 11979749609500) (lf 21650812559) (lf 21650812559)) (node (lf 17205419922586) (lf 19899885576) (lf 17205419922586) (lf 17205419922586)) (lf 118501) (lf 213313))) (node (node (node (lf 20573393543) (lf 26210270224) (lf 20573393543) (lf 20573393543)) (node (lf 31182900360) (lf 14041354901544) (lf 31182900360) (lf 31182900360)) (node (lf 11547632701049924) (lf 42015758) (lf 11547632701049924) (lf 11547632701049924)) (lf 61707947)) (node (node (lf 23529856647) (lf 26220216374) (lf 23529856647) (lf 23529856647)) (node (lf 13080233331854) (lf 17066889363510) (lf 13080233331854) (lf 13080233331854)) (node (lf 105105) (lf 64045172) (lf 105105) (lf 105105)) (lf 64874167)) (node (node (lf 48049811) (lf 8739762410133520) (lf 48049811) (lf 48049811)) (node (lf 5588619561848556566) (lf 108192) (lf 5588619561848556566) (lf 5588619561848556566)) (node (lf 47699) (lf 26353371186) (lf 47699) (lf 47699)) (lf 212253)) (node (node (lf 18979) (lf 14594320924700) (lf 18979) (lf 18979)) (node (lf 25819441324) (lf 23926432776) (lf 25819441324) (lf 25819441324)) (lf 28627557) (lf 212301))))) (node (node (node (node (node (lf 69253) (lf 213327) (lf 69253) (lf 69253)) (node (lf 85667) (lf 27405621276) (lf 85667) (lf 85667)) (node (lf 17062723103) (lf 31711090696) (lf 17062723103) (lf 17062723103)) (lf 28625477)) (node (node (lf 22722978441) (lf 13770107686936) (lf 22722978441) (lf 22722978441)) (node (lf 10492233063875594) (lf 22581657640) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 31325523593) (lf 37253134) (lf 31325523593) (lf 31325523593)) (lf 12814616116631596)) (node (node (lf 7259957204161670) (lf 25795002403) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 91699) (lf 13769698218048) (lf 91699) (lf 91699)) (node (lf 109267) (lf 31717382200) (lf 109267) (lf 109267)) (lf 16271069753)) (node (node (lf 78361) (lf 17061789089808) (lf 78361) (lf 78361)) (node (lf 13081309170838) (lf 15347303339044) (lf 13081309170838) (lf 13081309170838)) (node (lf 42571) (lf 49839160) (lf 42571) (lf 42571)) (lf 210207))) (node (node (node (lf 3412485) (lf 211297) (lf 3412485) (lf 3412485)) (node (lf 6345029317903492) (lf 6415396690745374) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 13219822918814) (lf 19900934156) (lf 13219822918814) (lf 13219822918814)) (lf 29151847)) (node (node (lf 44898955) (lf 51167260) (lf 44898955) (lf 44898955)) (node (lf 14641550861) (lf 14591639726124) (lf 14641550861) (lf 14641550861)) (node (lf 8247326714725514) (lf 6907426805663764) (lf 8247326714725514) (lf 8247326714725514)) (lf 62770895)) (node (node (lf 42279567) (lf 28496937044) (lf 42279567) (lf 42279567)) (node (lf 7664330277) (lf 26876624968) (lf 7664330277) (lf 7664330277)) (node (lf 7755433910044820) (lf 31181557796) (lf 7755433910044820) (lf 7755433910044820)) (lf 55869)) (node (node (lf 11015690987656) (lf 11840184145944) (lf 11015690987656) (lf 11015690987656)) (node (lf 8739121689) (lf 114232) (lf 8739121689) (lf 8739121689)) (node (lf 128667) (lf 31726819396) (lf 128667) (lf 128667)) (lf 208167))) (node (node (node (lf 51714693) (lf 209261) (lf 51714693) (lf 51714693)) (node (lf 31052357287) (lf 14589760677918) (lf 31052357287) (lf 31052357287)) (node (lf 102083) (lf 8385169370662924) (lf 102083) (lf 102083)) (lf 6489412817325690920)) (node (node (lf 27560057483) (lf 13424502269996) (lf 27560057483) (lf 27560057483)) (node (lf 12942525941900) (lf 17065815621678) (lf 12942525941900) (lf 12942525941900)) (node (lf 58038925) (lf 6908388878345236) (lf 58038925) (lf 58038925)) (lf 64874163)) (node (node (lf 11422415381) (lf 19360397328) (lf 11422415381) (lf 11422415381)) (node (lf 15719492133) (lf 29979878972) (lf 15719492133) (lf 15719492133)) (node (lf 111255) (lf 43544614) (lf 111255) (lf 111255)) (lf 197891)) (node (node (lf 9996488740972556) (lf 14039207417880) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 49632923) (lf 29980392504) (lf 49632923) (lf 49632923)) (lf 48719) (lf 219447))) (node (node (node (lf 43855495) (lf 221565) (lf 43855495) (lf 43855495)) (node (lf 14107824677) (lf 12529526402088) (lf 14107824677) (lf 14107824677)) (node (lf 8036632797480068) (lf 32785885196) (lf 8036632797480068) (lf 8036632797480068)) (lf 29153899)) (node (node (lf 4866635141830415366) (lf 26218134574) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 10633247847107598) (lf 14592721332276) (lf 10633247847107598) (lf 10633247847107598)) (node (lf 54367887) (lf 12941583743014) (lf 54367887) (lf 54367887)) (lf 17075377129684)) (node (node (lf 77335) (lf 6415532250651664) (lf 77335) (lf 77335)) (node (lf 16792832795812) (lf 29967806478) (lf 16792832795812) (lf 16792832795812)) (node (lf 25473609) (lf 44593194) (lf 25473609) (lf 25473609)) (lf 215313)) (node (node (lf 7824008820894862) (lf 23110637596) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 17070637) (lf 16789062871048) (lf 17070637) (lf 17070637)) (lf 120551) (lf 198981)))) (node (node (node (node (lf 99973) (lf 211285) (lf 99973) (lf 99973)) (node (lf 7125357093) (lf 27681922076) (lf 7125357093) (lf 7125357093)) (node (lf 17062190623) (lf 13074970472456) (lf 17062190623) (lf 17062190623)) (lf 26511909)) (node (node (lf 7047339141565572) (lf 26212367384) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 45438603) (lf 11980307455020) (lf 45438603) (lf 45438603)) (node (lf 31325522569) (lf 11703824700436) (lf 31325522569) (lf 31325522569)) (lf 62245581)) (node (node (lf 74257) (lf 25812597824) (lf 74257) (lf 74257)) (node (lf 5516420680164066322) (lf 14182007217216) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 109141) (lf 15968193531964) (lf 109141) (lf 109141)) (lf 17144231350488)) (node (node (lf 9857674860046344) (lf 13214557419544) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 16930540702870) (lf 29973573668) (lf 16930540702870) (lf 16930540702870)) (node (lf 6237280849675981850) (lf 62446648) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 218399))) (node (node (node (lf 5511685) (lf 220075) (lf 5511685) (lf 5511685)) (node (lf 8034429470852228) (lf 11978428406814) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 17071673) (lf 8313701114325004) (lf 17071673) (lf 17071673)) (lf 64869095)) (node (node (lf 53302923) (lf 13770109259806) (lf 53302923) (lf 53302923)) (node (lf 14645746189) (lf 17065548771372) (lf 14645746189) (lf 14645746189)) (node (lf 11688645605233732) (lf 8315214016566292) (lf 11688645605233732) (lf 11688645605233732)) (lf 62773993)) (node (node (lf 42279561) (lf 33079331) (lf 42279561) (lf 42279561)) (node (lf 8201201173) (lf 17069842153548) (lf 8201201173) (lf 8201201173)) (node (lf 45639) (lf 12254093272100) (lf 45639) (lf 45639)) (lf 33349183)) (node (node (lf 14864921996424) (lf 7049264343574552) (lf 14864921996424) (lf 14864921996424)) (node (lf 8739115545) (lf 55412804) (lf 8739115545) (lf 8739115545)) (node (lf 49757) (lf 32811051116) (lf 49757) (lf 49757)) (lf 203051))) (node (node (node (lf 6907426824589445) (lf 200053) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 8104935923207842) (lf 17063669723166) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 5840188786643076100) (lf 11426238319628) (lf 5840188786643076100) (lf 5840188786643076100)) (lf 61198025)) (node (node (lf 11839114384516) (lf 23128227884) (lf 11839114384516) (lf 11839114384516)) (node (lf 16243074877580) (lf 12531129150516) (lf 16243074877580) (lf 16243074877580)) (node (lf 31863442061) (lf 16787446984724) (lf 31863442061) (lf 31863442061)) (lf 30729813)) (node (node (lf 28628560531) (lf 7188488930737168) (lf 28628560531) (lf 28628560531)) (node (lf 5552520258378024980) (lf 15343538936844) (lf 5552520258378024980) (lf 5552520258378024980)) (node (lf 114375) (lf 31718955046) (lf 114375) (lf 114375)) (lf 206083)) (node (node (lf 5119330265992800268) (lf 14588963235864) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 65896115) (lf 16385215880254) (lf 65896115) (lf 65896115)) (lf 114335) (lf 208185))) (node (node (node (lf 9804456457) (lf 217471) (lf 9804456457) (lf 9804456457)) (node (lf 22726658697) (lf 8738940997632040) (lf 22726658697) (lf 22726658697)) (node (lf 60658375) (lf 8597237677450252) (lf 60658375) (lf 60658375)) (lf 65919723)) (node (node (lf 23526186631) (lf 14594748753972) (lf 23526186631) (lf 23526186631)) (node (lf 25681548943) (lf 7050093003833398) (lf 25681548943) (lf 25681548943)) (node (lf 32132402831) (lf 81976) (lf 32132402831) (lf 32132402831)) (lf 17075373451444)) (node (node (lf 14433815) (lf 12388866222096) (lf 14433815) (lf 14433815)) (node (lf 93751) (lf 28361959444) (lf 93751) (lf 93751)) (node (lf 31765017) (lf 31183130666) (lf 31765017) (lf 31765017)) (lf 205077)) (node (node (lf 25946308241) (lf 23386938396) (lf 25946308241) (lf 25946308241)) (node (lf 16017949) (lf 8174062599686152) (lf 16017949) (lf 16017949)) (lf 124651) (lf 206149)))) (node (node (node (node (lf 99975) (lf 218453) (lf 99975) (lf 99975)) (node (lf 5263726380768838660) (lf 33079324) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 50691743) (lf 8175711867140104) (lf 50691743) (lf 50691743)) (lf 61196965)) (node (node (lf 7048439728771716) (lf 26218093596) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 61691531) (lf 12530063273004) (lf 61691531) (lf 61691531)) (node (lf 104011) (lf 13490531108884) (lf 104011) (lf 104011)) (lf 122479)) (node (node (lf 36511685644) (lf 26894712904) (lf 36511685644) (lf 36511685644)) (node (lf 47539859) (lf 14594331945024) (lf 47539859) (lf 47539859)) (node (lf 6128983214411523092) (lf 8174203796737060) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 33484820696)) (node (node (lf 9857679021582344) (lf 10878111464472) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 7664855577) (lf 43558438) (lf 7664855577) (lf 7664855577)) (node (lf 113307) (lf 31187849276) (lf 113307) (lf 113307)) (lf 202021))) (node (node (node (lf 18098693) (lf 199017) (lf 18098693) (lf 18098693)) (node (lf 5299825134215644166) (lf 12528184224798) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 25953925280) (lf 12940773193740) (lf 25953925280) (lf 25953925280)) (lf 62770855)) (node (node (lf 3896777221) (lf 21918972958) (lf 3896777221) (lf 3896777221)) (node (lf 31855040165) (lf 12530323844142) (lf 31855040165) (lf 31855040165)) (node (lf 62233291) (lf 25540197396) (lf 62233291) (lf 62233291)) (lf 62511336)) (node (node (lf 39660179) (lf 33337179256) (lf 39660179) (lf 39660179)) (node (lf 15717393941) (lf 14596210993230) (lf 15717393941) (lf 15717393941)) (node (lf 60999) (lf 13078728568868) (lf 60999) (lf 60999)) (lf 65089)) (node (node (lf 7616019) (lf 6767926803721240) (lf 7616019) (lf 7616019)) (node (lf 5624718865319612440) (lf 61980268) (lf 5624718865319612440) (lf 5624718865319612440)) (node (lf 24422941) (lf 8597929972496434) (lf 24422941) (lf 24422941)) (lf 216367))) (node (node (node (lf 10231303) (lf 215971) (lf 10231303) (lf 10231303)) (node (lf 86569) (lf 6767379195386920) (lf 86569) (lf 86569)) (node (lf 30791799493) (lf 23927481356) (lf 30791799493) (lf 30791799493)) (lf 61196969)) (node (node (lf 14041895736452) (lf 26217610284) (lf 14041895736452) (lf 14041895736452)) (node (lf 14910510631) (lf 13768079740980) (lf 14910510631) (lf 14910510631)) (node (lf 14918915655) (lf 12254120535076) (lf 14918915655) (lf 14918915655)) (lf 6705586425683814452)) (node (node (lf 28635902613) (lf 8737288508952592) (lf 28635902613) (lf 28635902613)) (node (lf 24340417173) (lf 58529804) (lf 24340417173) (lf 24340417173)) (node (lf 102039) (lf 15965226037286) (lf 102039) (lf 102039)) (lf 198921)) (node (node (lf 10069198377858070) (lf 13765120637980) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 13081980261530) (lf 19094576136) (lf 13081980261530) (lf 13081980261530)) (lf 54887) (lf 208191))) (node (node (node (lf 4758337232222555140) (lf 14044983498768) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 22726396040) (lf 13766476992552) (lf 22726396040) (lf 22726396040)) (node (lf 8106588688450694) (lf 16786373242892) (lf 8106588688450694) (lf 8106588688450694)) (lf 62772939)) (node (node (lf 23529856651) (lf 26219707444) (lf 23529856651) (lf 23529856651)) (node (lf 32128196263) (lf 14180672904246) (lf 32128196263) (lf 32128196263)) (node (lf 106185) (lf 60899432) (lf 106185) (lf 106185)) (lf 65400563)) (node (node (lf 40185479) (lf 8738937776406544) (lf 40185479) (lf 40185479)) (node (lf 8470160935) (lf 16247765915668) (lf 8470160935) (lf 8470160935)) (node (lf 65385161) (lf 8386822664648746) (lf 65385161) (lf 65385161)) (lf 218393)) (node (node (lf 25812090000) (lf 13218583964700) (lf 25812090000) (lf 25812090000)) (node (lf 50690733) (lf 22852686856) (lf 50690733) (lf 50690733)) (lf 124579) (lf 216393)))) (node (node (node (node (lf 83603) (lf 210267) (lf 83603) (lf 83603)) (node (lf 24337795717) (lf 7189178004557854) (lf 24337795717) (lf 24337795717)) (node (lf 50163375) (lf 19095624716) (lf 50163375) (lf 50163375)) (lf 64342725)) (node (node (lf 11279883) (lf 27431573532) (lf 11279883) (lf 11279883)) (node (lf 6051088909) (lf 13767013863468) (lf 6051088909) (lf 6051088909)) (node (lf 53843595) (lf 22050523156) (lf 53843595) (lf 53843595)) (lf 12886153764576302)) (node (node (lf 21647138445) (lf 27431599180) (lf 21647138445) (lf 21647138445)) (node (lf 63792787) (lf 8739907365280840) (lf 63792787) (lf 63792787)) (node (lf 29718055573) (lf 43020324) (lf 29718055573) (lf 29718055573)) (lf 128747)) (node (node (lf 21649238665) (lf 11565298372632) (lf 21649238665) (lf 21649238665)) (node (lf 7664849433) (lf 55399466) (lf 7664849433) (lf 7664849433)) (node (lf 108235) (lf 26356516926) (lf 108235) (lf 108235)) (lf 197927))) (node (node (node (lf 43324037) (lf 209257) (lf 43324037) (lf 43324037)) (node (lf 31050257063) (lf 13765134815262) (lf 31050257063) (lf 31050257063)) (node (lf 50690208) (lf 6274107029604364) (lf 50690208) (lf 50690208)) (lf 119401)) (node (node (lf 10346576397) (lf 22591356968) (lf 10346576397) (lf 10346576397)) (node (lf 25412586125) (lf 14179591298094) (lf 25412586125) (lf 25412586125)) (node (lf 31863445133) (lf 31982672916) (lf 31863445133) (lf 31863445133)) (lf 64875251)) (node (node (lf 76309) (lf 11976528377872) (lf 76309) (lf 76309)) (node (lf 7664323093) (lf 17070915895380) (lf 7664323093) (lf 7664323093)) (node (lf 111315) (lf 8175715625236516) (lf 111315) (lf 111315)) (lf 62049)) (node (node (lf 81563) (lf 13214565826584) (lf 81563) (lf 81563)) (node (lf 65896125) (lf 29977243698) (lf 65896125) (lf 65896125)) (node (lf 58043085) (lf 16799258171448) (lf 58043085) (lf 58043085)) (lf 219445))) (node (node (node (lf 52236935) (lf 213919) (lf 52236935) (lf 52236935)) (node (lf 7661178377) (lf 12392079583272) (lf 7661178377) (lf 7661178377)) (node (lf 8036632798268098) (lf 26343409676) (lf 8036632798268098) (lf 8036632798268098)) (lf 61182633)) (node (node (lf 10611335695) (lf 13770113454126) (lf 10611335695) (lf 10611335695)) (node (lf 14914706983) (lf 14042965514292) (lf 14914706983) (lf 14914706983)) (node (lf 11759152057322510) (lf 16789606033444) (lf 11759152057322510) (lf 11759152057322510)) (lf 33484557013)) (node (node (lf 14592728181394) (lf 7048713514014736) (lf 14592728181394) (lf 14592728181394)) (node (lf 32932981413) (lf 16797519636492) (lf 32932981413) (lf 32932981413)) (node (lf 25473621) (lf 8175715893671974) (lf 25473621) (lf 25473621)) (lf 206093)) (node (node (lf 25677872783) (lf 12529507520540) (lf 25677872783) (lf 25677872783)) (node (lf 17205148865690) (lf 42012680) (lf 17205148865690) (lf 17205148865690)) (lf 120549) (lf 215361))) (node (node (node (lf 22722974343) (lf 26212317208) (lf 22722974343) (lf 22722974343)) (node (lf 31182899336) (lf 14178785991720) (lf 31182899336) (lf 31182899336)) (node (lf 11547632701049864) (lf 13078212672526) (lf 11547632701049864) (lf 11547632701049864)) (lf 8812479994762410)) (node (node (lf 27824823943) (lf 24470420534) (lf 27824823943) (lf 27824823943)) (node (lf 16380782793894) (lf 24460705846) (lf 16380782793894) (lf 16380782793894)) (node (lf 103057) (lf 23932727346) (lf 103057) (lf 103057)) (lf 64868023)) (node (node (lf 41758343) (lf 14038133676048) (lf 41758343) (lf 41758343)) (node (lf 25683650215) (lf 114336) (lf 25683650215) (lf 25683650215)) (node (lf 47691) (lf 31185227826) (lf 47691) (lf 47691)) (lf 215325)) (node (node (lf 20003) (lf 25795002396) (lf 20003) (lf 20003)) (node (lf 97855) (lf 35680264) (lf 97855) (lf 97855)) (lf 30724709) (lf 216397))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x750cb960b483ad73bc40a7504feb42b8fe93c7cf1e73b88653c2cfca3c25daf1cd9dad786cefe3ba8319785cdf638b4a2b2828a29784c1760e65e0f2db9e0b0a19cd1781c0e208d5e033be8fb977fd976630838a6cb4f6f4268f6e1735dfb4028ec577dcaf63895df338b8c622ad5ccb0a39cc977bc28e0e55deb3c58f8a1bd4e9f002904a3a75de73088bf5778c2d20c85ddf09f83956e5cb962069b95776cb962049b95775c1766255dd33be8ec940bd05e40b4edb3f28ed9773ceea3b3500b4349009738c076067432f1049ce10c6c32e2998319772c8167665dc73e18fb52c0cb1a2c08395770ceea3ef5dbf2d88b8a24c9db63b18ed2434909a402905a26d8a5e2e85dbb2998a621bd4a4b2838a4976dc17608b4f3f2838f3d76cc8d623f5daf200886576aca8e2ac8e25769cdf23268e1d768c1e20fd5d5b2b29d59767c2ea2e783d60f0835e0d581d27675baf6a684d66eb5d9f0a69d71766c4661bd50df4379d974268f6d764c2860e55d8f2de82827529d160c85d8b2e783020df83d11c4caae2aa87151c3c70e2ac8711761c2f22ba8355760cb2a2cb87b575fca0a3688a2d42ecb9e42e5d7b275821175dc1126f25d7304080fa0115d6f282889a2895d6b01d81a53e1d0d23e15d672359037434903629e5d6343790174269015757c0de0ca5d5b0a18321755cda27345d532858b51753cdf63895d4b0a087de0e55d47037831d750cc2e1145d3b2e79d3974fcace2e85d3b20b9ba13c8cfca3c85d373c586f23e2d0ae3e25d334158eeb42b8ee974bcdaa7345cfb37c8dee2fd4f0f73e8f0d74ac0860ad803206b5c172839c15749c5ba6cd4a532838b7e2945d232838a51292c8aa2925d1f2838a49746c396745cefa3b95d130da82d272d83ad04bd0e20c8412b04a800e04b5d0f36d8dc22fd5d0b0a19ccb2829cc9741c6221eb5d0318887b573fcaf60d55cfb434904d73dcb9e20d83020f15cf32bd9cc10dec37a07483c1734caca2829cd13e4cfca3e45cef4178fc573acdf6739caee32d8e2d738cce614c5cdf37d8302736c6221c55cd720b8875529c52a2fd50bb21083026e8502342f90b93f9d02242f8fe5409d0ae40954a35288e6a5295cd328b8322733d02242f8ee5732ca2e731d02642b8efe0e55cc30bc835572fca0e36f8cea2fd4efb42f8ef972ec36a6e69cb70e59cb33c390d23bd5caf0ba9ba172ac94a2d45ca73719ca32b98e25727cad62e8442b01c84293cfcb7e22a8a4d3abc0ee3cf90b23ab5c9b31d8c722ad5c972ff8e063214e331038c7638c5c932f98bce02e84a1723c08606b5c8b1468bf53bbd05e3bb5c87053819d3d6cc663d65c8330c8d2906cce1232141ab06a801206c5c732bd8359702cc6e33c9c0a12a4f5b03184a92eaccd616e813e1424ba702b85aa0fe8baa11b8ba62eb842671c9c7d2eac3fa3cf8f4242c90b63c98f5a1098baa71f40c308180c22ad4fa74248fa571fc13e16a850971ecaee3308e2971dc88225688a571ccf563c95c6f00382053f7d04a3f75c6b70d8f25719c97e2688b51718c276717c0860ad5c5b3178bf5715c88228888a1306c3fa306868e1095c530258a460b15c4f3458bf538cc0d21294cef0258ced388ce222a28e31712c3860e08045711cf5e3a59bf13a3ce8e0025c4317580c614c8bce12a5c3f42a9089233c88a26788cd3dcc8823058a22229499710280921ae845d25dc99625d8b513bcd0b23dc4eab3aa8ef1428c88a2334fcf0348ab53a6cfda42490a13a4c26635d84063f38fda3a48e9a3dc8ede428861e36b87460a45c3b102808a15f844d423c0c61284ea73a9908d70dd0b23cf5c3304e895a6fd850d6ffc40a0268c461164f472549bfd3a5ce963d149df22380ca2778c6a23b5c2f3379c2b3388b51125cbf601184962fd804637f83061c75c271028c42361845e0058641708cd863744fa33d090b63d645070e2813a15187e61418f563e85c1f222809a31188c5706c88a0268c462325c172b98a553d5d0b23d55c136fc9c0f3cf8e9241b8c85702c02214c5c072a3871d3afd04a3af5c0342a8fd56ffd0823435bfb102809a31184553cbd08a42a8f2d6fdcd0e3d590b2420561725696156fcc40202b85aa11b42174348f0d084c2120088215604c0aa314846d601d7ee60185b66045bef5fb97e216998055ebd8065eb85b25fb5beb31b8cda3564fef4268fed6f9d7625d78ab533dccf614c5be31ef9bdf38f8e3a2fd5bdb6ea83d26f5c37a0114cef2228a4630f88cd33accee33a8b516f4c9422d48cea2785bcf2bc83596f2caf20d75bc74148c9742f9021324cc962e98c916f0c37a0585bbf40990ae3bf5bbb3be90be4145bb725189e16ecc5161815baf5f897fe1309809438cf0e4348ee12d3caf60d747b33c7905e438436333e8b510d3c3622a3834d1ebc7b22d387ad6eac2f60dd83d16e9c5f212a5b9b2e5836a6e65ba30df83c56e7caaa2a2811624a5b9b2019b970b783ad6e4c14a0548b516e3c2761905b8b0fe8429) (ReplayFast.packedGroup 6 0x7dd945654b82862dba0023668e4a3889f3632e8efe5288eea1cf9d59800c36a0a18b6e28b909a40787c60859e5779588717b0ddda4278f123929ec17ffcf064215ffb18e86223765ff7004811d3f8c17605a889e002cfe20024ff3022819d255c9563fc5ff3055804541ac15641a5fef20988717fad5261cb952d7f9c2022785fe320d87ea0df9d8a188870e1eb87b6175815633d5fdf33c85da14c5fdb1cb9cd17f5c7ea7ea5fd320c88717f3c72e0c85fcb05385317f1cf863b85f737dc90517f0d3ce39a93d17efd55e5569fbb3999555557ce7e39a955d7edc1c60ea5fb339a934d7ebc0e208c5f972079f957eac82a21c5fa72d58ba17e8c2164138b897e7ccb23885f9b2049f9706e83b57e4ca8e2a288267365f8f022845d7e2c47613c5f8711e84ed7e0c47613e5ed706f9ed626e5f7f3308e2d7dec1be0ea5f770b682d24ae83de51353477dd93462b5954d7ddcaca2af93497dccc967ae5f6f0369bd17dacfe23ce5f6730d88c57d8c36a6e55f5f0da83ad794c8ee2ad496b2899e5225a5f5b3bd82164029edb7b683a97d5c2160ec5f532f48dd17d3cc3e22f5f4b24f89a57d1cd823745f43051819d7cfc2f20d75f3b0de90b17cdc36a0e55f3303f82ee71c5f2f37b8d957cac08e2305f272bd9f1e7c8cab20d55ccb2359cc97c7caf67c6ccba38b5f170f49f1307b81fa011461f031861d7c3cf0e2e85f0b043834d7c1c10e0d75f0318e8d957bfca862ab83597beccb22fd5ef731190a17bcc1166f35eef2ac835d7bad0164165ee70ba835d7b7dede28b5ee328a9edf32590522e85edb29c89b57b5cb160ea5ed302e84f17b3dd3272f5ecb02388c57b1c1460695ec33258a2d7afccba3885d3f74f8a2d7aecb6a0a28daa28b5eb7020811d377cdde3e75eb32599eaf3ff8f017aac0b20475ea73718e257a8d0163c6507f41f9d0d7a7dc7624a5e9b021819d7a5dcce0c65d132129d1118acdfa18a8d957a4c37e0f45e8f01e811d7a2c0320ad4fe72f48dcd240c9023f98a257a1ce8e3c95e8323589b579fcc8640e907179ec93a2d442fb0c182f979dc2d20da83a979cdd6226c5e533ff902923ecb6622688fa28a5e4b0bd804578fc37e0f044271099e3b3ce8ddf40f8c85375cdde2f08dd5772cb1626d5d4b30a88c574fdcce0c75d1311d871d742c09a311845d732c93226c5cbf2d89e6571fc6221c35c772aa8e2d710cdc63885c3337d84a9702c4761c35bdb25b8b516f4c73e7925ba701e8082293581302f8ab522dc8b674750d30248a550bec2fa011495f25789b24028ff542fcdb272f50b72e39e5142ccaea78e50af3039c3142acb6e732509f2e59d11426cb6e7424e931958e91141c40214150972e79bd9424cdea77250872de9d4941fcb9a6f446931a49e3d2e2cb8a74f442b307842941ac41271050670ff9c7d417cc0e71d504b1049c093f2c4c660443b32e583b1187c40e6e94407101861d186c4061864617101861511bc3fe11b450b1008509143c40214345131008511227c88222748a322088a1229c88222944270fe842526dcb8e26d4a2f2828a2d289ca0a2894a332828a310eacb960ea43b72e583b5398cb9239849c32e389c126fcb8e26f49b32e389b126ecb8e26e442f0fe842d108c3fa1084f833f28f813b5d05e3b54f074178f053e5d0aa3e5503b42d9039411d0b64274fd342d8fd13cad0b63ca504342d90853ffd09a3ff4ed34268ed13d4d0ae3d44f7b42b8f793a8d0be3a84ffb42f8ff93ddd0be3dd4ff34348ff13eccfb2425503f3ec907d3f8cfb23f8493741289353b0d04a3b04ebb4128eb93e6d0923e64edf4248edd2edd0b22ed4e8f42c8e8d2edd0662ed503b41a8bb52c7d0462c74ff340f8b1d3a8d0422c74a7b40e8a7924dcff224d400b3a8800979bcc5211cc3fe11c5e6b0b783af2e583ad799cad62e8cb8a2e84a4b2b88b7e2925e632bd9e1572bcb9e72b4f7301b8f713d6c40e3d64bab1008ba9423c40e4235c271ac9c2533dc41233d5bb72e69bb5117c40a117445b102845922fc88a22f48cb22288c9365ca16365427b2868279114c40a11444571028455113c40a11344a710384a512ac40e12a44a310384a1127c40e127449b1038499296ca0e2964a4f2838a4d295ca0e295494f224894d230c88a23048c722288c523bc88e23b45331048531278cb9a278464310586416e3c4166e35e5f0bc8b4d0f3cb9e0f343c32e783c16e8cb9e6e843c72e783c50f2cb9e0f25d8b2109d896eacb9e6ea5e5b31f8e210f4cb9e0f45e571ff9d41237c8de2ad5e530ea8b1626d5e4f00982c1792c2da727cad62e2832a74c9c9d791c0760465e433178cc578fc6861a59a6978ec3560d7829e75c437b2e78379243c90e2ad5e3721083021c55c3f1cf82da734577728897753f5cd0e70f8fd5789cdaa7895e334329003417900178bd02e43255373668e2154cd53654c5e2b0bc835954dce6a54d48fb3f988f9074c1d20768045789cb7a1f79cc9788dd1a0c65e1f14a8d29)) (q (ReplayFast.packedGroup 6 0x86961b716885c616f96ca854973501ac7f201a447302a847186cc92604861632e68b9e051a16186bcb9a2e780b208661ab35a8929858c23a85861a33138c895a7c0ae170a1a52e9cb9e85f884d01ae1ae868969e14d86462e68b9e5ab97565d6a1aa164974201a8f2670d8f562e98d625dc8baa5b2814608680c6028973616ba1a52e9e1b25dc85ee17d97362e996c986cc5a23358baa14296ca00185ea869973586bcb3a2cd87fe1eea1ab5ab857a306d76e3939755108e19613c406b0fe8a9e2a88aa62a0842a1088c1a6f9806a5de899e33b96e9869cc5611b61a35a79715865cb9a33c8c6e356617b2e68cf23168d595a7e19615a96fe10c8b9a2e7a17a53f9442145969e52d617b865856a5bf8432145a17a2e68b9e39a950252e969f071969e0938211867c36a2d88391865e1965ab619b0d683e9865c58615fa18f863a1932ce8b361ef618f5db97561ac8e565de618b4139fa585fcb3a2cda17d861ce2e3898c9a7435fa72af9fa5860cd4a33f617f18887bd85ecb9e85dd44639a944185cce6a53f616f4ac8e6a4aa616b322a16740f8f4d858c0b2082615f2e7825a0f9615b31b908d855c06210861532e68b9e05580c6086579f2078d365e76147851974d853caf638b614b19d867e6a061475d984ce5c55b635d6974216d97716d1db466b985b66d8614313497fd84fcaee2bd812584ec156175853184dc0566e261333cb8d0d84bc0626e248c770788c602084fd84ac91670761271798531661e126661868a6976127197865a651603720e83de80d61230809d89847cd8619060ab01d823a82a611b19f865268e491f2478c2a02088c925acac225a43532ba81020aa8351845d8b6690855a6cc4cb332c8e296abc08230a891e2315a7315a808a06b5a2f15ba0bd5fac4662059aa95f7d7ea69c9a2e12f97dd5fadaae12c84ca5fa5aaf60884b66ab6113006803606760d383484d212e97e1834e0d25f45c6f71b81a17f2ccf27f2610f6cb98c21549a4d842c07a049610700480320ae610300380260ae60ff12e9a4183ec33e04660f76919b421559b2583ccc3a1155edf2af9edd83bceda4184eab2af8ea983ac17608d60e73108451838db927a660df3b98efa0e360db6ee8399835d0323e086a1834c4c668960cf6b29b021509a39832c0320b160c76e49bd606759938319992699868665059931a0867e66460c76da99861a59a5d830d8ae14f9a3982fcc3a11460bb02182c5187cb7605f839d0e8cc6e187438f0e38b060e849bb26e8aff2bf8ba182dc1fe82cc1f201160af023a0ab05181a1829c14e068400b00288a1828c9d635b609f0248a59826c0920268a4d2c3c7e20e649b32c389b1825cd86824cc3237440977478096748608f2df8a59822c37e0f960873748c3e293409702582b5820c516164607f39995d581ec00e068607772684a979cc17608a4f3f2b88f3d0f2c8160f25bd7021808e29343cb34d88d624c9e7239841d381481d2077e0520f383ca0bf9bd5075c1d607780457f3c08a7f36073051820d81bce6a576606b7b39d59819d03e3ce5cd70f79cd5818cd56278605f20b837e1ed605b0df83c9815ca8e2ab8929814c3760bd83c5813ce6a4ea5cd3399942d3f8c282734416f05b8fe1812cc8a03ba0473ae9079810c076068603f24c89b9808c28a808603b14587ad734cb6e7345e4b0bf9e4980dc1e20f260330a18aca0da812d80bc83a07883cd80ac83a0f35d672e39d65782cb6e0b69e09809c36a7505d570a29d5525acb662268969808cb6a734412f0b7812e79a502f28b902e1a64da7633853e6b94da33698da2572601f807a0226b4855262a602314e853e62d601f690987a1519a35806c53a1509b31805db3a63385466b95e4f0039e4d804c092803cc42117600b0b4812e75060070379c9d3e4cf9229e49232d98a2d242c9222428ab5317cc623178ab57f8cb5628b5fcf30e9fcd7f6cf9240c5fcf161845d7f0c1e60f05fbb0b6832128ac89a28a5f7759f9f733999681755cb6a7555d2f15e832d557c82a14587b9468c5222fd502f40b8f7d0b5c2d646855171cb9d8d468d1a2553534f0a09fcd468ce6a554519b206881e5454eab3c39fa50b2c0da0c642bf0b280160af4e9f03584fd0b5dfc254c934e0b58e6a4d242d70b5955e7ee42d738d934674b8df67398e6a54e91a246682862db88267b095227899eba36a87de0da836e0dc903240994523e08eaa3c290c20f783020e88e5a4b1871605b80de183831e0c6869e0b587523048e9e3cd9b897b0c8268005d2f0a18b6e39a952a7559d2e5485d570b68daa7f65d2f1fa9fd65469ec2514955720b88714d3d34e7f095325559d2e557955974bd3465568df6739953e2db882674b83e67f88b8a7dc952574bc3de51588720da87ea7899525555dfc274b82862db955e54a95560b687467555ec30a18b6e0da88127b05d2f54c9fc24d19f760f9952e0a18b6e0b6882e74ba0031fa88717facc6612a5d2f7fa9d2e5495f7708783de) (ReplayFast.packedGroup 6 0x4b092922358ace21f833e49e86ca2d8836a2e8904e41582163fa9b9623f92ba31f84f27e286fe46692b607183b1860caa27c79fbd7a9caa22a082d67a99fbd5dbcd5e5d6976e8519d2e21c61475d5971614e974174bc14e20a9d2d740cd7a5e48d5e533a1467f48c196fac00e00881a55dbd7565c585565db4d5f2e78d5e0fb96fd357c06a04d9532357975a09696fd233c08e30d88cd55fcd523528bf5357d57e5bf8d5e7409be9357c6ae8648aa22cd86ae1b18d9655f84421028b3a2e787b63578ce6860803a1498bf6874848621361831ab8b362ce87b65bf957e01a8ce614c85d27408d6a13e557f01a957e115809201f9bea5bf557f30e8c42357544f0038012086544b06f957d466c06a2e7944e512951e5bb9199513c06a86096ee513618301a881e20496ee54b544f2e794565128816513617f2a98a827c1617b0539d2d85cc5ee13e615733f8bf53f2c3fe3f2615302e811983cc08a83c574730b96b702284555a9d7465a985425ad574714f855a5d1570f5a8970e15397295e7cc66127575b5ab9716154975504dd6fe04d975a80c88522a88aa62e78a820fa9d025e7550b39e950980cce86871579f5e783595d6c1362148b9e80c83ea5d6a1525338d7a5e4883e306615301a8aa62a086ba6d8835980ccaa22a08e2e3e95d032e783ee04383e96d8cc2e6d85beb2a98b9e2a0a1996d8c4ea5e8c07e1154c1b1398c195d6d75a217974d5e7c6c23898fa55e6cc6e12957977f484a55e4d74e5c584ca5a6543350a8e6a50c5783174887158ccb362cca1812e1ce6a58c4137877975501ac7f204d8b3a2cd85161ef806a1ac8b855b5c73e80c56cf4888e6a48656c75c5969a13497655a5cc66129556b02e80b2180406b2cd87f22ce813614587be18c841685f806a12ba1461648d7a3088c66129802e7134fa73a08e8639b968935ed74e5c584b25cd4c1b31980ba12941371fc81352e9cc6e127442312b96ce5b184ce13296d63e9969504dc1365d541b3031849904dc06a04d81b210897362e9969a12f974d2e9cb9e2e681365b28212091887d108c4ae2e68b9e5b282124238c665d9974e135969a09196fd06cd56a2e9975a2e6842221696da06c8d7a5d041b301a8c1a86d81b25dc4ba701a8ba6147a15286b8c1a5cd969a12d971555ac1365b2555f4bc92eb39a92e91eec80e206956904dc1365578b3a2cd87b916cd75a16c97415dfce865c8ce6e56456ef2ce8b3674056db55d8e6a55e413704d8ba6557cc1a55756d301e81215a3cc6687354cf5c594ce5d3413704d955f5d3971601a94cf12c84ca12ba1465cd8fa65a6543b02e84a1185c0ba12641375d58c1a04d8852191943a16186165d097725ab86c616e85065ba543b8638c1b15b8c193e9c0ba3afcc661284d5f357979a3919795357ce4e39297a12e1c6165d541b32e1859285ea19606c4b872e68d5e6fa81b35c5976612e973504dd7563938d625db406b01a87f25d5406b04d895606c81362a88a8201a86c638987e73af8e6a399950901ac06a0e287e639296f11f9c06a0e281b21fc86b22ce8b3639396ee15b87bd06ccb862e68b9e06c821209396fd06cc7f201a8166163859e33981362e185361918b9a06c87e63e9977285e8d5a5c58c4a8558f3a40f97663018e663214fa714d816616781b21f98fa639a94b53e9cb9a34da1711f9cb9a2e7944654081c652e41b35b1a1563ce903e35a96d635896da06c96cd04dc1361fc806a059853619184321f9859d06ccc0631381b13ccc0a603b47e75c5a1563cc8fa65d591ba21487e62e7838a5bf96ea0cf825e0f951bb35a84fd3cdcf3651188125334f37207881650e4ebf5438e7e54447b31ec8e6135ec5a66d89bea5cd4b871fc81362cd8b3a55749574f28e6a4f146173929779108ce4e5db426b1fc887104dc1361fc806a059a1ca163879609a975a5d588565d3426b09aa1be04da1ca1fc806a059859e1638956108879618549571fc806a059a1ca163859e09aa1be04d91ba5bf8ce61058b9e87683ea04384ee13f8c2231986322fd46171859771108cd5e108461786d975909ae1ca1fc806a0598516163413704da1be04da1ca1fc806a059859e1638ce6104826a18596362558e6658c49572e6961e58d921a1b39d0e32984f211f848631b9576875979d185c13639a87f28728b5e185861b39f9639185c6ca1b3827e3668dc67b7962d09ac1362e7818751e8e6a51d41835008e6a4ff41371fc8b3a2cd813687587b504dc18287287f201a81662a88aa61c5871a04d85d216341831fc9782218977d04dc7f22e986de5bfa1ca01a85361918b862a88aa61b286ce1c6827e854a1da087a1de5c8968e5b4806285581363c98f363bc8ebe1868616061818235e826a2548b760e58cee3bd89565e461df218974d876cb9e0fb61d72ce8b362e7884e14587bd874cb3a2cd8aa22a98b9e1ed871a21361cf128802e2fd61cb10ca1c386fa1c2871ce6e54361c33a1a1bf5388e6a5366153175a15186ec0aa))) (q (q (ReplayFast.packedGroup 6 0x77e9db509cc2720ad4a772838a163764a6b7c39f351d0cde61d09d9926bca6a26b8ea1270c3b60ec8a7229d8b162c689c27588e618c2d04e8c2639b23d889d667c56e88a5997665999e1a39945767dd9e0dd9d7133eccfa14c61d30f8a1d18e5c28642751470bc8df6451639339a95e58e3c726219638b3a18e6a58b638739a8e86583630b0ed83b2299a3097b5d00a0859ed526ecf1a26e901629789bd8d1ce868d148b736f8ae622d5fe32af9fe18c9c3828c94a272af8a257c0cdfa7c04a2b2b08a2903dc23a03d60c7283a0c52c0cb7a2c043cb37a83c9545c2da54549032b0890174fcaca74f50af10090ad8e0c7528634aff2b381be2bf637f1aca37b3618dd971dca8671d618b772a1893dbc1ba1198f6e3c64aff2358afd8ddccaa38a63730a29edd8dbccb638850b706f8ace2e288d64138afe40290b58dacc423766367166a24a163636337c8e2d8d7cc2e8d6c092117635711f84f98d4cc32376634f32e84fd8d2ca1a28586418d1ce6a58e54d71cf909152bd4ae07194d54a4d29213f633f036a33d8d0cae62945bd30399bd18cfc73e0ca633b32a8e21772d00a08581be0ed83b229c9dc98cdc4321b26333551843253e62a710c81168a9632f34289658cac33e13e632718da1d9880c4168804b573b78fd9289cb56289632303583598c7c48e17f48bb22e8a4d8c6c47e13c63173f490717b5c1be7b58a7226f631303782312bfcf1a08590164138afe26d630f2d68ba1754cbf66f79d518c2cb062e85edb24c81be7b66307037822926ecf1a085901641389b98c0c8120da9e698bfc7c624d5eef2a29eed8bec28628b62f76e481ad748dd222968ae270762f330d90a18bbd4da39c94e18bac27602482c58b9c55a67c62e33ec8f4d8b7c092113462f0a6862d80ec62280e62db111858d215c8566785a176799a15416c41610487ad3fbcfee41662d717fa2d3181a2cf03184a5766c2de2049d998b2cc3630c9d1d77ac2de2049dda1199de98b1c0860ae62c362c854e6b3462b36e86298afc0b2011462f0e0862d8aecb7605f839980ec83e80e62b7031820580ec7f280e409f22c9ba66f5a09a0274ac72da8ac58accbf6344893a14a8cfd7d5df563ed49d32748ab58abc69a3de8efd7d6c1be24c9f5a0e662ab14585958a9ccbe13f62a330d88bd8a7c2f27bc61f333e894d3f2c47687c480f11d84ed201c80e20195fd3abcfca02a8ead74dc80e202959104bc2d204b9e6a1979d358a6cbca2fb8dd18a5c0e60ca6293022a2257d4cbba7d4468b6dd868a69e59876619a6a6d98666665628f2f18bea374628b12a88e231b89e18a1cc6e13e628372684a53d6c4ee3d684fd89fcbd6128627b57f8812564627702c820589cc91624484fe89bc09a7bd48c323088be707808230a84fd773ddce08c626b0248459899c09288a626310c86d9897c146081625b126849e0339c99895c40a104858d894c432163624f6c2865e6bc5d7f10c859d752c9127524ac72b19d7d892cc3a11662472a28a8e1c562432ef8bde374623b02c8119683e23a683623f2ef8bde373623b64d83165f262372a08b5188cc47617e622f361a20588acc3a11762273108459888c4b61a8621f14585fd7b4ded213f621b55f8609885c4461675c072a29c057b4ded20476213342817a259620f06d89e1882c0ba04862073108dd1880c40a1b261ff06e83b187eca8a2a392b587dc00e00482057a8c93206f83aa7a889b587cc83e71f61ef515954a06f92c987ada528069ae1879c88e2848ab5878c18a064804518bc62e87660d76969b5e1509ae5248e0d624861df6338a2261361db0b982797c8ca8a7c85147105840e1c651436ca9b3a288996903dc0b201d812103cd1424518045000c0f200080f5875dd6280f61d30bc9f05873c1f66ed61cb211a059871c8466e8614b0c0884a0f34a2b2d98a29850c40e873568f103968d808cdaa8085e132dd9e114d3c2da4d348fb2b088f91eec81e1ee60fb01ea0f980bc4ce8505edf2d59edd7e6c6868525f370b79f9924dcb627cd4887221893569cc14e69c5ebb0f7a02d417caca7ae442b0fe8429019c066417504b17690497b8cabe2d59ee186fc2ea86f60131b1a01186fc3da74e495f24c895d86dc6da1b28d863735d730f582ea0d7837a75c61af24c9e81679d9e621599dd866c7f621f50ef05f90ed865d992667864e65560d383497dd815e0566f2619332e84f9863c0da727618306e983d85fc7a22d46127193a0db6b385426c65efb2d5a0da7e95ea72b98a4d740caf6284888e37d82f22ad4eab3aa83ad5dbc43213f52c32bb9f7d4afdbde1ed4b033be90222c08e594aecd2e31f8d6d4adc47620f871d4a4cca67be509b2b2909949ec15633ca125466cb9e466821e357887e0f9806a740976e86094a1466c13601a976e4669ea621f8d5d466c06a740976e5288d5e46692c60f8a17d466c06a5db8d5e2a98a82466835e0f88e6a4b2519b01a9d025db94a23578b9a2e780d6045810e4af92ca) (ReplayFast.packedGroup 6 0x5ef4c8b12b8c894a2cc0e85a4e9b14d99aa61a98fa01f9289322cc0e3224c83674854a6784bb301b8c0e7008e9a3f78bb241e8c81703ce0e303805a135a4ee342889d700c06e71544070998405504cfd250455b72dfa09d504c05a23d88a28e68a1e25482c600c9c8d4a2c23a7d04e933a48f722548256938504715099d13f6c0220674f5f14d8c427e3a4da61a4edf3149c0d332c0827d94c172f78dd92ffe16632345138908d290a5c29605c817a50442974be817e4a2405f939a4e214d99d261a854614f99e266a8c3a26599220178d2a33699f693c99fa0a59c1e6fe809a7bd88f232f84ae88a8a1e67b86461a98bfe31399da6778c8a35d8e0e41c904636b429714d8546678853e66a8c3a26599220178d2a93c99fa33699f63328bce67a8a22144930605c817a3dc8fda3b7829656d8686677429719186a60a58266676451367e99ea305853e66a8546678853630e89966488a22017813a2958a8e2b88ae6144a22a1a999da6778e923dc817a05f8e0a4a245133058c3a2659922288807e5ef85121a9843e67699de3318e9267b88f6715451301f97be3058c3a265992282f87fa12b9d3a93d85123d78e96700a1ba71599c223d84e267b64f7004800e16885ba08198f993ccbde1afa0e6937a24237684ae026807e3808cba28799ea5ef99ee30088f6228a4ef8c58c9193acbde34a4a3726586be9378dda8ee8a3682664e714d81a9938c53693681aa61a64df1afa00d936d9f215399d12d3c10e2d350977c49095935dbfa2955f7f0bc92b5542d50a5445e9f2bb9e9d7dacaee37d9f7d307cc1e2289f6a10a64d367099aa12d97bd933dce656b64cb60496d192ce4b228a609f026a09d852c1e285264c70fd83ee0ba9e91318ca0e2b98ab61c78e2e3188cba4235e4b7928ab526fc8d626f501340390123258f8a930ddba28b64bf24ca21192ece6a3a195a992dce6a47a64b3407900a73241d307881d26f59ba609862fb2dba2f9786c282786838d92bcdc68d064ab2119e91929c02206864a32db82860e461038409e8d927cd36398649b0859f5d0f1c37e0ba83d60f164970ba83d678f64932bd9d9d923c1060d6602b0ba83da80a648b06e881e0ec64870359c717d6c36a05d9f592c3c1722c3648305c823587fc10e0d6480b202a1fd3f1c1e28724ed73b58fc591fc2e673f5e570da9e5582bc98682b5b6f3109b6d91ec416103870d8e6cc028e6506770d8f566fc8bae4195c0f703846d758c93275889b591dd31639a930d91cce6a4a3646f37d8af67988e26309a379364e34a6e38d922d45bcb0459bc90a6c2e60a69cfd91ace6a515646737d9ca1918c2220c7645f05281a1916c15a08364572dca211604c2ee604644f91399a9914c54e68d644f674853e61a601b33a89ca2535cdf2109cdd7bacdf67294afb0b6934e0a087ca3b88ee640d8efa2c48afa0e559977328ace2d69ee91a4da428069ad11a2d9961a486891a3c68e697466319886596d9db6619586826985b6769a866a6d9644b2099b8d240c89a2405def2db9ded911caf67df40530148bfe23d8a22228a3163236443015847271a9b8970acc323768bf62909c2990fcc12156a12d71fcdf61c552bf2099cda0bc9c7e37d86227e487ea753887638b8dc28228c664af643b73c9e5e01e82c590dcdf620982f21c58af67539e623099ff990ccbba3199d9b3768e294c2c72a76653074c18e6a4c2642f1f8a2b990acde677a5eeb7ba8ba1909de7a2fd5cdb37d9cd9908c0d212843230b687460c84f1f1c98f1e79a641f3478bf5768cc223885a17063819a0115a030c099e70f19da20f4485768599e62159a01906c82a14c5c477119065905c5d6319908d855ca122858b3e2d0a155232cc2a2324e9b2889c563a68dad38cce3212980ce2ad641378f884d903d9f663e85c2670640b008801204864075258e6652664034e98e664e863ff39fa04d3d9ce7e39993113d3c0220048119101c6e610140073d38f6611b80061425fbb1ce9fb98fec2de0ed5d5f2b69d5d7b6cb5a7995e9702ca0712d5c28a7a5905d0f0d00a085836a7b641db0bb83d607683c10a4c2922d588a58fdc6b66e363f33098e1637463ef25089e18fac02600c820d8d9c0128d963e70f888798d9c1568d963e339a949d8f7c3e28f563db102840e13b56c7896849e31996c58f5c7ee21f63d383b822d8eac4fe13c80ba12a4ef38ea99a9101dc363bc84722ec84058f3c07e8f2cc2e11663af1199a8d89adf0a043899613b61172868a0e0b15b7720d88796dbc6c689a5b6b40c8f0a0e35a83845a3ad699ca6629c88fd027cae2027465b1969a666db86726da465b1969a821939b75196c64a1969a798f1c1e276263c32da87d28e560872ba8b7e8218a518efc9ee8ef45cf11985cd8efce6a54f63bb3769ea637463b702e84de04963b3651866e69e61178ec98c6154a1158ecc55615698b58ebda5261e855e84563ab67b84ce67763a77269e518e8cdea1bd639f55f8d6d77ec2824275d63)) (q (ReplayFast.packedGroup 6 0x5d89ea5514e9f39a8e92515952e0b791aa46b8b5e22595321a69fbe2bd9df63889da62aa8dee32a8cb62fd953e2b38e9e7c883e22e893d24b2904e0da928a42d8216547954a0ea957e250a20d3a7ce6a7ef8e2232d953e2b38e925158b5e225953209f8e9e4f48ba24148efa24d94a71f19fa93a7ce6a7ef8e2232d953e2b3952e3a49456547928a4f44e93225953286f869922adf1e7af8cba37ca0128ea469b22a88967ef869a39a9fb25498b5e3a48df673a953e3a794a20399ca655493d22b582867b78d9a39294a691a82d224d934b745831d3a7cdf654c8cba7e48e2d3a4d53254b82da4f48e921cf94a27af8cba3668dc60b5955221f82861af8e9e74f4e934f4952e0b68e925289ebe3668dc678395513a4d52e54c934a0b59fd63a4534b3718e2232d9bd254f4e9354b951e11984ae5c297c25c199ca039a25a2bb953d1a6c8aa7ec889654c9fbe1a694a263e934a607952e4f487522b58c0a515882e6768e924b2581f1d486462b5953237d93d20a08c0a60794562e788360c08c62762534b46a91ae7ec869a52887522b595324d28df673a883221e82d62838ae67288e2e36c8dbe3268bf655f93d2302852a51585fe2e78302848848a794534b1d48ad654b93d230294563a499fa4d258fb39a88a9535c2da535581f0b599e91a6debe32e8e6a3669fb22b5953246b91aa4f487de0a0981e0d9836a515882e21e82d62b98dbe38b8ab237d8df27a4952e6f78eba1cb869a609cf763b9581f7899516554952e2b99e154d2c83a21e48ab4d2889654c9fbe4f388aa3889ebe32d94a254e80e62b6981e5488752302945220b99da04a97fd607d34a7ef955a22a8e2232d953a2b69ebe52880e64f3889654c981e514836a6098ee20859b9654a9f9275358270b4831e0ca82861cf954e9199529607c8aa225953220b934a7ef9ebe5288896529952a1cf8e2232d953a0399532676812a6098e4a1fa9819529d53237d883672898f922ac89654c9fbe22a8dc60b593471fa887d22acd9a4f38b7a556934a469919e2259fbe54887de0a093462b98db236f88aa51482d20da909e0e587fe206881e3bd952a546821637d957e0ea8e2e06d8c9a41ad4a618148ab4f388aa5484f7f20d887122acb9e7ef889636693462b98a0e54c882e22a8df673a83027628ab61c78c62034a1228e948ab2259532556882e67692c60df8b9e7ef8d9a4d18dbe36c8ae6283934a0a087de469919e54a82da1cb981e2ac8df23859e922fd9bde70094a21a68f7e3c18eee0e3831a7578176035953a55088aa7a7469b1a8869a106860e13c906a1f05c031cb82da036831a3b88ee63e18f76535869a546860e14a87c1607d34a54a872e0b692c67ef9ce638b953a3268cba75780de04a8e323b9981e5f98f761bb86994d1c7de4d293460b5954e42a9d560da952a42e945167ec3de4b259eb0af99295f0d7c218599c9676c3de21e59d30f8887d3cbcf2e10a58fb0b58879504cb5a29a528b2d8836a7c39dd9429c05a8e650930f89f0541eca4e37182b5411cae638b4fdf27e8d293dccac228b4f5f0ea904e2998ba13d2c8123834f336a4991216a9ad13b0c5ee2e94ebb2b5934d3a6c2da8cf4e932d782da8634e0f2de87de77e4daf12781b21268bd600381dd35dd0925464c8f0da9e25240cb662404c8b0369e21320df5621943277338325311cb6e8e54c0b0da82d27634bff0daa0092ecc0de7739d5d225ce8639b955903bdd327ee40a702988f603ba04632446a71de877e71941cb16a80ae6fc81ca0d1cec23d24003411800266a42932619d49099cc2a7b2404b31484c27044003012800267a4053022a4de1ae8bb1000cc82674854e14d8c460268996117a4de1a9986a67799fa64899da3028d760268536311845e1919bfa12b89867529c1e7bda12a01799ee23c8a1e5ef821e3838dae0c580023ae90a5012d04666a804a67b805232099d2153986a14d8c2e265805a303808a7e3a4de19186a6677992267e99da0c58a220998d0a0a4405301280525ef85366d899ed014d04666a404b3208896674854e411853601288f223d805266a809280486ba61a97be09581aa067898e008803204782c60d19d1d2ecc1aa067898e00c82c60ad889f2ba9d1d014d92241199aa01288f63208c0e674854e34080523d799fa61a97be6779c3a0958e0e12b84de93899c22548c523dc8fde41e8c85014cc821af99fa6778c821a98a2201b804a23d8c0e674854e340986a5ef8e92676404b32099d2153904614d804a66a986a0229c3a93786461ae99fa64899de3838bb1012cc826749046014804a01684ae303854e14d99aa5efa4de1378e9a67e99c26778e0e3148bfe6fc405332099d2153904614d805231499aa61a99c202284de93799de5ef9c0e67e405312b8c8230399d2153904614d889e66a986a3a6808a5efa4de67799fa3838052323992241c86ba504489f12b928a30399d26fc8c8a41c907a3f48eba227895212b904666a99c201784de0878f32) (ReplayFast.packedGroup 6 0x6b55ab7339a139560c1be5605aa78f48ba1350e0ee8c44d3f34f8bae3504e833a0a3465a25a1b2b7875a3024e833a08e7e58d59fb39f92694bfc17e05c92fd67ad8ee38498f163ec25a06a581f05e8b727e99efa4148b163fea2115f2cd2271357c302486ba11354b3310a37d4d4c87221f82460ef85de89d43272b0832628a53334d4933203794b14d4c0da03893515a4d7ca39197cd551ccba5db55435509546564555362598b212c9879552c72e0a09929551ce66563554339a8e7e565553f39a91cd54ec4ee7fa84fd2d3c2ea2d3552f12c9b1554acdfa18e8715548c2ae295551f0aba4ad546c2ea0f5a1c5529cff625954a30baa1c5515dc6a84d54530c08df674453d31d3828a77848771fa88754c2cdf67c652cb2b69d451a6cb7224c83c205d9f5a3fd86994b1e09a8035293103840a13c519f2db9d9142fc1c26434fcf0ef82113aacfce8e94d772269a19225c73a782469b3938965197c36a42643b70da817637a9f620b7881a3c48f163be8f8a8679e1219786761bc43af37b9df50d8c3621f040d31a69fbe22595320eb80d20ed952a0bc8df6209871d0edc69a0eb889654c8d764f383da514836a0f892c62de83b652880d27ef8af65568c3e38d8b92469919e37a9f622068f123c58f1a3c88f8a76590e63988eaa54890be1198d3206e85ca34d87ea5cb9a923a88e4e39281426a79aa21439d0e3d88d1222181aa77550bf0eb889654c955a0ed8d761a693ce0f6945237a881a7d88f163e28eaa5489fd65464eab528872a4c2951a20a9b0d35dc3b652880d20eb889654c869a7ef8af635d8eaa77d9d4e37b9f227bb952a6d890be5489b8e1ca92926ad9a2a19a9aa542fc8964d195313aac89654c8eaa1fa889621f95313aac3ae7ef869a3aa9cf254a889654c9cfe35d834e6d882e60ed94a20349522847872a65990be4a4c46654691ab20a887942fda2a1999aa53aadfbe35d8e1636683ae5568cb654e8caa0ed94a2034869a2bd8c3e469919e225953209fa01221f887a35e87c61b087fe5488a76209952a1ca8eaa4b190be0d797fe0b382e60bb91aa46b954e36c8a420aa8bf60119bde1de9ca946bcb6a3dc51ab1ca901e40c8f863e0a2228e850bf32a8a763858cb62bd83366048ab627c88ed3aacd7a08780e293297fd3a7cd868fd4e932ca8cfd35dc69a7ef889654ca14e7c8827e3888d9a0eb9e6254a8dee3788aa22a583b65288af65568c3e38d91a6467887e21e86c21ff95221ca8e9236f8c325538d6e2da8d2e39890d64368c963e28a2e299882a35d4e931b08dda2909bde1de90be70a8d6d0edc0d27ef869a7af8cba3a484f28049f25034c89654c9fbe1a680d27c78df63a483b67c94e930eb955a469919e7ef8cba7af869a2bd8c3e22595327c78dee2ac90924b18df654a8d9a3788e364f383da2de94522069f623c48f2240890e63988d2e35b8d0230c8e5a2fd87de344952255088d2371817654e896a55340d37ef869a2bd8c3e22595323aa8e9e3a48cb60344e930bc835e50e842320c8879034c3ae54e889654c869a7ef8af63a78df60bc8eaa32a94a230f91a646783e20f692c651480e20348e9212840d3528800e12280c602e80d2115951a06e84225a48ab53a7ceaa7ef869a2bd83ae5568c3e225953254a849e1298c1a0bb80c63a74eab7ef869a2bd83ae5568c3e22595328539e622ac952a12784a603180ba3a7e02a0d694524f3827e2de836a7d88f123be94a60e54e933598d6a32a8af630f82f237d9d4e20c848a1c5887236186aa2fd8a766f78782181963233f89ce8e94aff06f8afe772a30930fcdf23268e2d29ac83250e48ab1afa0e50edc87a20a88a90ebc89654c869a7ef8af639a8b5e46b91aa3a494560eb9f1e7af8cba2ac8df637c8dee54b83b635b8c322fd8d1242492ca234953e2b38b8a29a951e5f093d1234cab26e7811633b9bcd0edce6a3a494567ef869a0eb9f1e37d952e0b78dee37c8cba7af91aa46b8b5e0ed8bbe30f8c424a49b9e8ea810e54f8d564b290b655243b734b8e6a46b91aa0eb9fbe1a69f1e37c8dee3a4945637d952e0b78bf655f8d46547954a20481c626e83b50ebce6a3a494562d7889654c869a7ef8af652883ae7989d4e31f8d9a2344a630f888ff2098879234dcea54f8ace37d82f22bd8ba241390560858fea29883e24f492ca0da80e26999db223f83aa55288d206d81ba2e68ab65478b3e8184a632b38df60bc8af673c9e5e09f80d67b79db223f955255288d22838b9a2ad43af5288e6a54b8e9e4f48a6209f8e6a3a494560da8d9a0b78b5e22595327ef869a7b795523718a4654987de24d8ef63be821641483ae2e887fe2b3887a54f833e32d9e9d298ce6a3a494560da82de7ef954654788127768f163e2928a3aa8a62554930a3719525551ce6a3a494560b78b5e22595325f0836a7e98ba25548a5e2b3953e3cfa3be55189fe5529ea24b257c3515836a0b7869a41390520858efa0eb83aa1ff9faa21e87c60f8839a4b2a1ee)))) (q (q (q (ReplayFast.packedGroup 6 0x170983d444da9e6d685c2645510f68f8e12693510752f8e6a530510319999fd43bd3e639a93e943ac56680450e766999c619399c9424c10e71c507b2bd83da7b94a7b0b180460bb90b1296c2f22ba909103bd9fa03b49c305c90ed26edd1e1b18a4d26bc6ae1ac8a5921bc88a00780420ada28e29543ab931a05906fd10243a40f30da83b103bc0ee49a80ee39b921a03c916a491914e06f91160ea8d36472882a80091e63978e0d0eac0ee06f911603c916a453836a38d8e6e486925a49187b247e882673a922e2b683aa07191ca7f591e64219e263bd9252402907a73292390eac2d20da83aa3c48efa421a00247941bf03b8e6e486925a222886e49495224538e3603c916a491801e00e802e26b8d36472882a7ea91aa1fb83e2469820a43c819e06f8172397984126bcaf6222801e2fa8bc600b87b247e8df62099d027539cea7c78b228ee9182116a3e65b497911ecc81a37a87b27d8486f03b8e6e486925a03c916a4918a1e90d91fa37a881a0b78a0a453836a71a8e362e39f623c48f223a890e624c8e6248e89ae27d8a7a2b0922d03cc0ee71580ee486882e42d80ee03c90f245391a605c801e00e819e86f911620b804280091e60ad828261340f303b92462f88bd603c921a0dfa1be20b83de73da036445926a47e91ca3568d362059b7a21b872e1fa91e503cce6e49a80ef49692462f88bd603c89c226e91062d68e6a44389fe48d8ace4448d5a03b912742e91230939d8903bcb5a27f92362b391122f5802e48084aa44883d62e8911e03b9155448cb5a27f92362b391124738ba2413900a86b81b69035113546a3c644792024559e6603bdeb203b510f488910b20b99d9441d23e0df92462f88bd639e920a80d8d5a4708d360df83de20ba03642e9a22470881647c49bb752924649680f2270912226e9ef543fc4ce5f449bb27f89ba443922526ecace26ea30e413905241582164028efa3faa1ae06d81c644490fe473912e4429f628f9882646d50ff20aa3e618190fe7ea85160da87c68ae9105444cbe22f1911220aa002181851634a8d6e31f8cba6e780e644991760da9085444c2d244b912a7d791b21ffa00126ecace48f89ba44491c1443d2362d689ba44391bd448c9fe4918d2e4489162665915d448c9fe44892262b38be22f5923e39e8d5a482911320aa3e68009c6a44f91124768ba241390520858efa44a512334b89fe4918be22f58b5a6659122356910f20aa3e6800910e4759e6641390520858efa44e912b0a0a2fe795512334b999627f920639b92353d7ce8644d49c303c924677389c239a917248f869a74449c349680f22709ef5395caee24a49c386f9246773912220b8b5e2b59e664148efa3fe8c962708f5e395a4be39a923d395d12a39590b64654e5724c8e5544ad12a42dc7ee21c4e5705d82868be8966395838d3d7ce6a49549c32d79e664158eea4148ffa20ba1be2b9924a80089c292f913e47c8eba47649c3222801e2fa80420ad86427a99d821fb912a4638eba46449bb0718d3620789ba27040f303c89fa77340f3491925a27e803a00b80f245e820a45691de71a83ee39a91563d78d2e2f5802e27d92362bf90b61ff82ce0b7920237d9c7e1c79f1e12886061e08871477d17a752515b45691aa7bd515b491917a456802e27e803a0828bd65b09d0212a98f62f88d5a640953e34d85be45c8afe27d9235456c1be456517b86f9ef5459c27e8c840f303c912339a911d03cd25a27d89fa00b91222b592462fa803a2f19c6a41e8ba241590623fa8eda03c90ba7379d8a0fd8dda06d820e2149452778822a7ea8e221fb8c7e0b59b9e05c913903cd24641e9d322b59c6a2e890563ba9052325904e2e3801e010803a00b82da45980f244e8a0a235903637a9155459cad63ae91660a191de39a9a79459c2da8cf92ca48a917a8be8cba54d512327e924671a907a27d8ad62e8904e085801e01082ba0f9802e04791220b49f7a42d836a44e5123457912245980de0a197b57c3cab27c75f071ff9f5d7bdce8639a92217acc28269e91ed7a8c2d20da9fb549bc82e800525b49b92593d7cb620da81be26e9ed63d75e5319087c149bce6a49b5d932d89d9167ece6667e515b070915975dc3d60ba9d75785c9322dda2ba05f9eb1440dde244042330708231782c4aa8645de303780da45e5c0f17c820d69ec88a09f82867039255664da7a664865619aa3b1775ce6a4725dcf39a90f9772dd124535d8f2b3928975fccb60485d4b39a91716b5dad66915d472a88e251a3c65a751868e6d95d47196867a6d95d3b7c39f5d74cce6a48059ff19f99fd744ce6a4555ccf2bd9f1e2ac909171acb5e2de914d715ce6e49a4b4f0f58b4d41ec88a00780422b98b7e41e9d1d713c36a70add1a7785c132b98df68795c0f2b98dc629555233719521700caea29347f71fd9d7d548caea5485a7b664a196194866669e5bcf13aa3cd6ddc3de6dd524b37d8b9e0c0a1e5491d24639a92496e7cace76c5ad762e853e) (ReplayFast.packedGroup 6 0x573412f37a881a04b9df9595d65a39a96558e8c5ea423552f54b9c1e26e62ef0aaa059748c7921e3815e2d4552f826952e8899d21276c0ca2a48b52276a4594fec08a8f2537b4de93fa4c754c738886894cece6e50b53374ce874e1c993354ced4c61cb93396c8d38239a937d6bce38a58a550b6599b2219bc66e6bc4e7739d9509537ccba1a24e8b8bb94dd39dce8a39d950d8e6cb2e1ef63971938656696607381ca0cd7c2c3e27c260c38309ac98dfe0d68dfa0cd81ce0da194a0718dfc6568366367003802206b604b02a8c528126347094887d8cfd84e5e9831662c40a701680a58cbdb2a62f85466b663231388c668b363138b085fd8c2c25a21f61eb03486931a4a1ea694854a68d61eb1a4855687a553f54f80d18bfdb0a62c855e6c662fb35b904a13c62f317888718b9e1f20345f070b4922640788720859f052e1cb662e162c335580ee55f62bf561881e5a04393809836a3c48efa92883920a095c93c3cf0e03c624f893a2be659624f893a2bf8af86761949af58afd96a19299618a3d7565ab85465d062377f3a23688a627300c801606b6073656a07264f59bf1a199bd89ae44e034623701f8261888c02600382c5884c002053a1f1077df1207760db8369a3d883c44e5f0a059000c00267c61f366aa2e661a61ef1cf97e9803c07e6d8a00e38861e765899821959965877c28e0a0939d871d84e1539979867e22a54d5fb74b19d1d5e2cdf676a871d5d3dfb6150c542156a451150d87a15098a95d2d78a5a8974e19397495e2d74e5c5864e1569789846c11633084fd651c2826514667846a19e65986666bc619f19f864e658611b68fa11a64f619700c8016067618f8ae9bba8c3617f7398129832c012832616b0539c8d859c33e856c07a0ad6073140a07184ec2f271f61371a5996583ccc2e26559471d4994583bcc427e360af1389ced827c07e1135ee32269ee181ce0da19fa063656854265e4fe72ee8fe552ec51603454ab0b48ad646d543739a94b93cdcf3650d94a9816c3e2040834d18cc63236560476c584ca69351cb4729f6180ace6a4f25f4b2df9f49802c3e2043a26a13b8c2e13e5fbf7ef9c717fac35a7efc34e0ba83ed7edda526b8853e6315fb33aa87197e6c53233e83862d45f177c59f9a6c1864e6965f9b1a0865668e5f9362b86566335f176c89a3e19a9af16e2c3022129f15675ca9633a9cf921dc82e21d59bb6ef8a29179c5e602c89d6092820f055820d3abcc061349b89131c4c616b804e3ab58730009872675853e66e5f6f2b98ab5160cc3a16089957d6c7523025f577d0800e81c4a673bd8a669264c8b0a087523225f1b2bd8c3d773db6e7735f032af9e257a2c4861c7537b0a382824de5dd70049e894fec28a4fe5d4f7759d4d7acca8e7759da930ae2ca35b8c2a3099d1d350cd427795e570058121779cb622e25de314d8d0d775cc2638b5dcf6ff8c428ee5d6f024a3c9170da921709b35752c58e74ee01e0345c6b16486920345c5b60084c66cb5c572bd9d4d703c83e7365baf3aa871d6e1c8467c55b7b0ef824e0fb4a9b2a58a9a1c5543752e881a50d5b6732686896d6c5760345a5f15b80d1284c4122858a126975a7b1e08715697cce67795a231fa8689159c56603459ff1fc9531671cc6e17b84a9669c4e650e59a31379439665c44a034595711180d1640c58203458f71f880d1619c4320344083020a2f13a0c256165468b3a086890a4c08e0a4585316580d1610c08684557b72838a1a01e86b60b156d301d8a1228681468af56c329fa23558ec5de3f3553f54f963a62a854a62d563b157854e6b4553f6319ae21519b3154de2c26c6552f7079b6e74754c330c8a75458c02e00e82053a0ce023998e81422c6621dc99912e1cac275b468b1a28b8658e49db2e68a922768b511a2ce6e3a046631a2908a7e6994a1a099a1196c6626d986591a3c02600c8205198c6621a3508b1a29f9a19c867a6554e973a590893e8c42a4589b85142ccd616ba1ba3e88509495c7a685f4dfb37e9c59492e1de62f524762c9a3e14f9acd473ddd647348a323d88a148ec14609089d60319c0d48dc1468d943232b7832148bcb7292f4c1f2d69f6d01cc07230750af15390ad48ac24282b52272b2a2f9481c07e8ed520335fa3f147cc58683c415f057a1f133ec15e33e48b72df88b5477c9f203b412f1cb812d125e47a125416f220816d476cb728cb48c389c88c142bccd242b51d71ae80920ad51cb72c9e1129acc661398a6a30651c337c8c6685351bf2ee8bd237c8ca64118dd946dcb6274e51b30da8b0d469c48e1c7519701d9f41464d36a0a193e9463ce3a7c051836a0859e034517b01d814e095819d45dc8aa93545f317ca159458cc126e248bb2df88b9457d15e6eb9a8e457d15e5ff84c66c5515f13084be602515b457915a68f84c2693515f6899a8e1339a99456c4ba54b513f1bb9a5d44ecce67204c172ef8c1544dd8566198656614512f304a13544aca9a2d4511762598ca)) (q (ReplayFast.packedGroup 6 0x56481c248c955a1fc991148cc17208b8ec63b2900a3be8b0e0e38b1609f9e827bc964d3b3c62e0ba8b9e0e9924e07e81ee0668e8612e4bdb18b837e0ba8af632e95f24a49b8512ec1b603b8af6425926257f9676556804605c95f20a9950e71c8736035810a01f80f65ac822659398828a08ece2b0989e3fa84ba76c47cb22589fa54681e60f187fe4718b4e2f68e6e48ca3ce1c987ca0a38b6e3a18daa54395921199f7276b52333a195d52f6c0ee0f582ea2bd9d9e73f8bda75d827e7b88e6a48c51c739b8e865984bdb03b8b4e2bd9d9e2f68be649891f6471917e4908d5a34da1e983ad5fe543846656458633979861808c0e283a59bb66e838d464ddaa6804897225a02239b91922db87d28f18aca9088e8637d95d636a874e40b860e78d60232258e6e8f182da1ce8e8680895d5225dcde908a3d239ba3c60a18aca2258d9a7af94931f48e865649492543642339ba3cd8f4ce6e2149a0276a8d9a737a3c6225a3cf3a195fd8f1ce864e963bf1ce87364d063a725c81a98cdc52216641e7079a4957f0e25a6a35f770ba8b9e2bd83d675c9f760dd9fc14f4d5d64f494998c1dfba1c650974c4926249a9d72526462721287161c7862612290958afc2ee03e835d7dfcdf67df61eb1cd9b1d703c2f27035fbb2ad9c9a9085fb3080924d464c28e4645f770ba8af637da45273ca43a75d8a1a09d9fb17dccfb63ee8f86325a4c14f4c36a2b287ca4f45cc77318a29780c48613c5dc31888df62bd82f21c69c7287f91c250e5d2737d82f28f45a030df8846679566f2198ed676d56472ee8cae8ea48fb23588f957dd8ba63285be62555f30a9a48d4f4d3d27459ded573c5320048455562d9127499ad1170c5c2644558701da40a068554f07085cd552c9722638b51541c59287a54a75d39851524dfba7709dad42ac36a77b8a6642a548f1cd8865509c27e921541377b9e028e34cb3743918e32c8bf5494c1c226f524f0baa4a921dce6e5a0469b2109a010edc7f28cd42cb2508cfd04bc2ca0ed924e04ba1be52443b7493836a04b88765958b7649495f6523930654195ce0ed94121a6942659b8efa4148b8a52955075959fd639a941357d958a1a6941259b8ace529c9ee591548f49495f60da83e221f887a1f187ee1ff80d279a9cb28ae525390da3cd493c12e86f8876595948e0da954a4c1924e57287de52995f24729681493e1be523836a493925252995f27dc967e2bd968230f9fd647295861f88e4e392954e59095061279dd31199aa259ada9e3459d0d590ccba10ca3a9552c12e21d96560f894a657c91aa5a0958638d89fe59083ca59a54a790d9f75508c82a8f9539f0bb835d4e6c2a68164ebb0f8a199350c7ee7ea43c3003a4a50e4c1762dd89320f094a504bc12e0b2cd42508412f04b939e4e642371d482c904bc876595823604b882e442930605d9eda41590623ba8eda0e495f63aea00257343938f39d8a73a81b68c1964504bc2362b588765958b760e4949257d836a4b2a3a604b95cd4b2e0021ff94a90e4e3c608dc876595839220b9682399967e442930605d823657c82da80095ca0a087de1cb838e3bf8eea4b2831a59080d60368cb654184fe89b9e9d08ddcea5909fee03782350e4c8765958b76523836a77493060f981767dc967e5a0839257ca3be47295ca1f895490e4d25249392be0e491aa8af5dd35239dd257ca3be572a0025a0882a38d95861ec8d3659a63bf383881a5a05dd3523836a21d9656209a00257288721f787ee0348d0a78596691edcb462d287b559ac9f259a554b86680d121dc95221d954a508a1be523836a7dc967e5a0a43657c881a38d8b7a79a87b23c48efa509958634d89ea59a554b254887677494224e6a3be52390ba57c926e0af954a57263bf5a093465728e0e8af881a10895f1774ddd2254887627d9641774c95221d939a5089dd2523882e0f79306037887208dc7c61fa87ee57280d20a0817208d5dd30e9a3bd08dc38e7748235916c83271f64532e79146740a4917efc1167ef641f0f9887d591ce6a591549339a949157dce6a57d55cf39a95cd21dc876350640f7e8a489066c20203b88461fc819a4169f11885cd12907419b1fc8d26066a2158f4e46e1c5487721da3895a1c9e203b487759588768f3a43686f8b6239a95f652482de5a1a1be524836a20a94268f98ef64c182167de89ea59b5687562a302085904e2e289f6591542720a9faa8f987c61fb93060e68172034487721d8d4339a942521de38a4e788768f48e6a5a190ba0f793067628df606d9ce635096458fdcd2635b63f32ee9ffa38863d321d939e8f1c826800a3c58f3ce6a5a163c739a9492573836a4219ecf3be905272f539f39a939d21dd6568e28e6a7b3926e21da3bf27e83e58ecdbde74386322fd5ecf4e795f650995ce7b38eb9596dcfa73948778e2a3b221d8e6a0af96598edc1720e363b38eca3895a1ce7e5a163b339a93468e9d39e57d949250995ce2b5836a545565b4e795f6509954a) (ReplayFast.packedGroup 6 0x3f08fca3a18e6e1f4836a57593a654382821d38b7a78880e62c24fcb2b99309383cfc23a1880639b95d638393a53f0ce863ee4fbf3419eea3ef41db37181d93efce860028d061f48fba3719ebe39b902d3eece6e5264fb70aa88b9076ddaa0764d0704d8d05165c44a1654ed77439ebd341c8522bece6e43448db1768d5922de3ea6ea48671079879002ce6e00244bb7ec80ee2b98df60ba88421c586361c78a0e2e78ab6762837e7ec9b8a2ec8eaa0429efd0bfcd3655341db37181d908bdaae38a400b1f48009076d51e0ab952271c9aae388400b04d81da08b8e8600240cb7268801002c2fe2b98a0e0df8b9e214926a49895fe37d830242e88427628ab60fd80ca78d871e18d863a7268802598800a7eea46636f9bde2768a427ef835a12e8ea9200ca0e22d8b7e6f7a42508bc1360768e8608b473b0709dbd08bcafa0bf931205d873a21981b600295922008fc23b4822d200c80276ba38e54395d601bcdc67af400b06d82ea4c48176499925e2dd82fe2b99fb259d89323ed9db67588eca2368efa3fe9e120e3896625883720db8d0601b8009219c73a0ba93120e988520ea924e1ff9592219964e27b93125648b761b7967649081c276d95d63b48fc28e34867498926a2b9886659d8fba543a0223b59dad3eecae67c79ebe30f8aaa37b8dbe2fd8d468fb48670708fb51ced31205d88520fd93a61ce82da21981b63ee9592200966d3eeda020808ab2739895228048674c48ae621483aa78f87fe2ac88663ee8fbe3be8eea0e39d5e0a0964e5758cb63718e1d3edc93205d9e82403901a3be8eda0e3916608a4afb3a18af92ecc29e0aa9f112bec2fe2b98a0e0df8b9e49a926259888b62df88b22be82ea7c78ab62ec80ca2e7837e283926a49888b62df88b22b982ea2ad89ea7398c3e23b4bb34c4950e54795d627a967621483aa49387fe564a38e0708fc227d8ed27eb964d2bed6624c488520fd93a61ce82da2be81b64e9966227d8bb25934afb27a967687290be56448b337c9cfa6f79e79121c8b229542ff21490d1076ce6e27e813621490d23a1837e2b98a0e2e7926a49887d244982fe0ba8b4e0f5951a0f181da83aa25a42a42ff3ed95d68f182821d396621f4926249a885290882fe5648802121950e83a949276b9dc676e44875758ae61218d9a2be8b0b27f964d2beccba0a08ada4d38ee23b9900a2c08d0235b8d2e27c9cca59d448732e95d68db8e1e5938de22b695162c28afa23584850bfcae607888466808ab20bf8fca76a8e2e7ac8db25a5a2193f2cae632e8e1e36c8dbe55f9bb21819e1e35b4fb72b99cde9088dc63f2a3c63a182da7afa3be737885254387d2464959283a880276b8fb63ef8f863ba9dba1bd832a37880e63878cb659350d38e2968142cd14674090b142ac37a0d499ce0118772425c29e8764fcb0ba83d60ab9cfd3b3dd0a43448af22b8a5517ec40e10485f932ccb6e7314a9b34980d11d7c0ee075416f1889d061c3a2462a68522726a14104dcfa639b875e05b813528cc77669e413704d8fca28c8cb23a187d25758daa5759d3642a4cb30bc8df60da9f7e20f87161838e861f495d6543828e36a9dee1d2a2ad120cd6a46041373f282f237d86221c681367409c0e28c8af621484827ee8b6e2148e8632c83ee5be4cb31f482f273687fe703836a5648cb203c8f123be9dde7704cb3071848727c9675120c2f237d86221c6862e4518af632e95f212084863b38e2a712804632c86c2370852e6f8507f73ea1853f2ca321f48fca3a1902f20195fe5439b9a0858fb65234fcb90887d22db885272e827e7c38ecf2bda1fe0fb9cfd2f6cdf237b97c928cce8652648bf7d3a33a22f475f05b8a3239b8e862db950e52693a61d7836a1f482862b29c2928cce8605b8e6e28c93d28f14a332f6949a74d8a312f6cfca526880628cd49a8f093a5234c17666e489732e89f623447cb8b088927f980ed1cdc17e4bd416f2258a1e05b9cde2109d2512ec10682c416f1f2889612e8e6e3a187d2575931249795fe05b9592493884607e873657595fe1c98af66c387d257595fe5438daa2878c3e1298a322b0964e32d9ce63888dee3768c424564a331c9828e2db902e1bb9a8d05bcdaa1c9828e2db88028e394123ee9f720db8efa3258b0211a838e28c91ae303816d1cdccba287924e7c79ebe37b8dda3108c3213c83a235b44bb2258e6e2878ece12e8e867ec8b8218b8af60e9966242595fe1f48736543959276b8fc23b4a02227b964d1cdd26249a862e0ba8af657ca0b62bd926a32e92620df9f1e30f9ebe71d8a9641f44bb3a180ee18b82ea2e783a62db95fe1f492324938bda07e81ee54384ba1cd87f26c252330ba83a648c92413b3c9ea2db8ece5ac8e8648cc1b618b82ea2bd8b9e0e9909657f959259d87d2200923206c950e1cd84666aa83be67252332bd8cba48c955a1fc843259084f25d49c995accece0ba83a62db8e86490c62e2bd909657f959259d87d2070924254387366435243))) (q (q (ReplayFast.packedGroup 6 0x627cc6e668581385c8871561ce6a5994c5b3168c2e331543313c8c6e8ea48db33c8c6e23651c762784fd1d8c4ae19186b21db87626bd83161b998021379a913d5c95a6ca4ea701fa1512eac2fa1c64a8725689126ca485f6cc9b362178d6e4ac8a8627a89fa78798322ea953e62d8cb632e97525d5887e21c963a6448222600807e6f3812a048834a0cf98123859e792eac9523268cb632e8cce5d1898621c853615a9b2a6c29ad23038d0e4208f562ea99128e89a92373cc563734a872179b3235b89126ca8a8662d895a7704a8721792b235b8cba32d808a60c887e21c825a280958606881466ed8a862aa8e2620b9b6e7bf83e53a2d1c650c4dcf2548cce5d1898614d856a6ca9ad230385ae34390823a98f560018baa12f991203d9801142c25a04cc08a69c81aa0689ad214d813214248a701688820ff90d26bd86e611c8f423f4903a2298d722878dcd39dce763a2446f315846d79ec7961b45e1f91c9285026c08a02689a53e8c1563e85e1302d811a0ce887d777e3865825dc71489cf9770d40e39a941576fd32239a932560cc1824cece864ce54335868e6a58452b350c8e7e73452af17488265e752ab4ab92b239c92a960ad7aa60c895a60a553f166953d3d9cf6691d5dbb08083f176dce2e2a18c7976cc12204a8af66045d770ef83f153bdcba6ab80de39a94ed72ed33e39a93414e8e04e4e849e71388d6d217c85e6909cba2799a92758c4b26c25cbb7589d7646049e775880ba72e918201d97525d5885e12b9c6a053841204681222bc89e603b80460b99c9a8a0943a17585d26789baa7f483ed72edd624609d764609cba7585daf6cb84ce6c25d63690885e60084ca6c2485f21798027588536460917a71a5d7709499e1758d182217980201d9b326cd8cce6909c6a05382560688f2f30489522618d0e3cb9b2972ec07675d5abf3138c566af485f217895246089866909b326cd9b2a3049d626cb88f672e5d6371a9182217897226397565d489526909b326cd8cce44b925683d8e5e4f28cba21c868944bcc1284c912d3e8c5d68ad485f35b91822178fa27575c6f1049bdd3e8c0aa0a49c6a14d9a426cd80563e88f2670d969e869991216f9b2671b99e1217c85e757d8fa678485f7589a9271a9d5e17488726c29b366c98e5e21794e1757cc661289d5e0039d778299c6971bc5de090814e0ef9c6d758c0d613b8cba3289c6a1459d4f7539d5f09699e1753dc6a053868a21c882681e84a974dcc428b05cb702e84e672d5cc731b8cf22758d5972ed0a68c5a1a13f5cfd642949132449c1d72dc076095a1b130dcc367b25c2b578957611994d9109cc061095c133258b856e6d61258a889a5824807201963620695e16abc0da6ab5b8b01da2396abc0de53a5aab505889a5025a7b4a3817a5055a072fe8edd672e06264f47b724ea41a1ed589f01d9ed15beca4270b56b3827844e024834d3b3e0e63b3844d3d4d4ce7ee44db3d484d95a1cbc293a52c72ba9d0a4b1889d5a0c64e62b566f09da0b9595dcb679d558306e958155fc77a1e18715534c0de03694d1556ca4204d554f1d4872e53240cb28380c9234c28623455171fb9fed524c1c286b51a737f91a5523cdfe7a242f70bd8376679541310e96454f4c10e13e53532baa259499d802088991134ec37e6e1446f11ba2e234e525f45981463fc84ed1cdc1721cd525306a8b7e831446b2949c1d0b8c46a0b886f52ddcb6e2dd9655490c28632c52338a78ea93efc7f25f28432147859112dc4b69104b3f2cf8fbd46ccdf675348a330088a145dd7c245d440719484051f2c88e1f2519715ca1693abc0563ab463338e8631459c23a465513b2ac9eb115dc57644e50d31aca22d3edcaea3ed4c6337d8c6142fcbd290c50ab05593513efcb26806440712f840528dcc4228d405315f805136bc40e36b41cb04f81c9144cc321444fa72de91b13cfcf3e1b08a493c7dbde55fa2b118ace3a18a4e0f726a311074c1e217e81d1341c29e8c94c831488cfd2c2cd3649448770ba9f39202cd4614882c9002c00a3e947d375796491f2cbc62fa87c91d3c05e03445973488595075c88e224968504ddbde0d88bf5002c00a04d81d63c78e861d388520fb88763ee83520da87d22de8b0a73c827e0e58ef6085880a3208e6e575950e1d299dd320df7e5c84b0b2b9930a2de836a1f48e6e57593a6322950d1d3ce867ba88750d4ce6e4c4422f2bd8dc60ab951e548834e7c8822d075c00a3418fbe2c28f1e39b874e0758e861f482f237d836a2b98a0e5759d365648fca543874a32081b607196762e69fba1c7871a1e587723cc41d71d39f7e3a18df640b82f241a91462b995d6543874a075883e3839a05075c2f21ff871638386360d481d642a4f1f39b8fbe2c28e861f4836a20195fe3c795d542ac71e1c5848e18e8fc1383c2f220f871e1c5848e383506b03b8b9a7044e0f0bc863618e8e0e3f0502f2b98dbe8dd4fc38b09069383c24607582aa0d64b0b0028fc11d3ce0e) (ReplayFast.packedGroup 6 0x373c4f20154c13537805516fc4ee015413371c8ab285340bf23da4ee4294057015813224781323048d6e16f805602fa1723738e7201f94363ab8cf287f812a048a14e00b9f3a3884eaf54f989e3cc4e7335b918271a814e8108cf227d89ea04a8d5a37ca14d373cdce04a8f4e27d8aee810a1324604c133598c11373c8722bda1321789c69304c5be01580be870891e32d99b604a887e0f69faa50da27617041cb01fa225012db326a49b2e6c299126b48bfa01240ab5d597526bc4057072805602f85be3808dce08789fe27e80aa6a498026cb8bae3149c1e3044dcf04c80be01581ca16fa16e02a94363809b326a498026cb8c522fe8c8641c90423048dce79e98b608899e264484b621c4dcf6cc9b2e2fe9a92314953e6b48f322178cd28289f562549de1304d18271a9a427f285363ab40ab02f805616f8e021689b326a498026cb80aa6814baf6cc98026cb9b2a2fe88f6016a04916fc0be1f944b78288fcd11be0a217d8fcd072cd6e015c0566a4413302fa1c1015cd6602f84b2015813227e89f287099d272e8b7a12c9b326009b3602a846e0029b0a21f81ca0c583de62d909e2a1943d04cc05612d80be04c450b068842f27a80ed04ce1c232d98026cd9b3202a846e6c984b26c2887e04c953e62da16e088817605c991217783be58e943687d89ea8f28b7a53c943e8cc94e60daa40d015c0be4609c6a0539802690805627e85be0649d5d015db3202a9b3611b9b266908c1271a91826c2805610b44b7373980212d8d666cc80be12c800a27e89f20728bae62d41cb6cd8c5608797464fe850a0909a7286699126b4860252b81c9373d80212d80be3599b0a02a9b326cd846e6c98e7621f813254f98b637389ea58e991208892a9373db322ebca8653c94f639c94f904cc13227d8dcd16fdb323049b3627e824206b991214d94565a7446f3338e5e16f846d12dc0be71a91826009b0a39d887221f9b326908c12015825a10bcc1205381a2067895214d912e2eb84b6101c6e66dc4057015808665a867e10b8f261019b731e59af5243ce16386890e76c5aef14d819d02fda926bb84c202f491f097887d130c25e67840bf6a49aea6dc80be5d497566bb807e21f9b0a1309b2e6f38cb604a9db2076833e385812e24791416dcdaea02f9b7254f9aee85ca1da5d4975601f8c2e6d88cb60489db200b9dc56dcc0be6ba9aee85ca1da5d4975601f974630b8cb615a80f60489db23cc802e73e96da352860102fdaea6bba1da5d4975601f8c2e249812a0489e4202f9af386199e16bbd80212f9b096bada927589a41638d8a263884be5ea5ac32b98aee7065a7f0ba83d169accb65935a632db8abe0e39bbe28b543750d94b5673e14e85f57235c8957566dc926902598b38b8aee04a594b02a8edd030de4a030420f031820d593d64e777586f2a58e2d012ce12012583760d8c523ab97a960bd86e673581b5f69a6219499495f6c64e19f9989133c4ce69f97da1359a69133d81a13284ce60b581b6dc84d2606449b127849a2ee800e1154afb2be9af161bd86e60d99b56aec3427ee5a8b3138ead60dcc523018c86819a12d5fcdcea71d89e228057b330f84a9593e38639b964d3abcc061349e3a3ab577f5fc983616e97b15b6d77e5b659a32839f6d16dd9a216d9ac21699aed668daea6e085ae6ae589f03d89ee7a545b716f85b66a24ba72788e5628049cb7ef889a2be485f0229a7206a81a26b485360518cd2711991112cd83221784b227289568299b2e6c2887213085ee6a449cb27292b221784b260c9b3232e9b2e2fe99a1272c85e12ca0f660c44b321784b227289568299b2e2e99b093d5d3f639a93f12e9c4c21359a926279801272c4b260c92b26cca172217887e7af887231089ca62d953e33ca1ea2e99c1e3d59dc12e9c9fa27a8ba5272c4b24ac98327af8c4221c887e5d4975685c885e022825a2e98d4e35189ea272803a0684ba7787a0c63f39912070941a39a941d272dcfa3568bf627a89ca360a1522e0a45e2d444b360c92b22179a4288b89566c2887212c88262e99a9188bccba82ce0b221c621b0fa99e1668db2e38084ae86ca2f221c85f666861ff7f989ee35661eb4b089ee03b9cf9668d9126a48f3202b8edd50cd9a27da9431499d26662d61db6cba1cb1309b0986cc4de60461a74c980de50261a320b83e5861c34a0ce8ab585cc40a1049c6985ac25a866615336c9ca1850c8da86461331028d5603b8d4a3548872178953e7ac8e223898caa73e60f78bc9c6983ade620f960c74f7a0b739a93d982cdc6a178882650c60a7359885d827c4fa21c887e0efa27574dc40a74d444f5d1844e1158dc2388607b46f8e21818d2d639a92d1813d5e25699d5658a527749d927339a9271806dfee2e95fe72bb8c3d7efddde2269af17dcd61e589ce6a5895f3b3109cf97b2d55e0d4ce860d45eb31029d0e8a44d776bc8d767775e4b2e79e497a2def65b3d26a39b96cd79ec56a7f259a34719e6250c56173849615)) (q (ReplayFast.packedGroup 6 0x14d845a21f8df63df83e62bd85be5d48f51116d5426cd991220985c66c943ff0129c6a5e083750f3d8026449b0a6ca9b2e38480a50ddc376146804a0ff84b2002845a11b89f227f89fa2369c6a54f84de707923a096868a3a29b2a7ef8ae64c28e2e2ac9eee90483ce886446f116837614683fe12c800a012846e731868a55785de13789de49945df50c918111bc45a0dd851a0ff804a1039c6a54f868a7a29ebe6788c420fd83ee05a8af68538b9e0f0986e73e898e0df8ce9116c3760ff84b2002804a1769c6a54f845a27f89fa0969c1e1a28e8a7af9d3636c8d75116c04a0dd83fe1769c6a35580ee352851a103868a7af99e231083f673ea14d0ddc04a0ff85f231b84b2002837654f85da236943a27c846d0ddc04a0ff8c6e0dd85da23684a227a89f20f0437701283fe31b9c6a022837627c89fe27e9c1e177849e3568bbe116868a5938e8a7ba85f72729b29179db2a23d9b2d177c3fe352804a0dd91de14685de71a437771a804a0ff8c6e12c800a179943a12883c20dd9801179c3fe35580ee352804a14685df31b868a7ac8e21146cd660ff447338686890ffc4b2002804a35b8c660ff91821388c2e11c89fe27e8cc6244a1c2177851a3af979e003a3ca7ba8e8a7ef9b29146c04a46084e23198c2e331964e1468e89177c4e23198c2e3318c1a6f3825e4819cf21b19c55146c04a54f918212c800a60a80e66c88af614584eb30b84e2115800e0249e2a5a54473012953e46084e290584b2002840611bd2665574407138892601fa2090ffcd6e5378d6e13a840609689fe0129cb631984b20028cc687083fe5e79e5e11b964d0ffc04a35b84ea319840627f8cc60969cb60ffa14a797a2190ffc3fe0128d6e10189fa69c9696820a365101cd6e5378d6e13a804a12c800a101837611c83c23af44eb32a868911cc3fe01284b20028d6e101a416075814e72d8c66103837606a83c2068851a5a5808637e8bf628599e20fd83ee0bc8b9e2429c72331437727da1c20dd955d101dcb660043ff0128d6e72d8c6612c800a1039c6a138808a30ba3ca8558d5e0ff89fe0968cc6870964e101846f6c880e660044077978af67bb8e310ffcd6e71a804a1389cb631984b200283fe3af908e0f0955e27d96da870964e038977d0ffcd6e0129c6a138808a8f2840e0ffa322031814606889ea1a29e8a0828df60be86250ffcd6e0129c6a1389cb612c800a181980255799e20fb884a5a583c227da1c20ddc0e2593429384f8e2d088c90e715416b79891c212a40670038fd9015c5e635b404b6a4837605a887e0978056864816a0dd891e01584fa0dd804a460805621f816a12b824e27e8d662448c2e0ff9b326009b0a62d99126ca9b362a18c0e2208c565a78cce3d088a63f4903a6ce8d9e019416b0dd805621c804a460953e05a84ea42a829105ac056864816a012953e0158d6e088816a012837601588720a4d53e12b9b326c29b2e6448c523848bfa02b8c8641b9c361019e6d088c5e613e416b0dd804a21c887e54f822258e89ea012953e08881560dd805621f88720ef85de08180a21a381b61ff84b232f918270784ea0ff84ae6cc980262d9b2a2a1804e2208c0e3599b363158cce0a4816a05c80d234387f64209c363a38bb611c8d7218486de1909af50a4d2fa4bd929e2b48b623c38ba1088c056012918213a818f60098b664482223d9404b015829206384ea0dd887e094887235b846e015829206384ea0dd887e09489de012418f015818e15accba13c4293015a192063c3760a4a3460a4805621784f2063856a45e418f0dd80560a4885e35b84f221c895a2eb818e01285f68274baf4598049217c07601584ae13a9c6a053a042067853635985bf6cc9a426cd8cce3cb429301584fa21789fa16f8292277c14e15a8ff10a4c85e25489de600829214d805612b8d666cc9b2a6b49b363038cd216ba1ba3a58d0d277c05649789dd217c05612b8c1213d885e08789fe7078bad304c37621f825a3044dcf2b391b5304c5be69c808a0688146277cf3235989731809541256da7282a80490ddc05612b8376460895a27f868a32e89fa70784c20878bad256c376460953e85c805612b8c1235b8cf225c89de7af8c4225689ea03b8dcd39cc2867b7495b46084ae2779ebe3108d6e54f8cf285ca12a12c800a6cc98b66ca895a4828dcf73e99e2362df1e0fd49df35b953e17984b200289de27a9b326c29b2e6448bfa38480ae4bb8ede0709621277d18212c800a84a9b326c29b2e62d96166ca49733048e710ddc376304825639c437785c805612b8c1235b8dce0228eae14d856a10e8f26012a0a205180b282a9e9685896d203b804608289f6263897217da2c20bd8376277a0522d48d8a8614f2702298023c9814648a81a22548f476cc9ad26cb9b2a2fe8cd23f54f276cc99126b49b2e2178bfa4198cd23d1485f6cc885e3149b2d3abcc12373808a35ba172015819e7d0803a0538f3239c96da3528d521a28ed68034e7313e8055) (ReplayFast.packedGroup 6 0x1d80b62f698f9260cd2206a4763272964d0f3c76201284c226481aa00183ce212804a10384c267881d62f68d89230d2667b2476349987620f3c0061c284c2103804a60486263889c7613f83ce26485867f38d2a3718ce22338ba50f3c4fe38884ae49989860f389822308dc6742498749984fe18984ae3458d2610da1ea7d983cd1d8c4c27b245f75e09d49130c04a13085f647c870a09584ce1d8a1c125ccbce34a45f71d884c201285f61c289fa2619d4a3398971261c04a30e845601f83fe87045f71d8884a07584c2001840e0128d261a2a1c23a28bda739964e1c283fe38b8cca2b985f51d8dfaa130804a21c887e1ff8d6a0f783e227c825e0ff9cba85d94361f989561d881c652a94fd249cce615b8c3a573491f0029339130c4c2095891d130c4c20348006012892624784de8078ce627e897334a86261a2491f2478049249c87e097891f12b821e27e891d130c4c2249495b349868a3a28bda4119fbd249c04a34984ae087891f35a89fe13f9c1e0f349134da8e6a4d948a301688a1229c01200c8dc60ae44b712d9149047c57a047485f8228b51001c006212cd6201247630f789562dea17679d836a3c48efa0e582820a19106710812d1c1d18639a917d177cf6617795411b1cae636c8e1d12dc00a4844007012800633984b630e856e3f7870a001804a12d856e30e8ce6104870634a89ea03b86c6012800633984b615b8c3a34a899224480d11b1dcfa13e807e1b1845d1c1c00601284b615b8c3a33995ce7ea870a12d8006012856e30e845601f884a87046c776d8ed512dc70a13c84b5171c0227fd44b701286c634980d21c2899284389ea03b89f627e84b6347800633984121f9a16e3809cfa853812a49981560cb85a225581726218c0617146c71c284f21c284b6001804a1f98e021b1853615e87621c1825e60b9a1d1c1c70a12d804a001857a14d87e638087051d8c04a1b1800615e85361c284b61f98e02870870610490aa67381d62f6470712d9a9269098366cb46c71c284b61f9804a0018ce61c145c7628994a5ea45b7273815d146cc22339841232e8c9a73ea3b268b44c753e8e6a53c412339f9661047c14e75a40b785392c204740071c285c6012851a01f84c60018c3a102812221f9ebe21c9c7609785b63498d1610ca1ea2808b9a02da1a27c79e622f680428479a926c29af689386e647440b78ca811e00b80b67938bda66845b714685c60128006131870a0489ebe2148e02803a01237185b6260808116dc4ae6a49b2e6c29b2a65a8c523008dde1d8412301f8c3a102845621f825e6738bda00b80ee27b8121146c4c6001a1921c2884a1a386c50a4c07e0a444c717185b6001804a131851a09280b27a2807e10287f620d885e2f69ce67c79ea9217c07e02c87f638880d28049b7a7c99eaa27d805d20dc07e30e840a115a13e2f68e2d1fdccba75f45b71c2884a13ea1c1146c5fe16d96d9131cf3218096d9001c5c6001821e1fd870a090824a27f89fa70798b66a49ad26cd98026cb85e61314007171804a20d885e12b870a2299a926b49b361469b2e6c28cd66af8e1224480d20018d2640fa12a3218c026ca491362d890b3d981724ac48a71c284fa217c8361a287f61c287e621280b24ac887e83e9a928729dfd212dc5a6a4483701285c6161808a7d087f73cc8971171c5c613c870b35a8049171daea17186c51c1c62634a46c71469435171c5c61a3c82a17f462730c9da1171daea870451b6a49ad216b9b3512dda9283f9b2d101c23e101446f3198c72470845b4b091c5101c0c60efa25d0ffdb2e6c284d6600437776b9a41012c04a0ff84060dd953e27c88d90ddc4068c28375101c04a0ff85c654f840611b845a01283760ff8872171953e17c843a14684b623189ee23644b701283760ff846e116887217184de146a1b221f84b649984ae0f3461320b830e0f945f32099049171c3767fb85c5177d9126cb9b0a06e8e128f89495171c46e277851a0dd804a11683fe86c84de31b84aa01983c214d89522618f46600445b01283fe31b845a1279fee0dd45bf17b8871146c46e01283fe0dd84e214685da806451b54f846e01284e25d193fa01a83fe0dd887e21c8ec229a85ee20d870a1c186fe0f9851a71c9b6e77d451b3168af25d4a30511bc04a0ff83764609c6a359a0b21768c6e12883c2101c9ea23643ff0dd804a35b83fe138846e101851a54f804a13892ae21c451b5d1a16a4fe446f1388c668e88871101c04a35b83fe101837611b89de4998c2e1388c6621f88721748ebe5e780ce3df83e61468cc67159b6e71c451b32d8f6511bc3fe35b804a138953e5d193fa01a8c2e1038c66855837621f88721168ebe5e780ce0f08f7e1c286fe8c189f60f98af6331445b7ea83750ffc376460a30a0dd804a0ff8d6e319918271a887214685d212b846e116451b174806612cc82612a446f460853616f445b35b8cba4608c6675343ff35b804a71aa41646083760ff8ebe5e780ce01983c2))))) (q (q (ReplayFast.packedGroup 5 0x80483f67c78ab271c43cf3458bda34989867c79dba2804377001818e04741d7001811e1758376075818e1a2437708e84de75241d7001811e17a818e07a80ee078840e0128cba13f8e2227e89fe0939c1e2159b2a256a0127c9a219063c5ea21c411f001818e04781d650e8c6e02e8ebe130804a0f395421f9958a24983750f3d43a31c80ba3af816a66241d7075868a063800621c81d6139811e130882e17741d721281d6063800604784c201283ce11e958a5b6447b0128006130811e063884a07583ce02e84e605a86261038ce62619cfa7ad85c638b832e2b98d2611bcafa5938e8a2269b290f3c4de13980ba21c83ce752846e70c84590f3c0ba139816a137840e33987962619e8e1b2a07a12c418f01284c2047884a0f395420638f650fecbba25c43cf212800601284c204783ce0fe926685e8d6a562847a50d43fb075840e85ba0625628ce624997561338c663088ebe5e7968e2848dfa0339fba386918d0f3c11e01283ce85e884a5629542047804a0f3884a130800632e899213f858615e9bea2f38ce25fc84a90f3c4c24998f6621281d6499811e1308006103804a8188cba56288c2339862621c84fe73e856e38b8cfa34a8a7e2a0898a495418f499a17a562411f0f3868a0fe84c2001804a06380ba17d8076791a20a78485be2bc8992047860620c975617b45f7001818e0fe84c201285f602e8c3a3a9807e5e8a20a784a24a2bc806a7f485ef5d4a281063c3fa0f3870a012818e47c84ce1f9418f0f384c206343fb0f383fa1a2457b30e858634a43fb001847e1c284c2103804a15e84de21c85ee1749d4a26481aa752899207584ae34897ca35c83fa24588c515ec3ce1c284c20128f6613f9266264858606a43fb6cd9b2e6909b0a6ca9ad231383fa3018e122208cd679f43cf1c284c200183ce15e80ba2179e4620d485f02e9e622bd8c3e1294837012800615e80ba0f384c21c2885e07588367528ce6103812a261c626596485f02e85da5e69e627918ea6752457b0f3870a012857a21791f2133a1c115ec4c2012885e264898615e81a9261c84a20a8605217c3ce1c284c249983fe85b447b49991f213343cf1c284c2001840e01283ce1378d62075847a264845a2f681a9116df1e116447b012800610384c21c283ce35881d611f89863888626137847a7528ce62fd9cfa2858d8236c9f1e7398e2e5938afa7ad8a826ca889a3a2896e262885e6784987137847a103887e21c85ee17481d67528992) (ReplayFast.packedGroup 1 0x17a847e07583ce13984de752887201d81461a2845a37b89927a297ca06943cf0dd868a8d3837607599e2001811e012840e1389e8a38883ce)) (ReplayFast.packedGroup 0 0x75c87242a887e1019d49069c11e001840e01285d6)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,31720030253),(1,49368124),(2,33309),(18,61962300),(20,6909147095572621),(21,16248979922569),(23,14041632284717),(25,23123270279),(26,58550957),(27,33476143785),(28,2960444330364965),(32,16315023723145),(37,4403268670215762066),(38,8318657665518213),(39,15146926024837),(41,2165426927223971337),(42,8668987263357500),(45,2301059353617451256964),(47,4229350414372873),(48,156196369766274334317391816496260),(50,308833240240205019025142002838),(52,88108),(59,105667),(60,19662099986958),(61,13766481484425),(71,49355836),(72,27413508684),(74,13766483845257),(75,55673428),(76,17142328404104),(77,300138674135202012154173146266),(87,27702433451),(90,8776874966463110),(91,300133809801999339614398402710),(96,50364444),(97,25811255326),(99,13288137903759),(102,3699332114961736847),(105,25278894652),(106,27425579149),(108,12530342776463),(111,3609752219764674569),(114,16860475116169),(116,1040916718497013514190481),(117,3483405553929100937),(118,33476143769),(119,1792763079285815452804),(121,27824829073),(131,7259960834334863),(132,14179607584911),(133,211743),(136,308811479519569986882031915652),(139,17139785613465),(140,18702313202184),(141,9855271826630673),(153,16039071025805),(154,25953921709),(156,12390349482628),(158,12252775786643),(164,4494256549905371782),(165,8739762410117645),(166,17135485137555),(175,28501422229),(178,8812479994764970),(181,7470928281763884),(184,5588619561984089607),(189,6768479671496851),(190,6838365632402564),(191,2787748967574243398161),(198,19248976242696),(200,19257708261908),(201,785376304128700459016),(203,16309915047562),(209,151311),(211,21515020424),(212,37782032),(216,2310084218940546442394),(221,25953394236),(222,11016496292491),(227,19524392069132),(228,3805351367162385),(232,32125832847),(234,13219682656398),(235,33484301977),(236,19662099985422),(237,12462161482388),(240,27418237575),(241,25543127697),(242,2292126543291641391),(244,13078081645710),(254,31870261420),(255,15968187217961),(264,25952083616),(265,2165429196584669221),(266,20075359784997),(267,105155),(275,8772750992022148),(276,15692245061797),(277,15691170269828),(278,4494256550039330957),(279,15692245060228),(282,4403127724828609172),(283,3826243866168752188),(284,32944534208),(288,31322097804),(289,8599858837792901),(293,1144975072032787807147140),(294,6415536038694565),(295,15829952975015),(296,15828877659782),(297,15829951401606),(298,15829952974470),(301,50415200),(302,4493092099310829209),(305,27424495656),(310,14819772987885576),(314,4204966519288181384),(321,1155071330902354445),(322,13419662349444),(323,20492642702858),(324,8742592413001900),(326,8777226489779877),(332,16103756617354),(336,11704359508525),(345,25412061740),(346,33464601764),(349,16868134976171),(352,31859231381),(357,15761099019404),(364,15349989269007),(365,27433719439),(368,8386822136166447),(369,13764334261897),(371,5444222898795205134),(377,8176268594149385),(380,8422353469003431),(382,25547327118),(388,13288536875033),(389,12530342776457),(390,17068233114176),(391,5118802502559740948),(393,65395429),(394,32670838453),(395,47526547),(396,33081648821),(400,16654588274322),(406,16792832002101),(407,4087236379032089),(408,16792828323893),(409,23933823029),(411,12247785040405),(418,127168),(419,16381185447078),(420,16243074091053),(422,6767998635160728),(425,4277237836005866125),(433,17144231088341),(449,44123688),(451,25549431974),(452,26759229106),(461,7187520407484941),(462,3418323278379537),(464,10915477798539807),(467,14041903349904),(471,3717134510257938052),(472,14595422984773),(491,25550742698),(492,4476813809827357),(493,1894454993979664586378),(494,6767929773030943),(498,26218415263),(500,1324553618577071783816209),(505,65097768),(509,8776939651533956),(512,1178105461404713112650906),(513,13218592357919),(514,17211606277805),(515,12599196731528),(530,62748732),(537,5779864874668556),(539,8740596324591768),(541,3843903804776723089),(545,14256965449455114),(549,8777915296993945),(551,16797136160921),(552,22279225379337),(553,8777769255250571),(554,16861684125861),(555,8600752596816532),(556,603213589625130023880574106),(557,7261060746520208),(558,14872049166469),(559,17139657445573),(562,16040144767620),(563,31865277069),(564,1533938094539289105),(566,32132126375),(567,4439684908055106198),(571,15833181032070),(574,3665026476184084),(575,50687648),(576,4088545416614408),(578,33323768333),(579,603204191008669731530019460),(580,24199063576),(583,65),(584,548607702689322720577556),(585,16309914783909),(589,9999035523676692),(595,16108059989642),(597,44060700),(599,1985390081043893316),(602,4088820294521356),(605,4511953607518947994),(608,16317305397389),(613,15693453019797),(619,7755225462302373),(620,22967090978374),(621,22962927864846),(622,7755433906367141),(623,22967089926670),(624,7191031543249421),(628,4439966383031819926),(630,2309849959943228694671),(631,22994559117),(632,16383071587470),(633,16386955234981),(649,23380216818244),(650,23376050819604),(651,11970670340647444),(652,16930406487702),(653,8636830852667557),(658,32805067465),(659,15147331848340),(660,16796599294612),(661,16796599290004),(662,7507558720156305),(664,25952072337),(665,19597012516381),(669,32943220404),(670,469914741051359855680754820),(678,62233132),(689,45665790484),(702,55672916),(703,3418322745441809),(704,14679869131602452),(706,11760318273576465),(707,9998689912501265),(711,7786519121491432474),(719,8424348086776970),(723,17133874262673),(725,5848685621768),(733,28507683357),(737,23380213668425),(738,47270115401),(744,47270115416),(746,2272450765371596149892),(748,1968079205579958332047),(758,8777914221419170),(767,1587452352362983956),(770,3100080156195353),(773,32945055924),(774,31320526473),(775,3418182885061137),(778,16386029105365),(781,16313948932749),(783,65392344),(785,2994940296313369),(791,8213862748890262),(792,2300626340998507211919),(800,8812479994762413),(802,849632958894326690321),(803,6058736369181),(804,24755145314344),(805,213845),(812,1533938094539289620),(826,8425243860378778),(827,32936921749),(829,17271987721866),(830,27291900075),(833,28636426899),(846,3500961729890296964),(847,25168269057070),(848,50683565),(855,29980981429),(862,29974153257),(868,2051558879628159169685),(869,17212950832818),(872,14592720038496),(873,8596687921633829),(875,3429151252303134879),(883,3417908944058902),(885,33350330548),(894,4457805617201508002),(899,300141091986769183541591360662),(904,65399016),(917,8776878598490248),(920,13449173917031486),(924,7984500718105),(925,33336414248),(928,8315423142519433),(930,53575756),(932,8390129952855210),(934,9857678891561489),(935,32931145365),(936,7516303143849202714),(937,5922472849383561),(938,2272956331818542517910),(942,13287197848209),(943,16035036089990),(944,16449638322343),(947,7614485824098469),(948,217873),(950,221969),(954,215833),(955,219929),(956,31181586473),(958,213789),(961,219933),(962,221981),(967,4367592540481347234),(968,221983),(970,201509),(973,6415535499148840),(975,14664815966901),(978,1938788913527321),(979,11565311006345),(980,1163698192303228418337833),(981,47737884),(982,6415535634980488),(983,26222838300),(985,65085456),(987,2649091543630323400209),(988,11970670339854868),(989,213813),(990,215861),(991,25953398431),(992,222005),(993,211767),(994,215863),(996,5606636163818884118),(997,203577),(998,204601),(1000,11773486375055),(1001,19522379332113),(1004,208751),(1005,28642194053),(1006,21231600158),(1007,2236206182805711176843),(1008,2236207379969998668942),(1009,23530126993),(1010,33476144809),(1011,7261129466519695),(1012,201541),(1016,2092664754139312662),(1017,33350340308),(1018,215881),(1019,181065),(1020,11841933744778),(1022,213837),(1023,217933),(1024,219981),(1026,211791),(1028,1583064343237208938662932),(1029,217935),(1032,213885),(1033,215893),(1035,33484819157),(1037,7444104811786046486),(1039,208745),(1042,16448427742887),(1046,49903779),(1047,45656336921),(1050,17139789295254),(1054,17137095488136),(1055,4493834069012474530),(1057,19523452548121),(1058,16793230977077),(1059,15828877659791),(1060,8772542816397457),(1061,14661179749011),(1062,4087236378506265),(1063,1659510221278818836),(1064,15696548432516),(1067,14647842317),(1068,1177920686343361721344650),(1069,50691245),(1070,48054431),(1071,4494256487640688807),(1076,33350313637),(1079,196399),(1080,147225),(1081,6274247718627878),(1082,16861683862165),(1083,47212572),(1087,5779596979229192),(1088,12253555608085),(1089,24203257896),(1090,50675345),(1091,31181566500),(1092,8390120671074351),(1093,8385307085921804),(1096,24604130961),(1097,48053905),(1098,8811378326975639),(1101,4401786243832358924),(1102,65391255),(1103,3212337508568026660),(1104,8598481078889020),(1105,33468270233),(1110,31182112809),(1111,31182098473),(1112,13423693340815),(1113,23123008137),(1117,7614487032058021),(1120,31724750988),(1123,64087735),(1124,8777702018203288),(1125,14044185307789),(1126,29979929252),(1127,9998210889430041),(1128,4367592538999445154),(1129,15899748556438),(1130,50683552),(1131,23380213666324),(1132,33480356023),(1133,3418939736209942),(1134,31853987976),(1135,17144093698217),(1136,33480855193),(1137,4186388964260782221),(1138,1172757472211851555857),(1139,51207214),(1141,13010166950546),(1142,22825220463116),(1143,99985),(1148,31853726349),(1152,33216123572),(1161,23380213643801),(1163,22825489685009),(1164,305071034699898287030714838164),(1165,6627054722293387),(1166,32121888397),(1168,1533938094539289625),(1169,11704359481389),(1170,8598475708082700),(1171,23529861774),(1172,4511425430014730381),(1173,7826077127376555),(1174,65111672),(1179,50686623),(1180,10464721121296),(1181,20438855696),(1182,32123213455),(1186,3418938800881181),(1188,60904099),(1196,127004),(1197,16929599083158),(1198,61922921),(1199,4492424284514632848),(1201,7755223312452249),(1202,6803035065694745),(1210,13213500211216),(1215,7187524434016781),(1217,28491950096),(1218,33476931241),(1228,3609013347925107209),(1229,3465179634828864040),(1233,50686624),(1234,10033596720490504),(1235,9857678894709273),(1236,2051433060312761323161),(1246,7472301440264725),(1254,13287192601221),(1255,14864921989255),(1256,33325903896),(1268,15965644993169),(1284,15761233500841),(1288,25949975185),(1289,17131724352009),(1293,23397948456),(1294,15828877659785),(1298,3717094776948662799),(1299,14179607584389),(1300,17135757513375),(1315,15899748553366),(1316,11757019470257681),(1320,23530127001),(1321,31720032396),(1324,32939009701),(1326,45962796),(1328,32945579700),(1329,64082112),(1331,29976250409),(1332,3609646654806041097),(1333,10915890115400217),(1335,61178025),(1339,7048439701447177),(1345,31724754084),(1346,16791481905205),(1349,50687661),(1350,23529861777),(1351,17139791915673),(1352,17139789556377),(1354,32664809110),(1355,3970782161138700453),(1356,25814925356),(1357,16240650252333),(1358,6415535634976902),(1359,31724754060),(1360,65100846),(1361,17135488553608),(1362,8811376985584781),(1363,6415113492130329),(1364,11429481566732),(1365,50690207),(1366,79660716647471706928491903708640405),(1367,25807585296),(1370,16378768200327),(1375,16930406479510),(1376,7259954758820367),(1377,17069842154060),(1389,16796194523781),(1395,4223403268374352037),(1404,7612285319457925),(1405,8386959574588940),(1417,14182007479360),(1420,16249396223658),(1424,4493690165725321897),(1425,15761233498788),(1427,52527176),(1429,849632184013104097294),(1434,603204162833130461659191334),(1435,14592735259277),(1440,6272446622878220),(1441,32677140652),(1444,16799269720072),(1449,8318859110013477),(1452,6345029317902489),(1453,15691170269837),(1456,17209454072986),(1457,1021971353181759667769385),(1459,51216480),(1460,14521590422153),(1461,1533409089457764889),(1462,50420782),(1467,15349994057397),(1470,2264003845087975519381),(1475,4259255867573033508),(1480,25815466030),(1489,16034767653517),(1490,4259256417328851501),(1491,16240656586797),(1494,15349719308333),(1499,15967257449096),(1501,16795894581781),(1506,17143948734118),(1508,29973614633),(1509,4150115183787855494),(1511,16036111405223),(1512,15691170269833),(1515,6696732102516232),(1516,8775776530419334),(1517,16864638741129),(1520,13011110677141),(1522,8530935482505890),(1526,3392979916565015077),(1527,8174203805159465),(1530,3428585057472503337),(1537,8386960110411272),(1542,3392981027888591413),(1543,1750392626511886865),(1545,158489),(1548,98332),(1552,28367202957),(1556,16240656586796),(1560,4292643770114779148),(1561,24337795628),(1564,8315216177731629),(1575,6133644980460169),(1592,3392557164545462796),(1597,45120029),(1598,27425587853),(1600,31859231276),(1617,2959572290268838425),(1621,24336730668),(1633,6626916070092853),(1636,16791486146613),(1637,30783392300),(1639,16310720088708),(1640,8777843493670038),(1641,16042553855625),(1646,1533938094539286540),(1647,4401294476116772885),(1649,16449638321798),(1650,8315216174537236),(1652,25953383057),(1653,1178151740606210692957338),(1654,25953910417),(1657,3465461591806914710),(1658,8600948530538508),(1662,99961),(1663,13219554164780),(1664,13217669394582),(1667,8314526829172761),(1669,3699789372880132742),(1670,8322178365977),(1672,65108661),(1687,31854512684),(1688,2093088960408725516),(1689,22553966161416),(1690,33481392200),(1694,7187524434016269),(1695,13078081647246),(1696,16243072505901),(1698,4229766616992265),(1705,3419218100100108),(1706,7191372735220252),(1707,7048432181322249),(1709,16309646347919),(1710,595841808658150167658441877),(1712,33477200549),(1717,6696735056362541),(1723,9914565593133),(1736,25809682456),(1745,8601367571130415),(1750,31859234348),(1752,31317904009),(1753,61198016),(1754,23441402243084),(1755,32927468181),(1757,25952075409),(1761,1792492405704369972356),(1762,5921439236299401),(1763,16654588274325),(1764,8811378329066123),(1765,19670830431770),(1766,3826243865606654528),(1767,11547633910583816),(1768,25543392918),(1769,15147331818117),(1770,25543124622),(1771,1163753641891093775216278),(1772,16380782795406),(1773,16383070510219),(1774,181021),(1775,174877),(1776,7118946850904203),(1777,181077),(1778,13835339641494),(1779,31320001161),(1780,3419216096809497),(1781,15147331820165),(1782,4511953608862440090),(1783,17279518606498),(1784,2125489690048142591130),(1785,8670225567394884),(1787,6696735323741704),(1788,10351220562611727),(1789,10527631930857516),(1790,26486067365),(1791,26488164517),(1792,15146924716692),(1793,29175148198),(1794,13081309175465),(1795,17135759089305),(1796,28671613377097),(1797,17143954770068),(1799,27432946341),(1800,17075373435059),(1801,16860746438821),(1802,3465180049303437351),(1803,8354875116201114),(1806,13012184418957),(1807,2092913037880341012),(1808,33481140917),(1810,13353362459780),(1811,850137609374258180628),(1812,16862759955090),(1813,33484271257),(1815,12389946041485),(1816,12393570708109),(1817,4511953607518925965),(1819,17279518606507),(1820,17131724417160),(1821,65392839),(1822,17144231334569),(1823,17136699139222),(1824,16868142848172),(1825,11842739051140),(1826,2236207379967984883362),(1827,14041897835146),(1828,16172475043465),(1829,24754742676520),(1830,8142874722520726),(1831,3419213807234056),(1832,33484826837),(1833,33484810933),(1834,4511883240118236299),(1835,25543392921),(1836,147229),(1838,22588444696),(1839,47270083097),(1840,14868010840724),(1842,22967089928777),(1843,17137098109585),(1844,31768604),(1845,25953386129),(1846,17136699140758),(1847,33468279455),(1848,11839114384521),(1849,65400009),(1850,65376951),(1851,16035842445477),(1852,17135753573012),(1853,13287462878874),(1854,8777913827689634),(1855,17132664728724),(1856,17140997254809),(1857,13081981577898),(1858,26488166565),(1859,4494221511301360290),(1860,51167772),(1861,146201),(1862,9893138809500692),(1863,16797136956100),(1864,4006951489757084331),(1865,8775502728620185),(1866,7190004537305741),(1867,16312470165133),(1868,26220216886),(1870,12942391724172),(1871,2092913033848825864),(1872,19662099985433),(1873,33484291800),(1874,25277581452),(1876,1107159247668909791855770),(1877,11422951961),(1878,9857472864203286),(1881,7444104398663094806),(1883,16035841395349),(1884,3897947000169374865),(1885,6768546510086287),(1886,16447350317199),(1888,29712021682),(1889,14661852410516),(1890,48053902),(1891,3417908008730141),(1892,5119507910001701913),(1893,217903),(1894,2301059709801794218164),(1895,3897948306243662481),(1897,33484295896),(1898,65398935),(1903,39860248),(1906,99868),(1907,8636830850306213),(1908,158107695857015181285474615189033),(1909,24199113355),(1910,19661164658202),(1913,47270105629),(1914,2127673134846066202),(1915,9998210895723034),(1916,4494256488447059094),(1917,33484826777),(1918,1659510224232135193),(1920,15973970956964),(1921,18701506322956),(1922,4493690164784468102),(1923,4087235841634838),(1925,1948339903883655706),(1926,1082837881437034504),(1927,37763088),(1928,849633063622406318088),(1929,6058736368154),(1931,195413),(1932,195405),(1933,33065624735),(1935,21516594318),(1937,5921439235773062),(1938,1163698193149439382459524),(1940,2310209191214834070674),(1941,7048439057683078),(1942,65398889),(1944,33481125529),(1945,47270115353),(1946,19662106279450),(1948,9575444504648712),(1949,19657938711054),(1951,567737355584182770225186),(1952,22962927866382),(1953,5280543270716836868),(1954,100032),(1956,25543126158),(1958,11839786261130),(1959,17142341011592),(1960,10068165572442649),(1961,17140733544596),(1963,170781),(1966,13286388870289),(1967,65398953),(1968,50687669),(1969,7189451021032068),(1970,50405392),(1971,38277495321),(1972,4186388964260782212),(1973,28395928567313),(1974,47270107673),(1975,15594727956),(1976,6677217972756),(1977,14864923570824),(1978,33476144821),(1979,33193800328),(1980,13835337804948),(1981,51216481),(1982,3418733308818444),(1983,26749511816),(1984,6677211658778),(1985,3483401557158672921),(1986,13285581990033),(1987,33464595095),(1988,3500961729889246852),(1989,32795871285),(1990,65392281),(1991,33484788377),(1992,33193800340),(1993,17133874524820),(1994,14595962014349),(1995,17213353486002),(1996,17133872687239),(1997,19661164658193),(1999,14868010840712),(2000,11839114910340),(2001,17281938999476),(2002,8318176627595403),(2003,16864779538629),(2004,33350340276),(2006,3099872387152409),(2007,19662099986966),(2008,19670830431773),(2009,16313948932740),(2010,33472999081),(2012,27699223616),(2013,2300445528026483864209),(2014,10068163423644689),(2015,17135757513369),(2016,15967526408840),(2017,12048634286215),(2018,15967526408868),(2019,15692245060237),(2020,8597237661985292),(2021,10071464107322385),(2022,2310066204542032763051),(2023,33484294825),(2024,38545963081),(2025,92324437),(2026,50690223),(2027,18701506322958),(2028,27829026457),(2029,3970782160059717797),(2030,2272956331814239162006),(2032,2051487103508289712166),(2033,159513),(2035,31856872077),(2037,50686639),(2038,174903),(2039,16447085301386),(2040,23380216818196),(2041,65392329),(2042,7613039084904584),(2043,50690231),(2044,3500820990655270020),(2046,16866929110707),(2047,29487776674841),(2048,50691253),(2049,1750638641696484369),(2050,3483440601131201169),(2051,17135354071689),(2052,32928516757),(2053,8597928905074733),(2055,12942121703469),(2056,9575450416527889),(2057,19662099986969),(2058,22574026780),(2059,18281157157),(2060,44073512),(2061,13286388872337),(2062,24609382061),(2063,22967089928718),(2064,14038137640073),(2065,15964957594121),(2067,3825820414580391961),(2068,25543392915),(2069,8176613288129160),(2070,13283433194117),(2071,17205822579871),(2072,23391656976),(2074,3418732771947030),(2075,17066620928564),(2076,4257672570831137325),(2077,2051487103508289498246),(2078,17142348867753),(2079,24190959668),(2081,4476100113207472788),(2082,21649764496),(2083,16796194539668),(2084,17075377134260),(2085,17075375794355),(2086,15147331832453),(2090,27417975433),(2091,16035842444965),(2093,23387200540),(2094,14592727393421),(2095,16310720352421),(2096,6274522591290413),(2097,45636636),(2098,28501420683),(2099,8315766739854381),(2100,15965241806889),(2101,8601227446249517),(2102,16240656543789),(2103,19318233638924),(2104,2309849960698873192589),(2105,16860476166309),(2106,8776876172852368),(2107,16860476164749),(2108,16037050403477),(2112,7472851218407561),(2113,28494080651),(2114,7048439730082438),(2116,23128252557),(2117,28367202948),(2118,17138171857049),(2119,16860746704530),(2120,27831131807),(2121,8315201250941477),(2122,27432143497),(2123,10280714513697293),(2125,10186200738341),(2126,17136699139225),(2127,8775843361131652),(2128,8777360298824328),(2129,15349720893485),(2131,33484820633),(2132,33484826325),(2134,12389946041481),(2135,29972836493),(2136,29968112265),(2137,12391154001033),(2139,22586347536),(2142,31855302285),(2144,5005807879725580),(2146,3418735867608593),(2147,1750498179628153370),(2148,33464601736),(2149,23124058253),(2150,25951558304),(2151,1663311435878284423213),(2152,13288536879248),(2153,7047336697012745),(2154,8353566621796488),(2155,22962928652814),(2157,4475607460997318804),(2159,50675353),(2160,50417704),(2161,8313701097821716),(2163,16383070527115),(2164,7613111836422801),(2165,26334344288782),(2167,7469549168638485),(2168,3500891359399975558),(2169,16791481903636),(2170,8777019662095010),(2171,3428585057336185369),(2172,16239850231853),(2173,11978433175173),(2174,29173309097),(2176,25280464532),(2177,17075377105061),(2179,1783521869460581724817),(2180,16239850231341),(2181,8530935485400226),(2183,16380782795430),(2184,28501420679),(2185,16860475116164),(2186,16310720350852),(2188,6697629893874318),(2189,4275757475661161102),(2191,33350342356),(2192,33350342324),(2193,29175148210),(2194,16310719302276),(2196,6627123442307724),(2197,25278367372),(2198,4006810749039628455),(2199,6132957785692806),(2200,8597930390147732),(2201,16310720350869),(2202,11842610086028),(2203,28507736741),(2204,27425580685),(2206,6415529845751327),(2207,13423695974022),(2209,16455154094728),(2210,3736100264967216262),(2211,15349720881197),(2212,16860475116173),(2213,5047132831447527958),(2214,33350314147),(2216,16315023724741),(2217,13836953670297),(2218,16241330047116),(2222,9997661137811994),(2223,14864921993863),(2224,16662251265698),(2225,14588969297037),(2226,16317309628629),(2227,15829951401615),(2228,2199312553989791895719),(2229,4295532332011312296),(2230,6627123442292869),(2231,12392635386517),(2233,16240925032588),(2234,14592735267477),(2235,14663192748677),(2237,2309849960703174187652),(2238,4259573352637485732),(2239,16243066171437),(2240,19661164658205),(2241,1163753641889510270259350),(2243,47270113357),(2244,4367519556364225698),(2246,15973968859812),(2247,8389780305698474),(2250,8174410238603925),(2251,6909079044786221),(2253,16249387047564),(2255,10189308703244),(2256,17143954774676),(2258,28367743155),(2259,33464600712),(2260,16868814727348),(2261,15973968859784),(2262,15692245060245),(2263,16035842443925),(2264,33481150168),(2265,27425577607),(2266,16868808157349),(2268,7984500730393),(2270,16866929109171),(2271,4403829003053460013),(2272,1750637265293683729),(2274,28504539732),(2276,13218592620598),(2277,16789579000371),(2278,17209580676266),(2279,4367803924678794914),(2281,27291361421),(2282,8178604277584548),(2283,11414963772969),(2285,9996490889242641),(2286,4422057950488651924),(2289,20434158104),(2290,16035841395332),(2293,50682528),(2294,44385928),(2295,25949450897),(2296,17063668138526),(2297,25953907345),(2299,16386830994574),(2300,8776882628685491),(2301,32004741805),(2302,19662106279438),(2303,33325892120),(2304,33325891608),(2305,33327464478),(2306,13766481745545),(2308,3465497259230178446),(2310,8246431608559242),(2311,13288133439632),(2312,47743542),(2314,2181716330374512154),(2315,19526677969434),(2317,17139654553241),(2318,4493056915609301650),(2319,20080727443981),(2321,17144220045977),(2322,8527906587371157),(2323,11704364767277),(2325,22825220463121),(2326,8774196117724822),(2327,14039614823044),(2328,2584130318511991168525),(2331,8775501788309145),(2334,49901219),(2335,17132664727699),(2336,18697745080840),(2337,17131724417033),(2338,10071464107324433),(2339,7611458537465989),(2340,4492423457056567953),(2341,21380801166),(2343,6885977045511994415),(2344,9998206727893516),(2347,17139791915668),(2348,3876132708717076),(2349,24201970228),(2350,25817039412),(2355,8777837825790004),(2356,11429486858281),(2357,4403127721062910612),(2359,16861684124292),(2361,27418237485)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s29071,get4 s29071 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s29071 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20c0821fa80aa1d8862e12d96ce2bd837e0ba9d9e39b98325578b7a05c80b24939fb26e181b658782a60d680d604282261af964d02cc7ea02a80821d885361aa80b260c8e6e2bd84b65b39d9e55781721ae86d61b0833e7af8e2270a94da5e79a8e68984ca5f846d718797222058af630f86ba07684b65b39d9e0ba837e2e7862e0d688061dc87761df83be1b59d0e2588a9638589b257c80fe011894a2d49bc22638b8126cd4da7249159258e14e7c79ce630694da9029ce255448070ba83d245998b91afcec63b2900a3be9e822c58b0d02cc0822bd80aa1fa84b65b39d9e0ba86aa72b94a27b9a41202c83551aac6aa020461f578800a4fc45df3c4902221240831fa808260c44071cf9b0d020c0aa1f1800a2de87ea4df8406578861e557808251d836a20191ca1778962427408300287ea187955e02a84064df87c61d881720208d9a37189ca2be408305c8b9e0fd800a4df95e20b687c67afa1c21cf808258a8a0e2b9919270aa25a670461f00280aa1fa937e10195e22de87c618794760da880675085de4278f1258a827e3bea4ae0e6961205f8761187c00a02a87ea4df840657882da2de861e3668dc61af8afa0a19c3e74f89b2536461f02a87ea002937e101921a4849ebe870861e68088460788a8e2ac9da6387863232a8fc1187c00a578873e7af8b9e0b6972270a94d63e38eee756962a2838ae67f0440700280aa1fa937e1f19eea73a8afa582861e55780de1019cde51d49cf04a9691187c00a73a960a4df87c673794761878835272c2866da922526cc0d68d341b33789ca502ace861fa868a39a87f21fa940254c80aa26c81b22d789ca4bc8fa66ee8985272c1da58b94020da87c627e961a05f9ef91aac2f270386a926cc7ea25c41b33a187ea1a28e6a1fa938250080aa25c87c606c8d9a371865e58b41b31fa8e6a1f180aa25c94024e087f254c89b25798ad60da8b5e7af94e21cf81b2713962e09fa342863961926cdeea58b865e3118d9a1ff9daa73649734ed800a51e461b0bc9cd902ace8602a87ea1fc8e6a1f1940218692f21a282ea2d78972261c1da58b8abe2e8497354c817241490623be8eda0e394269209531186c7ea488921e924861902ace861fa868a39a87ea4e089720fd90ba57982da50087f254c92f22d787c6261962e3719ebe538873e307a00602a9619261d2f205c981e0a4961a03789f658349733a187ea1a287ea39a9222487938225c962e2b98dc6769898668088460788ab240b86323f049871fa8e6a73795e63719ebe538873e2b99da655e849e8eb497339a87ea4e09cde57982da5008e723669ebe538873e81a46bb1af86ba3889daa6d89c7102cc97202c82a61fd49738538e221b09f21259db9e3fb9e65257cfba51d47631d8895d1aadc567988df61b086aa71c871a47099a5258c27e58aa4ae584495f1fc93cd256cdc27e7491765e9b4e2889b5d231ca0e2b99fb9074cb2e2a381d1230c86a00048af7569d16764485f2c5a455215ca0a2da8ea1212cd0a2dc8e5920dc9fa58444872b8848520ccae222b476300299fd15bc89a2d9856d1c2c17e0e39eae476461f0da924117ddcb23e945ef0da96550e7d02a40c8ffe3c289622c5839d179c73e8a545df2068c45175de32259432b1cf80e65359fc60ca45bf3429e15161dbbe187457b3969e2e417456f235895d133cdf6130c2f21c6446f235846d12cc2da1cb8fe111bcb8e0b68dea4d38ee240289b240d44070da82d208843ff21387c10ddd6aa14f97110c9e19e491431f4058b090a4caca0a1934a0e3423b2b282860c742232b2919e0a19349083d47200293ad077c0e60c941d75ef99ee13499a906cd3820479479069c2168c0418f81481dd047c2d20da8b6e0a19d1a75640ab3cf960d020c2868379d59012c63e1f04007001811e0318082069804a06c8ebe02a818e092989e752868a0839e6227b8129063d08e31c80c63af82921a240ab423887e09181d631c8c7602a8ea5012c1a6001811e02085d6063804a752868a08e9b8a10396d201da1620dd82f20889e610ddc23a6e291c28b3404b001811e02081a6063804a30e97a2345807e89280c6103868a7a2a13e41f41a70698082870804a35a83fd069c872001811e020887e03183763af824e06c8fce0ff89ee85b87e679894ee600416b2d69bd1020c00604781a6020816a13781d61a2416b05a8082069811e1a29fee3d6416b020868a05a800604784e202081a621f88723f389ee27a9c1e6009b2e6c285e6384964a0f3ce6a594416b02083ce1a24083069800604780c632e8406137816a1338aee020823a47140830128006047840603181a61338ae62bb84de0759d4a6ad8d26020846d11ec7623a244071018cba069800604780c601284fe11e84ce6b0884a12c84c1133d30a5ec44b332e84b2001811e03181a605a840675d99e1130de9e5b6964e179980512cc11e09399e111ec56e6ad440732e81a6001811e031887e05a88720ef83e60f3c11e093887d) (ReplayFast.packedGroup 6 0x7f9fb25899ef639a838a4bc822a49381b60df8b9e779904e402a1ae1bd41ff39a8c1a002838a4bc85162be873a07f96251cecc1a5b68e6a002838a4bc887659389f61ce8e8924ce4462259ebd21dce6a306800a0e292f21458afa5b6837e7bd8b9e779904e40294921bdcc123a24517306819a307a4b90e2cc1a002819a92e8e6a7bd82d62d883d62d3837a92583c6079951a21d89fa87095e606d87fe58996da8e28e8a1ca84660a38daa24c9fe2404901e26d8f8629c8a6e1bd422b0028c1a0b59fb2589924e07e81b6211a4ba2bda38a749828e7e99ede4139052366900a3be9ebe7698c7212980d28878d2e26fa03e59389f63a241ff07f8c1a0669ef60df89ea3a2817628382d60ba8b9e77990623b6a0228708cba7af8aca71d8a7a36f9bde2fd8d46250a3ee2d481b6290a48608a41ff27b964d07ccaf60ba8b9e7628df62108d0607f81f21c7804623182aa923419b30682d60ba8b6200280827bd8c76001a38a39a898618b893e39290523259fe209f9c720e2924e34e8516066a0aa8b6438b020800630682d631da38a0028e6a3928b6232f89864148c967f8838a4188eda24f8abe5b68c5a58989ee306800a73782d62bd960e3328c3e5904ccb00294e280889ea5864233038823132fc00a0b58c1a5578af64779d9d31dc1da1a248fb92c92ba23e4c5b0709aa50bfc2fe4378b71315c2ae26c48070ab8dc6548951e70786d91fac41610286cd0dec2ea0f5837a2e7880674087e9306e1be0b54b8f39a92dd273ce7e237ce6a58048b3003802622c469f37c88dd0b5c2d6273869e3068b622e34c1b00282d66c8469f30682d6158c3f642e40c7031908e3afa3f10b5c5622d882d60a087de00187ee0348c561a78c1a1588e6a0b587de00187ee03482820df8ad62e78f6643d90fa4b9934e7558ee604b8efa0e38c124bf469f306856239a82d61f780061fb80d20a08b621a78f66315cc72297cefa4149e651a7dd8a0c0882e1588b9e71f860e1a78a0e2b98c56318469f1f782822d8812e316905e36a9f0240c90262c68f824308e5a156869d0b5ce6a20b837e1588c1a2738b9e2d88ba64b791ee47a887a21c87c61fb80d205c9cbe4148efa3fe839a0b58b1630491da56f485f7af8cba8ea8c42117a00e0039e0910ec43a2fd470b3349bf614345638ff885e2b985621f28c1a49d89ce244882e0df8b9e39a87de44680061fb80d2304938e1c293960809e9244e8a7a30f85f91c2cae648b89323fd90063fe8ffe1c2900a3c29052431827e1329de68c38b1a4e18a5e2128cb626d8d9a1b181b6769883217e4c5720b8b9e0c08df673aa1226eb485f3069276273891220b812e0a38c562178c731f5a3b5315cefe4098daa7f8485f42d80d1158cc5630692768ff89ce2448e6a1f7935a446911e00187ee03481723168ae61588b2a217938e06a873a4e58c3e31c9bde36f8095217c37e2e78c11158e3fe2738912306927639a87de00187ee03481723168ae64d6911e4468c5620b837e2e7925229e8c1230f938e1ce8d0a4e58c7219087c214085623da8f06400885e1324c7320b80266ea84aa27595f5316c7de04ba1de36a9a61315e3fe273891220b8b9e0c09d8a3188c3704b8c1f0a38daa7b74c132b98a7a30f88012e3cc122b58e6a2e34c1b00289ce4429b222b591262d88e6a2e38c133ba90567994c0f1f580052fcc73e2edcd9a2ebdebe4414ba739fa06d2e3c00a56a934e5794b7337a88169274b67896849e28386b92ccc7de4da49cf49b8b322d9868a00283f66c8955e2738e8a7b681764148c962dc92268e28dc67af987687083c279180da5f34b730208a4b3928005273c00a6c8955e0fd8d262dca38a3719ebe29294d22734b730a180820018e4a7b74b672d9926e1a24b672d9926e0028b728e28dc67ba9ebe87089fa3a289fe593816a8e44b730a189fa3a29ee227f964d2dbce6a4874b6749b8b5b0029b212cfc2460fd4b33020893d2c3c0827354ad311988166a542d7002812e0b5828620ec1721f8838d074c3de20e9eba074a03524fd8f600147b724f87b5113c08a1134acb329a07912ed14612e44eb6d884e919cc6725f6480b38f88092a7c0828984a87020a251144c0821444a7f2cc8b3d1b1cdee1b14a7b37ba15129ac0827414a1302096ed1b4c0821b446db02086d91b3c0821b346cb02086c91fec0821fe4a0b2678c351f2cbf21f249db02094c1272c08261049b3020a201258c08270e495f02091991fcc082357416f1fc816d22cca7a0ad45fb17e8fc120dca9622c48070bc90b11fad1467dd4763020a20d0d8ce3e0d846d72a899d51b0c68284d46bf37c9df11aecdf242f46ab020a1b50bfc8160bf461f2a789d917dd1be7d444cb2de8b0d0a9c20203b9f1102cc0823df40ab1f88005020c0aa02c8082002942d02cc08202a87ea58d408368886aa02a87ea1d8861e020895e39b98320da80b2557810b17d9b9502cc7ea39b80aa020895e60c836a1d886aa1879b963c48efa90b8835)) (q (ReplayFast.packedGroup 6 0x4fc93b2453928650b93da50182d67cd941a0c78f191d0ce6a4a391564ed940a0b58afe507462b1b682761b3406b5458069076dca204b406b03ca3d601a89560f987ee35080061f9a16e50d8e421f78e4a44181da04b822251094ca54382de7e587b23c48d3632594fe27b94ea2e189ea53c45cf0f68c1a4cf450f7c18e4a311406b8f5806a050c3e603cc7ee555406b5458069030ce2245781ca456406b1fb8a6e0018d428f583da3328e4e1f78e4a01a8af630f849e03c80c2516946a45a9462119966a32f40c333287ee0018a6e01a8d422bd8c3e12780f239287de3908e4e21c87fe8f583da05080c2076812e143956e47e81ba32f8db674397ca2028fce645450f0da8b962bd8c3e79a8f12215892e14391ce5648cbe1ec8dc236d9d0e34b9bde5f28c81143c1ba1199a9e6419aa2345916274340c320c959e4799562307846606e8d365cd9a9e64197325708bda87d89be48d88e603041432bd8c3e43c931281892e24b68cbe1ec9d0e34d8d16202930103ccaf630f87de3938d420888e6a0768a7a55995a247b84665f29a9d01accca1fb80061f78e4221c87fe350a3d60f685363d9954205b862a01a894290181ba03c8f1a7658ed23c58f8a3c88f120da8b962de84661d085ce172968a34c8d3605088562c7812e28193525cb414359c814227b850e5928f620389e72221416f1ce816e2e94ccb1fb887220988728f5a1a27ea8cc9333dd4a1648d260f04ccb4ac8af630f8a6e001849e3938f5629a8cca1899a9d332ddca6a39a9e1ca8d1641f90ed29aca6a119a0b532fddf6322cbda6d7487721d8005316c27e1aa4c3789e9499307c8163db9f612fccaf61a78e223899bce7bb4bb71f794652eac81a26d4b4f52682224ed4b3339a95a12afc27e46b4a677898a6677b4a730a1992129bc036006840a104a2560688d261644a6b4f784664fd4a2f81f95d1284cb7a1f78c8926fd23608149b74b3881e4a649b318a8005250c62257e48df20c800518ac62a20c48af80a88ae231ce6a4ed48af76f8e6a4fd93de22b9e1e27e941605a89fe50248af2b59f364388e9918ace6618a48970da95fe564a42a5a248771f7936520cc7de575480773494291aec6165b1462b1f795d1188ce6657f45231128ba5125c7ee0be819a42d887e1ff83e639a80062cc87de0b486b911ac642196444b1f780050cecdf6231871d0bec08224f816f0be82220ab89b22ba8082283806a7f58eba05b844a2a784320ed8dba09a8796163859234983c254ea04200e8fbe32884f281d833a866444b08882fa0ab9fd605b81da3ae806a09a87fe39f8a0e2baa25a0da819a2d888de39a9e6a5659316544821606e846641399062e2821227b965105bc82618883b605b44470ab8aea37188060a89ef22ac9c790a8c6da0a886d10bec08224f92ca7b080820888a0e01a9fd639aa3fe0018e4a393911a4d6911e4dd8ae63719ebe729a25a4d08bda1199ac50acc6ae11a8a550a8c6ae935416f188870e05b802e89f416f29a8522147862218a816e1b286ce0ac82a2372849505bca6a1478a12020905a111844a0be816d1d8cad67d646bb27f8dce56c461b66b865266c459f167859a1129c890ecc026795422304b83b20a382222af8b6236a87de28b800640c87ee3c281fe034443b2099d250ecc19a0ec89860da822204b8e6a10e882a7ea90b61f1952605c9ef910ec43a0ec861a066898604b8abe559928a568461b90d8ba50ecdfd6020861a39a893e09a882604b822209a87fe862836a2af8b620ec82de46d43b355c95ee06e89ee0ec9fa257a461b10e8082066800639a893e1ce8e4a393916e45c945e2bd861a30f946e590849e774944510ec22204b8abe1ae843a2449cbe4158eea4148efa41382160da82860b49e76918a4a11aec19a261843b0888082066821e907422310e836a08888321ae812d10ec2220668941088cc3639a819a20c89860da812e2d88ba608889120f8843a6748af6508a3e622587c61fb8c3e1dd8f122178efa1d8839a059a269088cba6066898608895a221d82d22e9836a22b8bf219742230b4836a2099cea56c88721f1822219780e62ed498739a9465225d1aa5689dda55948332258f66225808204b99d2020a3fe001819a20c8739225c12e225819a25080827ea8e6a4b590f643e92be4b98abe4a2494339a92a5225c0827eaa002209889639a8006674812e2af8e4a7c193764a29359225c08204b99d2001819a2d88e6a4cb946e0a182da24f8e4a70f9d3e51180d6551461b209861921dc7c620cce4a7c1473b39fa3e11bddfa66f18b851aedf022e3469f6db81ca0d345171a0991910ecaf60f8a2be87482f2451a43a37d9cf200c801601082769168baa1ae84a10e2c4f24568e750b5d7ca202843908ac896911419b306800a2db819907fc28e31c419b306868a30682d60ba8b9e0028af60669ef692e8e6a1f780061fe838a4bc81fe493822a2ec8a0e145964e32d869e1b197ca8e78dbe20c45170028c1a06682d6) (ReplayFast.packedGroup 6 0x40b8a7a1f88e6a2d781ea72e9446462828217b893606d8ef617e821650d9ea227c950107acae630f8df640b8a7a91e841e07a94ce0ce8306128870e1e083924d6876251743936919a361699a2507ac7e247789fa2fd85fa14a823e07a92461d4932e4e393960da85bd0cace6a01a832a020893e4ac9d1245492bd0cace6a2d7832a0e490ee4ac9dbe4a38df673aa1a6076940a2e290568dc8fea04b8ae64c28e2e4f28c7e699a3810e4c32a06683e623f432b2098e6a01a80d22d782f20ca90ee4ac928e37d9cea7989f1e1c7940a31f93ca1188b8a038841e13690550cace6a86f8e7e01a80d2088893e0ca93165278fa63c08efa3ff905277983ce27d966648b89ee59e432b2ba8a0e20982f254aa47a0c3806a03486de37d906a73a9e627c78c3e46c871e28c84ea0ca8f520ce908e50d85b25b2432b2fd806a21485a23528f1e06a92fe6b592462088faa3eb8f963ec876a1d9841e5a8988e3aa89aa34f4247296882687e9c0a7e2880e21b863a32b8ca209185f90acda82721869106cc6b20ac416f7429fb505ad0d2824974d032cb9e2b9837e03240f32b685e501ad5160e4806a03ca0021ff8b0e0ca816a0208d4205b80063938e4239283b606c843247e91f651a850e04b8dc63229ca510cc39202080063928e42393806a2c3832a05a82da10c873e50d94421ec8d3627c94fd10cc39201a9e0e04b8dc62b98a7a1fa9da66df91de5f241b305b8392020806a80087fe2c399d205a949a57f959220c950e0da873e04b81b277a43b70e4808201a8b0e674816a4dc93564ca93a61ec8d3627c939103cc32a05a839201a80f235084320ed8e36399949656395fa1ec8d3627c96710edd49a57f968a30d82de8098de61d18ade3c58bfe2258f8a09f950e1bc860e0ed443305a88e6900432b0e49ec20e4806a2c3816a4ec92b2350816a0e4808201a99d24c8844a5018ada4fc82de4f6816e4f1832a50b416f0e4808201a843221f416b0e4806a2c38392800882639a8392020806a05b99d214882221258dc627e9ebe1128169148ce6a2d7816e0e4808201a887e6749dbe112940a148843310c859b32e825e13f45234fd9bd2255444b27f806905ad46e4cb9482511816a51f416f0e4864605b92b10e4c0f25458856148946256795d620691e64f991e211287ee24b8aca22b859a4d997ca143839122bdcce01a487750b949a6869689215c876148844a1fb892e32e8aca16695164a480061f7914e4fc97ca755885521dc8e6148932214887ee21d485729e812d148c7ee55588e6112852232e8aca4a4859a39a8856088849629e91725f2459b1fb806a21f8cba0968d6e09789f28508599215c06a545844a2b287ee7ea8cba8ea9ebe310929221f88e6455885604b8a7a5f28bf6096a335112cd4254588e622b806a112936655894be56795d638d94d63e290da2dc895b27c95c1112c8e622b844a4cf93c652d94ca3d280f2510444b1fb88e622b892e1129322453914a4fc895a0018a6a7558e4e04b8ae629e8c3e5f2849e6ac49b34ed940a0b480e672748af35088ae06688e6125898622b87ee11248af01a910a54588e622b495b1d4872a4c6492f350951623985224ac806a442a40628b95429008f4a25048e78f78069148d2b21fb8521076cd9a36a81d9238c40a8a69991237cb7e227488736c918d1aec6ba456475f07a875d215d3f64c99d564fa48334e995fe5b5950d19dcca68d54673661867219d864a650474306e94491bedb0a3849b2d0b5d3ea06695d509ac2d609a46ab4a0819a4bd46232ba9bfe826a2262274593470849d163d28e08893110e4ca7a572434b36895d236a967d08acbd23298df276641a7329a36102cc0fe4e7406f7df94520f9406b54581a601a87ee01b843232e80f221f9fd65dba3aa0f9834a30f406f01b81a61fb80b201a88de0018e361f7959e47891e632e80f221f94620f987b27c78d2e2f68d6d01bc1a602c806a088806e02c819a06987ee01a887e3509ebe0f9822a39a80061f78bb656c956676395a10b5cbaa4a5881626d426b4b992a620492d5069c0f254582d6020a41e01a82d610c808202c826a1ff882a18881a64c395fa5a294965638dea8a9941238d9f620b781ba59287b20018f123c58e4a3258f8a0e482ae1b2860e1e586fa1638cce16ba25e642439304b8abe1aa41a701a80b20b5826a188882a10c808229b941206982ae2a786ca36e8796164858e3408d2639983c24c4926a0e4953a89797ca353a0422389bb5069cc5a0694623191816d0e4d49a598839259d41a704b86223998ac65648b4e069901d09ac26a0b5431f2de828e36a8f710b5c0b21fb89b21fb852202c41430da8a6502cc06a0b5808210c92b232e826a7af887e256976e13c8dc636d80ba04b814267180b283a414321f9ebe3668cba13c8a6e35b8d26345a1ea0c7914e5f291c2050431f7e990523258a2639a9aa90b5c0f201a92b22b28cba4a49ebe1fb90b65458d4221f87fe8ea83e67c7822a37b8742))) (q (q (ReplayFast.packedGroup 6 0x5d39d2a67241ab06b808203b806a03494f24f1933e52f817e34281aa0a0988a74a995106bc0821f180ee01a80d221e83de06b938a4d98d0a1079a5106bc06a03480ee06b894256e94620da85be2564943107893f1d49a3d06bd40e4c893e634287521079a75032ce6606b401f00780c9148c01e148459f007859d07cc01e07c492f0079a15074c01e074491b0078c11063c01e063451b0078519241c01e71b48ff007907d17ec01e17e41370078135239c01e3c748e30078bb122cc01e2f648370078835200c01e20048af007a215225c01e73e46d700786d5224c01e34e488f0078df9222c01e5f24877007a39d1fbc01e7544587007a1e1131c01e75c43e30079c490d5c01e743434f0079bdd0cac01e6f8431f0078bf5011c01e01141af3808e7e50b80ee4e9806a24f8082575910a21d4123399812103bc1ae043a3da0f8887e02080ed06bc9fa06b812e27f832a86f99d225580821f1806a034822244184c653a94420a3831e0da858508bc7761dca07106bc22e06b8aea0f8806a5ac939a0ab82a2372845506bc3e201a80d2884a1f21fb81ad08bc3e201a89fe2ba832a222a05a0d383567619f660b98a5630c97a2223822e1f9488f01a9686190861a441488b01a96860ab8a626e3801e2ba82ae006806a8b782aa0f8a2be0ca9c4a2228a427c59105222ca0e01aa2ca34a96fe70b41af01a80d288481ae87c45d317484a121bd74e215c7827c5432b298832920cc9ce25047ef723a0590cac7ee0ca48231dd88791fbc3e212b93462fc8af68af8c3e12987ee934480f01aa2691fbd9d28f9877612b83e24d18bf201a825689a432b0f884ae21f808201a80d21a4841e0ca47cb4cd872a1d287524db469701a8d290eec01e2ad9e4a0ee9bc1125c3ee125869619f99bd1a5da121a599b1186c7ca44086191f2d92664a864e646449712599391eccc328de46bb12b86b91c9c7264f0872a4fb47271d287264ef476702089da5bea35119bc66e879434b02083491d8d24603e9f161a186826e3993d1d7e2d63cd474712b915a8b4849d19ac74663b866a6344747193868263747072a58aa271946f35d797765b9466f1a1866d17fe0ae17f46ef2a09d451a9c01e30f97c91a4cba628b467303e86c21a1993d183d5366b2854e7e445ef17b9aca194995917be1c6153865262b45e71799535142d5366c0865214245e76c086566d745b319498d9142e1c665744ef4f8817e56644b71b89a4510bc01e006806a03497125d29a3a194a39664f82be29e8dbe55640ef23f942203b41ab020806a034840e5d3a0da84981aa19fa0ce67287728f99d29103c78206743272908b8106fd9ca8358686836419f1999196067855a5a098b1067db021939b1903ecda6696401b06780fa0068b6d067ce8603ec01a12d403f19c981900dc412102a25674e401b006a4b6478401b06f842e03e806a102803e0068036103841613c8326067a00a0ad8cba2384327102840e13c806a0348bee104801a2f28416830832619386e61958cba3749a3106fc42e01a80d213b81be1c144ef10b80fa01a80d21c18be6104840a1038bca107872a35ea0da491971a1a98d2910bc42e209a47a10bd1f639a91fd06fc40a1038416107872a69b913e68a40fb03e811b01a80d21f6800503ec06a24f913100ec01e1049ff100ac02a03e803a0d340ef0f8806a7c2810e00e802e54e84aa2eea359010d5a600293e500ec01e00888b100bc4fa8d784ed007d9fa49691de00796ce7bd801f01a801e00e819e03480422f88bc600b842e1f283e6017a41a8008d2a117a2e500bc06a007803a06780ee2248be2223853200b916216c89e100bcbe201a803a14c801e067882e1428be201a803a14c80420078bd62f1a002117802e32e885e7da9ed100bd1ce01080ee0078bd600b811a1289bee27b8d6a83481bd16ccd62142c06a034801e2f1953e5d3808211740437a2806a0349dca1f880067a2806a0348042142801e2f8803a2f1808211791aa10b853234a9871010c0420f696ce0668f5d010c3ee14280ee2e69d0216c842e01045b301a888a020952216c822277245b324f914d010cbc601a8be234a80d20078bea010864211785e621a974e77289c262e85b245a91fa206926916ccbe200e85322f18d2a03b88922239d3239a923e3428d5616c98da1bb98a5179da82034450b007803a14242631d7826116cc9e227c8fa1169c9062468ab5148c412468451737f850f1c787721c644eb1e5a145136d6a65c344971459929112c5466568a226b6443360986a10f3cb62066873a2e9a3fe1f98ad60a0875271343b766a855667c4393209859a21e432b5ac99a907adec20ca88266dd81ea43b92b237d887a07683e276f83928dc812d0e4d2b273a8e6a2d78ae64c293ca1d489b107ac32a6dd8e7e39a8b5e07a949e576836a29893aa297908507ac06a24f82226dd882639a80d22d78df673a887a2b9a3e64c28e2e45d8c7e07a936a56c9106039896627c95c507acae630f8df6) (ReplayFast.packedGroup 6 0x1a808204289860c3869246a82de4f980f20d9a0364b6817220b8b9e1f18df6762a1220c09cea01b91a607e81ee23b99a252f812a6ab891657282be5ee83120a440c701a808204289860c3869220b82de4f98b9e08983de4b681720a28df6762830278d8c621c795ca0af80c60a18cba7af984e52c84590a2c0820b7810a261956201a86920b5882e5678d16205840652f422702082de558806a04289861a482d620b80f20d99cf65678d1652f8dae87b40f302086920b780824f9810a26182de020806a1f182d638d828a3bf8f023c28eea4098ed243380f256e884a3668bae042898620b82de02099da38892da32da02256b40f3042898620b82de020806a44292da05c839a52f80da08981b67629e9256782ce2ac80f2933439b04289860df8b9e0b780820069ebe2468d9a48995c90a2c2de020806a1f184ca2cc410b0b7808201a801a1f183a60e693e6575836a38d85be4418cba2b29ebe366810a4d9909a5728fca36c8dbe0a28d16239a02617795b9042c36a0b7808201a80ee79892da042959d16fc0820b793e60da95d601a801a16f936603b8af64b68c3e1328ef63c082163b49f62922959e558843a73a9c5646c8db256b88e680895b916fc0820b793e601a830e0b485be57089123c48efa3e989f24b6491302082de4f995d60e99f5e207828a558842227c83e516fc2d20da82de020806a1f18b8e0859f7a4b685be2444b8f0b7808201a836a1f18ef63e98b338ae92da244c9fa56e439b02086910b7c08292e808201a8e6a34689860e6836a0b780ee2448b3256f9ece90b4b3327e82dd0e6c08243b42df02090ee2cc80822e38d1a261836a2d882de01a80821f181720e68ef63be82164149f627de9de657189ee56c4b3307a80822cc4d1b020819a43b4d172b2885d24acae638a8a4624a498702089865184d0f0f59ee50d8c3622ed4d076b99b5e15398cd330c7fa3304cfb30e84562a64cc302a983124dcca28a1404b15980490a8c2d274f41b32b98dc60a886d21b68cc206c453714d893505bc53605b46a714d9685034c6a603445ff14d85fd00bc53600b4cf714d8ecd148c52203442b314d82b1338d4120344a6f29b80d1111c536111492f24b80d10a8c5360a8406b01a80d10fec5360fe4cd314d9ec5217c5362174ccf14da111019c5360194ccb14d97a132fc5365ad449b14d849917cc53617c47b714d87b532bc5368e94ca714da2dd322c5364b1444f14d844d320c5367a64c5b14d9251202c80a0344c478fd80d1165c5960344c378aa80d1307d6420344a872a180d122cc8b2034432f14d832d304c5365734bff14da2f52fdc53689c4bef14da3652fac5368be4be314da2352f6c5368384bd714da0f12f2c53683b4bc714d8ff12edc5367e64bb314d91652eac5368034ba714da1952e8ce82034488b22280d12e5c5365f04b8b14d9ced2e1c53663e4b7314da4dd28dc53628d48ab14d88a9144c5361444b4f14d9c812c7c5367424b0f14da0e52bfc5367e34adf14da4192b5e21e0344ac714d8cf92afe03a0344a9f14da22929ac536899458716180d1299c5366d84a6314d9745297c53649e4a5b14d9fdd28bc5367d04a2714da0bd281c53680449e314d9d29265c53626549cf14d9c8d270c53641249bf14d9bf926ec53670949b714d8cf526cdbb203449ab34680d110dc436034445f14d845d162c58a034457f15f80d115cc572034445314d8451115c536115496734580d1256c53634a453314d8531250cd2203447fb14d87f9062c18a034419306480d1147c51e034419706580d1167c59e034493f14b804524dde9a272a0ca2df9b91103c6b21ab840d245c06a03697fe73898b114ed73e5d4853a5c4416f26e816d1d3c06a1d3455b62b85466b2431712da33e1519ace0c5995913bd8c21519add12dd7a615197ed0edc3b66d4444b1129141103e0161039141112c9161579249103c44a49243b71529add0a2d462575881a56742470ed99e1067c19e01a80d2230806a034819e103974d06ac12e0a2828e76f419f1dd819e06a8246103c25a21e42471e08776020806a03484b610384ee156824662e98ae1b898b113bdb026d09b1a1b8808201a80d256693e205f98c512dda3e68e865212d988a6a186e213b44b712d8247342959906ac77607a824606a486f4419cba0a0895510bcdb236f85f90f3d2b20a081af8ffa401067c06a03480ee02081ae1e082460f390ee76f8956067893d0f3c7c6020806a03480ee06b877609181aa21b83de0f389fe2de82222b98c3e096842e26189363be905272f8ba22b3935d10bc7821e38776020806a034819e10b9a3d0f3c0ee0f392b121bc0ee01a80d2020882206b424721b878202080ee01a80d24ac8692091819e07aa3fe68f872e273486f01a886d091c77601a81aa091886f32e83928be424702080ee1a4a40201a80d203b80820a081ae1e0819e1e4878e1dd81aa21e825a5d2886e5c49a3e64f832617d83621d6872e10b82be7e6824657e41af)) (q (ReplayFast.packedGroup 6 0x20801a03340eb020801a27c8b9a2bd80b2025857e24b856a13fa0aa041a0429178152028a28a2029cc290e9e020c98dbe1fb404f0128af602c8082006804e15f858624ba11a280404f0128af602c8cba0258082006804e01680cf13f9852041851e011405b0128af610d805a37d82f27cf84de143405b020a11e016404f0128cba025808230d84367c9801a0428af602c80460139c520b19f4a28040a31478b9a355894607d89b2873816227a877e2ab8a926e4832673f405b0128af602c8082006804601a851e0f88ce221387c217d834d013dbca04582e6714a055012ccba01a83ea798806a0fa9f0e020806a0fa83ee0438cba13f843671ca1163a78c4215f8566089821e2bd830e12b8e02025801a0129c520b18a1e36c80ce35b88760e8884e81d80a201696da01a884e02597ae01380ea3ac8eb63f48f9a06388a26be9b126cf86e22478769063db526d290ae6b7405b5b697ae62f805a03a8eb23f488a263040cf2cd8b3a1f0884e19d80a758c831d012c0820438cba13f843671ca11631082260878af612b8e0200983820a78dda08a8d8235f804a12a85ea27e89f233b89fe23b8eaa5d996ca5a680a66f9409702580ce020818d03cc2f21c7948e3d4a1c1033c0ce01a94c5033c096020801a033888a3618d8e2a6806a0c49ce629e9df622f80f211e9b12034c0421d287526c840cf01a9b65027d87e1959891025cd62034809e2a699020109a3e7c58cee69280ce1d28095033c8826409b5a68d9a563358402020801a01a80f2693910e3138c028709e7e17d8d72222409701099027c580d268f97165c482020278096020806a12b875235a80ce1a291c26c8420364080d20808d6a6934203020801a01a82020b388b2130838a0fa830221087210e2c0d264099a90b3cc7e640806a0e2420331f990201a915a08084f239d420331f806a64080d201082022bd84f21f29a3d080c08200688b238b40d3034820201a9e5a1a240d310180d20278a9a33b8202301858a01a83aa3ce903e1a289660258e023218c4a31382ce5dc8b9a35642cf02082ce2768c7e02599020339f1e0ee40cf03384a1101c0d202082ce0278a9a33b82023018c7e162840610aa14e0ee442b640820231f84f201a80d239d440730190723ca83a90eece02020801a3218c4a2228db20af43ab10aa12e62f40d3020809e276820231f8096640915a12b8c7e533a02e03380d10c1e04660240d3006807a50e8bd27d4a13e034420308083060109b161939afd0b3c01a22c82cd033c01a03380ba13f83aa7269fba35f88890eac0260038a3a3758af60b0430725089660259902020801a01a8c6622280f22858c66020801a12b849e128888e0c1918e53384728c1420335a80966d6806a6a69ade3589b5616b96d9056c4f6080409f020809e006831222c8a9a640806a0109ce611e88be60c8afa0a3999a653864e663409f0c48082006809e36c81590e6e392578431301a86890bdc9f2587409f01a868a0bd8af6020801a22c9da602742f7020801a22c806a0278a9a3409da601087c62bb8ae660c8e8a2be891e593828e32c9b222c682a50b7c0424df8b5658a42d781184d268f42cf35fa0910a9c0421f18daa2da85790a4cb9a274428b2629bd9025ca9a025424b361a3b9063c942006a37a3619c22056cae603440970568096020801a010806a1a2891e60c88b209283ea6c88282648415b35a8082006806a056868a22ca14d056c06a3a2983224780960a2858a0fa818e05698690a2c06a35a8d626408082006868a38088b209283ea67b97be66a9a8a67d424b1a28d6a8534203834a1c107bc34e1f0418f27f8d6201a8d6a6d6990255a824a0978602063810e078cef2870418f020801a01a82be842847e2228a7a1a2415b05d955d03cd4de870409f2228e3a365409702588466d6809e3588605027c1e20808a01025c1ee2b88a0e0df88462e79b5a020801a025924e0ba88e203c8b2a1f0815a18e863e027415b2508e0e222409f00688928478485025c9422598ae2283806a0df88462e79b5a162808200699e61a682f62ab8ab205680962ca87c2847809e12183ba063409f2b882b628f807a86a40972b8837e2118b9e00680961fb9f523278d5218182a66e9892a02741ef01a837e2118b9e020801a2e0896625080f21a682f60af815a1fb8bd28d481ed056c9ee211806a253815a27f83a907bd9020208042190999103cc9ee25089660df88462e79b5a020801a49382ea2bc81ee25387ee2f48d528c480f27268b428d287c1098c91e536422732e93d107ec29e011410b043826101bc6021dd8609010c0820b7806e01040f3020801a6d6a31e22240c7732856e4038e46704406f0b78082042898601ba1be4d9406f02082de4f9806a042898603c8366031a0364b681721a48b1a2c58b062e7801a1f1806e56781fa7af8d9a08995ca24695ba34285d621242270a192266ef883907ec0820b793e601a92da05c830e52f873e03689163d397fd01bc0c6) (ReplayFast.packedGroup 6 0x121c096010841e1a9a4e62fd808203b89e27f386c266082928908cda010808265f86661dc864265b839207a8e5e54342af0ab9c0111fc4d643f447330ca0927d19c661a944631b68662100445b1e7879a71941c31d0945a0709485113d58252281c251744372b1925510cc43263c8e0a639443338199e910ac6fa10a854613b8e126b3442b62c8e12630441733982710cbc32e004999d101c17260f4403100840692e95a5101c06a01080aa43b44030028e864f943eb20fa2310f3c86200143bb7628b3e42e43ab23080690e8c7b601a438b11380690e0c7fa025430f25988090b3c5f201a429714480950a4cb4e02542732b78069092cc56006422b1fa8019089c416361831d086c4ae3d442032a8883507de2a289b9f2a46041d30d39caa0c741a32caa399063d73e5d4854a5da416f54f8a6a807416b5c497521559769058d86a678855266a41533ed8dd5043c19a4f0410b0f887bd03ccca28d540bf28180822dc88aa2c7807e04280ba043a36a02f8e0212b997a1a98cba254815102fc8aa0208b1e04280ba04394b28da804203c86520588e0212b9b026be86a632e895202f9afd058c10e52c8b7201f97f9043c0ba0208b1e2819ea62cb810e2b9810a2dc807e0048bca22a804232e84fa4c289ba05b8509054d9765ee80be65c40bb04280f20208bca22a8b7228190d2375a2421fe81521448fb622e80ba209a245054c7fa004804214285322b79c0a05881521fe80ba3eda2ee0a5416316c985d042c10a3108d0203c8a0601080822f285ee26e88aa4348fca8de410b2dc807e22a810a8648b720048d0229689e622a410b2dc801234088aa05b8b72004808289085321e088aa03c87767028dd60428bca0108a061fe816202e80ee3ed82966128652626416301081531cc8831042c0f22dc8012020804211881521e0810a38087321fea2422b7870e20c415334080f20208bca0108a0617b8d8605a8b7205488a9042cb7222a807e118a192042846203c87821dd870e02ec04202e81ad042c46203c8b721e087fa1dd870e22a807e13e80824808bca03b810a3758fb60a588321b986ea635410b7c788a903cc0822f2810a28199662dc801254d80f222a816205bc4e22968d6d058c13a054c07e864413b0f3804103cc08203c8af62ba8dd503cc0822f2810a2dc807e28188aa0d68ab21fe80ee7c792b23d9817203c411729f8d6d042c10a0548116043cb7201f800e22a813a043415328180822c7810a2f288aa1068d9a677813a28d8d7e0548dd605b8a8e2ae816201087c61a292b606381d23d992b230681729008282615418f0f980ca4ac88324e8934e0a08431058c10a677813a28d8d820208b1e0548c42281824a2dc80120cb87c221a8689054c8aa04299de04e8a3636089da1a98d7e32e8e2e2a0828904ec8aa2ca87fa21a898a14485762e087c23f289b9043c98a02085121fe86a60fea1928d491aa3f284a9042cb2e0428a361a989fa045a08a1fe810e21e411728d8d7e22a80823229f1e375410f21a99dd042c78e0208bca54d40f3281984e01080f236198ae19498b103cd8c62dc807e28188aa01080828daa2063f2a19232e98b235b89ba27085ed03ac53693940cf578819a4fb40bb1cb8831027c66a02740a35c99786193978d01cc0820128af60bc80a637d804214380a27cf9cf201c807a1c5a11620f805a7ee40a302582f237d8a32020804a2bd80a601a83ee01d80a25e4a1c1028c2f20258a3201d835a61489ca14380a27ee8ab609d883e1c440a76db81ca0d640a30bc850e28c8096020801a01d835a6148586272848a7ee4077094985101cc78a1dc86363618df60bc957e1438a3201a804a2bd80820069f3e73c869e90e80ba01e8a425ed8dbe011807201d848e03c407702e8d860128096020801a02984a101ccb52726894a0c7404f8478e9e91f404b01c8436310857e159806a0138cba0128096010808201d930a2b982be247937a647993264d98462fe813a42b870a64b8952428407701c806a025804a0138cba35b8436366804260c891e0289b220a099222b98c42020801a475827229086d601d40a301080822478afa6c8937a7b7a04d01dca1a0058032009806a020801a09d82be09c826e36c8dbe0a4a2c2086a41201d8c6a5bf8ab501dc34e14887c101cc04e32e804a010808213f8076856861a8478df601c407732e809635b84f200c801602889fe27d89ee06888da614407313f84f202e84ae02580820068042856861a84787821e28702614858624b807647181a266a80725b8867e5c2407301080ce23c85a66e480722878b81033d70619f96dd01cc07264b867e68240a332e804e0059ed203384f213f809638b8d6e0958a8e31b80a1033c4f213f809637d8df235ba3aa1768ba1013c04a010806a01382e66f29cfe0a7891e5938afa60c8ac23238185028c0966148c3628ca3a9016d6f65c2864e5c0404f0128af602c8cba020801a01380ea033843601680460f880a1033caf602c8096)))) (q (q (q (ReplayFast.packedGroup 6 0x2df89ad12fc4be68944d777588de83244bb02f8042137878213540b307e8aea02c41ef0f881ed0cedace6c785ba64341f3762884237d8af60df82ea2e78a0e66884ba0ce861e07c8a4248c4533608a02e5f54523179860e54d8656341451f020966e2279c61144caf60ba80a5142d31e066937d136c0425d2878213644ef0439c2a06684ed07ec2aa07e44970fd9929117c08a30b845d06fc49601040eb010808206f80ea529402b006802a16144fb1c994024fb97ea4f544df1379509135c0be01084d654d44f703b82bd13bd3ee11993d5138d99201044df13786861949b05137d9821959961135cd061a1a1c665644cb0108daa04b44c303b87f90ddc3765cf43631dd87821e38361069caf606944ab102841254144a330f831d00fc03e1b28401123e032043446b058846a10044472c98e91108caf623f43a71b384010e4c012115410f04394d909ac26a4c4403f00f99850d2d80e39398010c5d6aa5d485525c4430333c8cda54142a71f7840109ac26a0028e7a4a1426b4ba821b09a821a3d9426b0639271086c21a010806a02a9e1d086c18e01a864609a82a6017a4e678783160a0819a1aa842a342985e0af8ae663a872e1d4821a4c2a16d0a9c26a191801a063806a7878c0e1f582820c58b9e0df8e3624693060af82a64179d5640c821a3c28df60c0838e28c854e656431739a92a109ac31601a9e1e2de87d677e881e206826a10882190c5c18e0e983e50a4ccf235b424b2e48dea0b68f92535421b39a92e1063ce6a3d9818e29e806a111824a2ba8a0e4a192da3039f1a0a482f237d9e6246c930a1438a322e2a16e08688e60a5c05e93994a50a4c18e01a8f6611192da4a18c0e86f92a22ba92e2206823e85b8cf61ca841e5c79a6e1dd877e316924508fdf1a29e806a111824a7af8cba2178dbe8b088e60178d6d063cf660638e6a4c1806a1f884aa020804286f843a4a892e2050c81a050418f39a928505bca0e5cf818e233816d076d6aa5d4855e5da417f5cf816f5aa85465d441235d0971614f96ad017c34a01a805e10a812239a92fd048c06a0d2805e1238429017c4a20d2839208f806a03b84c205f805e7528c3a117807e01a816e0018c0e0c59361017c34a01a84c205f84a201784b604880ca561405f01a805e1a984a207682920a5a352336859a2b984c9076c06a08f839249186a6010834a130817e12880fa1d88e0a07a965e37d81d9130d2b201780ee128839208f806a100811a12d924616689561d49dbd12dca2602f9ebd128c34a0e4805e08f806a0209d4a12880ee12d84c20019dbe35a825e3888a060c544c34ac84b702084ab02a8069128c08201a842a02a848f39a9a7910ac736503817a4a1440f020840e752434b01a84aa0d28cda256434b08f98b2123806a12a842a020845e01f801601784a202f9ebe1a9886a16080420e4823e0d2843212d864207a9f825a2958e6d18686618985912dc66e44d8652637434b123806a12a842a020845e005805e12880be7af86a621a8582010839213885fe0d2864219b9b46550434b017842a128806a12380be7af84aa25680822c7858221a823e07a9c061c38a561e1834a2e096ba5af9c2d10adfee01a823e0e498ca017848e12898b212b885221c800635a842a6308c4e13084b601fa12a0978a9e8cb86463008c8641d8f9a184876d130c06a62c885203584c2156864a392a01628183161db8f9e40f8c9223c88f6707a32d130c06a21489ba8059c9619e90761008f9a1ab83161db44a308f8392123806a12a845633283fa2898082128800e5e5868d128c00e12898aa632989601a98b213098e212f84b5130c06a16b93ba1f898b509ad27e4b481ea0668269123c23e017839212a806a4919d4a020804221a83fa1a9895a6b58cda12382963768ae61308d6a38b8df61d1875e25585ce066954d132c06a08f83920179d4a21a9ad60fe83de35a824e38b860637d87463cd44c375280823768ae601a80424918cba8d38e2e0978aa2130987a19f984d130c33e822876512acc3230e848f0e4823e01a924675280fa010868261e409f027866a620448b525a182563439333986960e48ce618986950e4cc323088c3a2ee848621c9faa2098392591849d121c856010439313c915a1f94163118862a09d865a100405f01788220178ce601a895a30e823e058405f017887d048c06a05f8122597405f017823e203405f020806a2a783920178be227c887a20a944d0e4c06a0208a9e0058c3a1a9895a337882e0df90ba794423f01a823e2e1887d08fc0827f38096010a4e603b89e208f878215d999108fc082025a4e603b89e22fd86a67f380421229f16190823e0e4813a121993d08fc0969398bf61a9804202080ee2789fce122908a21e823e7c586422fb83fa12386265e285fa128448f025808293980ee0109fce27892b204e81ae1f98486651448b02586a6939808203b89e27f380420a48c3233789fe282a3ba2cb848a1f0886a186448b02587722e18879) (ReplayFast.packedGroup 6 0x1285127fa83b200c89f627ba04230d88b501bc04a0ba8b9e00a808e2bd80820068df6798a46e3098a0e317834e07c850d012c02a02380820de83d6013403b247818500ac0fe00e80ee023801e020802a164804a01b810202c807a1448b2a2cb83fd040c0ee1dd83c6051a1c101ec06e012809600780fe00a859200e80ee0238d9a010808202c841a6ff85127738622213a1c2360891e1f084fa0d98b4a2698b7601e828e2be407b01087c60e58efe3de807a1a840b3025985101bc04a00780fe00a859200e815a03b808e2bd8082006a29215c81920628196161806e0f88a1a0b990961af8c162e080b230986ba87040b30f880ee07b87ee21381e6253404b130803900ac03a03b87fa00e80fe05680ee023801e020801a02594ba02c81ca01d81020448c3600a83e2059819642598325938e8a2be8b7a01240b302380fe007803a02c9b6e04c80ee52e809627f89fa2bd8c3e020801e0238c42106a1c2006983201e964e3a281062be8db2050952d02cc0fe00e951a03b8096056808200687c630d8166064819616198320f88e8a0b9909609e89fe2be827e66e80b1056c0ee023801e2bd8082003a2be88987fa025815a0968c35056c01e2bd8082006802613180ee8708592213814724796da01e839a5fa9b0e204897103fc03a03b808e0de87fa01c407b03f804101bcd7a870403b2bd8c3e00e801e020806e056843a127808e01a8b0e01e907a0108146199415b00e8082023801e01b806a2c38af630f801a36c8dbe0c7834e063815a283806a290804206f852e0d88c825d241bf529a0ce8368bda1939715063c8ae017403b01b807a2bd8c3e023801e02081be20a803a129a2ce0bb835a10ba22100ec06e20a81be020808e007806a2c3807a41e8af630f801a00e82ee0d6814636c8dbe8c4852a0c7403b01b81be020808e007806a2c3807a010803a199415b020808e007806e01a8b0e030403b20a8082023801e01a8b0e41e8af630f801a0518db236f829e0aa85fa00ea311051c06a01080828328c8205189561079a3e12f97d1051c12e01a804208880f607f81723bd886608594425439f62532406f06381be023801e2bd807a7fa9b6e30f808200687fa02594ba614808607484a601ba0ba0b9835e0fb884607b8caa056406f025808e0079b6e52e9852020801a36c8dbe07ea2c2051806d074c01a88883c236c8dbe23941bf20fa139063caf630f808e00787fa063849e4239d8a01c418f023801e2bd807a7fa9b6e1339832002818e01083ee87090e65b684660e6418f0029eca010848e03384ee1ca9a2a5f984d20389a6a5f740f7063858d01ec082023801e072807a030c666010407b0308082023801e07280420cd833e01e91aa845805a24381e1030c01e020808e07280421998af630f801e50e8082023833e01ea11603d8cb673980c22a889ee27d8326748874e87040f7020807a845833e0cd8af630f801e50e808e072801a0eca40a0b18dbe290834e03d890e030a1c201a8c820d8a44d03dc05a010408f0238042020806a0078e222e29f160239df637b9daa38880ee7158af602086426e38026005809b1fd8359023c08e0269f16010408f3888cb61e09c561e1809a1fe80962bd808261480f60238266232897a294899a1bb8d9103dc08271580f67058a7a6e340f71fe8782026809661481d206587727b280821fe87820268096614966e32d8786007804287098325938afa038828e5ee80f669f81bd074c0821fe87820268096614966e32d80420749831026c01e2bd80420209bfe60c809a7b289fe27e8e2275b8a56074cafa11e828e65c409b0078082087809a0fb8bf1026c09a1dc801e8708af6769891e60c9c560ba9e9206680ce8b396360748ad25b641d31dc87fa2b58d66388409b2bd9da61fe8566025809a2ca9f2e38880820068c2e050c31e3598445026c0820068af6247983276987fa025801e01086222be828e3888c2e8f28cb60d3964e7cb831e0c3809a3a288fa7dc409b24e8099041cac2010828e1f18daa24840ff1d2872a0e640b300280421f1820e58195de050960d012c0421f1828e226839e28a401f7af801e2bd80420209f1e32e930a2ac8dee424804a01a80be08fa3522fa94a683699ca2e98652190a0cd012c01e7c78ab24248dee2a88af64c2893232e9f26069808200683ee1fe809635b837e01288963108ce213c8c3648e924d012c0820068c160c38802280401f7c78dee0208df62a88a96069801a007833e04180fe0f89ebe38582ca1fe804a528a3aa8da8c4229081d202c42cb020806a21e882a2eaa3a9007debe7c79eee37b8aaa2a88a962ac81a62bd80820068e168ca84fe16090ea8da8a063108a46290804a225834e395837e343801e33a82ca28043471fe80490b7c2de0399609073d112170855e445413f15797a502bdae26459a9e04f85aa02b8c5207383466fc45536ce9b5e1529ae5153c82e1eb45471aba2e914fd6ea5de8a225d8453701a8536103c40e04b4537)) (q (ReplayFast.packedGroup 6 0x10a0da8358e461a09729023c02a71980e9016c0760058e3a285802a01080821f0886a0eaa44e7c5805a11c407701d808e02089e271789fa2e940771fe808e01d8992017407700a804208b99ca04e87fa01081aa02087fa00aa0da010865283387861e2887a023801a2b9809e0f9819e01d859a246979221b409f2e783de316402f00a92465298042199802e19c408f1fe802a529805e3478d120488376010808e199878a1e1802e25d80fa82384c9023c7fa00a94a60178d1e3449246150804202087c60af808e06b92b21d6872e20c81ea209968a2de8e360278d9a8259f4639687c243283667ff409f1fe802a529805e01081220dd9f161e287860a2409b0ad88de0b1407f23784c901dc25221e402f020a096023a37900ac02a00b87f901cdb2239ba3c500bc04202087c600b8ce61e3805e01c814e7f39d2e25f89a226787821e487065b0807e30c89da2d48b9e2a980766f58a4e6bb827e03b80ca028808e28c81ae01e92b220c89f62de872e2069c4e5948ace5a2407700b80721e3814e1e4878201f80823758076026407f017897e26896c226780827f39d1e138807713d8c8101cc07600b8792017808200687821dd8d1e026809e02f8452667832e01c807e702812e13280f222b8d962a28ab20d680424ac883212c81ad027c0761e080c1026c02e1e0808201084b6199408f020801a023407700b805e3398082006807634780160af808f29e8ae6128407700b8792017878e01d8a0e0238b9e0a2408f00b805e27e802e01d877621e808229a83e60cf808e5e491ba1f9408f00b878e0178792283828901dc78200b808229a80420af8dd603b890a027407300b805e02080be56d999d00bc02e02f807201d8016020801a01087821dd878e13686660af8a0e29e8a422b98dbe30f813501cc77601d807201d801621ea15e21e825a0208076005878e21e808e3098a761e4954a939408f1e4825a35ba4e60f98a5e32b898e2e7912a0f4407b1cea40501dc04202087821dd878e1e4802e375a2427d480ba283807621e86665d2827e28e8a422ed8b5214992b2023815e067811635589ee3d98c2648089c616d860a31c8cc62ad84e611d8efe7e1826e0cc830a3ba8079023c02e02e8076020877621e8dd6283a2421e487820108666290974a2ed92b2149827e00689fa27d8f6605c8c723bf8eea01e83e60cf81fa2199f861f9407b01083da06681ae08d87e670288321cb82da0c887d101dc14e00b808237587921e3877621e825a2839aee9398c8222e8a82552402f1218082018806a2c780721e08776010887a01d84de2f58ca635b8a5e00b807a86fa32a29685da27084d607a826a10a8432122407b4759baa0f9402f01a80ee0979dd6296802d01dc25a2774073018848601a87820108e222f584dd018c7fa00ac312007c06a00740279088399007c91e007802600a8082006837e2e7891900ac01600a83f6007850a01090ba033872e060802a5578016007850a00980421f1819a584806205d810e0369e1900ac01e00a819a60c402b005801e14280261f193fe018810e27f960a03980420a0807658d8ae62de802a788831a2c48ee201c912257840732b696360b68dea75982f500ac0161428ada0438b9e02089f242e8fc658780ce70a95762d988d65ce8249009c016007891e60c819a02087c6010807600982be4de8496043801614289fe0b74027247801e60c819a02080161f1804201d937a0af84960079832066891e00989fe582402732e891e0079832066962a1fe809635b89fa27c8d2e3a280c6587401f009807a00587c600a801d009d832002801601087c60188072023803a009955e27f964e2b68c09023c0162d6406301e808e2478061023c7fa0258cba35b8d2e2b9930a00580420fd89fe27c9832247964e066850a0338ada58d846e58740632b9930a01e80ce1fe809632e8d6e12b801614280421cb8d2e1fe80961b1808200687c660c819a0a09636483921637a8b7a38d808e3668dbe21d95762058e6243590da3be8f762c08f8a0e383961a882e2018a43e0dc836e7a1408f0df8b9e34b86c62b980820068e1e7698ab22009ba278f96121ff81b62758e62875961d01ec3467af407700280064df82821d4872e09895e27af9f6a4c28d9a5828ae658a865e51d807627e856101dc00a5848382234955e23e82f501cc07200a800501cc016001406f0a4953d013c27221c404b18c831d00ac0d28704027247a1c260c803a6c8836a284401f247983200e8afa0479b21005c02a020801691b8af6007808e0bc80a67988c2637d804a361801a01c850e1e287821fe8c6603b831e06394a6316806658c8ebd005c08e007808200aa11e005a2261e0802603b87fa025a11e0b98e9e2bd804e01d8359009c08e020802a84782e600580263a78af6026808e007808200aa11e005a2261e08d86006806e01aa14e2e98df206394a501bc08e020802a01283ee013404b023808200a806e86f87721fe80962bd801e8478e9e) (ReplayFast.packedGroup 6 0x178d121084057008805647c811e0178cfa01a8a2602c89be033892604f810e0f9a1f60ab80f602392b1015c02201a80663108cbe006802201a8066310845600480ce2c39ec232f90d202c89be30489b688f80ea0f982ae03287fe01580d9019c06a01989de04780ce01680da1ff882e2098055019c062050404f0138019008c0b2008806a019814a2f1406700889de019805a20b8826008808a033806a02880be26e9ebe0018f66550807a06e8a2e02740a3102806a016806600180a204b834e20b8022033810a02b412f0018442310840219e814102bc06a00184ae32883b635b8c6e353800601a809e02d8e4e818821a02b81c64a9410b0228fce27a8cd102dc1c239a844d019c02201789a20169d2e2678c3a7f3882e209840a01a83e62f182ae052812e01982020698af638986b203040672f1814a268899e7f382ae25f8c3a34480662cd80be26e86ae14f40672f1814a10280661fb8b421e78ca204e8fe61b4402301680b601a882e0088152042814e01d88c5053c0ba110840a0be8d1210892b1042c0ba054811e10f8442102806a05381561b4862e0699f320d3835624f8109055c06a28180061f89ebe201415302ca1a201640570158f6502dc05e008c01a016840a02e84420088f667af8cba36d806e35b831e09c842287a85c624d402301a80da016882e209811e00680ce1ff8022015a19232e82ce35b4057001801a140954201e883206ea3fa3c69d9617286e662b855e6c0402301a805a00180ba10f844220b801a033840a299805601b827200880b6550807a86081ba157991502dc89602d413b0d0a32a0cc9c99047c11e0168796006411f02e805e01a805a1e5879a1e7813a047897614d414f01d92b1051c0ba1ac86ae01a8e2206c814626f806a0168796103414702e86b27af400300081cd050c002154406f000806d04fc002153413b000817d04dc00212a403f000803d04cc0020c541230008349047c0028a3411b0008301045c0020f3411300081f5043c002068410b0008109041c00214e41030008a6d03fc00213a40fb00082b103cc00216740eb000a05d036c0028bf40d30009d49033c0027ea40cb0009d81030c0020ca40bf00087bd02ec402000811902cc00221f40ab04f980d029c00207640a36b3854a6c6409f645854a642409b00d86c9025c0021bf803d020c002541407f3098225019c00233380662778bc6022810a6e48546434816e1bc407700080a900dc00230c8a0601d9d4a5d68316339895a330808201f83a200d92560164037000808201f8036760407f1ad87b100dc00228180763309d4a3398c32020803609c882e20a8156832a10601f80ee4ac8f66023d54201e817286040830008a0601d9d4a3398c322568cc225b8a420c5975a495887101fc422229404f000804d01dc0020218a0630c807e020899201d895a8518cde0c98bfd020c002285853a1048ce60c7407f26483f901dcc32339899225640430968041018c002292405b0008871014c00219683a5007c01e38840430008245001c002001401f000801e32e8a62118822a3268caa1bb80422b9834e3168002541814e27e89cd010c0020078cba298846205880420008cba0078a625418c9a32a814e241816a1bb846202180521b387aa55289cd014c002058846211a83ae0b04043715a2c5007c0020078caa32e848254f84562e280921e586d100bc00232a8cba54f91821788cf2304401f0008872007802b0009181007c00232a8cba1158b8a26f809206c844a2be401b54f8003000801a02580be0208a262a78a6a01080620179ebe56d92b2132808e04b401b00a801a007402b0c4801b00080be0108082006802e12e84de1178d6e02080022bf8bc22ef8bba022896200a805228b8ba6939864227a83ea3564053096877221e402f00680820008b1e2f58d6e00b805203b89fa278402f00080be2f58e222658bc22e580920208b1e00a804214882766e3a44a0ad809a07a887a4ac80ee86f873609aa16610c9f8275e8489006c00202f801a2f594c5006c00202f84ba2589ebe1a240170b58531000c0160008311005c01e000c00201d802a1fe80ee0a5400301d801600a808201087c6016801a8248dd6374a0da5298aea8218b7e309816609f87fa03ba1be27d89ea30a8d2e4ac807a3d980020e3833e3bd8f0213f9ed63b487e6781875658f401b01d802a01087fa03b801a836a37e835878a1a0971603a401b1fe8076005805a00a80420208d1234792b202781221d8802e2098082006805a1fe807606382f21458dfe21e807e52391a66ae409f1fe80ee01080822678ba6268889e04b84ca82e808f0a3998101fc02a2648375016c7fa38e8bde2858bc201d801600a80ee0168b2e2ce87861de838621e808e00b807e0cc952a20c408f00580420208bda6bb8152664407f491a0c21b89ad5016c07638e8a1600a805a361808e529812203e897601f408f00592b203b80420238b22027899e227851e04b84ca0a396f1027c02a))) (q (q (ReplayFast.packedGroup 6 0x149e6237d8e2e2b9809e3888072009800e00489ee00f80de001801a3928e4e01680a27d3896a60e97c605e89420219ffa78d4013014800a0008df600a8012739801604a9e620bc9c567c6943a1c6807e003800602a87e20c3401703580063928e52014800a0008df64c29f1e2b9807202780aa02f80ca00e400f004805e00a8026006807a0018e4a01a8052002800237d9ce600f8b0a403901a3258eda00380224c29f1e2b98072027922602a400f004805e00a8232009400b001801e19186de00680120148e02001800a01a81161f3800e0088cba30798666c58c4a1099a3d003c01a002806a00187ce39386de004805e11984ae0458006216800e6779b1a6a380760ef979e1858ec20ce9a5e005400b00b809e1b7802a009801a01180120178052001806202a891e39087e2010802202980320bf80720029f1a164830e00d404302a80061f8802e027802a004805232e8c1e61980960699fe601c808a8408a7100dc3566a840334899fda535402f026801a011801201480062838ae63719eea02a891e7af9da6029a25a39387e23929ac62508966012402b00a801a004805e014800627e89f227f805a00f891e002806a00b8e4202783ca7ba806500bc01a004805e01a807a34d80c5007c032100401b006803e004805e01480aa247819a00e802e009801e06e9cea01089ee084402f013801b006807200b80b600a40331f780a900bc02e00e819a02a402f0068072027802e0089fa64188eda41382160148012017803202aa3020009c5636686f627e805900cc012017802606e9fad00bc0527af9f1e3668ab27b7827e7c99092007c0aa0668091006cace004805e014801a00880aa247819a72f80ba414928a32580024c29ebe2b98d9a489809d006c91e014801a00080e60079e66415802e1009eea0278eea02a819a08e82d202e402f3ba80e61d4831a0a080a9007cb6202a401b2d79bd1004c05200b8e2200d802e004801a014802a3708db68b08c4601680322258dc60278d9a7398055006ce8602c4013011802e00d805200a94ba006805a004803e00780327f9804900ccbde2598875007d9962508081006d4ba00a8c462a68d4a35480826658049004c95223c805200b801a02b809e01180063938e4a2478011006dc4200a401325488f2014802a00d8abe00094ba00b86461688006287896a04481662a180d2165801e006801200899560128422358803201c812603982da1cf81de14197f5011c08e39b926100bc0ce0148cb63268caa00d802a00194ba00b840a655806e0d38bde35289660c380f233f8b4a2528a02030825609686ae0118e4e6838071033c0523268caa00d802a2a68136033808201b8bde23940cf00d94b901bc40a30b8c9a012404302e800201d806e63f402f02080d2010802e347898100bc02a03480ce00b8422225804a0228c9a35480328c6802279181d5033ccce040404b0d588960124043034808209580cd00bc04200b811a2f380d20208992095824218089662fb80528d384a5010c0820348bde2f98bce010896500bc082036811a03480ea1808606020802e25940eb82a8bb226a40db02080cf35a809713f8022005c01611f8305011c29a2bda2be011406f204809601b400b01e800a50640cb0a182a1009c3520324003000802500ec00200e40cb000955d02fc0020ee40bb000818502dc00231d40b30008b6d02bc00211e40ab0009831029c00270a40a30009b99027c0022be40730008071026c0021fc409700087b9024c0020fb408f0009211022c0020fd408700083f101ec0025874077000884d01bc00255e406b0009635019c002578405f00096d9016c0023a240571bd803d014c0021a2404f27f803d010c8ae939403f000964d00dc002330402f02586fe00b403323a849231e402b000840200187de60c4023000a1c1007c96601b401322c806e225400f0459b0d000c05a00d87a61e8803200a805e209882a004802202e840a003806a029804283192b24d1801e00f8c422e092565b08aa223f8e2e33c8cba126824e000404301d806900fcdc6007403700a805e008801900cc05a20a8012008811e01a8b462d28ac602f402b27e800d008c00e09680b1004c022004806a016882a02e895e017a17a041845a02686cd004c05a20a80ba257800e03b806a034813200a87961058436017801200c8b7e0ae86c900bc0360144023003806a0108029003c00e01a805a00880fe1e5879a1e7810602080d2719805d008c03e014803600a808603e400f008806a01e8c2e115800e0198056016801209c8bce1748cf200b84160248a62299800620a882e08180028188cb6280a3ee02a9efe4cc402f015806a01e802202e8c2e11580120038a62019a002326851a01385d227a802e14a882e0828002818a0c602d840501ec066015802202e807a023a0020228cfa0048415023c022015807a017808b01a806e388804e310839101ec0220e28055019c056008838a02e80b2102814604f83e60068626) (ReplayFast.packedGroup 2 0x247800a000802a009801a01180520018e4a00380120058c7e32a8cb632e8c9a00f8022038801e0278902016802e1f69816048840236d88ad00bc052005800600680460038caa326830e02a804a0a9401f7ba8886100831e1f6830d005c01627a800d005c02a0028002)) (ReplayFast.packedGroup 0 0x0))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z249:=zu 5 0 [4,7,13] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z568:=zu 11 0 [10,9,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z604:=zu 11 1 [9,15,43] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z660:=zu 12 1 [14,28,44] (by decide)
  have Z663:=zu 12 1 [8,28,44] (by decide)
  have Z664:=zu 12 1 [4,28,44] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1012:=zl 19 0 [18,17,23,3,51] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1088:=zu 20 1 [28,4,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1270:=zu 24 0 [26,8,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1332:=zl 25 0 [24,29,17,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1386:=zl 26 0 [24,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1436:=zl 27 0 [26,25,31,11,59] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1535:=zu 29 0 [31,13,61] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1546:=zu 29 1 [28,31,25] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1654:=zu 31 1 [30,29,15] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2008:=zu 38 0 [36,34,54] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2023:=zu 38 1 [39,36,34] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2382:=m.sepC 46 (by decide)
  intro h16 h24 h62 h64 h78 h88 h92 h93 h104 h112 h120 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u29 := (R u93 (m.sepC 28 (by decide)) 93)
  have u40 := (R u104 (m.sepC 39 (by decide)) 104)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s29071 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 37 4 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [13,31,62] [] 0 0 (by decide)) u78 78) u127 127),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1577,(R (R (zp false [3,23,29] [] 0 0 (by decide)) u24 24) u88 88),Z1577,Z1577⟩,bk49.1.2.1.2.2.1⟩,⟨⟨Z178,(zp true [11,19] [32] 0 1 (by decide)),Z178,Z178⟩,⟨Z1042,(R (zp true [19,38,62] [] 0 0 (by decide)) u127 127),Z1042,Z1042⟩,⟨(R Z1863 u40 40),(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),(R Z1863 u40 40),(R Z1863 u40 40)⟩,(m.sepC 53 (by decide))⟩,⟨⟨Z346,(R (zp true [26,62] [32] 0 1 (by decide)) u127 127),Z346,Z346⟩,⟨(R Z1197 u88 88),(R (zp true [26,59,62] [] 0 0 (by decide)) u127 127),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R u104 Z2097 104) u112 112),(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u92 92),(R (R u104 Z2097 104) u112 112),(R (R u104 Z2097 104) u112 112)⟩,(m.sepC 59 (by decide))⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [7,38,47] [] 0 0 (by decide)) u112 112),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1400,(R (zp false [15,24] [46] 0 1 (by decide)) u16 16),Z1400,Z1400⟩,⟨bk45.2.1.1.1.1,(R (R (zp false [23,24,53] [] 0 0 (by decide)) u24 24) u88 88),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zb 13 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 44 1 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z924,(R (zp true [14,19,47] [] 0 0 (by decide)) u112 112),Z924,Z924⟩,⟨(R u93 Z1610 93),(zp false [5,6,30] [] 0 0 (by decide)),(R u93 Z1610 93),(R u93 Z1610 93)⟩,bk113.1.2.2.2.2.2⟩,⟨⟨bk1.2.2.1.1.1,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨Z1102,(R (zp true [21,37,47] [] 0 0 (by decide)) u112 112),Z1102,Z1102⟩,⟨bk109.1.1.2.2.2.2,(zp false [9,17,24] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,(R (zl 54 0 [55,50,62,38,22] (by decide)) u56 56)⟩,⟨⟨(R u104 Z383 104),(R (zp true [38,47] [16] 1 0 (by decide)) u112 112),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1304,(R (zp true [35,41,47] [] 0 0 (by decide)) u112 112),Z1304,Z1304⟩,⟨Z2200,(R (R (zp false [17,23,29] [] 0 0 (by decide)) u24 24) u88 88),Z2200,Z2200⟩,(R u64 (R u62 (zu 61 0 [60,63,29] (by decide)) 62) 64)⟩,⟨⟨Z604,(R (zp true [11,19,62] [] 0 0 (by decide)) u127 127),Z604,Z604⟩,⟨Z1422,(R (R (zp false [20,23] [46] 0 1 (by decide)) u24 24) u88 88),Z1422,Z1422⟩,⟨bk109.1.2.2.1.1,(R (R (zp false [23,30,53] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 18 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 53 0 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z970,(R (zp true [14,37,62] [] 0 0 (by decide)) u127 127),Z970,Z970⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,(R (zl 51 0 [50,49,55,59,35] (by decide)) u56 56)⟩,⟨⟨Z268,(R (zp true [19,47] [32] 0 1 (by decide)) u112 112),Z268,Z268⟩,⟨Z1139,(R (zp true [22,38,62] [] 0 0 (by decide)) u127 127),Z1139,Z1139⟩,⟨(R u104 Z1981 104),(R (R (zp false [9,23,57] [] 0 0 (by decide)) u24 24) u88 88),(R u104 Z1981 104),(R u104 Z1981 104)⟩,bk113.2.2.2.2.1.1⟩,⟨⟨Z471,(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),Z471,Z471⟩,⟨Z1322,(R (R (zp true [41,47,62] [] 0 0 (by decide)) u112 112) u127 127),Z1322,Z1322⟩,⟨bk107.1.2.2.2.2.2,(zp false [17,29,57] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,(R u64 (R u62 (zu 63 0 [61,59,31] (by decide)) 62) 64)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (zp true [11,31,62] [] 0 0 (by decide)) u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1497 93),(zp false [24,29] [46] 0 1 (by decide)),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),(zp false [29,30,54] [] 0 0 (by decide)),(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩,(zb 25 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 61 2 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z998,(R (zp true [19,25,62] [] 0 0 (by decide)) u127 127),Z998,Z998⟩,⟨Z1779,(R (R (zp false [5,23,51] [] 0 0 (by decide)) u24 24) u88 88),Z1779,Z1779⟩,(zu 51 1 [59,35,19] (by decide))⟩,⟨⟨Z310,(zp true [22,37] [32] 0 1 (by decide)),Z310,Z310⟩,⟨Z1167,(R (zp true [25,38,47] [] 0 0 (by decide)) u112 112),Z1167,Z1167⟩,⟨Z2022,(R (R (R (zp false [15,18,23] [] 0 0 (by decide)) u16 16) u24 24) u88 88),Z2022,Z2022⟩,(zu 57 1 [59,49,25] (by decide))⟩,⟨⟨Z509,(zp true [7,21,38] [] 0 0 (by decide)),Z509,Z509⟩,⟨Z1352,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),Z1352,Z1352⟩,⟨bk43.2.1.2.1.2.1,(zp false [18,29,54] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(zb 6 4 (by decide))⟩,⟨⟨Z772,(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),Z772,Z772⟩,⟨(R u93 Z1518 93),(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R u93 Z1518 93),(R u93 Z1518 93)⟩,bk113.1.1.1.2.2.2,(zb 31 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 38 2 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [13,37,59] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1589,(R (R (zp false [3,23,54] [] 0 0 (by decide)) u24 24) u88 88),Z1589,Z1589⟩,bk49.1.2.2.1.2.1⟩,⟨⟨Z185,(zp true [11,37] [32] 0 1 (by decide)),Z185,Z185⟩,⟨(R Z1068 u29 29),(R (zp true [19,59,62] [] 0 0 (by decide)) u127 127),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨(R u104 Z1875 104),(R (R (zp false [6,23,29] [] 0 0 (by decide)) u24 24) u88 88),(R u104 Z1875 104),(R u104 Z1875 104)⟩,(R u120 (zu 53 1 [52,55,37] (by decide)) 120)⟩,⟨⟨Z350,(R (zp true [31,47] [16] 1 0 (by decide)) u112 112),Z350,Z350⟩,⟨Z1270,(R (zp true [31,37,47] [] 0 0 (by decide)) u112 112),Z1270,Z1270⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u92 92),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(R u64 (zu 59 0 [63,51,27] (by decide)) 64)⟩,⟨⟨Z568,(R (R (zp true [7,47,62] [] 0 0 (by decide)) u112 112) u127 127),Z568,Z568⟩,⟨(R Z1408 u92 92),(R (R (zp false [17,23] [40] 1 0 (by decide)) u24 24) u88 88),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk45.1.2.1.2.2.2,(R (R (R (zp false [23,27,33] [] 0 0 (by decide)) u24 24) u88 88) u92 92),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(zb 14 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 47 1 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z931,(R (zp true [14,21,47] [] 0 0 (by decide)) u112 112),Z931,Z931⟩,⟨Z1625,(zp false [5,9,24] [] 0 0 (by decide)),Z1625,Z1625⟩,bk49.2.1.1.2.2.2⟩,⟨⟨bk65.2.2.1.2.1.1,(R (R (zp true [13,62] [16] 1 0 (by decide)) u78 78) u127 127),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1112,(R (zp true [21,41,62] [] 0 0 (by decide)) u127 127),Z1112,Z1112⟩,⟨Z1943,(zp false [9,17,53] [] 0 0 (by decide)),Z1943,Z1943⟩,(R u120 (zu 54 1 [55,50,22] (by decide)) 120)⟩,⟨⟨Z390,(R (zp true [41,47] [32] 0 1 (by decide)) u112 112),Z390,Z390⟩,⟨Z1310,(R (zp true [35,59,62] [] 0 0 (by decide)) u127 127),Z1310,Z1310⟩,⟨Z2204,(R (R (zp false [17,23,53] [] 0 0 (by decide)) u24 24) u88 88),Z2204,Z2204⟩,(R u64 (R u62 (zu 61 0 [63,45,29] (by decide)) 62) 64)⟩,⟨⟨Z613,(zp true [11,22,35] [] 0 0 (by decide)),Z613,Z613⟩,⟨Z1427,(R (R (zp false [23,29] [40] 1 0 (by decide)) u24 24) u88 88),Z1427,Z1427⟩,⟨(R u109 Z2328 109),(R (R (zp false [23,51,53] [] 0 0 (by decide)) u24 24) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zb 19 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(m.conC 3 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z981,(R (zp true [14,41,62] [] 0 0 (by decide)) u127 127),Z981,Z981⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [5,17,57] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,(R (zl 51 0 [50,55,59,35,19] (by decide)) u56 56)⟩,⟨⟨Z285,(zp true [21,26] [32] 0 1 (by decide)),Z285,Z285⟩,⟨(R Z1143 u88 88),(R (R (zp true [22,47,62] [] 0 0 (by decide)) u112 112) u127 127),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u104 Z1985 104),(zp false [9,24,57] [] 0 0 (by decide)),(R u104 Z1985 104),(R u104 Z1985 104)⟩,bk113.2.2.2.2.2.2⟩,⟨⟨Z483,(zp true [7,14,21] [] 0 0 (by decide)),Z483,Z483⟩,⟨Z1326,(zp false [3,6] [40] 1 0 (by decide)),Z1326,Z1326⟩,⟨bk107.1.2.2.1.2.1,(R (R (zp false [18,23,29] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(m.conC 0 (by decide))⟩,⟨⟨(R Z693 u16 16),(R (zp true [11,38,47] [] 0 0 (by decide)) u112 112),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1501 93),(zp false [29,33] [46] 0 1 (by decide)),(R u93 Z1501 93),(R u93 Z1501 93)⟩,(R u45 bk43.2.2.1.2.1.1 45),(zb 26 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(m.conC 6 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1005,(zp true [19,31,35] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨Z1784,(R (zp false [5,24,27] [] 0 0 (by decide)) u92 92),Z1784,Z1784⟩,bk49.2.1.2.2.2.2⟩,⟨⟨Z328,(zp true [25,26] [32] 0 1 (by decide)),Z328,Z328⟩,⟨Z1185,(R (zp true [25,47,59] [] 0 0 (by decide)) u112 112),Z1185,Z1185⟩,⟨(R u104 Z2028 104),(R (R (R (zp false [15,20,23] [] 0 0 (by decide)) u16 16) u24 24) u88 88),(R u104 Z2028 104),(R u104 Z2028 104)⟩,(R (zl 57 1 [56,59,61,49,25] (by decide)) u126 126)⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [7,22,47] [] 0 0 (by decide)) u112 112),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R Z1356 u92 92),(zp false [6,29] [46] 0 1 (by decide)),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨bk43.2.1.2.2.2.2,(R (R (zp false [20,23,29] [] 0 0 (by decide)) u24 24) u88 88),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(zb 7 3 (by decide))⟩,⟨⟨Z776,(R (R (zp true [13,21,62] [] 0 0 (by decide)) u78 78) u127 127),Z776,Z776⟩,⟨(R u62 Z1535 62),(R (R (zp false [3,17,23] [] 0 0 (by decide)) u24 24) u88 88),(R u62 Z1535 62),(R u62 Z1535 62)⟩,bk113.1.1.2.2.1,(zb 33 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 41 1 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z904,(R (R (zp true [13,41,47] [] 0 0 (by decide)) u78 78) u112 112),Z904,Z904⟩,⟨(R Z1594 u29 29),(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),(R Z1594 u29 29),(R Z1594 u29 29)⟩,bk113.1.2.2.1.1⟩,⟨⟨Z190,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),Z190,Z190⟩,⟨(R u93 Z1077 93),(R (zp true [21,25,47] [] 0 0 (by decide)) u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 Z1880 104),(R (R (R (zp false [9,15,23] [] 0 0 (by decide)) u16 16) u24 24) u88 88),(R u104 Z1880 104),(R u104 Z1880 104)⟩,(R u120 (zu 53 1 [55,49,21] (by decide)) 120)⟩,⟨⟨Z354,(R (zp true [31,62] [32] 0 1 (by decide)) u127 127),Z354,Z354⟩,⟨(R u93 Z1281 93),(zp true [31,38,59] [] 0 0 (by decide)),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2175,(R (zp false [15,30,54] [] 0 0 (by decide)) u16 16),Z2175,Z2175⟩,(R (R (zl 59 1 [58,57,63,51,27] (by decide)) u92 92) u128 128)⟩,⟨⟨(R Z588 u16 16),(R (R (zp true [11,13,47] [] 0 0 (by decide)) u78 78) u112 112),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1412,(zp false [17,29] [46] 0 1 (by decide)),Z1412,Z1412⟩,⟨bk109.1.2.2.2.2.2,(R (R (R (zp false [23,27,57] [] 0 0 (by decide)) u24 24) u88 88) u92 92),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(zb 14 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 47 5 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z936,(R (zp true [14,25,47] [] 0 0 (by decide)) u112 112),Z936,Z936⟩,⟨(R u64 Z1638 64),(zp false [5,9,54] [] 0 0 (by decide)),(R u64 Z1638 64),(R u64 Z1638 64)⟩,bk113.2.1.2.1.2.1⟩,⟨⟨Z244,(zp true [14,37] [32] 0 1 (by decide)),Z244,Z244⟩,⟨(R Z1119 u24 24),(R (zp true [22,25,47] [] 0 0 (by decide)) u112 112),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1965 u40 40),(R (R (zp false [9,23,24] [] 0 0 (by decide)) u24 24) u88 88),(R Z1965 u40 40),(R Z1965 u40 40)⟩,(R u120 (R u104 (zu 55 1 [54,53,39] (by decide)) 104) 120)⟩,⟨⟨(R Z400 u88 88),(R (R (zp true [47,62] [16] 1 0 (by decide)) u112 112) u127 127),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1314,(R (R (zp true [37,47,62] [] 0 0 (by decide)) u112 112) u127 127),Z1314,Z1314⟩,⟨bk43.2.1.1.1.1,(zp false [17,24,29] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨(R Z617 u92 92),(zp true [11,25,37] [] 0 0 (by decide)),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1435,(R (R (zp false [23,33] [46] 0 1 (by decide)) u24 24) u88 88),Z1435,Z1435⟩,⟨bk45.2.1.2.2.2.2,(R (R (zp false [23,54,57] [] 0 0 (by decide)) u24 24) u88 88),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,(zb 20 4 (by decide))⟩⟩,⟨⟨⟨Z88,(zb 57 3 (by decide)),Z88,Z88⟩,⟨Z985,(R (zp true [19,21,47] [] 0 0 (by decide)) u112 112),Z985,Z985⟩,⟨Z1755,(zp false [5,18,29] [] 0 0 (by decide)),Z1755,Z1755⟩,(R u120 (zu 51 1 [50,55,19] (by decide)) 120)⟩,⟨⟨(R Z295 u78 78),(R (zp true [21,47] [32] 0 0 (by decide)) u112 112),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1148,(R (zp true [25,26,62] [] 0 0 (by decide)) u127 127),Z1148,Z1148⟩,⟨Z1989,(zp false [9,29,57] [] 0 0 (by decide)),Z1989,Z1989⟩,(R u62 (zu 57 0 [59,61,41] (by decide)) 62)⟩,⟨⟨Z495,(R (zp true [7,14,47] [] 0 0 (by decide)) u112 112),Z495,Z495⟩,⟨Z1333,(zp false [5,17] [46] 0 1 (by decide)),Z1333,Z1333⟩,⟨bk107.2.1.1.2.1.1,(R (R (zp false [18,23,57] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(zb 0 5 (by decide))⟩,⟨⟨(R Z697 u16 16),(R (zp true [11,47,59] [] 0 0 (by decide)) u112 112),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u93 Z1506 93),(zp false [53,57] [46] 0 1 (by decide)),(R u93 Z1506 93),(R u93 Z1506 93)⟩,(R (R (zl 47 0 [46,45,43,39,15] (by decide)) u16 16) u40 40),(zb 29 0 (by decide))⟩⟩,⟨⟨⟨Z160,(zb 62 4 (by decide)),Z160,Z160⟩,⟨Z1019,(R (zp true [19,31,62] [] 0 0 (by decide)) u127 127),Z1019,Z1019⟩,⟨bk107.1.1.2.2.2.2,(R (zp false [5,27,29] [] 0 0 (by decide)) u92 92),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,bk113.2.2.1.1.2.1⟩,⟨⟨Z334,(R (zp true [25,47] [16] 1 0 (by decide)) u112 112),Z334,Z334⟩,⟨Z1189,(R (zp true [26,31,47] [] 0 0 (by decide)) u112 112),Z1189,Z1189⟩,⟨Z2048,(R (R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u24 24) u88 88),Z2048,Z2048⟩,(m.sepC 58 (by decide))⟩,⟨⟨bk43.1.1.1.2.2.2,(R (zp true [7,26,47] [] 0 0 (by decide)) u112 112),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨Z1361,(R (zp false [9,15] [46] 0 1 (by decide)) u16 16),Z1361,Z1361⟩,⟨bk107.2.1.2.1.2.1,(R (R (zp false [20,23,53] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(zb 11 0 (by decide))⟩,⟨⟨Z820,(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),Z820,Z820⟩,⟨(R u62 Z1539 62),(R (R (zp false [3,18,23] [] 0 0 (by decide)) u24 24) u88 88),(R u62 Z1539 62),(R u62 Z1539 62)⟩,bk113.1.1.2.2.2.2,(zb 33 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 41 5 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z920,(R (R (zp true [13,59,62] [] 0 0 (by decide)) u78 78) u127 127),Z920,Z920⟩,⟨Z1603,(zp false [3,29,53] [] 0 0 (by decide)),Z1603,Z1603⟩,bk113.1.2.2.2.2.1⟩,⟨⟨Z194,(R (zp true [13,25] [16] 1 0 (by decide)) u78 78),Z194,Z194⟩,⟨Z1091,(R (zp true [21,31,47] [] 0 0 (by decide)) u112 112),Z1091,Z1091⟩,⟨bk45.1.1.2.2.1,(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,(zu 54 0 [52,62,22] (by decide))⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R (zp true [35,62] [16] 1 0 (by decide)) u127 127),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R u93 Z1287 93),(R (zp true [31,47,59] [] 0 0 (by decide)) u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2180,(zp false [17,18,57] [] 0 0 (by decide)),Z2180,Z2180⟩,(R (R (zl 59 1 [57,63,51,43,27] (by decide)) u92 92) u128 128)⟩,⟨⟨Z592,(zp true [11,19,22] [] 0 0 (by decide)),Z592,Z592⟩,⟨Z1417,(R (R (zp false [18,23] [40] 1 0 (by decide)) u24 24) u88 88),Z1417,Z1417⟩,⟨bk109.2.1.1.2.1,(R (R (zp false [23,29,53] [] 0 0 (by decide)) u24 24) u88 88),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(zb 17 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 51 1 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z960,(zp true [14,31,35] [] 0 0 (by decide)),Z960,Z960⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,bk113.2.1.1.2.2.2⟩,⟨⟨Z261,(R (zp true [14,62] [32] 0 1 (by decide)) u127 127),Z261,Z261⟩,⟨Z1129,(R (zp true [22,26,62] [] 0 0 (by decide)) u127 127),Z1129,Z1129⟩,⟨(R u104 Z1973 104),(R (R (zp false [9,23,33] [] 0 0 (by decide)) u24 24) u88 88),(R u104 Z1973 104),(R u104 Z1973 104)⟩,(m.sepC 56 (by decide))⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [7,11,47] [] 0 0 (by decide)) u112 112),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1318,(R (zp true [38,47,59] [] 0 0 (by decide)) u112 112),Z1318,Z1318⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(R u64 (zu 63 0 [62,59,47] (by decide)) 64)⟩,⟨⟨bk45.1.1.1.1.2.2,(R (zp true [11,26,47] [] 0 0 (by decide)) u112 112),bk45.1.1.1.1.2.2,bk45.1.1.1.1.2.2⟩,⟨(R u93 Z1493 93),(R (R (zp false [23,54] [46] 0 1 (by decide)) u24 24) u88 88),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u62 bk45.2.1.2.1.2.1 62),(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),(R u62 bk45.2.1.2.1.2.1 62),(R u62 bk45.2.1.2.1.2.1 62)⟩,(zb 24 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(m.conC 0 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z991,(zp true [19,22,35] [] 0 0 (by decide)),Z991,Z991⟩,⟨Z1772,(R (R (R (zp false [5,23,27] [] 0 0 (by decide)) u24 24) u88 88) u92 92),Z1772,Z1772⟩,(zu 51 1 [49,59,19] (by decide))⟩,⟨⟨(R Z299 u78 78),(zp true [22,25] [32] 0 1 (by decide)),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1162,(R (zp true [25,35,62] [] 0 0 (by decide)) u127 127),Z1162,Z1162⟩,⟨(R Z2017 u40 40),(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u92 92),(R Z2017 u40 40),(R Z2017 u40 40)⟩,(zu 57 1 [56,59,41] (by decide))⟩,⟨⟨Z505,(R (zp true [7,19,62] [] 0 0 (by decide)) u127 127),Z505,Z505⟩,⟨Z1342,(R (zp false [5,27] [40] 1 0 (by decide)) u92 92),Z1342,Z1342⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [18,27,53] [] 0 0 (by decide)) u92 92),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(zb 3 1 (by decide))⟩,⟨⟨(R Z748 u16 16),(R (R (zp true [13,14,47] [] 0 0 (by decide)) u78 78) u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1514 93),(zp false [3,6,29] [] 0 0 (by decide)),(R u93 Z1514 93),(R u93 Z1514 93)⟩,bk49.1.1.2.1.2.2,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨Z166,(R (zp true [7,47] [32] 0 1 (by decide)) u112 112),Z166,Z166⟩,⟨(R (R Z1037 u88 88) u92 92),(R (zp true [19,37,47] [] 0 0 (by decide)) u112 112),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1837,(zp false [5,51,57] [] 0 0 (by decide)),Z1837,Z1837⟩,bk113.2.2.1.2.2.1⟩,⟨⟨Z341,(zp true [26,37] [32] 0 1 (by decide)),Z341,Z341⟩,⟨Z1193,(R (zp true [26,41,47] [] 0 0 (by decide)) u112 112),Z1193,Z1193⟩,⟨(R u120 (R u104 Z2085 104) 120),(R (R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u24 24) u88 88),(R u120 (R u104 Z2085 104) 120),(R u120 (R u104 Z2085 104) 120)⟩,bk107.2.2.2.1.2.2⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [7,31,62] [] 0 0 (by decide)) u127 127),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1383,(zp false [9,57] [46] 0 1 (by decide)),Z1383,Z1383⟩,⟨bk107.2.1.1.2.2.1,(R (R (R (zp false [23,24,27] [] 0 0 (by decide)) u24 24) u88 88) u92 92),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zb 11 5 (by decide))⟩,⟨⟨(R Z828 u112 112),(R (R (zp true [13,26,47] [] 0 0 (by decide)) u78 78) u112 112),(R Z828 u112 112),(R Z828 u112 112)⟩,⟨(R u93 Z1550 93),(zp false [3,20,29] [] 0 0 (by decide)),(R u93 Z1550 93),(R u93 Z1550 93)⟩,bk113.1.1.1.1.1,(zb 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 37 5 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [13,35,47] [] 0 0 (by decide)) u78 78) u112 112),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1578,(R (R (zp false [3,23,30] [] 0 0 (by decide)) u24 24) u88 88),Z1578,Z1578⟩,bk49.1.2.1.2.1⟩,⟨⟨Z181,(zp true [11,21] [32] 0 1 (by decide)),Z181,Z181⟩,⟨(R Z1063 u29 29),(R (zp true [19,41,47] [] 0 0 (by decide)) u112 112),(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨Z1867,(R (R (zp false [6,18,23] [] 0 0 (by decide)) u24 24) u88 88),Z1867,Z1867⟩,(R u62 (zu 53 0 [49,61,37] (by decide)) 62)⟩,⟨⟨Z347,(zp true [31,35] [32] 0 1 (by decide)),Z347,Z347⟩,⟨(R Z1198 u88 88),(zp true [31,35,41] [] 0 0 (by decide)),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2102,(R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u92 92),Z2102,Z2102⟩,(R u64 (zu 59 0 [57,63,51] (by decide)) 64)⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [7,41,47] [] 0 0 (by decide)) u112 112),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1403,(R (R (zp false [15,27] [40] 1 0 (by decide)) u16 16) u92 92),Z1403,Z1403⟩,⟨bk45.1.2.2.1.2.2,(R (R (zp false [23,24,57] [] 0 0 (by decide)) u24 24) u88 88),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(zb 13 4 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 44 5 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z926,(R (zp true [14,19,62] [] 0 0 (by decide)) u127 127),Z926,Z926⟩,⟨(R u93 Z1612 93),(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),(R u93 Z1612 93),(R u93 Z1612 93)⟩,bk113.1.2.1.2.1⟩,⟨⟨bk65.2.2.1.2.1.2,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1103,(R (zp true [21,37,62] [] 0 0 (by decide)) u127 127),Z1103,Z1103⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,(R u120 (zu 54 1 [55,52,38] (by decide)) 120)⟩,⟨⟨Z384,(R (zp true [38,47] [32] 0 1 (by decide)) u112 112),Z384,Z384⟩,⟨Z1307,(R (zp true [35,41,62] [] 0 0 (by decide)) u127 127),Z1307,Z1307⟩,⟨Z2201,(R (R (zp false [17,23,30] [] 0 0 (by decide)) u24 24) u88 88),Z2201,Z2201⟩,(R u64 (R u62 (zu 61 0 [63,57,53] (by decide)) 62) 64)⟩,⟨⟨Z606,(zp true [11,21,41] [] 0 0 (by decide)),Z606,Z606⟩,⟨Z1423,(zp false [20,53] [46] 0 1 (by decide)),Z1423,Z1423⟩,⟨bk109.1.2.1.2.1,(R (R (zp false [23,30,57] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 18 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 53 1 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z971,(R (zp true [14,38,47] [] 0 0 (by decide)) u112 112),Z971,Z971⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(zp false [5,17,29] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,(R (zl 51 0 [50,49,55,59,19] (by decide)) u56 56)⟩,⟨⟨Z270,(R (zp true [19,62] [16] 1 0 (by decide)) u127 127),Z270,Z270⟩,⟨Z1140,(R (zp true [22,41,47] [] 0 0 (by decide)) u112 112),Z1140,Z1140⟩,⟨(R u104 Z1982 104),(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),(R u104 Z1982 104),(R u104 Z1982 104)⟩,bk113.2.2.2.1.2.1⟩,⟨⟨Z472,(R (R (zp true [7,13,47] [] 0 0 (by decide)) u78 78) u112 112),Z472,Z472⟩,⟨Z1323,(R (zp true [41,59,62] [] 0 0 (by decide)) u127 127),Z1323,Z1323⟩,⟨bk107.1.2.2.2.1.2,(zp false [17,30,53] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(R u64 (R u62 (zu 63 0 [61,47,31] (by decide)) 62) 64)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (zp true [11,35,62] [] 0 0 (by decide)) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1498 93),(zp false [24,30] [46] 0 1 (by decide)),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2382,(zp false [29,33,53] [] 0 0 (by decide)),Z2382,Z2382⟩,(zb 26 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 61 3 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z999,(zp true [19,26,31] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1780,(R (R (zp false [5,23,53] [] 0 0 (by decide)) u24 24) u88 88),Z1780,Z1780⟩,(zl 51 1 [50,49,59,35,19] (by decide))⟩,⟨⟨Z320,(R (zp true [22,47] [16] 1 0 (by decide)) u112 112),Z320,Z320⟩,⟨Z1168,(R (zp true [25,38,62] [] 0 0 (by decide)) u127 127),Z1168,Z1168⟩,⟨(R u104 Z2023 104),(R (zp false [15,18,24] [] 0 0 (by decide)) u16 16),(R u104 Z2023 104),(R u104 Z2023 104)⟩,(zu 57 1 [59,41,25] (by decide))⟩,⟨⟨(R Z510 u78 78),(R (zp true [7,21,47] [] 0 0 (by decide)) u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1353,(zp false [6,17] [46] 0 1 (by decide)),Z1353,Z1353⟩,⟨bk43.2.1.2.2.1.1,(zp false [18,53,57] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(zb 7 0 (by decide))⟩,⟨⟨Z773,(R (R (zp true [13,19,47] [] 0 0 (by decide)) u78 78) u112 112),Z773,Z773⟩,⟨Z1519,(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),Z1519,Z1519⟩,bk113.1.1.1.1.2.2,(zb 31 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 38 3 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [13,37,62] [] 0 0 (by decide)) u78 78) u127 127),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1590,(R (R (zp false [3,23,57] [] 0 0 (by decide)) u24 24) u88 88),Z1590,Z1590⟩,bk49.1.2.2.2.2.2⟩,⟨⟨Z187,(R (zp true [11,47] [32] 0 1 (by decide)) u112 112),Z187,Z187⟩,⟨(R u93 Z1070 93),(zp true [21,22,26] [] 0 0 (by decide)),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u104 Z1876 104),(R (R (zp false [6,23,53] [] 0 0 (by decide)) u24 24) u88 88),(R u104 Z1876 104),(R u104 Z1876 104)⟩,(R u120 (zu 53 1 [52,55,21] (by decide)) 120)⟩,⟨⟨Z351,(R (zp true [31,47] [32] 0 0 (by decide)) u112 112),Z351,Z351⟩,⟨(R Z1275 u29 29),(zp true [31,37,59] [] 0 0 (by decide)),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [15,29,30] [] 0 0 (by decide)) u16 16),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(zu 59 1 [58,57,51] (by decide))⟩,⟨⟨Z579,(R (zp true [7,59,62] [] 0 0 (by decide)) u127 127),Z579,Z579⟩,⟨(R Z1409 u92 92),(R (R (zp false [17,23] [46] 0 1 (by decide)) u24 24) u88 88),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk45.1.2.1.2.1,(R (R (R (zp false [23,27,51] [] 0 0 (by decide)) u24 24) u88 88) u92 92),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(zb 14 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 47 2 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z932,(R (zp true [14,21,62] [] 0 0 (by decide)) u127 127),Z932,Z932⟩,⟨Z1626,(R (zp false [5,9,27] [] 0 0 (by decide)) u92 92),Z1626,Z1626⟩,bk49.2.1.1.1.2.1⟩,⟨⟨bk65.2.2.1.2.2.2,(R (R (zp true [13,62] [32] 0 1 (by decide)) u78 78) u127 127),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1113,(R (zp true [21,47,59] [] 0 0 (by decide)) u112 112),Z1113,Z1113⟩,⟨Z1950,(zp false [9,17,57] [] 0 0 (by decide)),Z1950,Z1950⟩,(R u120 (zu 54 1 [55,38,22] (by decide)) 120)⟩,⟨⟨(R u104 Z392 104),(R (zp true [41,62] [32] 0 1 (by decide)) u127 127),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1311,(R (zp true [37,41,47] [] 0 0 (by decide)) u112 112),Z1311,Z1311⟩,⟨Z2205,(R (R (zp false [17,23,54] [] 0 0 (by decide)) u24 24) u88 88),Z2205,Z2205⟩,(R u62 (zu 61 0 [57,53,29] (by decide)) 62)⟩,⟨⟨(R Z614 u92 92),(R (zp true [11,22,47] [] 0 0 (by decide)) u112 112),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1428,(R (R (zp false [23,29] [46] 0 1 (by decide)) u24 24) u88 88),Z1428,Z1428⟩,⟨bk45.2.2.1.1.2.1,(R (R (zp false [23,51,54] [] 0 0 (by decide)) u24 24) u88 88),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 20 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 54 5 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z982,(R (zp true [14,47,59] [] 0 0 (by decide)) u112 112),Z982,Z982⟩,⟨Z1731,(R (R (zp false [5,18,23] [] 0 0 (by decide)) u24 24) u88 88),Z1731,Z1731⟩,(R (zl 51 0 [49,55,59,35,19] (by decide)) u56 56)⟩,⟨⟨Z289,(zp true [21,37] [32] 0 1 (by decide)),Z289,Z289⟩,⟨(R Z1144 u88 88),(R (zp true [22,59,62] [] 0 0 (by decide)) u127 127),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1986,(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),Z1986,Z1986⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨Z484,(zp true [7,14,22] [] 0 0 (by decide)),Z484,Z484⟩,⟨Z1327,(zp false [3,6] [46] 0 1 (by decide)),Z1327,Z1327⟩,⟨bk107.1.2.2.1.2.2,(R (R (zp false [18,23,30] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(m.conC 2 (by decide))⟩,⟨⟨(R Z694 u16 16),(R (zp true [11,38,62] [] 0 0 (by decide)) u127 127),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1503 93),(zp false [29,53] [46] 0 1 (by decide)),(R u93 Z1503 93),(R u93 Z1503 93)⟩,(R u45 bk43.2.2.1.1.2.1 45),(zb 27 2 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 62 1 (by decide)),Z141,Z141⟩,⟨Z1009,(zp true [19,31,38] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨bk43.1.1.2.1.2.2,(zp false [5,24,30] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,bk49.2.2.1.2.1⟩,⟨⟨Z329,(zp true [25,35] [32] 0 1 (by decide)),Z329,Z329⟩,⟨Z1186,(R (R (zp true [25,47,62] [] 0 0 (by decide)) u112 112) u127 127),Z1186,Z1186⟩,⟨(R u104 Z2032 104),(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),(R u104 Z2032 104),(R u104 Z2032 104)⟩,(R (zl 57 1 [56,59,61,41,25] (by decide)) u126 126)⟩,⟨⟨bk43.1.1.1.1.2.1,(R (zp true [7,22,62] [] 0 0 (by decide)) u127 127),bk43.1.1.1.1.2.1,bk43.1.1.1.1.2.1⟩,⟨(R Z1357 u92 92),(zp false [6,51] [46] 0 1 (by decide)),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨bk43.2.1.2.2.1.2,(R (R (zp false [20,23,30] [] 0 0 (by decide)) u24 24) u88 88),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(zb 7 4 (by decide))⟩,⟨⟨Z808,(R (zp true [13,22,31] [] 0 0 (by decide)) u78 78),Z808,Z808⟩,⟨Z1536,(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),Z1536,Z1536⟩,bk113.1.1.2.1.2.1,(zb 33 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 41 2 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z905,(R (R (zp true [13,41,62] [] 0 0 (by decide)) u78 78) u127 127),Z905,Z905⟩,⟨(R u93 Z1599 93),(R (zp false [3,27,57] [] 0 0 (by decide)) u92 92),(R u93 Z1599 93),(R u93 Z1599 93)⟩,bk113.1.2.2.1.2.1⟩,⟨⟨Z191,(R (zp true [13,19] [32] 0 1 (by decide)) u78 78),Z191,Z191⟩,⟨(R u93 Z1082 93),(R (zp true [21,25,62] [] 0 0 (by decide)) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u104 Z1882 104),(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),(R u104 Z1882 104),(R u104 Z1882 104)⟩,(R u120 (zu 53 1 [55,37,21] (by decide)) 120)⟩,⟨⟨(R (R Z374 u16 16) u24 24),(zp true [35,37] [32] 0 1 (by decide)),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1283,(R (zp true [31,38,62] [] 0 0 (by decide)) u127 127),Z1283,Z1283⟩,⟨Z2176,(R (R (zp false [17,18,23] [] 0 0 (by decide)) u24 24) u88 88),Z2176,Z2176⟩,(R (R (zl 59 1 [58,57,63,43,27] (by decide)) u92 92) u128 128)⟩,⟨⟨Z589,(R (R (zp true [11,13,62] [] 0 0 (by decide)) u78 78) u127 127),Z589,Z589⟩,⟨Z1414,(zp false [17,30] [46] 0 1 (by decide)),Z1414,Z1414⟩,⟨bk109.1.2.2.2.1,(R (R (zp false [23,29,30] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zb 17 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 48 0 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z941,(R (zp true [14,25,62] [] 0 0 (by decide)) u127 127),Z941,Z941⟩,⟨(R (R Z1646 u16 16) u24 24),(zp false [5,9,57] [] 0 0 (by decide)),(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,bk113.2.1.2.1.1⟩,⟨⟨Z247,(zp true [14,41] [32] 0 1 (by decide)),Z247,Z247⟩,⟨Z1126,(R (zp true [22,25,62] [] 0 0 (by decide)) u127 127),Z1126,Z1126⟩,⟨(R Z1967 u40 40),(R (R (R (zp false [9,23,27] [] 0 0 (by decide)) u24 24) u88 88) u92 92),(R Z1967 u40 40),(R Z1967 u40 40)⟩,(R u120 (R u104 (zu 55 1 [54,51,39] (by decide)) 104) 120)⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (zp true [47,62] [32] 0 0 (by decide)) u112 112) u127 127),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1315,(R (zp true [37,59,62] [] 0 0 (by decide)) u127 127),Z1315,Z1315⟩,⟨bk43.1.2.2.2.1.1,(zp false [17,24,57] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(R u64 (R u62 (zu 63 0 [62,61,59] (by decide)) 62) 64)⟩,⟨⟨Z618,(R (zp true [11,25,47] [] 0 0 (by decide)) u112 112),Z618,Z618⟩,⟨Z1436,(R (R (zp false [23,51] [46] 0 1 (by decide)) u24 24) u88 88),Z1436,Z1436⟩,⟨bk45.2.1.2.2.1,(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 20 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 57 4 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z986,(R (zp true [19,21,62] [] 0 0 (by decide)) u127 127),Z986,Z986⟩,⟨Z1756,(zp false [5,18,53] [] 0 0 (by decide)),Z1756,Z1756⟩,(zu 51 1 [50,59,19] (by decide))⟩,⟨⟨Z296,(R (zp true [21,47] [32] 0 1 (by decide)) u112 112),Z296,Z296⟩,⟨Z1159,(R (zp true [25,31,47] [] 0 0 (by decide)) u112 112),Z1159,Z1159⟩,⟨Z1994,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),Z1994,Z1994⟩,(R u62 (zu 57 0 [59,61,25] (by decide)) 62)⟩,⟨⟨Z499,(R (zp true [7,14,62] [] 0 0 (by decide)) u127 127),Z499,Z499⟩,⟨Z1338,(zp false [5,20] [46] 0 1 (by decide)),Z1338,Z1338⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,(m.conC 5 (by decide))⟩,⟨⟨Z724,(R (R (zp true [11,47,62] [] 0 0 (by decide)) u112 112) u127 127),Z724,Z724⟩,⟨(R u93 Z1507 93),(R (R (zp false [3,5,23] [] 0 0 (by decide)) u24 24) u88 88),(R u93 Z1507 93),(R u93 Z1507 93)⟩,bk49.1.1.1.1.2.2,(zb 29 3 (by decide))⟩⟩,⟨⟨⟨Z161,(zb 62 5 (by decide)),Z161,Z161⟩,⟨Z1025,(zp true [19,35,37] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨bk107.1.1.2.2.2.1,(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,bk113.2.2.1.1.1⟩,⟨⟨Z335,(R (zp true [25,47] [32] 0 1 (by decide)) u112 112),Z335,Z335⟩,⟨Z1190,(R (zp true [26,31,62] [] 0 0 (by decide)) u127 127),Z1190,Z1190⟩,⟨(R u104 Z2076 104),(R (R (R (zp false [15,23,30] [] 0 0 (by decide)) u16 16) u24 24) u88 88),(R u104 Z2076 104),(R u104 Z2076 104)⟩,bk43.2.2.2.1.2.1⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [7,26,62] [] 0 0 (by decide)) u127 127),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1362,(R (R (zp false [9,23] [40] 1 0 (by decide)) u24 24) u88 88),Z1362,Z1362⟩,⟨bk107.2.1.2.2.1.1,(R (R (zp false [20,23,57] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(zb 11 1 (by decide))⟩,⟨⟨(R (R Z825 u78 78) u112 112),(R (R (zp true [13,25,47] [] 0 0 (by decide)) u78 78) u112 112),(R (R Z825 u78 78) u112 112),(R (R Z825 u78 78) u112 112)⟩,⟨(R Z1540 u29 29),(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),(R Z1540 u29 29),(R Z1540 u29 29)⟩,bk113.1.1.2.2.2.1,(zb 35 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 42 0 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z921,(zp true [14,19,22] [] 0 0 (by decide)),Z921,Z921⟩,⟨Z1604,(zp false [3,29,54] [] 0 0 (by decide)),Z1604,Z1604⟩,bk113.1.2.2.2.1⟩,⟨⟨bk1.2.2.1.2.1.2,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1095,(R (zp true [21,31,62] [] 0 0 (by decide)) u127 127),Z1095,Z1095⟩,⟨Z1913,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),Z1913,Z1913⟩,(zu 54 0 [62,38,22] (by decide))⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R (zp true [35,62] [32] 0 1 (by decide)) u127 127),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R u93 Z1292 93),(R (R (zp true [31,47,62] [] 0 0 (by decide)) u112 112) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2195,(R (R (zp false [17,20,23] [] 0 0 (by decide)) u24 24) u88 88),Z2195,Z2195⟩,(R u62 bk45.2.2.2.2.1.1 62)⟩,⟨⟨Z593,(zp true [11,19,26] [] 0 0 (by decide)),Z593,Z593⟩,⟨Z1418,(R (R (zp false [18,23] [46] 0 1 (by decide)) u24 24) u88 88),Z1418,Z1418⟩,⟨bk109.2.1.1.2.2.2,(R (R (zp false [23,29,54] [] 0 0 (by decide)) u24 24) u88 88),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zb 17 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 51 3 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z967,(R (zp true [14,31,47] [] 0 0 (by decide)) u112 112),Z967,Z967⟩,⟨(R (R Z1674 u92 92) u128 128),(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,bk113.2.1.1.1.2.1⟩,⟨⟨Z262,(zp true [19,25] [32] 0 1 (by decide)),Z262,Z262⟩,⟨Z1130,(R (zp true [22,31,47] [] 0 0 (by decide)) u112 112),Z1130,Z1130⟩,⟨Z1975,(R (R (zp false [9,23,51] [] 0 0 (by decide)) u24 24) u88 88),Z1975,Z1975⟩,bk49.2.2.2.1.1⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [7,11,62] [] 0 0 (by decide)) u127 127),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1319,(R (R (zp true [38,47,62] [] 0 0 (by decide)) u112 112) u127 127),Z1319,Z1319⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(R u64 (zu 63 0 [62,59,31] (by decide)) 64)⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [11,26,62] [] 0 0 (by decide)) u127 127),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u93 Z1494 93),(R (R (zp false [23,57] [40] 1 0 (by decide)) u24 24) u88 88),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨bk45.2.1.2.1.1,(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,(zb 25 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(m.conC 1 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z992,(R (zp true [19,22,47] [] 0 0 (by decide)) u112 112),Z992,Z992⟩,⟨Z1774,(R (R (zp false [5,23,29] [] 0 0 (by decide)) u24 24) u88 88),Z1774,Z1774⟩,(R u120 (zu 51 1 [55,59,35] (by decide)) 120)⟩,⟨⟨Z300,(zp true [22,26] [32] 0 1 (by decide)),Z300,Z300⟩,⟨Z1163,(zp true [25,37,41] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨(R Z2018 u40 40),(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),(R Z2018 u40 40),(R Z2018 u40 40)⟩,(zu 57 1 [56,59,25] (by decide))⟩,⟨⟨(R Z506 u78 78),(zp true [7,21,22] [] 0 0 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1343,(zp false [5,53] [46] 0 1 (by decide)),Z1343,Z1343⟩,⟨(R u107 Z2241 107),(R (zp false [18,27,57] [] 0 0 (by decide)) u92 92),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(zb 3 3 (by decide))⟩,⟨⟨(R Z749 u16 16),(R (R (zp true [13,14,62] [] 0 0 (by decide)) u78 78) u127 127),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u93 Z1515 93),(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),(R u93 Z1515 93),(R u93 Z1515 93)⟩,(R u49 (zl 48 0 [49,50,52,56,32,16] (by decide)) 49),(zb 31 0 (by decide))⟩⟩,⟨⟨⟨Z167,(R (zp true [7,62] [16] 1 0 (by decide)) u127 127),Z167,Z167⟩,⟨(R Z1038 u88 88),(zp true [19,37,59] [] 0 0 (by decide)),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1853,(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),Z1853,Z1853⟩,bk113.2.1.2.2.2.2⟩,⟨⟨Z342,(R (zp true [26,47] [16] 1 0 (by decide)) u112 112),Z342,Z342⟩,⟨Z1194,(R (zp true [26,41,62] [] 0 0 (by decide)) u127 127),Z1194,Z1194⟩,⟨(R u120 (R u104 Z2087 104) 120),(R (R (R (zp false [15,23,54] [] 0 0 (by decide)) u16 16) u24 24) u88 88),(R u120 (R u104 Z2087 104) 120),(R u120 (R u104 Z2087 104) 120)⟩,bk107.2.2.2.1.2.1⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [7,37,47] [] 0 0 (by decide)) u112 112),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1385,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),Z1385,Z1385⟩,⟨bk107.2.2.1.1.1,(R (R (zp false [23,24,29] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(zb 13 0 (by decide))⟩,⟨⟨(R (R Z829 u78 78) u112 112),(R (R (zp true [13,26,62] [] 0 0 (by decide)) u78 78) u127 127),(R (R Z829 u78 78) u112 112),(R (R Z829 u78 78) u112 112)⟩,⟨Z1556,(zp false [3,20,33] [] 0 0 (by decide)),Z1556,Z1556⟩,(R u113 (zl 48 1 [49,50,52,56,32,16] (by decide)) 113),(zb 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 38 0 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [13,35,62] [] 0 0 (by decide)) u78 78) u127 127),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1580,(R (R (zp false [3,23,51] [] 0 0 (by decide)) u24 24) u88 88),Z1580,Z1580⟩,bk49.1.2.2.2.1⟩,⟨⟨Z182,(zp true [11,22] [32] 0 1 (by decide)),Z182,Z182⟩,⟨Z1065,(R (zp true [19,47,59] [] 0 0 (by decide)) u112 112),Z1065,Z1065⟩,⟨(R u104 Z1869 104),(R (R (zp false [6,20,23] [] 0 0 (by decide)) u24 24) u88 88),(R u104 Z1869 104),(R u104 Z1869 104)⟩,(R u62 (zu 53 0 [61,37,21] (by decide)) 62)⟩,⟨⟨Z348,(zp true [31,37] [32] 0 1 (by decide)),Z348,Z348⟩,⟨(R Z1199 u88 88),(R (zp true [31,35,47] [] 0 0 (by decide)) u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (R (zp false [15,27,33] [] 0 0 (by decide)) u16 16) u92 92),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(R u64 (zu 59 0 [57,63,27] (by decide)) 64)⟩,⟨⟨Z559,(R (zp true [7,41,62] [] 0 0 (by decide)) u127 127),Z559,Z559⟩,⟨Z1404,(R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u92 92),Z1404,Z1404⟩,⟨bk45.2.1.1.1.2.1,(R (R (R (zp false [23,27,29] [] 0 0 (by decide)) u24 24) u88 88) u92 92),bk45.2.1.1.1.2.1,bk45.2.1.1.1.2.1⟩,(zb 13 5 (by decide))⟩⟩,⟨⟨⟨Z35,(m.conC 4 (by decide)),Z35,Z35⟩,⟨Z927,(zp true [14,21,22] [] 0 0 (by decide)),Z927,Z927⟩,⟨Z1615,(zp false [5,9,18] [] 0 0 (by decide)),Z1615,Z1615⟩,(m.sepC 50 (by decide))⟩,⟨⟨bk65.2.2.1.1.2.1,(R (R (zp true [13,47] [16] 1 0 (by decide)) u78 78) u112 112),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1104,(R (zp true [21,38,62] [] 0 0 (by decide)) u127 127),Z1104,Z1104⟩,⟨bk109.1.2.1.1.1,(zp false [9,17,29] [] 0 0 (by decide)),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,(R u120 (zu 54 1 [55,52,22] (by decide)) 120)⟩,⟨⟨(R u104 Z386 104),(R (zp true [38,62] [32] 0 1 (by decide)) u127 127),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1308,(R (zp true [35,47,59] [] 0 0 (by decide)) u112 112),Z1308,Z1308⟩,⟨Z2202,(R (R (zp false [17,23,33] [] 0 0 (by decide)) u24 24) u88 88),Z2202,Z2202⟩,(R u64 (R u62 (zu 61 0 [63,57,29] (by decide)) 62) 64)⟩,⟨⟨Z609,(R (zp true [11,21,47] [] 0 0 (by decide)) u112 112),Z609,Z609⟩,⟨Z1424,(R (R (zp false [23,24] [46] 0 1 (by decide)) u24 24) u88 88),Z1424,Z1424⟩,⟨bk109.1.2.1.1.2,(R (R (zp false [23,33,51] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 18 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 53 2 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z979,(R (zp true [14,38,62] [] 0 0 (by decide)) u127 127),Z979,Z979⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [5,17,53] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,(R (zl 51 0 [50,49,55,35,19] (by decide)) u56 56)⟩,⟨⟨Z276,(R (zp true [19,62] [32] 0 1 (by decide)) u127 127),Z276,Z276⟩,⟨Z1141,(R (zp true [22,41,62] [] 0 0 (by decide)) u127 127),Z1141,Z1141⟩,⟨(R u104 Z1983 104),(zp false [9,24,29] [] 0 0 (by decide)),(R u104 Z1983 104),(R u104 Z1983 104)⟩,bk113.2.2.2.2.2.1⟩,⟨⟨Z475,(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),Z475,Z475⟩,⟨Z1324,(R (R (zp true [47,59,62] [] 0 0 (by decide)) u112 112) u127 127),Z1324,Z1324⟩,⟨bk107.2.1.1.1.1,(zp false [18,20,29] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(R u64 (zu 63 0 [59,47,31] (by decide)) 64)⟩,⟨⟨Z688,(R (zp true [11,37,47] [] 0 0 (by decide)) u112 112),Z688,Z688⟩,⟨(R u93 Z1499 93),(zp false [24,53] [46] 0 1 (by decide)),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u45 bk43.2.2.1.2.1.2 45),(zb 26 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 61 4 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1003,(R (zp true [19,26,47] [] 0 0 (by decide)) u112 112),Z1003,Z1003⟩,⟨Z1781,(R (R (zp false [5,23,54] [] 0 0 (by decide)) u24 24) u88 88),Z1781,Z1781⟩,(m.sepC 52 (by decide))⟩,⟨⟨Z321,(R (zp true [22,47] [32] 0 1 (by decide)) u112 112),Z321,Z321⟩,⟨(R Z1169 u24 24),(R (zp true [25,41,47] [] 0 0 (by decide)) u112 112),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u104 Z2025 104),(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u92 92),(R u104 Z2025 104),(R u104 Z2025 104)⟩,(zu 57 1 [49,41,25] (by decide))⟩,⟨⟨(R Z511 u78 78),(R (zp true [7,21,62] [] 0 0 (by decide)) u127 127),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1354 u92 92),(R (R (zp false [6,23] [46] 0 1 (by decide)) u24 24) u88 88),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨bk43.2.1.2.1.1,(R (R (zp false [20,23,24] [] 0 0 (by decide)) u24 24) u88 88),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(zb 7 1 (by decide))⟩,⟨⟨Z774,(R (R (zp true [13,19,62] [] 0 0 (by decide)) u78 78) u127 127),Z774,Z774⟩,⟨Z1531,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),Z1531,Z1531⟩,bk113.1.1.1.1.2.1,(m.conC 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 38 5 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z883,(R (R (zp true [13,38,47] [] 0 0 (by decide)) u78 78) u112 112),Z883,Z883⟩,⟨Z1591,(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),Z1591,Z1591⟩,bk49.1.2.2.2.2.1⟩,⟨⟨Z188,(R (zp true [11,62] [16] 1 0 (by decide)) u127 127),Z188,Z188⟩,⟨Z1072,(R (zp true [21,22,47] [] 0 0 (by decide)) u112 112),Z1072,Z1072⟩,⟨Z1878,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),Z1878,Z1878⟩,(zu 53 1 [52,37,21] (by decide))⟩,⟨⟨Z352,(R (zp true [31,47] [32] 0 1 (by decide)) u112 112),Z352,Z352⟩,⟨(R Z1276 u29 29),(R (zp true [31,37,62] [] 0 0 (by decide)) u127 127),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(zu 59 1 [57,51,43] (by decide))⟩,⟨⟨(R Z586 u16 16),(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1410 u92 92),(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk45.2.1.1.2.2.2,(R (R (R (zp false [23,27,53] [] 0 0 (by decide)) u24 24) u88 88) u92 92),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(zb 14 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 47 3 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z933,(R (zp true [14,22,47] [] 0 0 (by decide)) u112 112),Z933,Z933⟩,⟨(R u64 Z1629 64),(zp false [5,9,30] [] 0 0 (by decide)),(R u64 Z1629 64),(R u64 Z1629 64)⟩,bk113.2.1.2.1.2.2⟩,⟨⟨bk65.2.2.2.1.1,(zp true [14,22] [32] 0 1 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1114,(R (R (zp true [21,47,62] [] 0 0 (by decide)) u112 112) u127 127),Z1114,Z1114⟩,⟨Z1962,(R (R (zp false [9,20,23] [] 0 0 (by decide)) u24 24) u88 88),Z1962,Z1962⟩,(R (zl 54 1 [52,50,62,38,22] (by decide)) u127 127)⟩,⟨⟨(R u104 Z394 104),(R (zp true [47,59] [32] 0 1 (by decide)) u112 112),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1312,(R (zp true [37,41,62] [] 0 0 (by decide)) u127 127),Z1312,Z1312⟩,⟨Z2206,(R (R (zp false [17,23,57] [] 0 0 (by decide)) u24 24) u88 88),Z2206,Z2206⟩,(R u62 (zl 61 0 [60,57,53,45,29] (by decide)) 62)⟩,⟨⟨(R Z615 u92 92),(R (zp true [11,22,62] [] 0 0 (by decide)) u127 127),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1429,(R (R (zp false [23,30] [46] 0 1 (by decide)) u24 24) u88 88),Z1429,Z1429⟩,⟨bk45.2.2.1.1.1,(R (R (zp false [23,53,54] [] 0 0 (by decide)) u24 24) u88 88),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zb 20 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(m.conC 9 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z983,(R (R (zp true [14,47,62] [] 0 0 (by decide)) u112 112) u127 127),Z983,Z983⟩,⟨Z1742,(zp false [5,18,24] [] 0 0 (by decide)),Z1742,Z1742⟩,(R u120 (zu 51 1 [50,55,59] (by decide)) 120)⟩,⟨⟨Z292,(R (zp true [21,47] [16] 0 0 (by decide)) u112 112),Z292,Z292⟩,⟨(R Z1145 u88 88),(zp true [25,26,37] [] 0 0 (by decide)),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1987,(R (zp false [9,27,33] [] 0 0 (by decide)) u92 92),Z1987,Z1987⟩,(m.sepC 57 (by decide))⟩,⟨⟨Z488,(zp true [7,14,26] [] 0 0 (by decide)),Z488,Z488⟩,⟨Z1330,(R (R (zp false [3,23] [46] 0 1 (by decide)) u24 24) u88 88),Z1330,Z1330⟩,⟨bk107.1.2.2.1.1,(R (R (zp false [18,23,51] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(m.conC 3 (by decide))⟩,⟨⟨(R Z695 u16 16),(R (zp true [11,41,47] [] 0 0 (by decide)) u112 112),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1504 93),(zp false [29,57] [46] 0 1 (by decide)),(R u93 Z1504 93),(R u93 Z1504 93)⟩,(R u109 bk107.2.2.1.1.2.2 109),(zb 27 3 (by decide))⟩⟩,⟨⟨⟨Z158,(zb 62 2 (by decide)),Z158,Z158⟩,⟨(R Z1012 u24 24),(R (zp true [19,31,47] [] 0 0 (by decide)) u112 112),(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨bk43.1.1.2.2.2.1,(zp false [5,24,53] [] 0 0 (by decide)),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,bk113.2.2.1.2.1⟩,⟨⟨Z331,(zp true [25,37] [32] 0 1 (by decide)),Z331,Z331⟩,⟨Z1187,(R (zp true [25,59,62] [] 0 0 (by decide)) u127 127),Z1187,Z1187⟩,⟨Z2035,(R (R (R (zp false [15,23,24] [] 0 0 (by decide)) u16 16) u24 24) u88 88),Z2035,Z2035⟩,(R (zl 57 1 [56,61,49,41,25] (by decide)) u126 126)⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [7,25,47] [] 0 0 (by decide)) u112 112),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R Z1359 u92 92),(zp false [6,54] [46] 0 1 (by decide)),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨bk43.2.1.1.2.2.1,(R (R (zp false [20,23,33] [] 0 0 (by decide)) u24 24) u88 88),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(zb 7 5 (by decide))⟩,⟨⟨Z809,(R (R (zp true [13,22,47] [] 0 0 (by decide)) u78 78) u112 112),Z809,Z809⟩,⟨(R u62 Z1537 62),(zp false [3,17,29] [] 0 0 (by decide)),(R u62 Z1537 62),(R u62 Z1537 62)⟩,bk113.1.1.2.1.1,(zb 33 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 41 3 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z906,(R (R (zp true [13,47,59] [] 0 0 (by decide)) u78 78) u112 112),Z906,Z906⟩,⟨(R u93 Z1600 93),(zp false [3,29,33] [] 0 0 (by decide)),(R u93 Z1600 93),(R u93 Z1600 93)⟩,bk113.1.2.1.2.2.2⟩,⟨⟨Z192,(R (zp true [13,21] [32] 0 1 (by decide)) u78 78),Z192,Z192⟩,⟨(R u93 Z1083 93),(R (zp true [21,26,47] [] 0 0 (by decide)) u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1887,(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u92 92),Z1887,Z1887⟩,(R (zl 53 1 [52,49,61,37,21] (by decide)) u126 126)⟩,⟨⟨(R (R Z375 u16 16) u40 40),(zp true [35,41] [32] 0 1 (by decide)),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1284,(R (zp true [31,41,47] [] 0 0 (by decide)) u112 112),Z1284,Z1284⟩,⟨Z2177,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),Z2177,Z2177⟩,(R (zl 59 1 [58,57,51,43,27] (by decide)) u92 92)⟩,⟨⟨(R Z590 u16 16),(R (zp true [11,14,47] [] 0 0 (by decide)) u112 112),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1415,(zp false [17,53] [46] 0 1 (by decide)),Z1415,Z1415⟩,⟨bk109.2.1.1.1.1,(R (R (zp false [23,29,33] [] 0 0 (by decide)) u24 24) u88 88),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zb 17 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 48 1 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z953,(R (zp true [14,26,47] [] 0 0 (by decide)) u112 112),Z953,Z953⟩,⟨Z1654,(R (R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u24 24) u88 88),Z1654,Z1654⟩,bk113.2.1.1.2.1⟩,⟨⟨Z249,(R (zp true [14,47] [32] 0 1 (by decide)) u112 112),Z249,Z249⟩,⟨Z1127,(zp true [22,26,31] [] 0 0 (by decide)),Z1127,Z1127⟩,⟨(R Z1969 u40 40),(R (R (zp false [9,23,29] [] 0 0 (by decide)) u24 24) u88 88),(R Z1969 u40 40),(R Z1969 u40 40)⟩,(R u120 (R u104 (zu 55 1 [53,51,39] (by decide)) 104) 120)⟩,⟨⟨bk1.2.2.2.2.1.1,(R (R (zp true [47,62] [32] 0 1 (by decide)) u112 112) u127 127),bk1.2.2.2.2.1.1,bk1.2.2.2.2.1.1⟩,⟨Z1316,(R (zp true [38,41,47] [] 0 0 (by decide)) u112 112),Z1316,Z1316⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(R u64 (R u62 (zu 63 0 [62,61,47] (by decide)) 62) 64)⟩,⟨⟨bk45.1.1.1.1.1,(R (zp true [11,25,62] [] 0 0 (by decide)) u127 127),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1438,(R (R (zp false [23,53] [40] 1 0 (by decide)) u24 24) u88 88),Z1438,Z1438⟩,⟨(R u62 bk45.2.1.2.2.2.1 62),(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),(R u62 bk45.2.1.2.2.2.1 62),(R u62 bk45.2.1.2.2.2.1 62)⟩,(zb 21 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(m.conC 2 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z988,(zp true [19,22,26] [] 0 0 (by decide)),Z988,Z988⟩,⟨Z1768,(R (R (zp false [5,20,23] [] 0 0 (by decide)) u24 24) u88 88),Z1768,Z1768⟩,(R u120 (zu 51 1 [49,55,59] (by decide)) 120)⟩,⟨⟨(R Z297 u78 78),(R (zp true [21,62] [16] 1 0 (by decide)) u127 127),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1160,(R (zp true [25,31,62] [] 0 0 (by decide)) u127 127),Z1160,Z1160⟩,⟨Z1996,(R (R (R (zp false [15,17,23] [] 0 0 (by decide)) u16 16) u24 24) u88 88),Z1996,Z1996⟩,(R u62 (zu 57 0 [61,41,25] (by decide)) 62)⟩,⟨⟨Z500,(R (zp true [7,19,47] [] 0 0 (by decide)) u112 112),Z500,Z500⟩,⟨Z1340,(R (R (zp false [5,23] [40] 1 0 (by decide)) u24 24) u88 88),Z1340,Z1340⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(m.conC 11 (by decide))⟩,⟨⟨(R Z746 u16 16),(R (zp true [11,59,62] [] 0 0 (by decide)) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1509 93),(zp false [3,5,29] [] 0 0 (by decide)),(R u93 Z1509 93),(R u93 Z1509 93)⟩,bk49.1.1.1.2.1,(zb 30 2 (by decide))⟩⟩,⟨⟨⟨Z162,(zp true [7,19] [32] 0 1 (by decide)),Z162,Z162⟩,⟨Z1031,(R (zp true [19,35,47] [] 0 0 (by decide)) u112 112),Z1031,Z1031⟩,⟨bk107.1.2.1.1.1,(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,bk113.2.2.2.1.1⟩,⟨⟨Z336,(R (zp true [25,62] [16] 1 0 (by decide)) u127 127),Z336,Z336⟩,⟨Z1191,(R (zp true [26,35,62] [] 0 0 (by decide)) u127 127),Z1191,Z1191⟩,⟨(R u120 (R u104 Z2078 104) 120),(R (R (R (zp false [15,23,33] [] 0 0 (by decide)) u16 16) u24 24) u88 88),(R u120 (R u104 Z2078 104) 120),(R u120 (R u104 Z2078 104) 120)⟩,bk43.2.2.2.2.2.1⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [7,31,47] [] 0 0 (by decide)) u112 112),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1365,(R (R (zp false [9,23] [46] 0 1 (by decide)) u24 24) u88 88),Z1365,Z1365⟩,⟨bk107.2.1.2.1.1,(zp false [20,29,30] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zb 11 2 (by decide))⟩,⟨⟨(R (R Z826 u78 78) u112 112),(R (R (zp true [13,25,62] [] 0 0 (by decide)) u78 78) u127 127),(R (R Z826 u78 78) u112 112),(R (R Z826 u78 78) u112 112)⟩,⟨(R u93 Z1546 93),(zp false [3,18,51] [] 0 0 (by decide)),(R u93 Z1546 93),(R u93 Z1546 93)⟩,bk113.1.2.1.1.2.2,(zb 35 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 42 5 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z922,(zp true [14,19,26] [] 0 0 (by decide)),Z922,Z922⟩,⟨Z1606,(zp false [3,33,53] [] 0 0 (by decide)),Z1606,Z1606⟩,bk113.1.2.2.1.2.2⟩,⟨⟨bk1.2.2.1.1.2.2,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1100,(R (zp true [21,35,47] [] 0 0 (by decide)) u112 112),Z1100,Z1100⟩,⟨bk109.1.1.2.2.1,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,(R (zl 54 0 [55,52,50,62,22] (by decide)) u56 56)⟩,⟨⟨Z380,(R (zp true [37,47] [32] 0 1 (by decide)) u112 112),Z380,Z380⟩,⟨(R u93 Z1293 93),(R (zp true [31,59,62] [] 0 0 (by decide)) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2197,(R (R (zp false [17,23,24] [] 0 0 (by decide)) u24 24) u88 88),Z2197,Z2197⟩,(R u109 (R u93 (zu 60 1 [56,44,28] (by decide)) 93) 109)⟩,⟨⟨Z596,(zp true [11,19,31] [] 0 0 (by decide)),Z596,Z596⟩,⟨Z1419,(R (zp false [18,27] [40] 0 0 (by decide)) u92 92),Z1419,Z1419⟩,⟨bk109.2.1.1.1.2,(R (R (zp false [23,29,57] [] 0 0 (by decide)) u24 24) u88 88),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(zb 17 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 51 4 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z968,(R (zp true [14,31,62] [] 0 0 (by decide)) u127 127),Z968,Z968⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (zp false [5,17,23] [] 0 0 (by decide)) u24 24) u88 88),(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,(zl 50 1 [51,54,58,34,18] (by decide))⟩,⟨⟨Z263,(zp true [19,35] [32] 0 1 (by decide)),Z263,Z263⟩,⟨Z1131,(R (zp true [22,31,62] [] 0 0 (by decide)) u127 127),Z1131,Z1131⟩,⟨Z1976,(R (R (zp false [9,23,53] [] 0 0 (by decide)) u24 24) u88 88),Z1976,Z1976⟩,bk49.2.2.2.2.2.2⟩,⟨⟨Z455,(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),Z455,Z455⟩,⟨Z1320,(R (zp true [38,59,62] [] 0 0 (by decide)) u127 127),Z1320,Z1320⟩,⟨(R u43 Z2225 43),(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u64 (zu 63 0 [62,47,31] (by decide)) 64)⟩,⟨⟨bk109.1.1.1.1.2,(zp true [11,31,41] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u93 Z1495 93),(R (R (zp false [23,57] [46] 0 1 (by decide)) u24 24) u88 88),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u62 bk45.2.2.1.2.1 62),(R (zp false [27,30,54] [] 0 0 (by decide)) u92 92),(R u62 bk45.2.2.1.2.1 62),(R u62 bk45.2.2.1.2.1 62)⟩,(zb 25 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 61 1 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z993,(R (zp true [19,22,62] [] 0 0 (by decide)) u127 127),Z993,Z993⟩,⟨Z1775,(R (R (zp false [5,23,30] [] 0 0 (by decide)) u24 24) u88 88),Z1775,Z1775⟩,(R u120 (zu 51 1 [55,59,19] (by decide)) 120)⟩,⟨⟨Z308,(zp true [22,31] [32] 0 1 (by decide)),Z308,Z308⟩,⟨Z1164,(R (zp true [25,37,47] [] 0 0 (by decide)) u112 112),Z1164,Z1164⟩,⟨(R Z2020 u40 40),(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),(R Z2020 u40 40),(R Z2020 u40 40)⟩,(zu 57 1 [56,41,25] (by decide))⟩,⟨⟨(R Z507 u78 78),(zp true [7,21,26] [] 0 0 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1350,(zp false [5,57] [40] 1 0 (by decide)),Z1350,Z1350⟩,⟨Z2242,(zp false [18,29,30] [] 0 0 (by decide)),Z2242,Z2242⟩,(zb 3 4 (by decide))⟩,⟨⟨Z755,(R (zp true [13,19,22] [] 0 0 (by decide)) u78 78),Z755,Z755⟩,⟨(R u93 Z1516 93),(R (R (zp false [3,9,23] [] 0 0 (by decide)) u24 24) u88 88),(R u93 Z1516 93),(R u93 Z1516 93)⟩,bk113.1.1.1.2.1,(zb 31 1 (by decide))⟩⟩,⟨⟨⟨Z172,(R (zp true [7,62] [32] 0 1 (by decide)) u127 127),Z172,Z172⟩,⟨(R (R Z1040 u88 88) u92 92),(R (zp true [19,37,62] [] 0 0 (by decide)) u127 127),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R Z1858 u40 40),(R (R (R (zp false [6,15,23] [] 0 0 (by decide)) u16 16) u24 24) u88 88),(R Z1858 u40 40),(R Z1858 u40 40)⟩,bk113.2.1.2.2.2.1⟩,⟨⟨Z343,(R (zp true [26,47] [32] 0 1 (by decide)) u112 112),Z343,Z343⟩,⟨(R Z1195 u88 88),(R (zp true [26,47,59] [] 0 0 (by decide)) u112 112),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u120 (R u104 Z2091 104) 120),(R (R (R (zp false [15,23,57] [] 0 0 (by decide)) u16 16) u24 24) u88 88),(R u120 (R u104 Z2091 104) 120),(R u120 (R u104 Z2091 104) 120)⟩,bk107.2.2.1.2.2.2⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [7,37,59] [] 0 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1386,(R (R (R (zp false [15,23] [40] 1 0 (by decide)) u16 16) u24 24) u88 88),Z1386,Z1386⟩,⟨bk45.1.2.2.2.2.1,(R (R (zp false [23,24,33] [] 0 0 (by decide)) u24 24) u88 88),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,(zb 13 1 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R (R Z1571 u78 78) u126 126),(R (R (zp false [3,23,24] [] 0 0 (by decide)) u24 24) u88 88),(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,bk49.1.2.1.2.2.2,(zb 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 38 1 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [13,37,47] [] 0 0 (by decide)) u78 78) u112 112),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1582,(R (R (zp false [3,23,53] [] 0 0 (by decide)) u24 24) u88 88),Z1582,Z1582⟩,bk49.1.2.2.1.2.2⟩,⟨⟨Z184,(zp true [11,35] [32] 0 1 (by decide)),Z184,Z184⟩,⟨(R Z1067 u29 29),(R (R (zp true [19,47,62] [] 0 0 (by decide)) u112 112) u127 127),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1873,(R (R (R (zp false [6,23,27] [] 0 0 (by decide)) u24 24) u88 88) u92 92),Z1873,Z1873⟩,(R (zl 53 0 [52,55,49,37,21] (by decide)) u56 56)⟩,⟨⟨Z349,(R (zp true [31,47] [16] 0 0 (by decide)) u112 112),Z349,Z349⟩,⟨Z1254,(R (zp true [31,35,62] [] 0 0 (by decide)) u127 127),Z1254,Z1254⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (R (zp false [15,27,53] [] 0 0 (by decide)) u16 16) u92 92),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(zu 59 0 [57,51,27] (by decide))⟩,⟨⟨Z565,(R (zp true [7,47,59] [] 0 0 (by decide)) u112 112),Z565,Z565⟩,⟨(R Z1407 u92 92),(zp false [17,20] [46] 0 1 (by decide)),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk45.1.2.2.1.1,(R (R (R (zp false [23,27,30] [] 0 0 (by decide)) u24 24) u88 88) u92 92),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(zb 14 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 47 0 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z930,(zp true [14,21,26] [] 0 0 (by decide)),Z930,Z930⟩,⟨(R Z1623 u127 127),(R (R (zp false [5,9,23] [] 0 0 (by decide)) u24 24) u88 88),(R Z1623 u127 127),(R Z1623 u127 127)⟩,bk49.2.1.2.1.2.1⟩,⟨⟨bk65.2.2.1.1.2.2,(R (R (zp true [13,47] [32] 0 1 (by decide)) u78 78) u112 112),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1105,(R (zp true [21,41,47] [] 0 0 (by decide)) u112 112),Z1105,Z1105⟩,⟨Z1939,(zp false [9,17,33] [] 0 0 (by decide)),Z1939,Z1939⟩,(R u120 (zu 54 1 [55,50,38] (by decide)) 120)⟩,⟨⟨(R u104 Z388 104),(R (zp true [41,47] [16] 1 0 (by decide)) u112 112),(R u104 Z388 104),(R u104 Z388 104)⟩,⟨Z1309,(R (R (zp true [35,47,62] [] 0 0 (by decide)) u112 112) u127 127),Z1309,Z1309⟩,⟨Z2203,(R (R (zp false [17,23,51] [] 0 0 (by decide)) u24 24) u88 88),Z2203,Z2203⟩,(R u64 (R u62 (zu 61 0 [63,53,29] (by decide)) 62) 64)⟩,⟨⟨(R Z612 u92 92),(R (zp true [11,21,62] [] 0 0 (by decide)) u127 127),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1425,(R (R (R (zp false [23,27] [46] 0 1 (by decide)) u24 24) u88 88) u92 92),Z1425,Z1425⟩,⟨bk109.2.1.2.1.1,(R (R (zp false [23,33,53] [] 0 0 (by decide)) u24 24) u88 88),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 18 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 53 5 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z980,(R (zp true [14,41,47] [] 0 0 (by decide)) u112 112),Z980,Z980⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [5,17,54] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,(zl 51 0 [50,49,59,35,19] (by decide))⟩,⟨⟨Z283,(zp true [21,25] [32] 0 1 (by decide)),Z283,Z283⟩,⟨(R Z1142 u88 88),(R (zp true [22,47,59] [] 0 0 (by decide)) u112 112),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u104 Z1984 104),(zp false [9,24,33] [] 0 0 (by decide)),(R u104 Z1984 104),(R u104 Z1984 104)⟩,bk113.2.2.2.2.1.2⟩,⟨⟨Z478,(R (R (zp true [7,13,62] [] 0 0 (by decide)) u78 78) u127 127),Z478,Z478⟩,⟨Z1325,(zp false [29] [40,46] 0 1 (by decide)),Z1325,Z1325⟩,⟨bk107.1.2.2.2.1.1,(R (R (R (zp false [18,23,27] [] 0 0 (by decide)) u24 24) u88 88) u92 92),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(zb 0 0 (by decide))⟩,⟨⟨(R Z692 u16 16),(R (zp true [11,37,62] [] 0 0 (by decide)) u127 127),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1500 93),(R (zp false [27,30] [46] 0 1 (by decide)) u92 92),(R u93 Z1500 93),(R u93 Z1500 93)⟩,(R u45 bk43.2.2.1.1.2.2 45),(zb 26 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 61 5 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1004,(R (zp true [19,26,62] [] 0 0 (by decide)) u127 127),Z1004,Z1004⟩,⟨Z1782,(R (R (zp false [5,23,57] [] 0 0 (by decide)) u24 24) u88 88),Z1782,Z1782⟩,bk49.2.2.1.1.2.2⟩,⟨⟨Z323,(R (zp true [22,62] [32] 0 1 (by decide)) u127 127),Z323,Z323⟩,⟨(R Z1173 u24 24),(R (zp true [25,41,62] [] 0 0 (by decide)) u127 127),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u104 Z2026 104),(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),(R u104 Z2026 104),(R u104 Z2026 104)⟩,(R (zl 57 1 [56,59,61,49,41] (by decide)) u126 126)⟩,⟨⟨Z512,(zp true [7,22,26] [] 0 0 (by decide)),Z512,Z512⟩,⟨(R Z1355 u92 92),(R (zp false [6,27] [46] 0 1 (by decide)) u92 92),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨bk43.2.1.2.2.2.1,(R (R (R (zp false [20,23,27] [] 0 0 (by decide)) u24 24) u88 88) u92 92),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(zb 7 2 (by decide))⟩,⟨⟨Z775,(R (R (zp true [13,21,47] [] 0 0 (by decide)) u78 78) u112 112),Z775,Z775⟩,⟨(R u62 Z1534 62),(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),(R u62 Z1534 62),(R u62 Z1534 62)⟩,bk113.1.1.2.1.2.2,(zb 33 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 41 0 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z894,(R (R (zp true [13,38,62] [] 0 0 (by decide)) u78 78) u127 127),Z894,Z894⟩,⟨Z1592,(R (zp false [3,27,30] [] 0 0 (by decide)) u92 92),Z1592,Z1592⟩,bk49.1.2.1.1.2.2⟩,⟨⟨Z189,(R (zp true [11,62] [32] 0 1 (by decide)) u127 127),Z189,Z189⟩,⟨(R u93 Z1076 93),(R (zp true [21,22,62] [] 0 0 (by decide)) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1879,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),Z1879,Z1879⟩,(R u120 (zu 53 1 [55,49,37] (by decide)) 120)⟩,⟨⟨Z353,(R (zp true [31,62] [16] 1 0 (by decide)) u127 127),Z353,Z353⟩,⟨Z1278,(R (zp true [31,38,47] [] 0 0 (by decide)) u112 112),Z1278,Z1278⟩,⟨Z2155,(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),Z2155,Z2155⟩,(R (zl 59 1 [58,57,63,51,43] (by decide)) u128 128)⟩,⟨⟨(R Z587 u16 16),(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1411 u92 92),(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2312 45),(R (R (R (zp false [23,27,54] [] 0 0 (by decide)) u24 24) u88 88) u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zb 14 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(m.conC 10 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z934,(R (zp true [14,22,62] [] 0 0 (by decide)) u127 127),Z934,Z934⟩,⟨(R u64 Z1632 64),(zp false [5,9,53] [] 0 0 (by decide)),(R u64 Z1632 64),(R u64 Z1632 64)⟩,bk113.2.1.2.2.1⟩,⟨⟨bk65.2.2.1.1.1,(zp true [14,35] [32] 0 1 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1115,(R (zp true [21,59,62] [] 0 0 (by decide)) u127 127),Z1115,Z1115⟩,⟨(R Z1964 u40 40),(zp false [9,20,53] [] 0 0 (by decide)),(R Z1964 u40 40),(R Z1964 u40 40)⟩,(R u120 (zu 55 1 [54,53,51] (by decide)) 120)⟩,⟨⟨(R u104 Z397 104),(R (R (zp true [47,62] [16] 0 0 (by decide)) u112 112) u127 127),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1313,(R (zp true [37,47,59] [] 0 0 (by decide)) u112 112),Z1313,Z1313⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(R u64 (zu 62 0 [63,54,30] (by decide)) 64)⟩,⟨⟨(R Z616 u92 92),(zp true [11,25,35] [] 0 0 (by decide)),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1430,(R (R (zp false [23,33] [40] 1 0 (by decide)) u24 24) u88 88),Z1430,Z1430⟩,⟨(R u62 bk45.2.2.1.1.2.2 62),(R (R (zp false [23,53,57] [] 0 0 (by decide)) u24 24) u88 88),(R u62 bk45.2.2.1.1.2.2 62),(R u62 bk45.2.2.1.1.2.2 62)⟩,(zb 20 2 (by decide))⟩⟩,⟨⟨⟨Z87,(zb 57 1 (by decide)),Z87,Z87⟩,⟨Z984,(R (zp true [14,59,62] [] 0 0 (by decide)) u127 127),Z984,Z984⟩,⟨Z1754,(R (zp false [5,18,27] [] 0 0 (by decide)) u92 92),Z1754,Z1754⟩,(R u120 (zu 51 1 [50,55,35] (by decide)) 120)⟩,⟨⟨(R Z294 u78 78),(R (zp true [21,47] [16] 1 0 (by decide)) u112 112),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1147 u88 88),(R (zp true [25,26,47] [] 0 0 (by decide)) u112 112),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1988,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),Z1988,Z1988⟩,(R u62 (zu 57 0 [56,61,41] (by decide)) 62)⟩,⟨⟨Z489,(zp true [7,14,37] [] 0 0 (by decide)),Z489,Z489⟩,⟨Z1332,(zp false [5,6] [46] 0 1 (by decide)),Z1332,Z1332⟩,⟨bk107.2.1.1.1.2.2,(R (R (zp false [18,23,53] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,(zb 0 4 (by decide))⟩,⟨⟨Z696,(R (zp true [11,41,62] [] 0 0 (by decide)) u127 127),Z696,Z696⟩,⟨(R u93 Z1505 93),(zp false [30,54] [46] 0 1 (by decide)),(R u93 Z1505 93),(R u93 Z1505 93)⟩,(R u109 bk107.2.2.1.1.2.1 109),(zb 27 5 (by decide))⟩⟩,⟨⟨⟨Z159,(zb 62 3 (by decide)),Z159,Z159⟩,⟨Z1018,(zp true [19,31,59] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨bk107.1.1.2.2.1.2,(zp false [5,24,57] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,bk113.2.2.1.1.2.2⟩,⟨⟨Z332,(zp true [25,41] [32] 0 1 (by decide)),Z332,Z332⟩,⟨Z1188,(zp true [26,31,35] [] 0 0 (by decide)),Z1188,Z1188⟩,⟨Z2041,(R (R (R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u24 24) u88 88) u92 92),Z2041,Z2041⟩,(R (zl 57 1 [59,61,49,41,25] (by decide)) u126 126)⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [7,25,62] [] 0 0 (by decide)) u127 127),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1360,(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),Z1360,Z1360⟩,⟨bk43.2.2.1.1.1,(R (R (zp false [20,23,51] [] 0 0 (by decide)) u24 24) u88 88),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(zb 9 3 (by decide))⟩,⟨⟨Z811,(R (R (zp true [13,22,62] [] 0 0 (by decide)) u78 78) u127 127),Z811,Z811⟩,⟨(R u62 Z1538 62),(zp false [3,17,51] [] 0 0 (by decide)),(R u62 Z1538 62),(R u62 Z1538 62)⟩,bk113.1.2.1.1.1,(zb 33 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 41 4 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z907,(R (R (R (zp true [13,47,62] [] 0 0 (by decide)) u78 78) u112 112) u127 127),Z907,Z907⟩,⟨(R u93 Z1601 93),(zp false [3,29,51] [] 0 0 (by decide)),(R u93 Z1601 93),(R u93 Z1601 93)⟩,bk113.1.2.1.2.2.1⟩,⟨⟨Z193,(R (zp true [13,22] [32] 0 1 (by decide)) u78 78),Z193,Z193⟩,⟨(R u93 Z1088 93),(R (zp true [21,26,62] [] 0 0 (by decide)) u127 127),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1890,(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),Z1890,Z1890⟩,(m.sepC 54 (by decide))⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R (zp true [35,47] [32] 0 1 (by decide)) u112 112),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R u93 Z1286 93),(R (zp true [31,41,62] [] 0 0 (by decide)) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2178,(zp false [17,18,51] [] 0 0 (by decide)),Z2178,Z2178⟩,(R (R (zl 59 1 [58,63,51,43,27] (by decide)) u92 92) u128 128)⟩,⟨⟨(R Z591 u16 16),(R (zp true [11,14,62] [] 0 0 (by decide)) u127 127),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1416,(R (R (zp false [18,23] [40] 0 0 (by decide)) u24 24) u88 88),Z1416,Z1416⟩,⟨bk109.1.2.2.1.2,(R (R (zp false [23,29,51] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zb 17 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 51 0 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z959,(R (zp true [14,26,62] [] 0 0 (by decide)) u127 127),Z959,Z959⟩,⟨(R (R Z1672 u88 88) u92 92),(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,bk113.2.1.1.1.2.2⟩,⟨⟨Z258,(R (zp true [14,62] [16] 1 0 (by decide)) u127 127),Z258,Z258⟩,⟨Z1128,(R (zp true [22,26,47] [] 0 0 (by decide)) u112 112),Z1128,Z1128⟩,⟨(R u104 Z1972 104),(R (R (zp false [9,23,30] [] 0 0 (by decide)) u24 24) u88 88),(R u104 Z1972 104),(R u104 Z1972 104)⟩,(R (R u120 (R (zl 55 1 [54,53,51,63,23] (by decide)) u88 88) 120) u128 128)⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [59,62] [32] 0 1 (by decide)) u127 127),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1317,(R (zp true [38,41,62] [] 0 0 (by decide)) u127 127),Z1317,Z1317⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(R u64 (R u62 (zu 63 0 [62,61,31] (by decide)) 62) 64)⟩,⟨⟨bk45.1.1.1.2.1,(zp true [11,26,31] [] 0 0 (by decide)),bk45.1.1.1.2.1,bk45.1.1.1.2.1⟩,⟨Z1439,(R (R (zp false [23,53] [46] 0 1 (by decide)) u24 24) u88 88),Z1439,Z1439⟩,⟨bk45.2.1.2.1.2.2,(zp false [24,29,57] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(zb 22 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(m.conC 8 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z989,(zp true [19,22,31] [] 0 0 (by decide)),Z989,Z989⟩,⟨Z1771,(R (R (zp false [5,23,24] [] 0 0 (by decide)) u24 24) u88 88),Z1771,Z1771⟩,(R u120 (zu 51 1 [49,55,19] (by decide)) 120)⟩,⟨⟨(R Z298 u78 78),(R (zp true [21,62] [32] 0 1 (by decide)) u127 127),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1161,(R (zp true [25,35,47] [] 0 0 (by decide)) u112 112),Z1161,Z1161⟩,⟨Z2008,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),Z2008,Z2008⟩,(zl 57 0 [56,59,49,41,25] (by decide))⟩,⟨⟨Z501,(zp true [7,19,59] [] 0 0 (by decide)),Z501,Z501⟩,⟨Z1341,(R (R (zp false [5,23] [46] 0 1 (by decide)) u24 24) u88 88),Z1341,Z1341⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(zb 3 0 (by decide))⟩,⟨⟨(R Z747 u16 16),(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1513 93),(R (R (zp false [3,6,23] [] 0 0 (by decide)) u24 24) u88 88),(R u93 Z1513 93),(R u93 Z1513 93)⟩,bk49.1.1.2.1.2.1,(zb 30 5 (by decide))⟩⟩,⟨⟨⟨Z164,(zp true [7,37] [32] 0 1 (by decide)),Z164,Z164⟩,⟨(R (R Z1036 u88 88) u92 92),(R (zp true [19,35,62] [] 0 0 (by decide)) u127 127),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1833,(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),Z1833,Z1833⟩,bk113.2.2.1.2.2.2⟩,⟨⟨Z340,(R (zp true [25,62] [32] 0 1 (by decide)) u127 127),Z340,Z340⟩,⟨Z1192,(R (zp true [26,38,62] [] 0 0 (by decide)) u127 127),Z1192,Z1192⟩,⟨(R u120 (R u104 Z2081 104) 120),(R (R (R (zp false [15,23,51] [] 0 0 (by decide)) u16 16) u24 24) u88 88),(R u120 (R u104 Z2081 104) 120),(R u120 (R u104 Z2081 104) 120)⟩,bk107.2.2.2.2.1.1⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [7,31,59] [] 0 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1371,(zp false [9,53] [46] 0 1 (by decide)),Z1371,Z1371⟩,⟨bk107.2.1.1.2.2.2,(zp false [20,29,54] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(zb 11 4 (by decide))⟩,⟨⟨(R (R Z827 u78 78) u112 112),(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),(R (R Z827 u78 78) u112 112),(R (R Z827 u78 78) u112 112)⟩,⟨(R u93 Z1547 93),(R (R (zp false [3,20,23] [] 0 0 (by decide)) u24 24) u88 88),(R u93 Z1547 93),(R u93 Z1547 93)⟩,bk113.1.2.1.1.2.1,(zb 35 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(zb 44 0 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z923,(zp true [14,19,37] [] 0 0 (by decide)),Z923,Z923⟩,⟨(R u93 Z1609 93),(R (R (zp false [5,6,23] [] 0 0 (by decide)) u24 24) u88 88),(R u93 Z1609 93),(R u93 Z1609 93)⟩,bk113.2.1.1.1.1⟩,⟨⟨bk1.2.2.1.2.2.2,(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1101,(R (zp true [21,35,62] [] 0 0 (by decide)) u127 127),Z1101,Z1101⟩,⟨bk109.1.1.2.1.2,(R (R (zp false [9,17,23] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,(R (zl 54 0 [55,52,62,38,22] (by decide)) u56 56)⟩,⟨⟨Z381,(R (zp true [37,62] [32] 0 1 (by decide)) u127 127),Z381,Z381⟩,⟨(R u93 Z1299 93),(zp true [35,38,59] [] 0 0 (by decide)),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2199,(R (R (R (zp false [17,23,27] [] 0 0 (by decide)) u24 24) u88 88) u92 92),Z2199,Z2199⟩,(R u109 (R u93 (zu 60 1 [52,44,28] (by decide)) 93) 109)⟩,⟨⟨Z602,(R (zp true [11,19,47] [] 0 0 (by decide)) u112 112),Z602,Z602⟩,⟨Z1421,(R (R (zp false [20,23] [40] 1 0 (by decide)) u24 24) u88 88),Z1421,Z1421⟩,⟨bk109.1.2.1.2.2.2,(R (R (zp false [23,30,33] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 18 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 51 5 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z969,(R (zp true [14,35,62] [] 0 0 (by decide)) u127 127),Z969,Z969⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),(zp false [5,17,24] [] 0 0 (by decide)),(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,(m.sepC 51 (by decide))⟩,⟨⟨Z267,(R (zp true [19,47] [16] 1 0 (by decide)) u112 112),Z267,Z267⟩,⟨Z1138,(R (zp true [22,38,47] [] 0 0 (by decide)) u112 112),Z1138,Z1138⟩,⟨Z1979,(R (R (zp false [9,23,54] [] 0 0 (by decide)) u24 24) u88 88),Z1979,Z1979⟩,bk113.2.2.2.1.2.2⟩,⟨⟨Z459,(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),Z459,Z459⟩,⟨Z1321,(R (zp true [41,47,59] [] 0 0 (by decide)) u112 112),Z1321,Z1321⟩,⟨bk107.1.2.2.2.2.1,(zp false [17,29,51] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(R u64 (R u62 (zu 63 0 [61,59,47] (by decide)) 62) 64)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (zp true [11,31,47] [] 0 0 (by decide)) u112 112),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1496 93),(R (zp false [24,27] [46] 0 1 (by decide)) u92 92),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨bk109.2.1.2.2.1,(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zb 25 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(m.conC 7 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z997,(R (zp true [19,25,47] [] 0 0 (by decide)) u112 112),Z997,Z997⟩,⟨Z1778,(R (R (zp false [5,23,33] [] 0 0 (by decide)) u24 24) u88 88),Z1778,Z1778⟩,(R u120 (zu 51 1 [55,35,19] (by decide)) 120)⟩,⟨⟨Z309,(zp true [22,35] [32] 0 1 (by decide)),Z309,Z309⟩,⟨Z1166,(R (zp true [25,37,62] [] 0 0 (by decide)) u127 127),Z1166,Z1166⟩,⟨(R Z2021 u40 40),(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),(R Z2021 u40 40),(R Z2021 u40 40)⟩,(zu 57 1 [59,49,41] (by decide))⟩,⟨⟨(R Z508 u78 78),(zp true [7,21,35] [] 0 0 (by decide)),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1351,(zp false [5,57] [46] 0 1 (by decide)),Z1351,Z1351⟩,⟨bk43.2.1.2.1.2.2,(zp false [18,29,51] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(zb 5 4 (by decide))⟩,⟨⟨Z758,(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),Z758,Z758⟩,⟨(R u93 Z1517 93),(R (R (R (zp false [3,15,23] [] 0 0 (by decide)) u16 16) u24 24) u88 88),(R u93 Z1517 93),(R u93 Z1517 93)⟩,bk113.1.1.1.2.2.1,(zb 31 2 (by decide))⟩⟩,⟨⟨⟨Z175,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),Z175,Z175⟩,⟨(R (R Z1041 u88 88) u92 92),(R (zp true [19,38,47] [] 0 0 (by decide)) u112 112),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R Z1862 u40 40),(R (zp false [6,15,30] [] 0 0 (by decide)) u16 16),(R Z1862 u40 40),(R Z1862 u40 40)⟩,(zl 52 1 [53,54,60,36,20] (by decide))⟩,⟨⟨Z344,(R (zp true [26,62] [16] 1 0 (by decide)) u127 127),Z344,Z344⟩,⟨(R Z1196 u88 88),(R (R (zp true [26,47,62] [] 0 0 (by decide)) u112 112) u127 127),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u120 (R u104 Z2094 104) 120),(R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u92 92),(R u120 (R u104 Z2094 104) 120),(R u120 (R u104 Z2094 104) 120)⟩,bk107.2.2.1.2.2.1⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [7,37,62] [] 0 0 (by decide)) u127 127),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1397,(R (R (R (zp false [15,23] [46] 0 1 (by decide)) u16 16) u24 24) u88 88),Z1397,Z1397⟩,⟨bk45.1.2.2.2.1,(R (R (zp false [23,24,51] [] 0 0 (by decide)) u24 24) u88 88),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zb 13 2 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [13,31,47] [] 0 0 (by decide)) u78 78) u112 112),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1572,(R (R (R (zp false [3,23,27] [] 0 0 (by decide)) u24 24) u88 88) u92 92),Z1572,Z1572⟩,bk49.1.2.2.1.1,(zb 37 3 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
