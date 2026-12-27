import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1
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
private def s19449 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 102266662158352) (lf 155653) (lf 155653)) (node (lf 26940786663461) (lf 1004403881100640264) (lf 26940786663461) (lf 26940786663461)) (lf 696403) (lf 3350935)) (node (node (lf 110512261177481) (lf 900803496814116888) (lf 110512261177481) (lf 110512261177481)) (node (lf 401425) (lf 122606955397162) (lf 401425) (lf 401425)) (lf 1728667) (lf 107212987195422)) (node (node (lf 936836693155233932) (lf 918833291304992808) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 105015911211163) (lf 129753110380592) (lf 105015911211163) (lf 105015911211163)) (lf 7047258153) (lf 86867861594142)) (node (node (lf 253979) (lf 109963646500936) (lf 253979) (lf 253979)) (lf 99135164195684672269221896) (lf 1103514964915290292) (lf 109963645616195))) (node (node (node (lf 1089541) (lf 954842294296150032) (lf 1089541) (lf 1089541)) (node (lf 57727649128457) (lf 1071979316256817164) (lf 57727649128457) (lf 57727649128457)) (lf 974937) (lf 3391829)) (node (node (lf 112709673787525) (lf 7527028273677414498334) (lf 112709673787525) (lf 112709673787525)) (node (lf 8929061901273685835922) (lf 1044957721445335096) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 778271) (lf 98965710725136)) (node (node (lf 117108257235091) (lf 102265856458792) (lf 117108257235091) (lf 117108257235091)) (node (lf 69823216672799) (lf 828753594659766310) (lf 69823216672799) (lf 69823216672799)) (lf 9224444023324234301610) (lf 918826688060915747)) (node (node (lf 88521357615247) (lf 116560312926292) (lf 88521357615247) (lf 88521357615247)) (lf 13758980235) (lf 8523833451) (lf 927853686511222860))) (node (node (node (lf 13221666949) (lf 756688306724732952) (lf 13221666949) (lf 13221666949)) (node (lf 1053944578930204834) (lf 122605479002132) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1826967) (lf 3260771)) (node (node (lf 113809185431691) (lf 918833290633904158) (lf 113809185431691) (lf 113809185431691)) (node (lf 1499191) (lf 882780298319101960) (lf 1499191) (lf 1499191)) (lf 1925315) (lf 756688304778575896)) (node (node (lf 3691175955) (lf 113261778665550) (lf 3691175955) (lf 3691175955)) (node (lf 1630403) (lf 1044942872669356080) (lf 1630403) (lf 1630403)) (lf 15906480301) (lf 13087752364)) (node (node (lf 1368227) (lf 954863183003811894) (lf 1368227) (lf 1368227)) (lf 8707854109071898083468) (lf 3293449) (lf 6198790635077291409424))) (node (node (node (lf 22541666230281) (lf 98966247833624) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288653839) (lf 122606552743972) (lf 3288653839) (lf 3288653839)) (lf 14564368537) (lf 3375481)) (node (node (lf 44533509398537) (lf 927828391100006430) (lf 44533509398537) (lf 44533509398537)) (node (lf 466999) (lf 7010591488410552565774) (lf 466999) (lf 466999)) (lf 16443547845) (lf 94568603475998)) (node (node (lf 84628054252196339615170568) (lf 12483657854) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1630279) (lf 1908945) (lf 12080381987)) (node (node (lf 8412490009117514285188) (lf 954873080621727816) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 53331750412305) (lf 3522847) (lf 837761899331649552)))) (node (node (node (node (lf 1138821) (lf 954862086713409552) (lf 1138821) (lf 1138821)) (node (lf 26940786663433) (lf 1004380791624548364) (lf 26940786663433) (lf 26940786663433)) (lf 1728659) (lf 3473729)) (node (node (lf 9597722763) (lf 918817895323631640) (lf 9597722763) (lf 9597722763)) (node (lf 1378164161762451490) (lf 122607894986800) (lf 1378164161762451490) (lf 1378164161762451490)) (lf 1810525) (lf 684626310546522128)) (node (node (lf 1543675923) (lf 98967321821224) (lf 1543675923) (lf 1543675923)) (node (lf 1126004372998013082) (lf 855785095008075832) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 15638257833) (lf 94569274605603)) (node (node (lf 12550660251) (lf 12483723360) (lf 12550660251) (lf 12550660251)) (lf 128107132035269) (lf 8523800631) (lf 12483035171))) (node (node (node (lf 4630618117) (lf 810734804546076696) (lf 4630618117) (lf 4630618117)) (node (lf 128104447385737) (lf 1004393985898496014) (lf 128104447385737) (lf 128104447385737)) (lf 581655) (lf 3490135)) (node (node (lf 918828891447050372) (lf 756691607272882206) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 99517816152213) (lf 1062972120357503038) (lf 99517816152213) (lf 99517816152213)) (lf 1585320401457348696) (lf 927848735286345744)) (node (node (lf 117110136316053) (lf 900812292907139112) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015844192414) (lf 7010591501604692099110) (lf 105015844192414) (lf 105015844192414)) (lf 200118431989836) (lf 954855485616971816)) (node (node (lf 8191210140627843104910) (lf 927843790034157622) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 59928820162629) (lf 16846315707) (lf 112161125810252))) (node (node (node (lf 1006706695) (lf 102266125352984) (lf 1006706695) (lf 1006706695)) (node (lf 130303739125925) (lf 122606687879206) (lf 130303739125925) (lf 130303739125925)) (lf 9076798002143725928598) (lf 3260777)) (node (node (lf 113810124955783) (lf 98966650732574) (lf 113810124955783) (lf 113810124955783)) (node (lf 93696104730989123407757334) (lf 8560117987306438590472) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 7852597349) (lf 102264782479384)) (node (node (lf 10671562903) (lf 102266796605494) (lf 10671562903) (lf 10671562903)) (node (lf 55530236715013) (lf 8707718987882426777656) (lf 55530236715013) (lf 55530236715013)) (lf 8523735143) (lf 11543511075)) (node (node (lf 1315106069458231330) (lf 109963645812808) (lf 1315106069458231330) (lf 1315106069458231330)) (lf 100949364644899552838074382) (lf 3522833) (lf 837753103238496272))) (node (node (node (lf 79790579942186610048679940) (lf 7822239225953552613400) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7449485327) (lf 1071979317867429924) (lf 7449485327) (lf 7449485327)) (lf 1007699) (lf 3506553)) (node (node (lf 10035389090457605734408) (lf 98967590600744) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 466985) (lf 1071944682177413140) (lf 466985) (lf 466985)) (lf 7449944167) (lf 98966649987102)) (node (node (lf 101715631349909) (lf 954876382243618894) (lf 101715631349909) (lf 101715631349909)) (lf 15503794375) (lf 16443662515) (lf 12080627747)) (node (node (lf 6912663591) (lf 954875279644983372) (lf 6912663591) (lf 6912663591)) (lf 53331750363153) (lf 3326245) (lf 756683908678221840)))) (node (node (node (node (lf 1204359) (lf 7822239221555506102288) (lf 1204359) (lf 1204359)) (node (lf 57727112241161) (lf 1004393985764278284) (lf 57727112241161) (lf 57727112241161)) (lf 102762089264516544363790356) (lf 3293509)) (node (node (lf 11476787339) (lf 954846690329395224) (lf 11476787339) (lf 11476787339)) (node (lf 100617462112403) (lf 122608700391472) (lf 100617462112403) (lf 100617462112403)) (lf 6241820749) (lf 756683906732064784)) (node (node (lf 12013707411) (lf 7600878305864728363048) (lf 12013707411) (lf 12013707411)) (node (lf 516151) (lf 1071957877122252856) (lf 516151) (lf 516151)) (lf 1049465172316979368) (lf 98967321116707)) (node (node (lf 221197) (lf 109963243405384) (lf 221197) (lf 221197)) (lf 8560226109437932765320) (lf 7852597305) (lf 12483584126))) (node (node (node (lf 9463472261) (lf 711652310450946072) (lf 9463472261) (lf 9463472261)) (node (lf 1044936279962468488) (lf 1004403881503293454) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 1777863) (lf 3408225)) (node (node (lf 1140973579) (lf 918828892587393054) (lf 1140973579) (lf 1140973579)) (node (lf 134702591025317) (lf 1099008066416705644) (lf 134702591025317) (lf 134702591025317)) (lf 106994141370981130044981282) (lf 89619862126608)) (node (node (lf 954862087250813074) (lf 927833888658145320) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 516153) (lf 1044936275599491120) (lf 516153) (lf 516153)) (lf 15906726061) (lf 107213658783784)) (node (node (lf 10805821592) (lf 900819987475267638) (lf 10805821592) (lf 10805821592)) (lf 100344827939109294114947140) (lf 137455329968348) (lf 113262784675918))) (node (node (node (lf 4765048839) (lf 94568201322520) (lf 4765048839) (lf 4765048839)) (node (lf 129753983303844) (lf 122608298491966) (lf 129753983303844) (lf 129753983303844)) (lf 5973385241) (lf 3195245)) (node (node (lf 927828394321764490) (lf 819742002056183838) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 7010591510958326464662) (lf 855760899175481356) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7315693605) (lf 927848735823216664)) (node (node (lf 12282159251) (lf 954863188104085558) (lf 12282159251) (lf 12282159251)) (lf 125907840344261) (lf 131407344877774) (lf 100067638165539)) (node (node (lf 95119098552453) (lf 954876383183142990) (lf 95119098552453) (lf 95119098552453)) (lf 8781650092566125297806) (lf 3490073) (lf 6198817656675055681552))) (node (node (node (lf 92918464454791) (lf 918836588766134296) (lf 92918464454791) (lf 92918464454791)) (node (lf 7449600043) (lf 1004403883113906214) (lf 7449600043) (lf 7449600043)) (lf 1827037) (lf 3416479)) (node (node (lf 88520417992841) (lf 918828893258481704) (lf 88520417992841) (lf 88520417992841)) (node (lf 101717107974297) (lf 93469226172458) (lf 101717107974297) (lf 101717107974297)) (lf 15638257831) (lf 107214867251230)) (node (node (lf 119307817394313) (lf 116559776301140) (lf 119307817394313) (lf 119307817394313)) (lf 1646665) (lf 7852679253) (lf 918841538581725238)) (node (node (lf 127004935774343) (lf 116556689047636) (lf 127004935774343) (lf 127004935774343)) (lf 14027448521) (lf 3162419) (lf 102266125287440)))) (node (node (node (node (lf 1335435) (lf 102264245846032) (lf 1335435) (lf 1335435)) (node (lf 31338833158153) (lf 1004407179904008204) (lf 31338833158153) (lf 31338833158153)) (lf 8117540287063797563540) (lf 3391821)) (node (node (lf 1140957189) (lf 810740302506950686) (lf 1140957189) (lf 1140957189)) (node (lf 102816619585683) (lf 130856849883184) (lf 102816619585683) (lf 102816619585683)) (lf 1810637) (lf 94567664214032)) (node (node (lf 1677893637) (lf 900822191330361384) (lf 1677893637) (lf 1677893637)) (node (lf 1040447) (lf 855774093315014692) (lf 1040447) (lf 1040447)) (lf 15906726059) (lf 819747494782369827)) (node (node (lf 10551960965571011592206) (lf 112162266660940) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 1663051) (lf 1693418338057388088) (lf 109962102308936))) (node (node (node (lf 10000375941) (lf 6715371531134182948888) (lf 10000375941) (lf 10000375941)) (node (lf 129205167038635) (lf 1062972117136277518) (lf 129205167038635) (lf 129205167038635)) (lf 2023635) (lf 3514795)) (node (node (lf 5301739535) (lf 94568604221470) (lf 5301739535) (lf 5301739535)) (node (lf 1098979476296319140) (lf 6789149491433807593480) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 1925351) (lf 711652306357305368)) (node (node (lf 2080579607) (lf 92367433236520) (lf 2080579607) (lf 2080579607)) (node (lf 1597507) (lf 1044939574134423600) (lf 1597507) (lf 1597507)) (lf 1941677) (lf 100067101401142)) (node (node (lf 303139) (lf 918834387998048310) (lf 303139) (lf 303139)) (lf 130305886822541) (lf 14093884494345342271550) (lf 116561319805012))) (node (node (node (lf 13355835527) (lf 900818891721736216) (lf 13355835527) (lf 13355835527)) (node (lf 4228259883) (lf 129757338665068) (lf 4228259883) (lf 4228259883)) (lf 729161) (lf 3285391)) (node (node (lf 26939175854093) (lf 102265185615902) (lf 26939175854093) (lf 26939175854093)) (node (lf 9076653869361651826838) (lf 87970460073998) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15638241477) (lf 107212585041944)) (node (node (lf 1253401) (lf 112162669690956) (lf 1253401) (lf 1253401)) (lf 7822338331541218279556) (lf 1958121) (lf 112163273736268)) (node (node (lf 99517413499013) (lf 116560715825236) (lf 99517413499013) (lf 99517413499013)) (lf 44535523156041) (lf 3408159) (lf 711647912404434960))) (node (node (node (lf 92919001325701) (lf 102264782962712) (lf 92919001325701) (lf 92919001325701)) (node (lf 7449600015) (lf 1044957720237375526) (lf 7449600015) (lf 7449600015)) (lf 1810587) (lf 3441023)) (node (node (lf 114909770817677) (lf 94569275310120) (lf 114909770817677) (lf 114909770817677)) (node (lf 101717040857240) (lf 104464342564912) (lf 101717040857240) (lf 101717040857240)) (lf 1908841) (lf 954852741804097566)) (node (node (lf 7969822186296669536392) (lf 927841590876684342) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 44535120437257) (lf 16443662517) (lf 100062001127478)) (node (node (lf 1035920284480454790) (lf 1004392885984198664) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 114912724066449) (lf 3326259) (lf 954857688666898448))))) (node (node (node (node (node (lf 155655) (lf 900818891184865296) (lf 155655) (lf 155655)) (node (lf 31338833174565) (lf 1004407179635572744) (lf 31338833174565) (lf 31338833174565)) (lf 1745107) (lf 3375425)) (node (node (lf 110512261243017) (lf 7600977376260437671960) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288670225) (lf 1004403883382341674) (lf 3288670225) (lf 3288670225)) (lf 1663131) (lf 112163272884259)) (node (node (lf 936836693155233928) (lf 927840490559750184) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 855786745484361882) (lf 828760198708920370) (lf 855786745484361882) (lf 855786745484361882)) (lf 7047028777) (lf 107212987695134)) (node (node (lf 2080595987) (lf 112162669756492) (lf 2080595987) (lf 2080595987)) (lf 99135754527523827993837576) (lf 2023543) (lf 113262785413198))) (node (node (node (lf 2483101701) (lf 79173293703184) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999369) (lf 1099000914021089292) (lf 57728185999369) (lf 57728185999369)) (lf 729111) (lf 3424597)) (node (node (lf 112711552868493) (lf 7600815249972386922526) (lf 112711552868493) (lf 112711552868493)) (node (lf 101716973740197) (lf 1071979319209607224) (lf 101716973740197) (lf 101716973740197)) (lf 1827023) (lf 107214464483344)) (node (node (lf 117110136283283) (lf 102265856704552) (lf 117110136283283) (lf 117110136283283)) (node (lf 8523341855) (lf 855775192826642470) (lf 8523341855) (lf 8523341855)) (lf 1639370194860933196) (lf 918826688061136936)) (node (node (lf 105014166282383) (lf 116560313172052) (lf 105014166282383) (lf 105014166282383)) (lf 15772278987) (lf 2056435) (lf 954875282128011340))) (node (node (node (lf 13221798021) (lf 756688308737998872) (lf 13221798021) (lf 13221798021)) (node (lf 1053936882281627786) (lf 1004407180440879124) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 2023623) (lf 3309923)) (node (node (lf 87420906365063) (lf 927840489888661534) (lf 87420906365063) (lf 87420906365063)) (node (lf 93694038668630720082395158) (lf 1044909887320358920) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1990851) (lf 94568200822808)) (node (node (lf 2080563207) (lf 116560313548884) (lf 2080563207) (lf 2080563207)) (node (lf 1663171) (lf 1062957271447273520) (lf 1663171) (lf 1663171)) (lf 1957999) (lf 113261241024547)) (node (node (lf 1400995) (lf 954863185017077814) (lf 1400995) (lf 1400995)) (lf 100949364644900102929465414) (lf 3326217) (lf 774702708455309328))) (node (node (node (lf 40133852274697) (lf 98966248079384) (lf 40133852274697) (lf 40133852274697)) (node (lf 7449485351) (lf 1004403882979688484) (lf 7449485351) (lf 7449485351)) (lf 14564270233) (lf 3408249)) (node (node (lf 10035244958226898321416) (lf 954849988864278558) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 31339772715033) (lf 87970862727188) (lf 31339772715033) (lf 31339772715033)) (lf 16443547813) (lf 94568940027934)) (node (node (lf 10330573028832560988168) (lf 109962706288712) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 5302198343) (lf 130857723298000) (lf 12080930912)) (node (node (lf 8412526037914533249156) (lf 109959619280968) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 53331750395977) (lf 3178789) (lf 7379454313390888255504)))) (node (node (node (node (lf 1204357) (lf 98965710962704) (lf 1204357) (lf 1204357)) (node (lf 57727649128487) (lf 1004384090159480844) (lf 57727649128487) (lf 57727649128487)) (lf 1744981) (lf 3506497)) (node (node (lf 10403029131) (lf 7822347312344609701912) (lf 10403029131) (lf 10403029131)) (node (lf 1378164161560985618) (lf 116011227922480) (lf 1378164161560985618) (lf 1378164161560985618)) (lf 6510321749) (lf 684626312694005776)) (node (node (lf 3422724115) (lf 837769597523771432) (lf 3422724115) (lf 3422724115)) (node (lf 1126002723126591642) (lf 882806692772347960) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 15638241481) (lf 94569275613224)) (node (node (lf 12550627475) (lf 12483723390) (lf 12550627475) (lf 12550627475)) (lf 114912455598217) (lf 16577880247) (lf 12483584096))) (node (node (node (lf 2483200005) (lf 6715326495137909162008) (lf 2483200005) (lf 2483200005)) (node (lf 828755251310133384) (lf 1004396184921784334) (lf 828755251310133384) (lf 828755251310133384)) (lf 974871) (lf 3539287)) (node (node (lf 918828891648401540) (lf 98967590518814) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 134702322573477) (lf 1071979319612260414) (lf 134702322573477) (lf 134702322573477)) (lf 1585320401457348688) (lf 954842291477176336)) (node (node (lf 117110136283269) (lf 7822338313941447966760) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819316894) (lf 8560118003799113007142) (lf 12819316894) (lf 12819316894)) (lf 200118431940684) (lf 92365419511843)) (node (node (lf 8191210140627843072142) (lf 954865387798429750) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 59929625501773) (lf 16846250171) (lf 112163273293900))) (node (node (node (lf 2617319431) (lf 900814493675225112) (lf 2617319431) (lf 2617319431)) (node (lf 130303739125901) (lf 122606956314666) (lf 130303739125901) (lf 130303739125901)) (lf 6510288981) (lf 3309929)) (node (node (lf 711647915559436422) (lf 7600878300367170224158) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 105015777091751) (lf 666609713886167052) (lf 105015777091751) (lf 105015777091751)) (lf 7047258181) (lf 918841536568459288)) (node (node (lf 10268893319) (lf 900819992575541302) (lf 10268893319) (lf 10268893319)) (node (lf 55531042086981) (lf 7674728341350577111096) (lf 55531042086981) (lf 55531042086981)) (lf 8523735119) (lf 11544060000)) (node (node (lf 10773348921001831055364) (lf 109963646058568) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 113813078204559) (lf 3375385) (lf 7822104113566684741648))) (node (node (node (lf 79791760533807327459983364) (lf 819738701508034584) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4228210727) (lf 1004396186532397094) (lf 4228210727) (lf 4228210727)) (lf 679963) (lf 3539321)) (node (node (lf 79724190736521) (lf 819749701456150568) (lf 79724190736521) (lf 79724190736521)) (node (lf 466969) (lf 90170691289124) (lf 466969) (lf 466969)) (lf 7047274535) (lf 98966986539038)) (node (node (lf 119307817394325) (lf 113261241172046) (lf 119307817394325) (lf 119307817394325)) (lf 13490512007) (lf 16577880243) (lf 12080930942)) (node (node (lf 88859811120682653817520134) (lf 112158642536524) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 114912858317001) (lf 3162407) (lf 756683910691487760)))) (node (node (node (node (lf 1335431) (lf 819734303461523472) (lf 1335431) (lf 1335431)) (node (lf 31339370061861) (lf 122604942131212) (lf 31339370061861) (lf 31339370061861)) (lf 102762974726248130400632852) (lf 3342661)) (node (node (lf 13624270987) (lf 954846692342661144) (lf 13624270987) (lf 13624270987)) (node (lf 133602945179827) (lf 122609505796144) (lf 133602945179827) (lf 133602945179827)) (lf 761941) (lf 878294295977984016)) (node (node (lf 7748434236364146507923) (lf 7822239234749645635624) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228309023) (lf 1062953976402378814) (lf 4228309023) (lf 4228309023)) (lf 1925227) (lf 98967322124328)) (node (node (lf 172045) (lf 927853685504589900) (lf 172045) (lf 172045)) (lf 8560262138234951729288) (lf 1693418338862825560) (lf 13087752318))) (node (node (node (lf 10000343173) (lf 711652312464211992) (lf 10000343173) (lf 10000343173)) (node (lf 1044936279962452104) (lf 1004407180038225934) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 2023641) (lf 3440993)) (node (node (lf 1140973575) (lf 927836091842150430) (lf 1140973575) (lf 1140973575)) (node (lf 134702591025301) (lf 87970057420808) (lf 134702591025301) (lf 134702591025301)) (lf 1892581) (lf 79171280199696)) (node (node (lf 954862087049461892) (lf 927833890671411240) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 516145) (lf 1062950674377408560) (lf 516145) (lf 516145)) (lf 1941733) (lf 92369916510248)) (node (node (lf 10805821584) (lf 900819989488533558) (lf 10805821584) (lf 10805821584)) (lf 100344237589254090412032012) (lf 14093884496544902529118) (lf 113262784921678))) (node (node (node (lf 9597689991) (lf 94568201568280) (lf 9597689991) (lf 9597689991)) (node (lf 129753983303820) (lf 122608701145156) (lf 129753983303820) (lf 129753983303820)) (lf 6510288969) (lf 3244397)) (node (node (lf 927828394321764486) (lf 927843788423544862) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 9076653869361651925158) (lf 882782497342357516) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7852564549) (lf 83569326448664)) (node (node (lf 10671546503) (lf 100067101638710) (lf 10671546503) (lf 10671546503)) (lf 112713432342661) (lf 16040960233) (lf 100067638272054)) (node (node (lf 125905692598437) (lf 113262180696142) (lf 125905692598437) (lf 125905692598437)) (lf 8781650092566125265038) (lf 3391773) (lf 774706006990241808))) (node (node (node (lf 92919001325703) (lf 927843788020891672) (lf 92919001325703) (lf 92919001325703)) (node (lf 7449436175) (lf 1004407181648838694) (lf 7449436175) (lf 7449436175)) (lf 1810643) (lf 3359103)) (node (node (lf 114908697059465) (lf 927836092513239080) (lf 114908697059465) (lf 114908697059465)) (node (lf 101717107875993) (lf 855777398426681386) (lf 101717107875993) (lf 101717107875993)) (lf 16040911015) (lf 900827138461597726)) (node (node (lf 6789122479188201341064) (lf 11543756896) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 40136939708425) (lf 7852564565) (lf 927848737836482614)) (node (node (lf 127005875298439) (lf 1004379691844468744) (lf 127005875298439) (lf 127005875298439)) (lf 114912858284177) (lf 3227955) (lf 900814493138354192)))) (node (node (node (node (lf 1597579) (lf 102264246091792) (lf 1597579) (lf 1597579)) (node (lf 57728185999397) (lf 1004410478438940684) (lf 57728185999397) (lf 57728185999397)) (lf 9003002018649834406036) (lf 3359055)) (node (node (lf 5167521805) (lf 6715371534432717832222) (lf 5167521805) (lf 5167521805)) (node (lf 133603213631667) (lf 134155384815664) (lf 133603213631667) (lf 133603213631667)) (lf 794719) (lf 107213927612432)) (node (node (lf 5704458261) (lf 918836589839876136) (lf 5704458261) (lf 5704458261)) (node (lf 8523341855) (lf 7010591500505180471332) (lf 8523341855) (lf 8523341855)) (lf 16040943787) (lf 819747495654899752)) (node (node (lf 10551960982613777399830) (lf 954876382780489806) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 5302231115) (lf 1693417238545760312) (lf 109957605818435))) (node (node (node (lf 11074117765) (lf 837761899868520472) (lf 11074117765) (lf 11074117765)) (node (lf 129204227498123) (lf 1071979316391034894) (lf 129204227498123) (lf 129204227498123)) (lf 1728663) (lf 3539297)) (node (node (lf 2080497675) (lf 819754098831573022) (lf 2080497675) (lf 2080497675)) (node (lf 1098979476296319124) (lf 8560036922513145774088) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 1990887) (lf 711652308504789016)) (node (node (lf 1677910023) (lf 100067639132214) (lf 1677910023) (lf 1677910023)) (node (lf 565315) (lf 1062953972912341040) (lf 565315) (lf 565315)) (lf 15906480301) (lf 12483657763)) (node (node (lf 319523) (lf 7822347328837284118582) (lf 319523) (lf 319523)) (lf 8707854109071898132676) (lf 3285391) (lf 10939777120))) (node (node (node (lf 13356032135) (lf 918833290231250968) (lf 13356032135) (lf 13356032135)) (node (lf 3288686607) (lf 130856850292846) (lf 3288686607) (lf 3288686607)) (lf 5973286937) (lf 3482023)) (node (node (lf 26939175854089) (lf 7822338308443889827870) (lf 26939175854089) (lf 26939175854089)) (node (lf 1515577) (lf 1062937482520002574) (lf 1515577) (lf 1515577)) (lf 15638241445) (lf 107212585287704)) (node (node (lf 31337759285257) (lf 113262181318734) (lf 31337759285257) (lf 31337759285257)) (lf 8412634141899923931268) (lf 1958097) (lf 113261777895459)) (node (node (lf 125906229502117) (lf 12483280992) (lf 125906229502117) (lf 125906229502117)) (lf 53331750412365) (lf 3440927) (lf 774711504548462608))) (node (node (node (lf 110511187370117) (lf 7600959361861928157208) (lf 110511187370117) (lf 110511187370117)) (node (lf 11142112670088564097038) (lf 1062972118746890278) (lf 11142112670088564097038) (lf 11142112670088564097038)) (lf 2056415) (lf 3473791)) (node (node (lf 114909770817673) (lf 819754099502661672) (lf 114909770817673) (lf 114909770817673)) (node (lf 101717040758936) (lf 107762877497392) (lf 101717040758936) (lf 101717040758936)) (lf 7047274569) (lf 954870333990141982)) (node (node (lf 7969822190145161576584) (lf 954863188640956470) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 57729259970569) (lf 16443547861) (lf 107214598307894)) (node (node (lf 8486322021408760414342) (lf 1004393985495842824) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 14027432081) (lf 3359031) (lf 94567664451600))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 918833289694380048) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241189) (lf 1062972116733624328) (lf 57727112241189) (lf 57727112241189)) (lf 1728707) (lf 3408193)) (node (node (lf 1138699) (lf 7822338305145354944536) (lf 1138699) (lf 1138699)) (node (lf 1466419) (lf 1071979318270083114) (lf 1466419) (lf 1466419)) (lf 2056347) (lf 113262784528419)) (node (node (lf 936836693155217544) (lf 954862088324022312) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1126004372998078634) (lf 1062947379332612146) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 13282128667113555558440) (lf 89620801896478)) (node (node (lf 10671579283) (lf 113262181384270) (lf 10671579283) (lf 10671579283)) (lf 99135754527527676485877768) (lf 1040503) (lf 116560716128340))) (node (node (node (lf 4630585349) (lf 6198817661073102192664) (lf 4630585349) (lf 4630585349)) (node (lf 128104447402149) (lf 122606285078542) (lf 128104447402149) (lf 128104447402149)) (lf 778263) (lf 3359063)) (node (node (lf 918813498284261508) (lf 7822176178857304195102) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 101716973740181) (lf 1004417078864248894) (lf 101716973740181) (lf 101716973740181)) (lf 1826975) (lf 102264245346320)) (node (node (lf 99516071190661) (lf 7600959370658021179432) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015911309471) (lf 936839987327270950) (lf 105015911309471) (lf 105015911309471)) (lf 200118431989860) (lf 927848736896958504)) (node (node (lf 8191075032088930599054) (lf 12080627808) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 13893197963) (lf 2056427) (lf 954875284275494988))) (node (node (node (lf 7231862348606289805445) (lf 98967590469656) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1053944578863022218) (lf 1062972117538930708) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 1630359) (lf 3342691)) (node (node (lf 113809185431687) (lf 954862087652933662) (lf 113809185431687) (lf 113809185431687)) (node (lf 93696104730989123407855654) (lf 7010591485112017682440) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 8929278100447367282850) (lf 94568201084952)) (node (node (lf 3691241495) (lf 12081004640) (lf 3691241495) (lf 3691241495)) (node (lf 1613893) (lf 7231979461982978293816) (lf 1613893) (lf 1613893)) (lf 8523735147) (lf 113261241024579)) (node (node (lf 1466531) (lf 100064014630966) (lf 1466531) (lf 1466531)) (lf 100948774286038799349235726) (lf 3375377) (lf 810731505474273296))) (node (node (node (lf 40134926016521) (lf 7379517368183718068248) (lf 40134926016521) (lf 40134926016521)) (node (lf 4228259855) (lf 1004407181514620964) (lf 4228259855) (lf 4228259855)) (lf 1007709) (lf 3424633)) (node (node (lf 10035389090457605750796) (lf 954849990877544478) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 3825655849) (lf 936836693356052500) (lf 3825655849) (lf 3825655849)) (lf 15369543845) (lf 94568603738142)) (node (node (lf 10330573028832560971784) (lf 112161729544268) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 98531217785703672605851654) (lf 7852679219) (lf 12080382019)) (node (node (lf 1368103) (lf 7822347340931912024140) (lf 1368103) (lf 1368103)) (lf 44535388905489) (lf 3227941) (lf 7600815242275805528080)))) (node (node (node (node (lf 1597573) (lf 98965711208464) (lf 1597573) (lf 1597573)) (node (lf 31338833174537) (lf 122606285062156) (lf 31338833174537) (lf 31338833174537)) (lf 64327135043605) (lf 3522881)) (node (node (lf 11476770955) (lf 927825092565123096) (lf 11476770955) (lf 11476770955)) (node (lf 11289920813158002606098) (lf 122608297689136) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 6510321741) (lf 756683904920084496)) (node (node (lf 3422740499) (lf 7379517376979811090472) (lf 3422740499) (lf 3422740499)) (node (lf 9224227823600260169882) (lf 936849888300892216) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 15638241449) (lf 94569274826792)) (node (node (lf 12550627467) (lf 927851486481334344) (lf 12550627467) (lf 12550627467)) (lf 128106595131529) (lf 16577781943) (lf 12483035203))) (node (node (node (lf 4630683653) (lf 837756402310299672) (lf 4630683653) (lf 4630683653)) (node (lf 1044936279962468516) (lf 122605076348942) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 103367511432038938879508502) (lf 3318163)) (node (node (lf 1171471) (lf 819749700785061918) (lf 1171471) (lf 1171471)) (node (lf 134702322573461) (lf 1062972120760156228) (lf 134702322573461) (lf 134702322573461)) (lf 1585320401457315920) (lf 954842291477438480)) (node (node (lf 810731505810817156) (lf 918826689403387944) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12819284126) (lf 828755793683021866) (lf 12819284126) (lf 12819284126)) (lf 1941739) (lf 92369916264488)) (node (node (lf 8191210140077751713934) (lf 102266795982902) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 59928820162573) (lf 2007277) (lf 954876383787122766))) (node (node (node (lf 4764803079) (lf 927836091439497240) (lf 4764803079) (lf 4764803079)) (node (lf 130303739076749) (lf 14966587440) (lf 130303739076749) (lf 130303739076749)) (lf 5973385289) (lf 3342697)) (node (node (lf 7600770206283894702214) (lf 7822239229252087496734) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105015642841255) (lf 87970325856268) (lf 105015642841255) (lf 105015642841255)) (lf 7047258149) (lf 927825091356811288)) (node (node (lf 12282175639) (lf 918834391085056054) (lf 12282175639) (lf 12282175639)) (node (lf 97926681079912863791333380) (lf 8560172056890246201400) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16040943823) (lf 11543511107)) (node (node (lf 1315106069256880132) (lf 954875283671515212) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 8781650092566125297862) (lf 3408153) (lf 684626314640162832))) (node (node (node (lf 79791760605864921497911300) (lf 819738703521300504) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 2886000655) (lf 122606686961702) (lf 2886000655) (lf 2886000655)) (lf 1007691) (lf 3187075)) (node (node (lf 88520417992845) (lf 102266125484072) (lf 88520417992845) (lf 88520417992845)) (node (lf 3825541145) (lf 91270202916902) (lf 3825541145) (lf 3825541145)) (lf 16040927463) (lf 98966650249246)) (node (node (lf 119307280490633) (lf 113261241417806) (lf 119307280490633) (lf 119307280490633)) (lf 15503843527) (lf 9224480056519836713138) (lf 12080627779)) (node (node (lf 100616656707719) (lf 954876377143345230) (lf 100616656707719) (lf 100616656707719)) (lf 14027448525) (lf 3211559) (lf 98967590404112)))) (node (node (node (node (lf 1597575) (lf 819734305474789392) (lf 1597575) (lf 1597575)) (node (lf 26940786647049) (lf 1004403881369075724) (lf 26940786647049) (lf 26940786647049)) (lf 134704470204565) (lf 3293511)) (node (node (lf 13624500363) (lf 83571340214296) (lf 13624500363) (lf 13624500363)) (node (lf 102816485367955) (lf 127558314950704) (lf 102816485367955) (lf 102816485367955)) (lf 761933) (lf 94567663951888)) (node (node (lf 1220629) (lf 819747497601056808) (lf 1220629) (lf 1220629)) (node (lf 8523341879) (lf 936856485370658884) (lf 8523341879) (lf 8523341879)) (lf 7449976939) (lf 98967321337896)) (node (node (lf 1279072873453092876) (lf 954875283268862028) (lf 1279072873453092876) (lf 1279072873453092876)) (lf 8560262142083443769480) (lf 1693418338862825528) (lf 918844288233209928))) (node (node (node (lf 11074084997) (lf 774711505085333528) (lf 11074084997) (lf 11074084997)) (node (lf 1400875) (lf 1004410478573158414) (lf 1400875) (lf 1400875)) (lf 1777815) (lf 3473761)) (node (node (lf 2080514063) (lf 954857689606422558) (lf 2080514063) (lf 2080514063)) (node (lf 134702322458773) (lf 828750301493657608) (lf 134702322458773) (lf 134702322458773)) (lf 1925349) (lf 107212048171024)) (node (node (lf 954862087250813060) (lf 954855486422417448) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 466993) (lf 882809985133166640) (lf 466993) (lf 466993)) (lf 15906676941) (lf 107213659029544)) (node (node (lf 88521290481808) (lf 7822338321638029361206) (lf 88521290481808) (lf 88521290481808)) (lf 100344827939109294114947084) (lf 14093884496544902398014) (lf 116559172075604))) (node (node (node (lf 11208302727) (lf 819754098428919832) (lf 11208302727) (lf 11208302727)) (node (lf 129753983254668) (lf 122609506451536) (lf 129753983254668) (lf 129753983254668)) (lf 794713) (lf 3260781)) (node (node (lf 927828394254614662) (lf 954865386187816990) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 9076653869361651925142) (lf 1062926485121531916) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7852564517) (lf 89620398997528)) (node (node (lf 12282224791) (lf 100067101884470) (lf 12282224791) (lf 12282224791)) (lf 117111478853765) (lf 1958125) (lf 12483723299)) (node (node (lf 99517145063557) (lf 113262180941902) (lf 99517145063557) (lf 99517145063557)) (lf 8781650092016033906830) (lf 3440925) (lf 810734804009205776))) (node (node (node (lf 110511187370119) (lf 954865385785163800) (lf 110511187370119) (lf 110511187370119)) (node (lf 7449600039) (lf 1004410480183771174) (lf 7449600039) (lf 7449600039)) (lf 1810635) (lf 3383707)) (node (node (lf 114909770817679) (lf 954857690277511208) (lf 114909770817679) (lf 114909770817679)) (node (lf 101716973658265) (lf 97867272699952) (lf 101716973658265) (lf 101716973658265)) (lf 16577781927) (lf 918841536971112478)) (node (node (lf 7969714099905612644488) (lf 102266796671030) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 57729259986953) (lf 1675403390463279188) (lf 100062001020963)) (node (node (lf 819747502366670982) (lf 1004380791356112904) (lf 819747502366670982) (lf 819747502366670982)) (lf 14027448465) (lf 3277107) (lf 918828891647868944)))) (node (node (node (node (lf 1597587) (lf 918813497277120528) (lf 1597587) (lf 1597587)) (node (lf 31339370061833) (lf 1004417075508805644) (lf 31339370061833) (lf 31339370061833)) (lf 9003002017000365523092) (lf 3457359)) (node (node (lf 95117487743115) (lf 837761900271173662) (lf 95117487743115) (lf 95117487743115)) (node (lf 8929043885775664726162) (lf 950363987328352312) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 778319) (lf 98965710462992)) (node (node (lf 5704425477) (lf 927843789094633512) (lf 5704425477) (lf 5704425477)) (node (lf 4228309023) (lf 8781478931584518651940) (lf 4228309023) (lf 4228309023)) (lf 16846250155) (lf 102265856000035)) (node (node (lf 10551960982613777399822) (lf 113261778042958) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 13893214411) (lf 2056315) (lf 109964249792584))) (node (node (node (lf 13221601413) (lf 7379454317788934766616) (lf 13221601413) (lf 13221601413)) (node (lf 129205167022219) (lf 122606285127700) (lf 129205167022219) (lf 129205167022219)) (lf 1827015) (lf 3162467)) (node (node (lf 5301854223) (lf 102266662273054) (lf 5301854223) (lf 5301854223)) (node (lf 1098977826827436180) (lf 828737101985349640) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1892547) (lf 878288798956634136)) (node (node (lf 3691192343) (lf 12483723436) (lf 3691192343) (lf 3691192343)) (node (lf 581699) (lf 1071961172301299760) (lf 581699) (lf 581699)) (lf 15906676941) (lf 12483657891)) (node (node (lf 417827) (lf 927841585239539766) (lf 417827) (lf 417827)) (lf 8707800064226900869260) (lf 3293443) (lf 13087260768))) (node (node (node (lf 7305658333200028598407) (lf 927840489486008344) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7449485355) (lf 1004393987374891044) (lf 7449485355) (lf 7449485355)) (lf 729113) (lf 3277173)) (node (node (lf 44531361898505) (lf 918821193858514974) (lf 44531361898505) (lf 44531361898505)) (node (lf 3825655849) (lf 6789167509130851991566) (lf 3825655849) (lf 3825655849)) (lf 15906676933) (lf 756694358199435294)) (node (node (lf 10330428896601853558792) (lf 116560716202068) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 8412670170696942895236) (lf 1941737) (lf 113261777895491)) (node (node (lf 125905692565637) (lf 918844283602698312) (lf 125905692565637) (lf 125905692565637)) (lf 44535523155985) (lf 3473695) (lf 810740301567426576))) (node (node (node (lf 92919001391241) (lf 7822320290746845429784) (lf 92919001391241) (lf 92919001391241)) (node (lf 11142328850567661961254) (lf 1071979318001647654) (lf 11142328850567661961254) (lf 11142328850567661961254)) (lf 1826971) (lf 3506559)) (node (node (lf 720655664502898824) (lf 102266662354984) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 101716906541208) (lf 114359947362352) (lf 101716906541208) (lf 101716906541208)) (lf 7047274537) (lf 86867861331998)) (node (node (lf 7969822190145161560200) (lf 100067638509622) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 57729796874249) (lf 16443547829) (lf 107214598553654)) (node (node (lf 1035927981061849222) (lf 1004396184519131144) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 14027399313) (lf 3424567) (lf 94567664697360))))) (node (node (node (node (node (lf 1106053) (lf 927840488949137424) (lf 1106053) (lf 1106053)) (node (lf 31339370061863) (lf 1071979315988381704) (lf 31339370061863) (lf 31339370061863)) (lf 1990867) (lf 3440961)) (node (node (lf 1006739467) (lf 918817893310365720) (lf 1006739467) (lf 1006739467)) (node (lf 1378131176212152338) (lf 122607492284464) (lf 1378131176212152338) (lf 1378131176212152338)) (lf 9224371956932425629850) (lf 13087260707)) (node (node (lf 1204243) (lf 98967321575464) (lf 1204243) (lf 1204243)) (node (lf 1126004372998078618) (lf 1098976176351641650) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 15638257865) (lf 107212987940894)) (node (node (lf 10671579275) (lf 116560716267604) (lf 10671579275) (lf 10671579275)) (lf 99135754527527676485861384) (lf 974903) (lf 116561320296532))) (node (node (node (lf 2483134469) (lf 774706007527112728) (lf 2483134469) (lf 2483134469)) (node (lf 128104447402121) (lf 1004392886386851854) (lf 128104447402121) (lf 128104447402121)) (lf 974919) (lf 3424599)) (node (node (lf 918828891648401546) (lf 756691605259616286) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 134702591025331) (lf 1044957721847988286) (lf 134702591025331) (lf 134702591025331)) (lf 12986944728738600517712) (lf 102264245608464)) (node (node (lf 117108257235077) (lf 900812290893873192) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819316918) (lf 1044926379994775590) (lf 12819316918) (lf 12819316918)) (lf 1639370194860933196) (lf 954855485616750627)) (node (node (lf 8191210140627843104918) (lf 900822192269885494) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1679437) (lf 2056379) (lf 112163273048140))) (node (node (node (lf 1105927) (lf 819749700382408728) (lf 1105927) (lf 1105927)) (node (lf 95119232770189) (lf 122606553661476) (lf 95119232770189) (lf 95119232770189)) (lf 2023575) (lf 3211625)) (node (node (lf 113810124972175) (lf 98966650486814) (lf 113810124972175) (lf 113810124972175)) (node (lf 93696104730989123407855638) (lf 7231952413996934955016) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7315726437) (lf 102264782217240)) (node (node (lf 10268893331) (lf 12081004670) (lf 10268893331) (lf 10268893331)) (node (lf 46734412161093) (lf 7674701319752812838968) (lf 46734412161093) (lf 46734412161093)) (lf 7449960527) (lf 113262785298510)) (node (node (lf 1315073083908046852) (lf 954873084648259656) (lf 1315073083908046852) (lf 1315073083908046852)) (lf 100949364644900102929465358) (lf 3457297) (lf 6715299469142098378768))) (node (node (node (lf 40134926082057) (lf 7600878297068635340824) (lf 40134926082057) (lf 40134926082057)) (node (lf 7449600049) (lf 1044957720103157796) (lf 7449600049) (lf 7449600049)) (lf 761883) (lf 3449251)) (node (node (lf 10035389090457605750792) (lf 86869875097630) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 3825655833) (lf 1062937482922655764) (lf 3825655833) (lf 3825655833)) (lf 1892455) (lf 107213927727134)) (node (node (lf 88520954912905) (lf 112161729790028) (lf 88520954912905) (lf 88520954912905)) (lf 13893181639) (lf 8255332403) (lf 13087703136)) (node (node (lf 3691323431) (lf 954875277631717452) (lf 3691323431) (lf 3691323431)) (lf 53331750395921) (lf 3309861) (lf 7822176171160722800656)))) (node (node (node (node (lf 1138823) (lf 837769595913158672) (lf 1138823) (lf 1138823)) (node (lf 57728185999399) (lf 1004392886252634124) (lf 57728185999399) (lf 57728185999399)) (lf 102762974726248130400632900) (lf 3547567)) (node (node (lf 10403045515) (lf 927825094578389016) (lf 10403045515) (lf 10403045515)) (node (lf 102816619602099) (lf 116011630624816) (lf 102816619602099) (lf 102816619602099)) (lf 794717) (lf 756694357259911184)) (node (node (lf 10403094675) (lf 7527091329569755938856) (lf 10403094675) (lf 10403094675)) (node (lf 1564735) (lf 1062950677867495480) (lf 1564735) (lf 1564735)) (lf 15638012073) (lf 107213927809064)) (node (node (lf 837756402512576650) (lf 109963243159624) (lf 837756402512576650) (lf 837756402512576650)) (lf 7969930299079227113608) (lf 135805928259766) (lf 13087752288))) (node (node (node (lf 4630814725) (lf 7822131139562495524888) (lf 4630814725) (lf 4630814725)) (node (lf 1044928033423917192) (lf 1004400582968360974) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1827033) (lf 3375457)) (node (node (lf 17043571204107) (lf 102266125402142) (lf 17043571204107) (lf 17043571204107)) (node (lf 101716973625493) (lf 1062977070374420584) (lf 101716973625493) (lf 101716973625493)) (lf 942187) (lf 79171279937552)) (node (node (lf 954846693886673028) (lf 918826691416653864) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015844192414) (lf 855785088431358000) (lf 105015844192414) (lf 105015844192414)) (lf 15906726093) (lf 92365419733032)) (node (node (lf 88521357598865) (lf 102266796228662) (lf 88521357598865) (lf 88521357598865)) (lf 59928551661581) (lf 2007261) (lf 113256140750915))) (node (node (node (lf 2617434119) (lf 954857689203769368) (lf 2617434119) (lf 2617434119)) (node (lf 95119165653132) (lf 122607895838776) (lf 95119165653132) (lf 95119165653132)) (lf 729173) (lf 3178861)) (node (node (lf 927820697673220230) (lf 819742000042917918) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 135802505322663) (lf 936836692819181580) (lf 135802505322663) (lf 135802505322663)) (lf 7315693637) (lf 927825091357073432)) (node (node (lf 10671546515) (lf 927841590339813430) (lf 10671546515) (lf 10671546515)) (node (lf 97926681115941660810297348) (lf 8707746009480191049784) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16040911055) (lf 13087637600)) (node (node (lf 99517413531813) (lf 112162669314124) (lf 99517413531813) (lf 99517413531813)) (lf 8191291231262545068174) (lf 3424537) (lf 684626316653428752))) (node (node (node (lf 84122371432583) (lf 900822190256619544) (lf 84122371432583) (lf 84122371432583)) (node (lf 7449436199) (lf 1004400584578973734) (lf 7449436199) (lf 7449436199)) (lf 1007643) (lf 3219847)) (node (node (lf 114908697059469) (lf 900814494748966952) (lf 114908697059469) (lf 114908697059469)) (node (lf 101717107974313) (lf 828753601639153702) (lf 101717107974313) (lf 101717107974313)) (lf 16577798375) (lf 107214464598046)) (node (node (lf 101715631349897) (lf 116559776055380) (lf 101715631349897) (lf 101715631349897)) (lf 13893165191) (lf 2007157) (lf 13087703166)) (node (node (lf 127005875314855) (lf 113258154164302) (lf 127005875314855) (lf 127005875314855)) (lf 114912858316945) (lf 3359023) (lf 819749699845537808)))) (node (node (node (node (lf 1204363) (lf 954865385248292880) (lf 1204363) (lf 1204363)) (node (lf 57727649128485) (lf 950363984375562252) (lf 57727649128485) (lf 57727649128485)) (lf 9003002018649834406084) (lf 3424585)) (node (node (lf 1155085) (lf 774711505487986718) (lf 1155085) (lf 1155085)) (node (lf 133603213615283) (lf 129757338239024) (lf 133603213615283) (lf 133603213615283)) (lf 1810645) (lf 94568939913232)) (node (node (lf 5704425491) (lf 819747499614322728) (lf 5704425491) (lf 5704425491)) (node (lf 516127) (lf 7010510435711887654948) (lf 516127) (lf 516127)) (lf 16040960235) (lf 107214464679976)) (node (node (lf 1302559) (lf 112162266415180) (lf 1302559) (lf 1302559)) (lf 8560262142083443753096) (lf 1693418338862694456) (lf 927851487487967304))) (node (node (node (lf 13221568645) (lf 810740302104297496) (lf 13221568645) (lf 13221568645)) (node (lf 102815948431499) (lf 1004417075643023374) (lf 102815948431499) (lf 102815948431499)) (lf 1728711) (lf 3490145)) (node (node (lf 43432789811215) (lf 94568603975710) (lf 43432789811215) (lf 43432789811215)) (node (lf 828761849185206420) (lf 747672308155727880) (lf 828761849185206420) (lf 828761849185206420)) (lf 1876163) (lf 107212048416784)) (node (node (lf 1237015) (lf 954855488435683368) (lf 1237015) (lf 1237015)) (node (lf 175926021652528) (lf 936853181466918960) (lf 175926021652528) (lf 175926021652528)) (lf 1941709) (lf 100067101294627)) (node (node (lf 10805772432) (lf 918834385984782390) (lf 10805772432) (lf 10805772432)) (lf 100344827939107644646129676) (lf 14093884496544365527102) (lf 116561319559252))) (node (node (node (lf 11208351879) (lf 102266662223896) (lf 11208351879) (lf 11208351879)) (node (lf 3288686631) (lf 127558315409512) (lf 3288686631) (lf 3288686631)) (lf 6510288921) (lf 3342701)) (node (node (lf 1187857) (lf 102265185370142) (lf 1187857) (lf 1187857)) (node (lf 9076626847213796245654) (lf 7231952416195958210572) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6778560549) (lf 83569326710808)) (node (node (lf 12282159239) (lf 109963646435400) (lf 12282159239) (lf 12282159239)) (lf 8412670172896167502018) (lf 16040960209) (lf 12483723331)) (node (node (lf 125906229469349) (lf 116560715579476) (lf 125906229469349) (lf 125906229469349)) (lf 1712209) (lf 3359007) (lf 7822131135164449013776))) (node (node (node (lf 84122371432581) (lf 102264782716952) (lf 84122371432581) (lf 84122371432581)) (node (lf 7449403407) (lf 1004417077253636134) (lf 7449403407) (lf 7449403407)) (lf 2056413) (lf 3408255)) (node (node (lf 88520417976457) (lf 94569275064360) (lf 88520417976457) (lf 88520417976457)) (node (lf 101717040857256) (lf 101165807632432) (lf 101717040857256) (lf 101717040857256)) (lf 15503777959) (lf 927848736225869854)) (node (node (lf 7969822190145161576596) (lf 918834391621926966) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 57729796874309) (lf 16443662549) (lf 100066497658934)) (node (node (lf 1035927981128999074) (lf 122606285029384) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 14027432137) (lf 3309875) (lf 927836090902626320)))) (node (node (node (node (lf 7158066364012550996100) (lf 954842292282884112) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57728186064937) (lf 1044957718492545036) (lf 57728186064937) (lf 57728186064937)) (lf 729159) (lf 3375445)) (node (node (lf 95117487743109) (lf 7379454321087469649950) (lf 95117487743109) (lf 95117487743109)) (node (lf 8929061900174174208146) (lf 1004407182856798264) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 1040479) (lf 98966986424336)) (node (node (lf 99516071190675) (lf 954865386858905640) (lf 99516071190675) (lf 99516071190675)) (node (lf 8523341879) (lf 765703199339659302) (lf 8523341879) (lf 8523341879)) (lf 15772246187) (lf 102265856221224)) (node (node (lf 10551960982613777367054) (lf 113261778288718) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 15772262603) (lf 8523833459) (lf 109964250038344))) (node (node (node (lf 11074183301) (lf 7600815246673852039192) (lf 11074183301) (lf 11074183301)) (node (lf 837764100167843978) (lf 1004393986301149204) (lf 837764100167843978) (lf 837764100167843978)) (lf 2023647) (lf 3195235)) (node (node (lf 87420906365067) (lf 900818892124389406) (lf 87420906365067) (lf 87420906365067)) (node (lf 1098979476296204436) (lf 855758700152225800) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 1990891) (lf 756688302966595608)) (node (node (lf 2080563219) (lf 112162267037772) (lf 2080563219) (lf 2080563219)) (node (lf 1614019) (lf 936856480001851440) (lf 1614019) (lf 1614019)) (lf 15906676909) (lf 12483657795)) (node (node (lf 1351843) (lf 927841587252805686) (lf 1351843) (lf 1351843)) (lf 8707854109071898132620) (lf 3350935) (lf 5829855753602429288464))) (node (node (node (lf 1122313) (lf 954862087250280472) (lf 1122313) (lf 1122313)) (node (lf 4228259879) (lf 1004396186398179364) (lf 4228259879) (lf 4228259879)) (lf 14564368585) (lf 3252619)) (node (node (lf 26939175837705) (lf 7822347315643144585246) (lf 26939175837705) (lf 26939175837705)) (node (lf 3825655833) (lf 7674611224670521081870) (lf 3825655833) (lf 3825655833)) (lf 15906676901) (lf 878294296917508126)) (node (node (lf 10330573028832560988180) (lf 12483657824) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 8412670172895966150788) (lf 1941713) (lf 113262785364046)) (node (node (lf 8412526040113757855906) (lf 954873078608461896) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 53331750412361) (lf 3490079) (lf 6715371526736136437776))) (node (node (node (lf 110511187435657) (lf 900803494800850968) (lf 110511187435657) (lf 110511187435657)) (node (lf 401449) (lf 1099000915765919782) (lf 401449) (lf 401449)) (lf 1728715) (lf 3539327)) (node (node (lf 936828446616682632) (lf 900818892795478056) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 105015911276715) (lf 127554087092272) (lf 105015911276715) (lf 105015911276715)) (lf 7047258185) (lf 89620801650718)) (node (node (lf 1269787) (lf 100067638755382) (lf 1269787) (lf 1269787)) (lf 99135754527527676485877828) (lf 16443416757) (lf 109963645616163)) (node (node (lf 1384489) (lf 122604673695752) (lf 1384489) (lf 1384489)) (lf 941365585509941392) (lf 3506487) (lf 819754097892048912))))))
set_option maxRecDepth 524288 in
private def p19449 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x140c4b188f387e22a3a064c149093e16140b988ed0cea19cc2dc84a505d2069413f854b066e182c31c86370e1a1d2c4a9896b03ce03240fa8aec91e32f1438648ed85d2180c474c27f066d1c3e24f870e912f198c2cb41238256048c00f4835894a05540c481ac8e17125c2d84709813606520b9c8ed11f2169c18c870b0e1223a41478307031205ca3edc125003d1c2e47c88ed061e1c24192817285a7175c339819b08de16d20b9c8970b0a23dc24d81730e121c2c0d881b3091e1c340c0814d179e18bc33a85d70ce606742dc80ad017a150c13488f3066e128c16d88e917d20a3c221836f06da07e416b42d185a2111c169470f96c6066a310c14d08c205da23bc47708f20c1a20dc4030afe106a2e9c4a5176d14f60cd8387974a0cda0b9c8f709361c3431786750bae05cc41a8387112e060409c831703350e1e38484a502aa2f820b9c8f7070e1c240a6870f112e060460087db0a7a174c0b988e90e121c2c4768c05051e00d415b45d38e120bc4474453d89361c3431886710c42174c24784550e121c2c08a819511da026c2d388e911e20bc40928129051e23d4200853d082530066008c06980b0a3c15d8c05056d301e384814d0e1623b447482f1051e05cc15d82b700ee30162be81e09803126c38686310ce218842478455070e1c24385811511da169c47482f1024a04a414788f50802301420988f10a7b15bc2d882b90a7a0782387c709029a12945f0438791ee126c22a870d0c66199c2e7870f070e23dc24d870d0c6219c42e98709029a300444b81810fb61224384849911e2026c0ca85af022a23b4474828f05e20aea1c3c8f709361c3431986670b9e11541c3870f906a0bac387815f0236125c47a48ef815a2f4a387c1370272300444b438791ee126c3868709029a18cc33386170c6219c4310845509121c3c24c849711e223d42008c05022a23a4178817702fa118c02f807711de0d641f1834716160e1c2c8840e980b1004384814d09361c3431886710c421154208834711d223bc1788c0380fe2dda600c4710e122f865f088ec8cc7188c3314bff80ee01bc00f4bfd88020d1c2074bfb8cea17ea5fccbbf0cc1189633a862508592f165e28336977311bc5dc460d8c1e183230ec65b0c392fde08a856f05752fd608d815e91d706042508455091e12a431786750bae2d5a386c455091e12a2384c8f911d61c2438688f705c20c5424f858708aa123c254862f0c6e19d431c85fb0ce6182c3348bbd0b720cdc2cb85990b3e16842748bf389922fc625886450c0217e41318bef858a0b24086828a97db04a420d4beb880e121a5f4c3f507a52f9e22983e9094d2f962478bb4979f180c30586750c72175c31b8bcf03352f8e5da81390c76066c2f0c60f0bc12f861928b5c8bfb199c2fe4bdf891e115c5da815f17bb18cc5edc6670b9d2eb633a8bac97b3180c30586750c72175c31b819b08ce12a25d0cba10ce52f265e485d697af100c20d4bd596120cd457c4bd3812e03f220bc403082d2f4631c863696cb2d940af4bcf884612a25e6c28f06052f2e1478306978f127c5e34bc98cea18ba5d6c49f17592f1e254862f0cea2eb62eb86731759061e0c380bf03492ec6228840117612f1631b86390c152f0e08a82b6978318bc5dfc6750ce52ef624f8589062a16d25ddc62f16a92ee624f8589064216d25dbc32502aa2d725dac45709512ece24984010896104c5ba8b549763104c0af8baf8c4219c42e64bad833610ac2da45df8c72177a5d5c30f03352ea633885d2974f18dc31c8668974b175c5d0c6750c05072e0a48b5c805f00bc0e544f785d611740b144f589ee13d42244b9d838213dc5d045d18c721742308c5f10bc502ae2788b9c814f029c00480aa8bcb179432f86530a4912fe316861089770dac00f434f867610341a742a1838a12e425f81fd00220a82007c1c5001e005c0fe84bb054113560dc84d503912e8e28a85249743016c0fd4b7b80822dea5cfc18d0316007a5cec05703f90d7e19f83b906bd2e6e22f841a8be319b42f84b998a2a13a45cbc5250962193c336863c972b0cfc1af465d89320efa32cc6590cb9195e02b81f88b7f16fc32b45eb8cda17aa5c9c4b10b7e19125c8c15705b10a7e00b8237053d17d608582868b7716ec2fa4b8f867e010c272835a87830cfc02184e506b90ef61e0847507792e36329865f0bc92e2e268802b03992e262e280d38cea175a068c0d1001e034a5c3c569055616025c2c2e905c20bac41c4b8389e6145c2a84b6d8b0a1664548c3370cca199c3034a8f89462db250cca91151e112250bca17143211225c0c30b16ff16ac2d484c496fb2d840d68397830e007a1b4c36906d607f21c8c39708620e425bdc33f082a13841af4b7988c605e25bbc46302f52dd631886238ce218822eac4930822065431186670ba92dce2478195094e2dc62e986710c612dbe2878394884b10ac21285b496db0d9c1e94b6b8b4e16c25b4c39d07752ade55b8abd041e2b0a5b3c51b04892d962eb86750b952d8e2da83058bbe18e433e417d82fa10d40b94303860a12141814b61829e06140d64b5f85022cba29fc4a103022d5a298c5310a7e13125aec189034d2d6e041839296b31174173859696af0c4c5a94b558936112c24584a896a705140cd43b3891a0f9c1d9429d82220a725a8c1b90395) (ReplayFast.packedGroup 6 0x18f43234c1189f2158a5e7c189035905460a88bce981f16142da4c0d8b0a152c2dc4be185ce2f82605c367079d302609e82e702c5301e1b183c48c4f189c323465b8102143c0828103072200f404480a882af055c32d4c05823610425bacb75081d2fa6311863109512f9e20886230c62129a5efc0ad01f92f660a7801e979f0a440894ba3873a0f325c8c14f02252e2e27981fc96fb10745c782be96e70014314470d97b618b422e8b63096919d60f68b908ce3058c5ed8633093919be069862f093919b61cd83c28ccf0aa411282d686b70a3c168412b882e2f5c095835a8ccb00cc01b84188cb7054400f45cf88c2173a24dc49b17bd194624d8bd88c9b126c5e74643894a2df22eac4010ba9190624d8b72834716240d1463f89462fa226bc49b17cd00be26b802e8c73126c386429f898e2e8a00cc019053d17d60de85f4895b06e45c5419d8942067224ec49b09590a360de828c851306f4144428b837a0a2a143c1bd050d0d3619d834c839306e40e441cd837207321e2c49d0789104e2008412881f100420744ab893612aa2dac49f0b6906662508198833f12840cf45b7893e16da2d9c49f0b650f2624e83c8878712741e143c7893a0f1a0e3c1b9038d0d9631c83648c4f19bc313463d8cde19422e3c65b0b8d185633386148c5b199c33246198ce218622f7c6750bdd1806300864c8c27180430941eb8c5a07aa2e0c62d0b8118ae336862a89631904258462b8c7a12c2314c6430961189e31f84b0885b18ac21646158c4e10b21b2c629085907ae30a8364837706ec0f54b87828a066e250819a894f126c2534b678292069a2dcc49f0b712d662c38b58839712940e540ab838202aa32bc1c10cad15b62718b8686d307041b4440983862d9a0f1c1bf03c50d5e19f835686bb0cfc1ae4407880e15b2089c409022507860df81e083fb07040fe423f838608fa0fcc1c103f107de0e081f683eb07040fa441d8806107220cc40308310d6619f835886b70cfc1ad43cf89460f3a122c1c3048909060e182408487070c12143d189460f421e6c4a307990f4e25183d287ab128c1ea429d838a0a720d5c4a50355069625281a496bb12945ae41a7894a069a0d4c4a5035120d6192883496c312945b04bb5828e05d20d6c4a5035918de1b383f3072913be27785108b9f05dc0bd812117fd061e252818685db126c5da86370c6618e433386690b9e0bb25f2c49b17c92fb605f80c3003d0bb622e82ed00ce140c5f645d78cea175c30744a9893612a2172c2e50b0e165a094c2f102521882600c4a10272066a5facba1066d2f7623c84850b61185e333861682bb2f740ae452d8a6614b25f6cb6302c503260648bec8a5b14b42624bed82e6257c174849b0e1a18dc31c860b0bf62582339c5990cc2197e33a849f0ce616d22f9c65f0be52f1e5e3842308421c3a5f1c2e517c3161c2cc422388c2088a208c40108212f2e13f8172978b046c5d8453d894214f25dbc4a1066e180c30386750cce175c332819b16c710ac2cc48f58a862a3a476c2e9066d171630d85c48e13125438440c982e603245b188ed12e50b4e18d858505d2128409c845d11ea0b4a476c31b0b0a0ba40c084a111da17ec33a86070bae19cc1698667033a16e42118665015a02f405a85430b3225ac3fd850307ea2a3c4b145bd8bb617f41644005800a18b42de4bab891e06045d2c4a117c5088e2bf8222973704e40af4b5789422d5a5b1c0c911ee05ca5abc58308562eac16a48f785d20c5c47b4b538fde026c4a64b2789420c845a94b1b88020454209460f89422d5a2e4c60f0b91186e33a861a89fb169c5e54165863213f20aec165084605720d1c31f03452c5e5fd8602956f108c21082c891f3026c1ee80e491ef09fc478c49b11e123a620184970afe2e6a2fdc27f06320cda25ac45117e9088e201849717d9077e5938223156d03262d38173019225cc45c82e909361c340c486370c72182c0ef8307096a0a3c4a344b588aa126c386862f0cea17ec31b86390c1619a425a84fd8622255225ac28505d20cdc4a3828f12aa161c162820b0b31077e18788e8819305cc06481df0632127c45b870d0c6e18e430581fb85d223a20efc49f0b4e06241838309038a0a140fd88350ba60a3c18c809102e60ba427e81af01e20bf41218ac5165e12d425c82150412077c32b8b1689fb05cc27e860b0c7218dc386894489fb0ba419b82830fd907ee18c817305d2161424f84fd05f607ec4a9885108ba04f416385fb11eb19d430186610b960cdc2cc822102c507ee17484550e1a18dc31c860b0cd20cdc2cc82210416085c5628b29163601540fd80350966078227ec4a505d2161424f81cb035e13f43fd895305060cdc30186750bf6079c16244fd85d21154386862f0c6e19d431c85fb0c1619a419b85990506082c16287ee819305cc174849f061e032419288b70e1a09fc5e240c9861e05cc2c282e9093e032437086e5116e22b422a870d0c5e18dc33a86390bf619cc30586690b6a0cdc2cb85990b3e168426484fd041619162588bef0c8a18042fc40c9861e05cc1748585093e062447686750bf6032413f83370c1618e431b870d12a6214409e81a383ce0b22064c30f093e16140b988ed0cea19cc2dc85430bf60ba406481a304fe152c19b860b0c7218dc386895312d6079c164842316da)) (q (ReplayFast.packedGroup 6 0x2a6c1dc8b7b148128d644e831b124528165028a4515622ab420a810e944f0bc40d84a2385e205ea50dca350655283e05b8a1b141e297c2528a47036603b4530825b144d286e05b8a0f14c2286c1628a27142a09a45344a158946285250dc4a3094a286c51380d101da291a50dca5d04c2298250ac51b194d13b6251851b09da1542505c579052509360488408816f02dc1238249194611ec22084a508e210bc2d882b1056a093409a441b894a0cb20adc181091e065205bcca3016e056c126c4a5036205bc50a83351425056e05b8a13039e094c0ad824d066a28521d5c441085e05e4654424d816e288c0e781db03b211f423d8471085e0a8c157830b14162f5c48f840d0a822e5450d415b93e611f423d8441085e0ac415582b502f228541858a0b02b620ea09ac179036102de0e7847d08f6093405b841b0616248205bc24d026a328c0e783ab0836128c23e847b061602dc48e87e101f2028c54983db1235106e23d847119610eae09a8ca309461294516832181da034209acca3039e128c655813506420eac20d8a350fc203e405180ed123628dc1ed891c946b11f423d8c488cdf034451b43ab8756305c33743ab894624cc3f580f9014603b41d5892e8cdf128c25288a30fa203e405180ed0756228220dc4a30fbe244407c80a301da243c1d5c3db146d0c8609a8cab049a328c0e781db03b21294238842f1272229c3f480f9014603b44968a39146e0ea41d58181146a2e54337891506422e1c2ec8ba9032a045420d466f88fa11ec6248920826b32ac54181351969127622a849c826b073c251847d08f611c42178135127224cc49183e106160c2414782a905560c3c48b8bd7028a2f2449b4135849a073c23e847b08e204d46598920826b09340e78259094611f423d8135085616240cf80d30c5e19bc48e891118930a3c185466f88420f8424e41359892128c48e83e108f611c42d8857f123e1154245866f08de04d2624c47d08f611c46594bc9889631245e4819e996b09340e7847d08f61294238889d19670c2c658c2ab0b6132ae12d8a82816f128c252889d016e2472653c4f30aa12a0e1268ca719560cd45414caf84c229aa656c4a5036532ae23d8471056216c2066c053019932a625281b0994f2a04652c2471425328e0e78a0d048e292c526825d14b6293412d8257144a2924550c4f30cad0b1625184a50122015c06a421b84362a84544821714c5086e1628a9504362982162c213043e299a161c2c508560b0a650c02316a1327e02d8057079d19be05b83e10cde067264ec36307be0f121c6c54f06da0f32087c38d09b200dc1ae408f821e023c00f4b2584d209dc592445388a612725ccc4c7173119f61fa85628b67114c1b183df0a9612742d9862e883f107c21484a71792066a1e1c67b0cfa18745e883c3083e129a64dc46100ee049c0ba42418482091404682549933079c18f8b28978b1dec36c8bc50f6d2b2e3f8809b12b1075e0eb81cd8afa0ae2013c4cd039a07240158027042e2b2a64bc5c90c7503a604d80e8992b01cc00f4aef83ce2bba649c20102e5324601c8132985313cc6144c8f88aa12a2646c48d094d322e01e80890149192e32585048c4f189c2824c898b0e22ea643c03f0086106262ec56f174d311e3008504982f05142c38455064231745b7cc1709512c9e1908c47164d2d861fe8b6e82a72d840a981ad0c86120c1b783ce82a711140a983cf190b0e9400f4c8386f62bea5f6c039007a10620d4c14f03510e5e1fa899c83532fb40a781ab0352054c1cb4c818112033a63fc081020531f628286010bd12e9e5ac8ba717c931d60408c74829f06140a781a697d3122c5f44c7b87fa04125c8c185172131e6282806d0b82192a63bc3db07360f1a5ecc15317b12f16249813d178931d628783fd072131ce29c825498d711546354c718a7209425b2c13916ca3002637c5b917f21662636c46509512f062dc8bc1094d31ae227845d112131a62458412826b04d42534c678b0a161c40a415f827a057a632c3470821318e2c28587138531862c2858710d9317e2c285871389317623384650e1d0d9e1b383f10729316e04182f3029a2dda62cc53716d104d632f862e8263126429b83ba801704d4005813098af0f9c04d864098ab046c24d4c5389e207f2628c3fb01fd175e2eb862e989f07941184c17982e18ba626c3ed07a1312e1a1848681cf01940734c498916129a623c3050b71311628f80950485177e2ff85fd0bbe2ee633c8bb89887062427e4c418b0a165a593c181164d30fe0c0819a986b103c331c6630b250e1631686170c2a16641c2813705b630d261ec6150cf130ee05a819c96e32dc42544c398cd22f442544c3789b208ca61ac05f02f530ce1b383cc986311b41da4c2f807a0d62223c44702ed30b601e84e106b919b61b1866c97cf122c22583e3068e2f9a615c0c5003d2fa65f484129853015c0fe4c278a062f8a5b4c3ed16d1309603e817c98470a6c2034c21886211140bc4c1f8a1e0ff41c88233008213962728b948c6b187431a4c1d827a0b9c25a4897912e104a605c3f11815177630e85dc963715bc58d4c1b8856165a60cc03d06b90e7e1cf84c48b67186c5df85b28527162c14984068b670f0c23685b28b6b11bc2da4c1781a62efc5dccbb9164d30561d1854d0799304e2a684c48c8f) (ReplayFast.packedGroup 6 0xa9c0dc85b0840310f421f8441085e000c50b8193148501a6252806881f71cc43968bfe81a3150c2b14035804e0cbc05680d101f6137c6568001094a080401a826503c1080665681b98abe03fa07dc0ad004e0cbc0688cad000212942ae821b04dd03460688cad000203ec0dc856109b603fc1148200837332b421f8441094a10bc06a82ab056a0b5c19481b109ce085a07dccad00021104252842f08360b3426684d50ac603ec0dc80d489ab1294273832a899b158426d822501fe080601a81e081a312942668cad0002135407d84a506560004273856304020344113817289cf11ec23e830b142a034226ac0ff042615841198172899b060c257c28f06590cbe1338271951a0cd454f426f82e608cc132c07d036106e615a813481b3000417780c8804f02b406c810104b611ec238855f0ab6158452c85b114b6295c15882b3053e291c5c6802681b3283400084a504b606e4526830f01b21f4c3fd8bab0f86086617a80c8842709941098a61043227fa109c21d042627e2132ca8914c60854500424981e232b2066c5390b610006066827f0001071e21f844105b20b5c083c26504d90336137826d065e110421f80cd04ca0b5c50a81c3094a0cac11c8237000207fc25781d903b609245438a99152e041c0fc80e104e20ad40e38a4c820f0b0425e84f103e6007c54a8107053e0a1c2f98652895f03341008000865f1294196826f819a000423e847b04022a341378ca500060c1c15480da819b000423d84710a7216c454b82b1056603345308a411532134425685150bc90b2e0018a5083ef13cc0fb427980ae07d2138c47b087e12941498407052e0cba137ca8d08fa11ec1848002842f158c07d8178840713c407042018436085c1008a89040608641374217843607fc5308a63040e087452e821713f108060ff8201042608545388217140109be0ff821b14da27fc10bc05509e207e2066c21704a213b450a80cc842f128c2a98b83019b03341378a5d042e29e2137c20b0402299a066ca61152a0814536402b8122128c25282c5045603c406640018056000404b8c7284cf0ccc1988a8884cb129417f832a84bf129405bc2f5036100ae015847d08f602dc136830884b7293419a8a4e838f1104252842f036206cc0378178837329341998a5081a311f423d843f0882129418382d7065902de23d847101a202da070c1f9002a131206ac47b08e216c2068c02b000211f423d843f0882129415882ab056a0c2c183832d05ae0b1450a80d101aa036e0c98a4081ab0cd41348a3081a32a6419a8aa2816f09242d8404783e60b5a017c11f036100ae0e7802b039e128c48e84a5113a24845d581811076088c48f8b550c5e034c05e819c8057129451a4003894a0c6418b88d88003283c05b84a3000200bc0018023038e17a4300802b008e095451085190aa6287c26685510aae139c12d8a1c808f000401780030946129402380d701b60384068855b1475011e000802f0006283c05b802b00be035450a84ed045e06e428d84a30aa2139c25e84ed011a102450a824b0046071c2f486010bc617ac02f847b087a11c4217855b072a16c40238aa9154e2a94268825b86fa1412023c08d0386128c23e843f0882129419682ff05820b5c17882b302a2011c3f487eb0fca1f8c127c5850b65011e252809f003e06c402381bb149106e62528319062e22a206ac001005e1294199833514b62aac5518069944e0cb2015c251049e128c252806901120354068805701da292412b8a4a800700bc00080b7094612940018251049e01a4044802b01aa27f402b825713f501a62518069170606e45158257145106e612d8cae80d32a1412d8a3a8057128c2528068800700bc0008003049628844f984a3094a2e0c5088261141202440dc4003805e000450780b704aa023401585e30bd217ac2f885bf0006281c1338a3b04c2099453e8aab094a0cd419682cb1545000e04684a3094a285400189fb04c227d406880ed13ed000e204851b094615442738a1504ce000c5148a7b04ca134453982ff14de09bc2fa8289147e12bc2b2852714fe0e9c5bd8a750ab60ea453b400384c2097c51982ff145e09bc0dd8003050d09be25282c10659099e25184a50373014c06a402f800209bc1338278805706e401781c70392135401584cd09a209c2133c26304d2099c2528517145228cc19a832d059628c228bc4a3094a034407682c51491038625184a501ae03843374279800209e413743b9899a13a463e81c8864313a428242798946129412e826304d229ac515805701120352138ca05155d09be00080b7049e098c1348a11058a2822136c4a514360cb2000ca0f016e128c2528a130002094454083b90bd218041368a9904e628b404480d500ae09bc536426d894612942a985171706154454a855714da139c2668505152609b41be8a2d13fe01a607580d0800309c45098a0f04962a5c26881c90bce17042f185f1151a1294196832b05820bfc54382870002000c52681b30362035c07b815900d227fa0c1c4a5065504362b3810d03061c3a138c47d08f60c3c1388307051e284c18884a504f20c6446842798946129419189bf017a28b41908a4c84e309c4509808d08122a6413a8a6d058a09e45164271816e094454082710aaa2a621dcc1b9087a10fc220842f005e071c26a8a190056))) (q (q (ReplayFast.packedGroup 6 0xca4013862f08ce1c3a507c437090d28361758b649417028c08243d591fe200c1ea846104b52826134833688cf119c2544a078846306a502c3170339280e0c08a01862e066a4ffc27f077127f617082eb10a927ee1748283066d27e617482e1122527de1748904937f0c6c4df49f585ea13b24f9c2f305e2241a4dfc585065e108c2f947e593e2088c4d247e385d20b8448a4795816a19be19182ca8cd7053417981788cbf05344be465b829a020c1798b788ca70bcc612464b8afa15e42624491941613121bfc45909220d1c207859106fd18962278c348beb0c6c14080b5066e0b2c30145f39522165a2f5c83f039e21322f4c28101c90f1614082e1028a0f122f3c28f0079177609c83f289770d0425d459b851e166a2e0c3750c29166e17782ba8b2b181c19b451185d611742c2831b0a2115ee28785628acf14e45b5455d8b0e0b842cb44e785de073c273455786360c4c4e241618a4e0bac4d689db05a611040b089208aab073c639455398ea26c2299c1610bb501c6038801e895f0c2c257830887bf0c6c2c286610cd6034c5df860d0b72303c19b826907bd0fce14083c482af15ec29985b0818b0fcc547407182ae07b403880c506de0172293c3131359146e25e84c30b1e0aa2055c22b015608ca28cc347131d13962278896871701fc63d4389977e16e21acc38b071208cc021c04309c900de1ac8357171e00dc61b4517868e21d20f1c03f03c514462cb866101a62efc2da8c0089db073c15f4095812a0912273c07109bf07b4115436b8afe0daa21ac1cf04a910be219843505a9071e21a843305ae071c21744dd8b0e161448b4055845a015411944db889e11644ef44d5838e2ffa1e1c39b07b6152c1e185b8899b017c08144b7846e10ba256c3db191911f60408c1e81830304615447b846e0c22223c3f507a111062ed8bb8887f0b9c2c3862d0bfa2d64163856f050a0aea21ecc0b13dd10be0f6801e83d707ac325441b87c60f9c401441587c60d1c5ba84a686d72f5c22f8b7c80ab01540fe426d86d609b21efc46f03390f561758858800f001c00480ca878b02d418b8387033d0ee618d832f08462db21d5c5dd07890e3e19b8b17058d0ca60698bbf065105860e7813d0b0e18b42fe816116b20d7e16381150ade0cf614282bc86671194618432f8b0a0c6c19b853d0c0611bc32f43298636303c2378c008597034c5df819d08de303a162c45d05d61662157c2ef039e08aa154c341080a1122152c09d013e007a151c46102422ed214ac295022509c659f8ad316820eb42ae8b42828f2b5c5a58b4d075a15745a74113828e044a137c433088d071e0e281c105ad060e0a681c702f505a603f818302d109b61ca838f09b22e52133c5bb096109960a68a2284bf1654210859a84b7053403e82f302f5092617a8c2484870ff463f4241893e2efc3128469181d086e2488c6482c304f42c3845d0c5a2f6c2fe821b02c20b2427c805f03ca08bc11881cf05f103860e080e0840707041014229891e2dba10dc45d17c1086622e8c0883d70cf40f5402f89c200ba10bc325188508561e983d106de3212109c189094a169c24c8486840306240d241e197aa0cc41998af6838f10cc16b4183897a12dc0c18510837307e416b41b581960f520c1c3fd015105a619f834108c60e4a09ac42b033504c61fd80b682570904128410788c60cfc1a0850f16b5036e1f680b681b303641ed83e30f2d03663d083df0f2902de19f8343026102a619f834100fe118c1c740698f561e7c1a387b8807b073c15c4035813622c2017c41506b900ae2878232804f11942378ba4800700f426e835e800300d412d8cad0002009c00180f7006a05cc109802b00d1000e054802f0982000c000847d08f602dc121830a816f00d4083832e815300d41978027011a09b2017c02f006a0cbc00180a9004e1104252842f195a03dc07680b7003e00e409a40b7887a1104252805d03da0cb2017c00308fa11042528295005e044a054c47d08f600ee0e281c3061500d60018027000211f423d8471006a16c429b80b700760a8c054808d061502de01380b705ea12940d8847b08e200d42d885370a6610bc00080d90abe196c0958c2f0aaa15740ff8a4714ae295452d8a5306ee0ee201ac0b7094a0bbc001847d08f60a9c01a40d9816e0bd425281b1004e000423d8471014e0e9c29b85b114b20ac41598a47147a13442568b8d0a55035619b8ba10b7102de00080c880071294195800280d3086c01d81e109be138c06a4003865e01a40ff802700062944654816f140602dc06c8a64816f000423d847100760ac40f084df0b6101a616584a5065e02dc00081728057136c01d81e0804f01a412d80db00d2009c0b48249075609c423e847b094a00ac154818306160b140e3832c80570924000821302e600ac136416994620cd451640db84ce01a601384a500d228940d880010431036610a8a8c80d306d406c847d08f601a41848307058a0a9406d8a0d032628f206dc2a50002097c0b4833301b6284a0b4ca6514e6324c5464069836a036400084a500062944532806914062a3410a8168836b036423e847b05460abc183820081b3129406c832c82d302dc0b940f18aca0a2a034c4a502de03c40da4035865a0c1a013c035004e02b4034847d08f6129423881b3036205bc0b48201060e) (ReplayFast.packedGroup 6 0x402037c0450006140c17488f713fe2252022c0030302019c33680451271019e175813908b212842c2832906361c3c33085cb180211a42cc84f70b82176a022c00305d604e40c0845900ce058c2e580d3140100ae28b88708007000c250802b00de01fc2318077033e316c2ab8c5f02ea06044d2804512fa0514220870f08d22684227861506c22d82022c76300fe125c151804508c601fc121838b16c2022425d4175833e118c03f8174833f118c03f8229033e241c4d2831b04fe17ec1dc860309f20b2c31b80bd133908a60b4846300fe088c132823d04520ff4064824b07160a9404f826c84531f8c62f85570f761ed43968777089e08a211ec11f052908a60a284410bbe0cbc31682c904162f8a03bc06f00ee000a0dcc455080105d617a8c03088a2d8203bc6390c5e034c3188ba9030201fc03b811502b6025c18b8bdf033901de0c08463142205d2022c463024e0112037c02b0b4e000c03787990f3a01dc4d8898f05e20a3c0be892700fa092450b81d70306047c0f681ef003e2e7c5c0823d092105f6174827f15ed01de0c081450b0e0c4c170853f142a176c4c789630c5a17f411182c70592136c14285990b2e082c2b78a13124d01be001817d00fa01bc31c862f01a62efc29f89b3121a161418d82cb0b720ba41ac406f800605f403e806f04521442037c02b000605f403b806f00fa035c1ea86390c5e2efc0698181029a0b04178828f16ae0ebc174892906360b2c2dc80ad0a8602f4492863f08860db40dc43af8c7218cc31686311752115458185970b3215942b784c901920a2415d82b90a7217e408a81db161e16fc0ad835d0a560ebc58543d58446144417483d48a230c5c478827f11fd1006301860b07f32efc5e88a1a84530ba447f417d800608a431c862f01a62efc29f89b30b0a0c6c2dc82cb015a18e43188ba906b20b6c0be811517a6056a114c0030452264418d83f905b605f408a819887f326441c9c6390c5e0c6c1658585177e16e41acc26911e10c8e30685fa8453000c0a6802b04ca0bc4147843302fa0b5408a830f0333060431c862f033218c2015c003005608a4231807f06460604231807f094226b429381450b0e0b8429f8a1512be176c4c4862d0bfa092c11182c913ae100422786150b320d8427c820b072a0e4c49082f506b10c8e13289888453000c01582290c720604317863b01a6183429f89af06360b2c0cd80ad026e090c601890b05b617ea114c07f08c605340ba81150c7218c45d48a24833f0b6c170865f180500ae4c08003044600ac17489c9138e246418b8b55030201f4124862f0c6204540ccc0d31752056c477819c8057000c015822313921e043bf89c7139611542458b55030216141148bc70c5e18cc4d3859f177e18b417885b90b32255c5cc8539161d00ae18d89ca80070664191800310c2067c16d82e91082020442881cf0055067e18b88950b0a0ff40cf83370c062efc41f85b9015a02f42a18a8f1119067e1fe827f10a2210429c81cf0102090c2878563046608bc0b0c2ef1851000e0b085a7064604e41758003134a1444194856f0b9612d44a289a10a721c2a001c32305d604e40cc831707f20bac22e813904fe0ff44328081048631d408280ad033e176c2f0862d17b619fc5cd811511d2000c1b584b513e12196175845d127203241ef81810a723004182836a909704542cd4161864621dc1918317032e04e4175898907f2257c0b0832b16120bbc13f89208aef15dc61143f9830214f2191c66d08aa066431c862f0c6618ec5df862d0c1a0c5c41f83f905d202b41fe824310860c8c2c288f50b710fe605683fd04860fe241fc0d3107b06040ce43f9862e0cdc5e5853906d609fc421436b8b0a16e42cc854318210c8e05e883e85a707140e1830284970fe450542278afe1c2a0ccc36b0332089c43f82eb0302046c18b8b64844f2d543178bbf05a6219441e88810646161416585b9015a02f42a1826904e609dc43d8aed15e20fd408081031096092c113867c90cb0b4c5aa863b0c1a18bc5df888110b3161420ec31b059628242dc42d396aa18cc5ed813905d612d20ccc199131e21640138990833306644ef857f092e27245b5853912c506660cc866d10f906660cc841d092e15fc2af8b6a833315fc1b582d30c7218bc31980d317b614fc0cc82db05d621944f0886e833314fc0c0819910ca21bc17789e1851e00f44254199827206621b5c45508ba21fa169c2d310fa277c01389e085a720f41b5887f124e0b4c4f1483d85d20bac41e436b892e15fc1b5853716d61076336886e86d7125c2bf86390c5e18cc0698bdb06d604545cd886f0ace212a1b5c4970afe10745c78a2d05f60daa516ca2d10de280e09c8a02945b0a3c15e4a2b822a025c0ad4a25944a056a1c1c05f070528a629d8254944f0c8c0ce4a25812e0e2a299c2a3003d0b9e173818102b20c742994a239786065226ac07d020909be178814d02fa09bc26a4a2188b2309a50fc3fb020928762b7803c943731b4607429583160a5250cc2690b710436143810d0511285e03c812502f9285618981450a7914ce2998c0094270bd401e4a11826e2802336c317175513361968476833306640b180ad09990fbe1ce83ef077d19961a3890c86ab2fb4052404586aa19945f68c870089119e1ec866c804f115418d85850272)) (q (ReplayFast.packedGroup 6 0x10146254249871218ba089c2990225090e1ce83d0845315042d842258916103a0e9c39d07da0efa0e4c39d1899040e251839d07da0e345b485350a5e040a0ccc3e900c619c20c1c39d07d630ca086c4a3071a040e2628b7f17d504061b6863e81f715bc5b540f3891e2dc40ad40858cc6104a037c2f5142d011605d8b72807f0db42244023891a0f0a004c54916e500162a080a30869000e02280050012000c011818108b2128401f897d134a155c62f8945028a0b8429f84410a721c3c2f0862d08d219fc216836b06c60e5a01fc07d0302116424786390c5e18c40698bbf0c3214fc4bf87510ea624ec2c2831b01f62f1c2dc8199012e028c2cf811512ee30941f1833305b62e640cf402380fa07fc1b882c104b60bcc3298461062e04540f0806f03320b344d287650ec226844a28585092614e4042833515662bd4580810d0be2178c0118aeb044a074c01f8aff06ba320a011c02309a22d42042c58508b22ad41ef8897161e16642b88b9906fa2c442ad8b0c80df0bcc0c1822b022200fc09940458012001402282f5032e019a022c0050012096c219814d05ea0c5c1248115044601f4001819703c201bc19582cd0b4e02140cc87bd0f6e1d3c2c28493039e00f463982330ade028c27c8625068e1e9a002c197000a011416d8067865a0782022c005030200240018459062e0114630806710d61b4c36b8895028a14fc2ef8a1508821c3c2f082c90c5a167c43088510cfe07942cc8539039e16e427c826106d62e6411780f315b5019e630863911e218bc0698bbf107e14fc50c886c808b2eac02289a5138a0b9c4b9400580120b0403382eb062e001443088950b0a21dc147833510a22bd40e486110219001603382eb062e060400186390c5e034c5df883f033602b4215800510c616e42d9826910ba0fd457e8101108a0f8c051885a800b000c004806705d60c5c11481810c7218bc069819b027e050c2158429107e18cc30b8bbf091e0b041478335015a116457a81bd050e17dc2f885bb0bc6072442986c5178e16e42d980bb0b42167c2a4884d000a12c41fa84ff06920e0c08141c983fe14e40e78b0115d613440e4422985d6215c175848f030207fc43c8bc70b420cd44248539039e2c0457584d1039b17940e440678012000c22c8067062e073444a887710c21614177828f07be165c50e8850839b060422c804516ca276c08a811b134a27c42bf859a80cf060422c86390c5e18cc0698bbf0c5a0c5c5d5822911e220fc0cd842b140e15bc03381cd1432218a0e6c2ef051e00f450c885280cf21e442488570d8e1b2460785b90a720bbc2cf8b99161d010617082eb10d500be020802e808b04e422c84a10b0a0c6c19480670cc2172c235846f008a166207ec32b03c103ee03e84d501fa0f5c0568453059618ba042c23d05ea285c03e825b051e071c0c684af0122023407e40778cc20fe4334406f8462199c115404589ee303c1ba8c3c801301bc02280030486002403b87e3120e088c147823d010a12641fd85370192028c0808105077e024c07d4085926a0b6c1b8892d068e021419a8afa810b2e3c0e6835680ef0024121806f000611640cb8077122a05142c383130a7e176c064862d0bfa14e42ae82c70ade0a142668b6a80ef0024121806f0006116449c8077093214dc2c28b6b0ade0f7c2cb407780de0024022800306e224b44f98907044624d41a38b0b01922e3c6178c728013090c0c0806f008a000c22c848f0c7218bc318863301a6188c31686170a7e002403b84dd122e23ec18d8223033627e4214824b121e12641fd853716d60cd42b78593081e0ddc57e40778006011403782430c7218bc3188623091e116403b83fb0a6e02dc042831b059602b4132408589322424111823d16d624dc2b7840f08260d1408a83bb074209ba03bc045029a000c0378181048618e431780d30c62188c319861700120b6c2478459094209b42c2831b178e066c23485a10b3e10a40a1813f00ee1c4c38887150e2e24041f1837f13ee118431085cf02f60e1408a808500be13fc27d864116e600a41c04077830218e431780d300061164022806f0486123c00482db0c62188c31986170a7e09b418d819b027e10a416580ad178e167c2d0858504460a3c03b84ff09f6164414a87230e4224ac31584b11766193c2dd81150a460a3415d85ad16090a561f1837f0e4e1ca425885bb051a0cd457a426d921224bc111828f126e2f9c5fb8414801318e431780d30a7e18ec3068bbf00de002426e841d122d00261c98045029a000c03782430c7218bc069853f03020dc439a890904460bc4147823d16ae0ebc004812504dd090e0378921000601bc12186390c66185c31886230c5e034c0c0804511fa248c111831b0596247c0cd80ad0852092c48d83fb04cb0324051810084970f8c1bf42438c7218bc31d860d177e216449142298c5e18cc069862d16c6066a037c18105d2000c281845900dd067e2c2819f0b32119461c419f8b0a19ca0bac499014615041f7406f862e09fc5db4045808a0604001806f10821b0442186bf091e18e42c2831b182e2f1c317883b107216842cf8bbf059620dc2dc80ad051e0d6403b84ff09f6164425885bb021a2c1c2d68b99160901de16d86390c6618b43188ba9091e060400184590b2615bc15d8115032a0cd404b8aff0ac2) (ReplayFast.packedGroup 6 0x1b7c08385b30de502de24c83bb0de902a6004870301520f5c1ed80b70de902a635e87070b0a1c0c24e86330c5a0b141c286810672003400e81b1049e1bcc05486fb025e046c2b88ae50ab6157c5748b9915cd0ab61bd815c80d7084c03587a68553084c3d3426b80fe2de20c5c0bd144d02a622f8497067e003400e80a9083104b60e7822e81b306bc0a48c028153105c2bf812c814b0fec05182ac808b0af43a781cf0e61006e2d380a480131ecc00486d10f62115c5f280270c661bdc5ed87830b4e029424b87ad0236057c3b982170ebd00263d887830c7218c4311862f01a61a1419c85a70036029437b81810c1e1dcc0a6875f04460a3c17887ad16ae1ecc18d866f0652103c61f859f0b42050c09f80090c7218bc06981810c1e1dcc14786330c5a18c431184550d0a0ce408a811d057615bc02240a5894a0624130401b8c7218ec30686330c5a18bc069845508e211e424c84970f421eb4054875f01b204540c586f7042e1dcc2c382e10aba1664206801b05ea1c94281879708c609ac154401b867e003400d8b0b032606bc0528ad68317060430787730e8e0a3c17884fd056e0c3c0e781fb0e49036631c86310c46125c3d6875f09321e8405484710c5e034c0c5821b0ade1e5c23182a904d61bdc0c080d90c1e1aa43b9874702d20a3c178803c84d7130c25e82170b1d03660cb80d7001a006c05287a101361ec41f381b3159e0ffc083872505062b32054c7b1091e05240a686f70ee6060405486a9063a09aa054c773074e1ec405485d709561ec2054c3d701520362135c137187e034c317849506ee1ec212cc51509a214945c68ca081cb0394253425784ae09ac12c8b20872b08ac629823282c719ec30e846680c704f4031845b05be0eac0b14353872a0e441a984ba852715e4149441d85fa2a8416c441586c62f92021c043045d104e2078bba821b1154086835886f305142ef8382851b0f9404d828c86db15cc2b8862686bf07040df822c869b0bac1a6435d8932316214ec56905390d3e03e81b284af2cbc12b8b28869b0604228835c80c304f4030434987ea030410a418f803600740c7826084db0fc461940dd83022d92035c2810a960db2024c049004a133c1bc834d01ba01aa085c02d069d03c608580f083330664444835f11ba104c4f4899913d618e431780d30a7e26e4178863b0c1a113c4b389cf051e0c5c0fd892f04da00f415b856f0691104e0cc8889044626620ccc41313ba0d7c46e813908ba0bac0ac89eb03620664001881c8827104c08a811b0829104e22e835f11ba060418b8a0c86bf0d7c20f842086bf27ac209888908ba0bac20e86390c5e18cc4cc841f17f62f6c13689b9027a161c5d3835f02bd104e4f586390c7618340a487ab0f5226644e78413031208f44dc8401062207ec40e892f035e061c213c14b00de007a212c1810785108618889b8883b123c17689dd0c7218cc5ed8455083e26e40af8c1d0839107e4e782171331107608a8415933223a44f44413842e273a207c31b026907e623681f881cf325c07341b985020b840dc83368527168c149440185c20c441fcc28111e109261248be487df124c08d819487d7125c2434087831205240d781a6808b164c11284e909960112004c44b091e2ecc07984110052021c269800887bf05240d7820086e30dc41a383e5159e30bc58a43dd80f205e21eac0b5144d0f2607284aa878f0d142b78224851b0f0c5c4828c87870c5c61d43bb8632008a1d7c0ad01c50c8e191867e87572f6c2ca41e389c6078a0e2c1c503820b421d4c5850b710e8618c854b0b0a31ba041c08316ed05760ae84a8872f060450a408b81160292186c1c503860c32049c8bf068e231203dc093019d01ae30985c300d501d603a807b003e2e7c23d438b8a9a30ca1c0c81f0d561ab41c588111042162418a83810c5e18cc5fd8bbf0c5a2ef42dc859f0b420e4e2a483150b1211541708597033e2fcc478438b904220241c0863b0c1a18cc316862f177e034c40f86ab0d5a0c6440b8217051e1f5c0d98c3f0cde04d45d584230856109413487cb0b3e0bc43fc853903f61f9c01e856f16022e642c943818702323c40f4381891e207a0fcc4270791016e02d81f885cf180c173864d177e10842da434d87520de41a642ad8a760ef20afc2df02bd067605e8317033a107c1d5414b829606bc06181a4853b0ab414e417b8702039664b80e482ef113c22a89a0811f16142c3897e806705ec0bb80530066023a15ac97d03ce241a0f1c2b503c50e1622e82eb0b2d0e0e2c482c8870312341bbc3e709550db61cd83dd01720f1c2e288f886d711140d240d58a960c6414080d486c718bc5df863b0c1a2fec1758585027a0c5416485b904c60cda1aec11b16c90d6624784a881cf0a0c073418b889631a2089c18b0225089622582248547162c61142a188aa136a10dc44d0435025628f8094801f0b3417f800f05420912086c7950c5d040e1ce85a7007614dc1f682a3020616c4270810c86270c4c18d89c2869304545f4432986362eb209ac0d3177e16dc2dc846f02690b9e18d86030c1619445df8bd118da1092171c2dd066d018603082e302c50a8e2d5854d052b128c1ce83ed141e2e8a03bc45500ed0a3605a85e884cb142c1324287839e0ada137c31703f509b64b381cf125d099628384c484c3)))) (q (q (q (ReplayFast.packedGroup 6 0x39e04d80e681f7076463940a5835e174a050c0fb188100ce050820b004e029446a89d9020a26ac31c862f177e05243c387850632161405b83a9181e27442a1859d130e12641f681c917460a541788431034200ca082c31105c20e9c4c340a5862e060424786390c9a18bc0fd80d3123e0f0c006883d070202b403e81e28143082c01380a50141036e03c822a8143028429b849901b6085c5b588e5063218e42c2862f177e0ea405b854311be0e741ae83ed030630b432e40db918a06244d186390b0a18bc5df8103016e266a050c1f5093214dc5b5856f091e087c0c4810301420e0420089c313760c6422a8c630a960f845e040a18b4e062401d814901b608f41fd81af0296061c00f8bff0142041210fc8cd11ca0c4403b84550ab907d60fa8381080225ea0fac1f507f623140d784d50146250a0fac2f7118a06240a581f5118a25ec48281af05ba2bba052c20b004e029410f41e387f6314405181e2814b0c4c1788499029a14dc5b586390c5e034c0c083170786003441e8381015a0fec05281e392e2090c4b440a5800a05bc05281e304d60f02189c6390c5e034c0c083170786003441e83811336268c05683fb0487103c2a18242843f0f340c0848f0626193447589c312a218e40fd862f12261e5410f43cd91d625ea086c10d07010d661fb857a8417009c1ac820b130e0bac18e83a78c7218ec30681fb11e2247c140821f12b90c7618c89d884170d64105831d0ba620d410b81b706c7031c4d18be50c5e2efc18c8c0d13350c761ac8027093214dc5b5856f17ca18bc31980d30c5a280c18e88e486b3082c43a8359042e217a1acc1b1105e06046358359000618bc1c080d30785082e1058026843f00141c0420b8416087c4d589c317ca18cc31684990a6e2dac2b7831d8b0a0e1210fc21f082a276210fc4990a6e31745b5420b90d221d424c853716d631ac449856f05c20c5418e4027939a265401388db042e279c4da86390c5e2efc2c3802711b60c44200838113d20d8c2dc80b7110a150c4f2818b835e0daa03fc07f043d009e01383a71369009e4f389e9091e082c4e68027110a060418d87a50f4618e40fd862f132a24ac069866f081e1e54147829305e2062c05685430702075c4f28101098a0fd41e5c3a307a10e9e47589e68727000c2ee838080f72ef416f8bf480b32e642cc401780b210dc243801700f50dbe5f2863b0c1a18bc5fd82df027a16241c1833704c609220fec63f06de07f2080c54f02010e3e23a85b0871707dc5ce863e82bb115c0ae436b818e0fd41e8863f09060daa130c009094609821bbc90711fe0f8c480418f80120cfc25180c7031d012e02584eb18f10b9e185848305ce2e7a1a1c5a706150cfe1a182e686730d041a183cd00110c7e28484c4805700ac43742e786820b9c004431d80ee3102182c40307d50b9e1fa83ce8553031c22342a3863e25d214fc43b08720b52146c5a7045312641144289892e2daa127c297080d09062658b72843f118c31b420985020c441c7419d97b6067408a8208843b0b8446541118016044415c40cf85ea0f72048c091019d084e17582e1108d084628684c482c313cc0b0865683b7076c15c420f85d20b8444d412f889a2ff2065c1810519005e25184370796121a008c011002e032a088c111025d083626384e9053e191c282420b86360b9a081c4990205067e22a819e841311740af420788a230120efc3a30715042e269810a82af16a40ab40db81b600220cec13d087d040e06d8102810b113c042417b8b0a09020b7c0a3145102060408b6082af162c2bb4131892e055a087c22d02de08ba073c3e702f502f607384d6815316a41514099813202a40ef821f043a2aea054c09915722c841108b2a81330264054820904162b22054c099157a08445984099840e083c1068ac280d7028c29d83fb014a158c08780fe80d3124c04c811d032901160e782f5045500a607980290821003605e8a04801300340c08009001a01140348585003901a622a818106b218bc0698069033204c41e186b680d3123c0c0839b07b60672022c7bd0b0a060400ec18b060a02da00dcb930bf20a22006c21300d201ac054800d042e1d9a006c6d905d6006c3db811b001a0074097845d0ef62f142c3813d02be15bc2e5876717f60c4416482c703ce0a14022406b8152084c0a48069094a00241a184050f7a161403585d30a36118c05b854b0f3a19ec30e8467055101ae03487bd0152084c0048343080a06bc03586b4842701a43c7410788aa046c5f44069815201a400481070f2501a6034801b892e006a034c0690035041e2c286390c5e2efc05bc54b063216e2034c343080a084c05b848908aa002419c80690b0a041c34187a50c7218bc3198bfb177e18b43ac82170ee215745de83150ae216841c985b8820f16141dd800880d30d0c202821308aa0ce434387b90f560e6c1ed84ad0c5e18c4319861b0c3218b45ed876f042e1df42c382e10aba30742cc85710db6118c034879f07622e6423340b788aa129400480b7020e1ee43d584ad0c662f6c3b782170a361df40a48c1d0db5041e05b80090c7212940838759042e146c3b8814906c61b2a083c585077502de1a18405042502a605487030de200240838707016e2dac29c86e6816f161405b41078e0e16142b784550c7218cc316859705d2) (ReplayFast.packedGroup 6 0x1060c48041064a13f4430404183e21b6436a8189032201042d3853910c2089c63580630bf621040e78c7118e608dc11c809f17b203dc0d280c301de03ac1ca83a102c2156411740f7808217ec42083190b0a03e41d085430b7219e43168599014213e423a80f687431b6436a856309f214241d0864b111a2dac100c4750551018e18c85850c06181c5df862d075202dc2cc854300c622320f8c1910da61b5c0c48585036e1f342e98281008221ac06a888d0b4e14e4081888703d2008c11388608323064444a86390c5e034c0cb81b1000606041e187ce832321e444a88330322085c43141918c7218ec30688630a72169c0c4803b0c6618b424784550db6318443682e10aba057c20085990ade210c3e784f916d60a340e78475033231c463982370472027c5ec80f7040202b406380ef111e158c2a1819081ef03dc07c822f0ac62e2c64f81f10aa1028e0518a1e873f0a0c0574027892612540134387862e0e1c1e14385852e00f219cc50304fe2db2197c493067104d62c382e10be5008618d832f137e0cdc09f81430ae215cc30181350596150c2a48545015a02ec5b98021042902be18d8181065e26fc1dc8337027e050c2b885730c0618145df813505962ea460784e9015e01a42d08b7283d3026c18a8493089e16142f98b6d066e15c43018605177e2ea430c8bbd075211bc2368b9903d21c22026cc1d0b962f6c5df860700990e0e1a383b684130c44104433982360bac5d8842b09c9005e262858d002d02f61f480bc842b0ce410a424f8b52093a103c493040d077e1f881de80eb0b4c03a437188160dc20dcc31903710dd618c89da86cb0b84175882a855b0b8415641eb8cf201365de84690b0a0c542dc82eb066e04f424f845d03f602dc2a48263070617fc5fd85d106ca198410c804d058a0e141ba84c903d50ab618d82ac87370a0440d439785021f1a1bcc2e111750d8e17087fe82c7152c0b180b6855b0de41cb8263055904860908112820b153411c8104807f128c2c6803e81830e6c1b14033851e076c1fa8293008e03042578215020211e42a68032863f143418f43938afe13b21c6c531044d0dbe2a1840e86d300241fa8338857b0af4337436387b2301a0c8c3db032231da073c28101cd0b9e2a182a8832318d42554073829a0a3c178823d039e033c02384af173e01cc26f417f82fe06441d781ac81030bbc2f3404380fa020463a850f008507ce11483c706b905c62b780cd88f2121406640e1851e0cfc02384af05ce2c7c24181f30a420382018c539029208f42d381890076073c1a8825118e6072c0d68237015605c401880530a36007a1b0c5a7031200ec07dc2b3001203ea1a8c1cf03510d3e1f881df071a192a19ec1cf007a0adc32581250a12007c0398232866705c427a420b84160ae218ec28f179a0b44217829f047213d40704047847208dc262801f0b1a011a189c28f179a11dc168842f053e08e427a803283b715f40ed42a589ce073c1528c7283eb07d420940fb847a06bc0c48149030e052c15280fb003d0bde1a7866a825f2284097889e85c704940ec82b685bf152c47042dd8436278a16bc1b303c10afe4e281e7127101961f2806501d107e618c854b03f202da15ec269081d0ace06383de83f307e42db42b1862e0c4446842ad8b122c9a135c05b05ad096e09281d9057d090e1de83bf06a20e7a10fc1cf007a082e58d82b680b7112427a805a8413307416f83aa838307040df822a83eb09a433741e9881a0eda0d4c25504a2025c17f8a2282bf0c4413f82e282a70a9c15882b3172231c463981c305490436259850d00a9033e09280ce8097124c25a8baf040d010e1b4804280670a4c325852d16d5008e0258023112620bc0d8889100060432011c04b036200cc472831911ca161447182eb033e23c427c82810046092445a83810a86046629c867c80670bac1c9402391c6239446f80230065012e0fa804b18d6224401988930c7218cc316862f177e161418c83bb0752222c2a1885f042e213c434853905c206e42cc838100c713e433e404b83ea012c1c081b700c2174c03189c28097012c03189f1138620d410b836280c7117417581890b0a0c64031849501e218e44788077033e0924317863104fe165c26485450a922efc30c8c0f08da167c2ba86590caa1924292850507c60ccc1d88193055903c64e082171341018e2c280270066018a025c2eb062204f42c3804b13e218e45d388f1093618bc2b789a304fe04545fd8971126e0b1c0e7833c8097161c09e831101ae1174175818906de26843db87b500c6009c02589ed07ea031c07886030cc2172c2fd82c50b2e057c10c893512de13e42b7811500be073c07f82bd045e31c404f800f02a503c65df817b07520d842a1863e8097161c09e831108ba0bac0254063893214dc0818b6b13da15bc05b8bf918810186140845d05d60c4409e858700c60cdc10485f30c06181c5fd862d17b60b24162815f00c207a426481a901e1012e2a583a1016e19e433d862d17b617f430e859702be08641c181a308ce132408c804a83eb21d4175831d13ae18e4478862f050227645df895d070216140cf80b7049214e427c89d103c7150c33e41a9988e17e202ec1af04b610c432982f300fa05340c3806f023e06a40e3801f059a030c02e4017802e1122082c3a30a41)) (q (ReplayFast.packedGroup 6 0x1eba03cc98900f207fc05c831901ae161425281890b4e25143b2876112fa0354140899d066e14e408186030c0e265c5df862d013607a41d489a10806118424b848716d60e942b783551882097c56a8459041901e606b803900ef0c6405c83370c062efc607859f0b420ea4303862d17f616143b2876112fa241c2a482b503462adc5f78a0716da17e42648b9280ab326c299405380a60284015805500ee00ac4c582f1103601e40d7817c80f31e443c9881b00ba248a03bc961050201544c5853904460a4c17880d70c7218ec30686330c5a18c4311848f08aa05242528077015a1e4c3c889d901ce066424c807912460ba40fd80bd061e272c23183f701b60b642c1858d04ae2c842cc8243165a09d410282470112102458e40db80ae2a8432b818309ea320423f865c80f314e40e7812b18e631c428e809703e60f241f089d480ef01544c5853905e218e431d860d0c6618b431886230c5e17bc247845502921e4c3c88077061e0cc40d68479090212142d8856f0b2e097c2c184f905b20b5415580db0cea08cc03c864281b70524252892300b6140c23189ca80ef088c4ec87910f2614e4178814913f6248c0e7812b18e2082c11d8235052201d40f282cd03da09f459d8b190c86096403c8abe80eb073c1788077055d01560a4832700aa262c40d81af16ce06ac23c8485018625840c785390b62054c0f04055880226ba029c0a10056015402980a5042e2032029c217128e20d40568325014a06242d3830900a6015c048810301ce0662029c3250312029441a85a7061208e4183829b00320a641868539015a18e4317861b091e115414080e703321dbc0818075133e02444c883e100a602f464e80e512120e6404b82f30cba1584118407588c60fdc03a826506a503060e7810e80ab028401581890292169c060823d007601540d782b302960d840c38009003e01bc064405581b6030431c863b0c1a18cc3168455029212943fe881518ce14e4170855d02be16642b787eb09f22dac4fa82f5039e08b402a823308e605b427a40db818203ac14080da81d710044aa40db8b4e062401d8223047a18e431d85c90c62188c5d4848f08aa0524252853901b60bd40e7803104a208dc11c80eb05fe0cf410587b881d72f3c0bf805f0155036e11e85a7031218e431d860d091e0524200877d122e07ec1878bcf060e02b407380bd033226cc146846300ea0a9c14e8178818318e431d860d0c6618b4317861b08aa25fc4a3876d0ed2023c17084010aba057c29c8599101a15bc15983df051a2dac4cf80ad0332125c63b80c1134613a42a3836c814302844ed8189064a13f44d2401788c2125c0988016814302844ed40b985c225f2050c02b014225cc1b089a4814300ac4e282e10622028419b8281104502864e2831105c2181431180a10172208c4d2828105ea2cba05cc973134a1f940e782f5089e124c63882ff041502860c483110072161c303862d0c062fec2f78973104624e415f8a2105920b0c29c85a713c6281c142856f068616c411a847504f602b405c843c80ef036c64a404184ca0d9a01cc28104fe1fa2015c041007206c4001802b104d0106020802b109101060208039031201dc1928835018e00ac050885080ef010418c85850056214436286c3108e084c0cf84550c7201dc2ae88f1099218bc5fd8bbf0752303c2a2854900c7098c2cf864480b3045c5b940398072018c01580590f85018e015884900561f0c0db85d3007200ac200884680b318e431780d30056109441340418056214a01cc851005700e40c880410c7218bc01581b1105a000c18d82cb016a1f22015c039008218e431d860d0c62188c30c862f177e06442c28319181e0ea405b81fb10ae11b42ce854310e620ec29c81cf044e04ac63980230746077c04b81f3055200ac43883b30f91010643b8039807206c40c8804100b2123c31c862f0c6218ec5df8ba90c1a018c001831903f6303c412882908de0bbc0e7853903520782031c0590072010431c863b0c1a18c4311862f091e11540c8831903f6018c14780eb066e0b6c07b8081043e15fc01140f7904a1e543e040eb85020af43df406390521e543e24059807201040d8819110620c640c080030f9a169c29c85f50f2a0f0c16d82e90c3e178443088410cfe0a3c11381cf181e31ac0118465041501060d881910b0a0c6419685391626010422a863900ee18bc5df8c0f0752018c2cf80030d721aec1b28058808321ac1568830807306240c8804101d600e41928835018e0282077c5390511028631c862f177e161405b84fd10b900e607580410c7218cc316862f177e11540c883190142064431c862f177e0ea42a18c0f0b3e16842ce846d0c761834319862d0c62186424784550b0a02dc0fd85490a7200e4113836b0046219c2f586cf0d9a0b842ae8c7302de166404b888306da2e641c1403988aa161429c822701de13e40cf859305b62e142b784ed039e044401c8c7281df14e42b1867d01f217ac63940a186320ea42a1858513fa14e405b80a104022172075c041036e174c031c1910632018c31c862f177e303c2ce846f091e06dc3188ba90a72089c01180eb05b62e1419a835115f103ae31c862f177e0c641d48549181e167c2d086330c5a2fec22a858511e2165c140839704c615cc34586890c89018e3e281b910a9) (ReplayFast.packedGroup 6 0x85c11180b7181e167c2ce846d08de0ea417482db0c62188c30c8ba9091e129401887190e36244c4888b99176607cc0c9890f009f0f9c1da402f8632005c01786390c6618b422a8c410ade16142cc84c909f200b431d860d0c5e2efc5fd83a909d2303c2cf85a10752150c19b8585016e07ec12e8263009e0bc4028835f00c601763f8874100b9018e17881cf13ea00f4119822d02ce0b340f04051923a062c3f0404f82920c9c01d81af030e2d9c57980cd047d00ee35386a50c8a203a017c079031218e4319862d08aa31042c28599099200b431d860d0c622ea43178bbf17f6123c18c81fb05020ea460785450a92098c237859d0b3e00ec10b823d03120524017804f00a206bc0c380a3084d01463f786990d2a1912027c2f5094a00c2017c0c901f61f7c34686910c8900b631c863b0b9218c431186190c5e2efc2c2806300ee0b6c174804f11fa0c6405b83a9181e24f44c285430a8a15242ce853903162004140802d01ce260c0e4849906b208a41ae81f3052a00bc4c381a10c4100b65df8c0f0b3e11b423787550eae123c22a80ad016202cc47981c91302260c1f4809b0766315c07483b5005a133c1b98b73021205ea027c07705d20b6c03186390c5e2efc0c480a5064a071402786a30fba1a7435083190752303c3f6859d0b3e0c1c184829b04720cd4028404f8502018c03b8325106a02b40c482c1009d01460288b99063e2ce2027c2e90c7218bc5df85ef08aa161418c80b701ce0ea460785450a921674184823504f6013c0dd85ed0c7a14a40288941020624fa028c5391675013e028804f02f501de31c863b0c1a18bc5df858500ee0c6405b83370752261414085430316200203bc4550b0a18e4319862d0b32018c3178bbf014a0c9403b82f3002e1a7435083190752303c3f6859f0a722e645a44079863223c203bc31900df18e431d860d066e0fe413f87dc80c718e43178bbf0b0a018c4ba82a3075206e405b85431002062c4c240638c7218c430c862f177e123c2c2818900c60b843a88753063202dc1d48c0f12f215142a4846d0b3e0acc1b1810312ee0f9c04d83b3076a133c5cb406380ae18e4319862d08aa31042c28599099218ec306862f177e2fec1598087061e0cdc1d48c0f09d216842cf854b12f21d6c3ae8bf080af18e4319862d08aa31042c28599099218ec306862f177e2fec00b8319066e0ea4607869d0d421ffc021c4e90b42018a00bc31907f1004e029802b002e010c03b82f100ae0c6403c81af0252028c04681af0292061c044806f00260172051c009018e0cfa046c08d05d22482046c0d90542248419c89c880f3014c0158017008601dc40c805785e20524252828f106a0294192835b085e0a7c3fd86b50d6213d402b865680ef01dc1938043002e052440c81af030e06ac0a780c3018e0024037895f064e05240d781ab04f21f8c063800901862d9c06689ad1242054c64c4077808608f40c4814900ee06bc0c382b30296002403c806f85ea01f403781c1003d01e6064804306c201de03b801710260b8435a87fb0632036c0214077802e010c40987e903ce00e417086b30d5e0c6447682230c06181c1c08bfb177e18b422781a305860ea45f182e50282159414585450a92140413340438086262202ac27f165d010e00b8043014a202a021c94500ee005c2d381890b0a00ec0c4814910161d9c0d7818700fa0acc0a580a3133a01544cb8163131e118c021407780ee010613f8906802f005c03c821706320104174828112be24840e7808d012314e459d8b190256134428981cc811b085c3c5878f011201d60e7853904aa31c404680748113047c1488b9080eb073c1788075059a07b43ed82b680af0bc40a4823d051e0c9421782d10606033c25b404180f2005c17885850446085c4eb831912be1e243c6844f050217cc5b683370ae214e43018bbf07522e64599401780f2035c02082db05d225143b18767120e0c641408989031220d419285a706120c1c11c829b05322a2c00b89a100ae265c04d8ad11922322c32d85191669015e2d38229020616042b680910a1a015c11640178292129400b4041931201e4020832505e6019618c8b5e808301e40648989031220d42d38325015a0c2418382390536035c01c85850632035419b86090b8e267448387670b4e00ec081899701360194071898f00be118c0204079863201e404480bd05c2254c3bd8777050226b411e81cf05ea0524252810d18e208dc11c833d052e0bfc26281cb179e2a2c06040bd80f2088c2c280bd0e921d344a9895f12de0354140818912d607a40818964817b01e404482f5063202f41938b5e81b706242d3803b047a073c17a8149094a0434638823704720cf414b82ff098a072c5e78a9d018314240558333018102f603c808905ea0c642528281066e180c3028bbf1752303c23784650061022603c831901ae00e43f180c9044602f449089ad0a72022205ec0d70072032418c87e3066e180c5df8c0f0b3a0ea42a186070c5a16140c480a1122a03c406a844f137a0ce46208539136215bc1c7826c8143035c01c858501aa032429c80890e5e1cac4988935020607a44964089866e181c3168a210c062efc607859f0b4216741d4854317f6161406a85490346079c2118141140e0b0c5b6856f099206f414585b10bf211d45c9879b04da))) (q (q (ReplayFast.packedGroup 6 0x9c08a84f900b202143db4011800e00ac0168049004200dc008807d05ea0c6c0e7822b038208cc2788041009e0b843bd853104a208e4108404f85ea0114020c579070900de010802b000e0bd400981b301fa004c0d980210056001c0168049063606042c280370252316c2d380410ff6258c00e83d512d6178433f83a90a86032c03c8964808302040e785a7047a0bd40f08c710b5e070c180826100e900de00981b3004200ac00382f500cd00461568952800f2624015804101720b6c01680490042001c19a89450ec61d9c0c085850a7200440bb89a1003a26740ba83f5132e014c01b898f068e2cfc5a183ad0baa013c56940118a72169c3b18767003a2674082803e800f0104015802d00920c6c01082db0172004c0d98945066a0534041898f1016169c3b087650ec61d9c0c085850a722c0400e83d5016a26742f08ad9020a19fc0038011007e303c1d489a10266167c2a18b9915c601e457f8193132e15841b84041805600b4024802100820ab44be82f3128a26242d387630ece06042c2801d133a05d429c83f5132e041401f81771342014c4c78037068e2d3c5a583ad0baa2b5c027c115013a027c0898070807f05342d3840308c2055c098803f0989010601680490bea202a010c049030200b42c280130056010411180c900420b6c17487e30e621cb449a8921029a0a3c249823d0b4e0074498804f05c600ca027c585003a24c414781db0b4e24d422782930e5a1cc418d87e90f2a0f5430f85e1041619fc29c81d90752011c2a184af00f2022c12940218056010401680490636004c0108921055a26b4178832b00a90086064802b00820004024802d002608f42d3804f000600840a682f105260a3c0ed831d00a20174031856f0572096c06682bb0ace06fc257816b02ce11cc023826b0e6205a416784ef0131018e227831b18821984207826905950176178828f03b60a4c0a685a7047a0c6c19b89bf0c0615bc20782b904b603342a181bf095e0da4023405181920104010802b05e2053402785a7047a088c0248181005a161400987b70f6a01444df801d0ade27b412d8032804300b4024804f0056010411e8223002606042c2832d05a60ab43ba8779122a270400e827f137a0fd4010404f805601041118049005a004c0d9804f05e200e457b404f855a204c3ba8779122a0e7c4e04041809200b4015805d009e2624064890700c6125c0bb831b0302161402083b9003a0ce427c899d00fe263a031c5390b4e013c2d8856f008226fa02ec04f1312202c48387650ec2032414180af137e26842b780ee809f0ba448340498026235c0248013118e0a4c015804f05e6053438186ff0b4e0a3c11e81d7116e0a1c0398125038e011c0c684ae80b308f4152404f802600b4453802b0092231c13f82e906460bc445b85391666088c471844f06321c0437e8c0f0752167c5cc8b6c803715142cf801a8093004c46b802d0026233c170832d0632013c015804905ea1c0c37f823d116e073c0328c710fb208dc11c8045067a15e42b5824e809f004c016802b0092088c46b88b70632233c45388e3089e09fc196804f0fb2233c45381e7164607dc13c838b05be2cf2027c2e1014205c409a40498026231a022c07d05ea073c02281c104660e5405584f1002a14c41288255047213140ed84d9001e2d145848ac515c22d2402480f9168d00b601587e5089e26944ed823d12e600b441187bd0f7601640c08317009e24e403e804503ca0a944e28c5f05c205142de853e809f09fc174831703f62edc301804f01a600344f740598026239a029c2f308fa196a028c27f1269013e27c850300fe278a016c9db002600ac4d2802d05e20a3c47383170fca25cc0c0844f09260f0c2ec80d30c46180c10f81fb127100b6140802b134a004c06b81b3005a0bd402783c51389013e46782e115ed00b63f1828111ce06041c340138056014c01680128063073c01e822d050a0794161402f85d21f72016c059006200bc17082e9005a18e43178bbf0b0a0c6405b83a90a86014402789490e7a0172027c02d005e0b840188059063218e43178bbf0b0a02dc17483a90a86014419a804f011201da02cc3190c7218bc5df8c0f0b3e16842ce846d08de0ea42a180d7006200bc17082e9005a18c430c8ba908aa161405b82810a92088c027808900c61cfc39d895b12ba01a403c89591596016203cc4990a6e0d740c181d3185a16c2031c2230502018c03bc1cf0a720244638812b0386130403a40638c7218c431186191752115438e871f123a247c03481f31236026c02cc0e70766315c1a580b101660162027c3271292242c0e7809080630c64027802d005e0b8417482db0c7218c45d4862f177e123c607846f0b0a02dc10b80310fde0acc4a74031842e129401883610fbd013e18c86390c5e2efc607859f0b4211b423783a90a86035c0c4802f05c20ba416d802d0c6618b43188619175211542c280b70a92085c111804f0b2615bc03189510e6e1ce44a78573020618a44a68b53097e0ecc62b83470215018e1118217091e12940188567051a244c4888475121e09b404d86650765013e01782e10b0a18e43178bbf005a085c11180b7181e167c23683a9031218c430c848f0b22018c4a887370e72253c5d98b990206064c027894c80c700bc2c882e10b0a18e43178bbf005a) (ReplayFast.packedGroup 6 0x1ff40eb82bd004e23c412587f4802b001c015801105ea001431c862f01a6002418b883d015a06040cd842b0786003429f86311752003c4a787ef00fa010c2a1840f12a9003e003802b05ea001431c86330c5a18c45d484550026073c2aa8c71012e056c08a89f5056e15bc2c984f9045a08cc007807d05ad004600480050c7218bc0698317107a02b40c0863b0c1a09bc1e1800d002605cc00883170fc224741fa817512460cac48d840f057a2cdc1f1854311e62462008c0050c7218ec3068009062e09bc0b980110a72001c149802b05e218bc069883d015a06040cd81370786003400086311752123c009823d0b4e0a3c17181db063a005420782bd0a8609cc13b801d01c206fc0d4401d83661a3c349804715e100562d389330e6a1ccc01987ea8023001431c863b0c1a002418b826f0c5e034c41e80ad03020f0c006853f000e004c01587df12220e2c1118913062e0cb448b840f03ea09dc5914009800e001431c862f177e004c015800905ea00442c28015065602dc18c88d3115e0ea40e7854303c231cc63881b3012a0fd407683d0802b00440048015063200ac009800508aa123c31c86310c46001c00e82230c5e2efc1d48543181e16842ce828f047a161417a86330c5a02dc2a486e70dca1b8437188b3116a01e410588b103aa008419a8349002606cc3e980a7006a2b32010c1ff08aa067c620836d0ade212c5f3401d851e0bd40eb82930446053411e81cf043e0b8c63886fb0df2011a00ac011000a18e43178bbf00260c641d48543181e167c2d080090b0a001c31d860d0c6618b45fd8455005602dc2a48015115a1b9437082e10aba067c5f98336802b0cb4169823d05ea073c02081e10a7209540d9809f01da03e4022821504390046009800911b2004c00887070e0a22e40158007029a08f417a800100ea0c4a008c0130562001c01582f5000a18e4319862d0c5e2fec22a80130022161c170855d0b3215bc27c80311171004600988d08013001431c863b0c1a004c004889d05d217ec46c400980220c64003801d051e00ac178814d0022161411e80050c7218c4311862f177e123c0098c0f075216742a180c903b60024111829305c60ba436f86dd114a02dc02388a3095e01e424180cd069e15bc0974009800e00ac178828f03b614e400286390c5e2efc1d48543181e11bc0a6823d0c6618b43188ba9091e11540098c410ade02a415d82b9022a04940df8195012e2dac1298475046e011c00a834100120da40da401d8022001431c863b0c1a18cc316862f177e2fec22a80130632083c19683a9188215bc064853916d611dc142820f066e07ec13182c3113500460038001000a18e431d860d002600ac008814d05e21c1c38288a903f622e418783128023001431c863b0c1a004c468815f1151001e0158021005a01f400286390c5e034c0088317107a02b40c0800d000e0bcc00e863117522614021836f131500b600880050c7218bc069801d005900be18c88d8805b06041e18800802300740084021800a007400988bd0c7218ec306826f11f9007601580050c7218c45d4801d0c5e034c0038317107a02b40a6802d05e600bc2078543006e01f4021833f0302066c21584290c76183431986170c460af40068337128200840358053007d010e1fa863f01fe28ac610403f931a264c125899a804314e401582f30382001431c86330c5a11540098121092e00842b38115024e15bc0798593012e13e412984b7046100de002802b000e053400e802d05e6004c0d980830c7218bc017840f0a86034c18b883d015a06040cd84290b4e18ec30686330c2e18c431182bd001a1e5419b86a30fda201c34f88030a7207240828805007e106c1bf8380805f00140158007029a007401686390c5e034c18b883d015a06043188ba90ede1dac00683c3133e20344a383f500fa03fc04b809f013a056c0388115022500b631c862f01a60c5c41e863b0c1a00b401786390c5e103c2a180ad030218ec30680d3001a09bc48180c9094605d41fa88f307a60ddc2188443086e016c592402f8c7218bc0378795005d00b6137890880430bcc23082f70c41007600988c90b0a004c37786eb0b4e001c00286390c761834319862d0c5e2efc22a802b063207ec05b8c0f0752226446188ab08da150c29c8105007e01e4460801d0cfa13e428685090b2613142b780a8803b001c01582f3029a001431c86310c32004c0d987d50106026c04983b28023004c45e4007800a18e4317800701a614fc4bf831b0596023c0c08013015a25fc207854306360cb415e801d0f2a09dc4bc87ff164604040fe4007800a18e4319862d0c5e2efc5fd845500260de464488bb0dda1ba42cc85970992232418a8bbd0752010c4784005800a257c015802d009200840038037000a004403e829300060bd40c08585039e0abc0e081ef0f1e14c4152801d18e604ac08f89d301f2308460a4011855a26b2002c02d009200dc00180210056001c0c085850022001400e896b044625bc3a7874b05ea0a3c0eb829300fa0fd4013896500a6258c1ab834700a20cd45608b3f06fa2d04027827080a30fd45638b4b06fa2d340a3804f8a12156407683cb0989009e24c8537073a0d740e98b6b069e3062002c00700220a3c010802b005a00dc111807d05ea16140e78081000a0a1c11981c10ade)) (q (ReplayFast.packedGroup 6 0xf444a5894d188a0f8c56f400f8c662f6c3178bfb0b0e003a005c009000e257c0c482170015003e2d38007000a0bac0ac813d183a0c4401182c7060a0a14622830a8017317c0008007000a0bac0ac897312a60c6409e804d0046169c1828c4506860a141638bfb0bfa180c0f540098012001c49e40098012001c00588aa801b0c6445c400b8c7218bc5df861b000e00140ac800b106a174c05681b7018e251c0fc89408017001c002815905f2023c006893a80132514003c0130c7218bc06980051406002c0028159001e06c40038009065600440f082ef04fe2272008c0090026003c00282eb005e23c2004c00b0026004406686390c62188c3178bbf0c66123c0078007000a0bac0ac8009010213f4011830f18aa046c386820711e210ac0ae84f904420d141bd805f1152227c14080b707221f441fa88a28027004c18b8013000a056400781b1000604e40c0800b000e117417580dd069a14f408a802300720bbc1c94013801e1c0437e800b000a05640d8800708ba0bac00b88e70b0a235c004853900460cbc2b8856f0102229c13f85fb16da2c043018b990711002e005800502b2003c0d88013000618e43178bbf05d614e400a88c90b0a067c12480b709f2150c33e88c28027002c007800505d600545d583f90fa9002e0028159001e06c40058003118d002e009800a802f0c5c18c88e680270a04405400b931214e40028159001e06c4009856f16d6125c011800b02362b8a009c013000a117417585f3002b0c5c18c88c8802716144d2400f8a72001c0aa80050026085c00786390c6600443168bdd002a161416284f9002e006418781a7035a03d405f80ed0ac610241294019800a18e4319862d0b0a0b1427c82eb08ba310431886230c5e2efc247815911e2303c1d4859d0b42150c27482270ac6008c1fe811b040e09fc0ae833b06f61dfc1b64017800a003c31c86330c5a00542c282c5002614e40088bdd0c622ea43178bbf091e001c10b815505d605640db81a7061e23c4607846f0b3a089c011811b07de057404b80df044215543f04015802614e4007801117ba18e431d860d0c66123c0038293042e055400282eb02b21e4c3c88015002e248c17681fb13960c3c1fe81a7035a02fc0768253049a09142b184b90a3a13e41c6870d0045005e15282ef052200f200ac00505d605640db839b034e0c3c478400f800e004c10b83750a72001422e82eb02b2276c3c5878f002a005c4908555054a0bbc273809d030a0a440a8803d0246003a00bc27f03f60ce45b68603139213e45df83fd01a20ea200ac0050f1a1e2429c845d05d605640db881905020cdc5b68603177e303c1d4859f17322c02009c0070a7200140ac8013002a18e43178633177e18b44c58585058a13e400b8319016e0ea40f18984802f00141758017100100560028159000e2624009c53902aa169c1928189106a174c1698307061206dc14d8299003208e405180f501da030c639801f03a2077417e84c50b1a107416c82030ac5004600281590ade15fc0838022801f15bc1978022801315fc07740078012001422e82eb001e18e4317863317f62efc3168007002226bc2c283190492067c05b8c0f188223c42a1854904c6151427c89a90b3e132414085390ac60fd401d40118b4e001c00286390c62188c319848f05d6056429c82270046315408d832f0ae61c341038137085604ec0ae84f9068a0dec012805f00220c3c18c82b116ba2f3c4d981b701ea0e42008c6390c76183400282eb11e207ec140806d0b8618041908249102a26cc63a8916801f002400282eb02b2317c00789c5135a0c642d38539044e008c08d834d065e233c2b7828d0ace26dc23a80110bf60cdc48a82811026004c33b8623040e086c1a28552802702dc1d482e7137900463018605177e188c05b83a9043626f42a1826d1361003e00281590622003c4ed804d004614e4113859d0b4a01ec095827f039e2482007c5a7000a04f417581590a7201841138023023630741978209009a012c2e6856f04fe208c1a28623051a24e463a82dd13d50026047800502b20be417580090c7218bc3198bbf0c5a0b1427c800d12fe0c6412480b700ae150c08c8978801b001431c86330c5a0b1427c863b0c1a2f6c3178bfb05d6105409e83110432057c164805f189e2422004c08f000a11741758159134a26244be8319027a013401184970ace15bc2ae813500121982003c311000a18e43198bdb0432017c22e862d000e13e409e85870c5e2fec1758159059206740f2812d05f500265fd8bbf0592098c1d440078b0e0b842cc4005800a18e431780d300120c5c0c0819b0856001c015801105ea0054007801300fa00744b080050c7218bc0698317107a02b40c0800d0c622ea4015840f12b6150c021401d800e00ac17a801300fa070400281810c7218bc0698317033610ac0078293044620f405d80ad028604fc00686310c462ea42478455051e075c00e87430e8a25a44b68329081e16842cf8549004215bc2b9859b16e6045401440218c7218cc31686310c4611545d98593044a0474120401d867e04046098042802700140c086390c5e034c18b819b0856003c1e187f1000a060431c862f01a60c5c0cd842b001e0f0c01580130366316c3f9800704460e0434d8697001a1fdc17a84290c66185c3188623051e) (ReplayFast.packedGroup 3 0x14000866d000200140ac81970362001c001813905d60fcc3fd4001801618e4319862d0c5e2efc00782c1000a056400081b10012001c22e82eb115e22e437286e1001a032414785851882067c1248c0f05de2c0c26485490035003e0008007000a002c45684151171002e0008007116d0006004800b000218e431d860d0c5e2efc003800505d625842c28415063202dc2fd894911e20ea44ad81730502150c12e826905de1fc415480c7188a2b72000c217031218e43178bbf0002001c00282eb02ca23c4140800f12aa1fbc2c280b70752253c2a1825d04d20fd406380c50206)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19449 : (runProg 6 (evenMask 217) (s19449,get4 s19449 0) p19449).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1747 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1957 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4281 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4441 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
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
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  intro h14 h16 h23 h30 h32 h60 h64 h78 h87 h88 h120 h124 h126 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u94 := (R u30 Z1519 30)
  have u29 := (R u32 (R u30 (R u14 Z1522 14) 30) 32)
  have u26 := (R u32 (R u30 (R u14 Z1531 14) 30) 32)
  have u22 := (R u32 (R u30 (R u14 Z1533 14) 30) 32)
  have u62 := (R u32 (R u30 (R u14 Z1535 14) 30) 32)
  have u96 := (R u32 Z1625 32)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u127 := (R u128 (R u126 (R u120 Z3292 120) 126) 128)
  have u112 := (R u128 (R u126 (R u120 Z3304 120) 126) 128)
  have good : Claims4 f s19449 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4827 u26 26) u29 29),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z990,Z5992,Z990,Z990⟩,(R u45 (R u43 Z2103 43) 45),Z3613⟩,⟨⟨Z186,(R Z5028 u127 127),Z186,Z186⟩,⟨(R u32 (R u23 Z1209 23) 32),(R Z6404 u88 88),(R u32 (R u23 Z1209 23) 32),(R u32 (R u23 Z1209 23) 32)⟩,(R u109 Z2324 109),Z3906⟩,⟨⟨(R Z403 u88 88),(R Z5344 u26 26),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1506,(R (R Z7339 u16 16) u88 88),Z1506,Z1506⟩,(R u60 Z2643 60),(R Z4235 u112 112)⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R (R Z5599 u26 26) u29 29),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,Z1859,(R Z2996 u124 124),(R Z4519 u29 29)⟩⟩,⟨⟨⟨Z35,(R Z4893 u127 127),Z35,Z35⟩,⟨Z1008,Z6092,Z1008,Z1008⟩,(R u43 Z2213 43),Z3708⟩,⟨⟨Z286,Z5200,Z286,Z286⟩,⟨Z1306,Z6552,Z1306,Z1306⟩,(R u45 (R u43 Z2395 43) 45),(R Z3999 u26 26)⟩,⟨⟨Z489,(R (R Z5368 u29 29) u112 112),Z489,Z489⟩,⟨Z1591,(R Z7502 u88 88),Z1591,Z1591⟩,Z2731,Z4281⟩,⟨⟨Z752,(R (R Z5638 u26 26) u112 112),Z752,Z752⟩,(R u109 Z1925 109),(R u45 Z3119 45),Z4624⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4947 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1090 u87 87),(R Z6188 u88 88),(R Z1090 u87 87),(R Z1090 u87 87)⟩,(R u107 Z2237 107),Z3771⟩,⟨⟨Z330,(R Z5239 u26 26),Z330,Z330⟩,⟨Z1360,(R Z6822 u88 88),Z1360,Z1360⟩,(R u113 Z2516 113),Z4059⟩,⟨⟨(R u43 Z528 43),(R (R Z5436 u22 22) u26 26),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7668 u88 88),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u126 Z2780 126),(R (R Z4328 u22 22) u29 29)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5693 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1995,Z3357,Z4735⟩⟩,⟨⟨⟨Z158,(R (R Z4986 u26 26) u112 112),Z158,Z158⟩,⟨(R u23 Z1154 23),(R Z6304 u88 88),(R u23 Z1154 23),(R u23 Z1154 23)⟩,(R u107 Z2272 107),Z3858⟩,⟨⟨Z372,(R Z5293 u112 112),Z372,Z372⟩,⟨(R u60 (R u32 Z1420 32) 60),Z7129,(R u60 (R u32 Z1420 32) 60),(R u60 (R u32 Z1420 32) 60)⟩,(R u113 Z2556 113),(R Z4193 u22 22)⟩,⟨⟨Z589,(R (R (R Z5463 u22 22) u29 29) u127 127),Z589,Z589⟩,Z1784,(R u128 (R u120 Z2883 120) 128),(R (R Z4449 u26 26) u112 112)⟩,⟨⟨Z932,(R Z5806 u127 127),Z932,Z932⟩,Z2058,Z3467,(R Z4788 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4832 u26 26),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z995,Z6032,Z995,Z995⟩,(R u109 (R u107 Z2141 107) 109),Z3617⟩,⟨⟨(R u65 Z221 65),(R Z5035 u127 127),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1276 u26 26) u29 29),(R Z6456 u88 88),(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,Z2329,Z3973⟩,⟨⟨(R u1 Z408 1),(R (R Z5351 u26 26) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1516 u94 94),(R Z7354 u16 16),(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u120 Z2661 120),(R Z4253 u22 22)⟩,⟨⟨(R u109 Z660 109),(R (R (R Z5603 u26 26) u29 29) u112 112),(R u109 Z660 109),(R u109 Z660 109)⟩,Z1875,(R u43 Z3018 43),(R (R Z4533 u29 29) u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4924 u26 26),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1031,Z6116,Z1031,Z1031⟩,(R u43 Z2223 43),Z3722⟩,⟨⟨(R Z298 u78 78),(R Z5207 u127 127),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1341,Z6616,Z1341,Z1341⟩,(R (R Z2458 u16 16) u64 64),Z4024⟩,⟨⟨Z501,(R Z5389 u127 127),Z501,Z501⟩,⟨(R (R Z1621 u96 96) u127 127),Z7523,(R (R Z1621 u96 96) u127 127),(R (R Z1621 u96 96) u127 127)⟩,(R (R (R Z2758 u22 22) u56 56) u62 62),Z4291⟩,⟨⟨Z774,(R Z5656 u29 29),Z774,Z774⟩,Z1955,(R u109 Z3150 109),(R Z4646 u127 127)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4955 u22 22) u29 29),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1128,(R Z6240 u16 16),Z1128,Z1128⟩,(R u107 Z2241 107),Z3797⟩,⟨⟨Z344,(R (R Z5246 u26 26) u127 127),Z344,Z344⟩,⟨Z1385,Z6843,Z1385,Z1385⟩,(R u49 Z2524 49),(R Z4079 u29 29)⟩,⟨⟨(R u107 Z545 107),(R (R Z5443 u22 22) u29 29),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1747,Z7744,Z1747,Z1747⟩,(R u23 Z2805 23),(R (R Z4349 u22 22) u112 112)⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R (R Z5720 u29 29) u112 112),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,Z2022,Z3399,(R Z4740 u29 29)⟩⟩,⟨⟨⟨Z162,Z4996,Z162,Z162⟩,⟨(R u23 Z1158 23),Z6340,(R u23 Z1158 23),(R u23 Z1158 23)⟩,(R u45 Z2307 45),Z3863⟩,⟨⟨(R Z379 u16 16),(R (R Z5314 u22 22) u26 26),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u60 (R u32 Z1431 32) 60),(R Z7185 u16 16),(R u60 (R u32 Z1431 32) 60),(R u60 (R u32 Z1431 32) 60)⟩,(R u49 Z2576 49),(R Z4201 u26 26)⟩,⟨⟨Z603,(R Z5488 u22 22),Z603,Z603⟩,(R u107 Z1818 107),(R u113 Z2928 113),(R (R Z4465 u26 26) u127 127)⟩,⟨⟨(R u23 Z954 23),(R Z5827 u127 127),(R u23 Z954 23),(R u23 Z954 23)⟩,Z2067,Z3496,(R Z4794 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4843,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z999,Z6048,Z999,Z999⟩,Z2177,Z3639⟩,⟨⟨(R u65 Z232 65),(R Z5042 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1283,(R Z6468 u88 88),Z1283,Z1283⟩,(R u45 Z2334 45),Z3987⟩,⟨⟨(R u65 Z440 65),Z5356,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u32 (R u23 Z1577 23) 32),(R Z7359 u16 16),(R u32 (R u23 Z1577 23) 32),(R u32 (R u23 Z1577 23) 32)⟩,(R Z2678 u124 124),(R Z4261 u26 26)⟩,⟨⟨(R u30 (R u14 Z679 14) 30),(R (R Z5624 u26 26) u127 127),(R u30 (R u14 Z679 14) 30),(R u30 (R u14 Z679 14) 30)⟩,Z1886,(R u60 Z3067 60),(R (R Z4550 u29 29) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4932 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1040 u88 88),Z6132,(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R u107 Z2228 107),Z3759⟩,⟨⟨(R u23 Z303 23),(R Z5214 u22 22),(R u23 Z303 23),(R u23 Z303 23)⟩,⟨Z1348,Z6696,Z1348,Z1348⟩,(R u49 Z2505 49),(R Z4030 u112 112)⟩,⟨⟨(R Z508 u78 78),(R Z5398 u112 112),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u32 (R u30 Z1626 30) 32),(R Z7647 u88 88),(R u32 (R u30 Z1626 30) 32),(R u32 (R u30 Z1626 30) 32)⟩,(R u126 Z2769 126),(R Z4296 u112 112)⟩,⟨⟨(R (R (R Z826 u78 78) u96 96) u112 112),(R Z5675 u112 112),(R (R (R Z826 u78 78) u96 96) u112 112),(R (R (R Z826 u78 78) u96 96) u112 112)⟩,Z1964,(R u126 (R Z3209 u94 94) 126),(R Z4656 u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4961 u22 22) u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z6264 u16 16),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,(R u43 Z2246 43),Z3811⟩,⟨⟨(R Z350 u87 87),(R Z5257 u127 127),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1407,(R Z6974 u88 88),Z1407,Z1407⟩,(R u49 Z2529 49),Z4096⟩,⟨⟨(R u107 Z554 107),(R Z5448 u22 22),(R u107 Z554 107),(R u107 Z554 107)⟩,Z1769,(R (R Z2839 u87 87) u127 127),(R Z4421 u26 26)⟩,⟨⟨Z921,(R Z5732 u29 29),Z921,Z921⟩,Z2046,Z3437,Z4768⟩⟩,⟨⟨⟨Z173,(R Z5004 u29 29),Z173,Z173⟩,⟨(R u23 Z1163 23),Z6364,(R u23 Z1163 23),(R u23 Z1163 23)⟩,(R u109 Z2313 109),Z3875⟩,⟨⟨Z384,(R Z5319 u22 22),Z384,Z384⟩,⟨Z1442,(R (R Z7320 u16 16) u88 88),Z1442,Z1442⟩,(R u113 Z2605 113),(R Z4212 u29 29)⟩,⟨⟨Z609,(R (R Z5498 u22 22) u127 127),Z609,Z609⟩,Z1837,(R u60 Z2949 60),Z4484⟩,⟨⟨Z972,(R (R Z5856 u112 112) u127 127),Z972,Z972⟩,(R u120 Z2081 120),Z3553,(R (R Z4802 u22 22) u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4854 u29 29) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1003,Z6072,Z1003,Z1003⟩,Z2203,Z3672⟩,⟨⟨(R u14 Z258 14),(R Z5195 u26 26),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1292,(R Z6484 u88 88),Z1292,Z1292⟩,(R u126 (R u109 Z2363 109) 126),(R Z3991 u22 22)⟩,⟨⟨(R u14 Z470 14),(R Z5364 u29 29),(R u14 Z470 14),(R u14 Z470 14)⟩,⟨(R u32 (R u23 Z1581 23) 32),(R Z7426 u88 88),(R u32 (R u23 Z1581 23) 32),(R u32 (R u23 Z1581 23) 32)⟩,(R u113 Z2714 113),Z4265⟩,⟨⟨(R Z746 u16 16),(R (R Z5631 u26 26) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,Z1890,(R (R u60 Z3077 60) u64 64),(R Z4602 u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4940,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1077,Z6156,Z1077,Z1077⟩,(R u107 Z2233 107),Z3763⟩,⟨⟨(R u23 Z310 23),(R (R Z5221 u22 22) u127 127),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R Z1355 u94 94),Z6796,(R Z1355 u94 94),(R Z1355 u94 94)⟩,(R u113 Z2511 113),Z4053⟩,⟨⟨(R u43 Z519 43),(R (R Z5411 u112 112) u127 127),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1678,(R Z7662 u88 88),Z1678,Z1678⟩,(R u126 (R u120 Z2775 120) 126),(R Z4323 u22 22)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5686 u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1988,(R Z3236 u64 64),(R Z4692 u127 127)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4982 u26 26),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u23 Z1150 23),(R Z6280 u16 16),(R u23 Z1150 23),(R u23 Z1150 23)⟩,(R u60 (R u43 Z2250 43) 60),Z3823⟩,⟨⟨Z356,(R (R Z5267 u29 29) u127 127),Z356,Z356⟩,⟨Z1411,(R (R Z7056 u16 16) u88 88),Z1411,Z1411⟩,(R u113 Z2551 113),(R Z4104 u112 112)⟩,⟨⟨Z565,(R (R Z5456 u22 22) u29 29),Z565,Z565⟩,Z1779,(R u128 (R u120 Z2871 120) 128),(R Z4440 u26 26)⟩,⟨⟨Z926,(R (R Z5742 u29 29) u127 127),Z926,Z926⟩,Z2050,Z3462,(R Z4779 u112 112)⟩⟩,⟨⟨⟨Z181,(R (R Z5011 u29 29) u127 127),Z181,Z181⟩,⟨(R u23 Z1168 23),Z6384,(R u23 Z1168 23),(R u23 Z1168 23)⟩,(R u109 Z2317 109),Z3883⟩,⟨⟨Z394,(R (R Z5326 u22 22) u127 127),Z394,Z394⟩,⟨(R (R Z1462 u96 96) u124 124),(R (R Z7335 u16 16) u88 88),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,Z2628,Z4230⟩,⟨⟨Z615,(R Z5591 u26 26),Z615,Z615⟩,Z1850,(R u126 Z2979 126),(R Z4495 u112 112)⟩,⟨⟨(R Z985 u87 87),Z5972,(R Z985 u87 87),(R Z985 u87 87)⟩,Z2088,Z3561,(R Z4807 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4829 u26 26),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z991,Z6000,Z991,Z991⟩,(R u109 (R u107 Z2129 107) 109),Z3614⟩,⟨⟨Z187,Z5029,Z187,Z187⟩,⟨(R u32 Z1218 32),Z6412,(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u109 Z2326 109),Z3942⟩,⟨⟨(R Z404 u88 88),(R Z5345 u26 26),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R Z1513 u94 94),(R Z7343 u16 16),(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u60 Z2648 60),(R Z4236 u112 112)⟩,⟨⟨(R u45 Z631 45),(R (R Z5600 u26 26) u29 29),(R u45 Z631 45),(R u45 Z631 45)⟩,Z1861,Z2999,(R Z4528 u29 29)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4897 u112 112) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1009,Z6096,Z1009,Z1009⟩,(R u43 Z2214 43),Z3710⟩,⟨⟨Z289,Z5201,Z289,Z289⟩,⟨Z1335,Z6560,Z1335,Z1335⟩,(R u109 (R u107 Z2419 107) 109),(R Z4000 u26 26)⟩,⟨⟨Z495,(R (R Z5372 u29 29) u127 127),Z495,Z495⟩,⟨(R u23 Z1592 23),(R Z7504 u88 88),(R u23 Z1592 23),(R u23 Z1592 23)⟩,(R (R Z2755 u56 56) u62 62),Z4283⟩,⟨⟨Z758,(R (R Z5642 u26 26) u127 127),Z758,Z758⟩,(R u109 Z1930 109),(R u126 (R u109 Z3137 109) 126),Z4626⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4951 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1091 u87 87),Z6204,(R Z1091 u87 87),(R Z1091 u87 87)⟩,(R u107 Z2238 107),Z3773⟩,⟨⟨Z331,(R Z5240 u26 26),Z331,Z331⟩,⟨Z1381,(R Z6824 u88 88),Z1381,Z1381⟩,(R u113 Z2518 113),(R Z4061 u22 22)⟩,⟨⟨(R u43 Z530 43),(R (R Z5437 u22 22) u26 26),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7669 u88 88),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2787,(R Z4341 u22 22)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5697 u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2017,Z3359,(R Z4736 u22 22)⟩⟩,⟨⟨⟨Z159,(R (R Z4990 u26 26) u127 127),Z159,Z159⟩,⟨(R u23 Z1155 23),Z6312,(R u23 Z1155 23),(R u23 Z1155 23)⟩,(R u107 Z2277 107),Z3859⟩,⟨⟨(R Z374 u16 16),(R Z5298 u112 112),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1421,(R (R Z7176 u16 16) u88 88),Z1421,Z1421⟩,(R u113 Z2557 113),(R Z4194 u22 22)⟩,⟨⟨(R Z590 u16 16),(R (R Z5476 u22 22) u112 112),(R Z590 u16 16),(R Z590 u16 16)⟩,(R u43 Z1789 43),(R u120 (R Z2889 u88 88) 120),(R (R Z4450 u26 26) u112 112)⟩,⟨⟨Z933,(R (R Z5810 u112 112) u127 127),Z933,Z933⟩,Z2060,Z3488,Z4790⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4833 u26 26) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z996,Z6036,Z996,Z996⟩,Z2155,Z3618⟩,⟨⟨(R u65 Z225 65),Z5036,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1279 u26 26) u29 29),(R Z6462 u88 88),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,(R u45 Z2330 45),Z3975⟩,⟨⟨(R u1 Z414 1),(R Z5352 u29 29),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1517 u94 94),(R Z7355 u16 16),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u120 Z2666 120),(R Z4254 u22 22)⟩,⟨⟨(R u109 Z663 109),(R (R (R Z5607 u26 26) u29 29) u127 127),(R u109 Z663 109),(R u109 Z663 109)⟩,Z1876,(R u107 Z3041 107),(R (R Z4534 u29 29) u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4925,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1036 u88 88),Z6120,(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R u43 Z2224 43),Z3724⟩,⟨⟨(R Z299 u78 78),(R (R Z5209 u22 22) u26 26),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1342,Z6620,Z1342,Z1342⟩,(R (R Z2459 u16 16) u64 64),Z4025⟩,⟨⟨Z505,Z5391,Z505,Z505⟩,⟨(R (R (R Z1622 u87 87) u96 96) u127 127),Z7526,(R (R (R Z1622 u87 87) u96 96) u127 127),(R (R (R Z1622 u87 87) u96 96) u127 127)⟩,(R (R (R Z2760 u22 22) u56 56) u62 62),(R Z4293 u112 112)⟩,⟨⟨Z775,(R Z5657 u29 29),Z775,Z775⟩,Z1957,(R u109 Z3151 109),(R Z4648 u127 127)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4957 u22 22),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1131,(R Z6244 u16 16),Z1131,Z1131⟩,(R u43 Z2243 43),Z3799⟩,⟨⟨(R Z347 u87 87),Z5251,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1391,(R Z6905 u88 88),Z1391,Z1391⟩,(R u49 Z2525 49),Z4092⟩,⟨⟨(R u107 Z547 107),(R Z5445 u22 22),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1748,Z7748,Z1748,Z1748⟩,(R u23 Z2807 23),(R (R Z4350 u22 22) u112 112)⟩,⟨⟨(R Z906 u22 22),(R (R Z5724 u29 29) u127 127),(R Z906 u22 22),(R Z906 u22 22)⟩,Z2035,Z3432,Z4745⟩⟩,⟨⟨⟨Z163,(R Z4997 u112 112),Z163,Z163⟩,⟨(R u23 Z1159 23),Z6352,(R u23 Z1159 23),(R u23 Z1159 23)⟩,(R u45 Z2308 45),Z3864⟩,⟨⟨Z380,(R Z5315 u22 22),Z380,Z380⟩,⟨(R u60 (R u32 Z1432 32) 60),(R (R Z7295 u16 16) u88 88),(R u60 (R u32 Z1432 32) 60),(R u60 (R u32 Z1432 32) 60)⟩,(R u49 Z2579 49),(R Z4202 u26 26)⟩,⟨⟨Z604,(R (R Z5489 u22 22) u112 112),Z604,Z604⟩,(R u107 Z1819 107),(R u113 Z2934 113),(R (R Z4466 u26 26) u127 127)⟩,⟨⟨Z960,(R (R Z5831 u112 112) u127 127),Z960,Z960⟩,Z2076,Z3498,(R Z4798 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4844 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1000,(R Z6056 u88 88),Z1000,Z1000⟩,Z2178,Z3641⟩,⟨⟨(R u65 Z233 65),(R Z5046 u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1284,(R Z6472 u88 88),Z1284,Z1284⟩,(R u45 (R u14 Z2336 14) 45),Z3988⟩,⟨⟨Z455,Z5357,Z455,Z455⟩,⟨(R u32 Z1578 32),(R Z7373 u16 16),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2681,(R Z4262 u26 26)⟩,⟨⟨(R u30 (R u14 Z688 14) 30),(R Z5625 u26 26),(R u30 (R u14 Z688 14) 30),(R u30 (R u14 Z688 14) 30)⟩,Z1887,(R (R u60 Z3073 60) u64 64),(R (R Z4552 u29 29) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4936 u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1041 u88 88),Z6140,(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R u107 Z2229 107),Z3760⟩,⟨⟨(R u23 Z306 23),(R Z5215 u22 22),(R u23 Z306 23),(R u23 Z306 23)⟩,⟨Z1349,(R (R Z6767 u16 16) u88 88),Z1349,Z1349⟩,(R u113 Z2506 113),(R Z4031 u112 112)⟩,⟨⟨(R Z510 u78 78),(R Z5402 u127 127),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u32 (R u30 Z1627 30) 32),(R Z7648 u88 88),(R u32 (R u30 Z1627 30) 32),(R u32 (R u30 Z1627 30) 32)⟩,(R u126 (R u120 Z2771 120) 126),(R Z4310 u127 127)⟩,⟨⟨(R (R (R Z827 u78 78) u96 96) u112 112),(R Z5679 u127 127),(R (R (R Z827 u78 78) u96 96) u112 112),(R (R (R Z827 u78 78) u96 96) u112 112)⟩,Z1965,(R Z3232 u64 64),(R Z4672 u127 127)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4965 u22 22) u127 127),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1145 u88 88) u94 94),(R Z6268 u16 16),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,(R u43 Z2247 43),Z3813⟩,⟨⟨(R Z351 u87 87),(R Z5261 u29 29),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1408,(R Z6975 u88 88),Z1408,Z1408⟩,(R u49 Z2530 49),(R Z4101 u112 112)⟩,⟨⟨(R u107 Z556 107),(R (R Z5449 u22 22) u112 112),(R u107 Z556 107),(R u107 Z556 107)⟩,Z1770,(R u120 Z2867 120),(R Z4423 u26 26)⟩,⟨⟨Z922,(R (R Z5733 u29 29) u112 112),Z922,Z922⟩,Z2047,Z3452,(R Z4769 u22 22)⟩⟩,⟨⟨⟨Z175,(R Z5005 u29 29),Z175,Z175⟩,⟨(R u23 Z1164 23),Z6372,(R u23 Z1164 23),(R u23 Z1164 23)⟩,(R u109 Z2314 109),Z3880⟩,⟨⟨Z386,(R Z5320 u22 22),Z386,Z386⟩,⟨Z1447,(R Z7324 u16 16),Z1447,Z1447⟩,(R u113 Z2614 113),Z4220⟩,⟨⟨Z612,(R (R (R Z5502 u22 22) u112 112) u127 127),Z612,Z612⟩,Z1841,(R u60 Z2960 60),Z4488⟩,⟨⟨Z982,Z5956,Z982,Z982⟩,Z2082,Z3557,(R Z4804 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4858 u29 29) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1004,Z6076,Z1004,Z1004⟩,Z2204,Z3680⟩,⟨⟨(R u14 Z262 14),Z5196,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1293,(R Z6488 u88 88),Z1293,Z1293⟩,(R u45 (R u43 Z2383 43) 45),(R Z3992 u22 22)⟩,⟨⟨(R u14 Z472 14),(R Z5365 u29 29),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u32 Z1582 32),Z7445,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u113 Z2720 113),Z4267⟩,⟨⟨(R Z747 u16 16),(R Z5632 u26 26),(R Z747 u16 16),(R Z747 u16 16)⟩,(R u45 Z1892 45),(R (R u60 Z3078 60) u64 64),(R Z4603 u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4941 u29 29),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1078,Z6160,Z1078,Z1078⟩,(R u107 Z2234 107),Z3764⟩,⟨⟨(R u23 Z314 23),(R Z5235 u26 26),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R Z1356 u94 94),Z6801,(R Z1356 u94 94),(R Z1356 u94 94)⟩,(R u113 Z2512 113),Z4055⟩,⟨⟨(R u43 Z521 43),(R (R Z5431 u22 22) u26 26),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7663 u88 88),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u120 Z2776 120),(R (R Z4325 u22 22) u29 29)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5687,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1990,Z3324,(R (R Z4706 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4983 u26 26),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u23 Z1151 23),(R Z6284 u16 16),(R u23 Z1151 23),(R u23 Z1151 23)⟩,(R u43 Z2251 43),Z3830⟩,⟨⟨Z359,Z5286,Z359,Z359⟩,⟨Z1413,(R Z7064 u16 16),Z1413,Z1413⟩,(R u113 Z2552 113),(R Z4120 u127 127)⟩,⟨⟨Z579,(R (R Z5457 u22 22) u29 29),Z579,Z579⟩,Z1780,(R u128 (R u120 Z2874 120) 128),(R Z4441 u26 26)⟩,⟨⟨Z927,(R (R (R Z5746 u29 29) u112 112) u127 127),Z927,Z927⟩,Z2051,Z3463,(R Z4784 u22 22)⟩⟩,⟨⟨⟨Z182,Z5022,Z182,Z182⟩,⟨(R u23 Z1169 23),Z6388,(R u23 Z1169 23),(R u23 Z1169 23)⟩,(R u109 Z2320 109),Z3884⟩,⟨⟨Z397,(R Z5340 u26 26),Z397,Z397⟩,⟨(R (R Z1464 u96 96) u124 124),(R (R Z7336 u16 16) u88 88),(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,(R u60 Z2636 60),Z4232⟩,⟨⟨Z616,(R Z5592 u26 26),Z616,Z616⟩,Z1853,(R u126 Z2989 126),(R Z4496 u112 112)⟩,⟨⟨Z986,Z5976,Z986,Z986⟩,(R u120 Z2091 120),Z3572,(R (R Z4808 u22 22) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4830 u26 26),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z993,Z6016,Z993,Z993⟩,(R u109 (R u107 Z2139 107) 109),Z3615⟩,⟨⟨Z194,Z5030,Z194,Z194⟩,⟨Z1254,Z6440,Z1254,Z1254⟩,(R u109 Z2327 109),Z3946⟩,⟨⟨(R Z405 u88 88),(R Z5346 u26 26),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R Z1514 u94 94),(R Z7349 u16 16),(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R Z2651 u56 56),(R Z4250 u127 127)⟩,⟨⟨(R u109 Z657 109),(R (R Z5601 u26 26) u29 29),(R u109 Z657 109),(R u109 Z657 109)⟩,Z1862,(R u60 (R u43 Z3005 43) 60),(R Z4530 u29 29)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4921,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1019,(R Z6108 u16 16),Z1019,Z1019⟩,(R u43 Z2221 43),Z3716⟩,⟨⟨(R Z295 u78 78),Z5202,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1336,Z6608,Z1336,Z1336⟩,(R u109 (R u107 Z2421 107) 109),(R Z4005 u29 29)⟩,⟨⟨Z499,Z5383,Z499,Z499⟩,⟨Z1610,(R Z7506 u88 88),Z1610,Z1610⟩,(R (R (R Z2756 u22 22) u56 56) u62 62),Z4288⟩,⟨⟨Z772,(R (R (R Z5646 u26 26) u112 112) u127 127),Z772,Z772⟩,(R u109 Z1931 109),(R u126 (R u109 Z3139 109) 126),Z4628⟩⟩,⟨⟨⟨Z87,(R (R Z4953 u22 22) u26 26),Z87,Z87⟩,⟨(R Z1094 u87 87),Z6220,(R Z1094 u87 87),(R Z1094 u87 87)⟩,(R u107 Z2239 107),Z3774⟩,⟨⟨Z333,(R Z5241 u26 26),Z333,Z333⟩,⟨Z1382,Z6840,Z1382,Z1382⟩,(R u113 Z2521 113),(R Z4063 u22 22)⟩,⟨⟨(R u43 Z531 43),(R (R (R Z5438 u22 22) u26 26) u112 112),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1731,Z7741,Z1731,Z1731⟩,(R u23 Z2802 23),(R Z4343 u22 22)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5701 u112 112) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2018,Z3392,(R Z4738 u26 26)⟩⟩,⟨⟨⟨Z160,Z4993,Z160,Z160⟩,⟨(R u23 Z1156 23),Z6320,(R u23 Z1156 23),(R u23 Z1156 23)⟩,(R u45 Z2300 45),Z3860⟩,⟨⟨(R Z377 u16 16),(R Z5302 u127 127),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u60 Z1422 60),(R Z7182 u16 16),(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R u113 Z2558 113),(R Z4195 u22 22)⟩,⟨⟨(R Z591 u16 16),(R (R Z5483 u22 22) u112 112),(R Z591 u16 16),(R Z591 u16 16)⟩,Z1807,(R u49 Z2902 49),(R (R Z4451 u26 26) u112 112)⟩,⟨⟨Z936,Z5817,Z936,Z936⟩,Z2062,Z3491,Z4792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4837 u26 26) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z997,(R Z6040 u16 16),Z997,Z997⟩,Z2175,Z3619⟩,⟨⟨(R u65 Z226 65),(R Z5037 u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1280 u29 29),(R Z6464 u88 88),(R Z1280 u29 29),(R Z1280 u29 29)⟩,(R u45 Z2331 45),Z3985⟩,⟨⟨(R u1 Z420 1),Z5354,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1518,(R Z7356 u16 16),Z1518,Z1518⟩,(R u120 Z2667 120),(R Z4255 u22 22)⟩,⟨⟨(R u109 Z664 109),(R Z5618 u26 26),(R u109 Z664 109),(R u109 Z664 109)⟩,Z1879,(R u107 Z3045 107),(R (R Z4535 u29 29) u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4926 u29 29),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1037 u88 88),(R Z6124 u88 88),(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R u43 Z2225 43),Z3756⟩,⟨⟨Z300,(R Z5210 u22 22),Z300,Z300⟩,⟨Z1343,Z6640,Z1343,Z1343⟩,(R (R Z2460 u16 16) u64 64),Z4027⟩,⟨⟨(R Z506 u78 78),(R Z5392 u112 112),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R (R Z1623 u87 87) u96 96) u127 127),(R Z7568 u88 88),(R (R (R Z1623 u87 87) u96 96) u127 127),(R (R (R Z1623 u87 87) u96 96) u127 127)⟩,(R u126 (R u120 Z2762 120) 126),(R Z4294 u112 112)⟩,⟨⟨Z776,(R (R Z5658 u29 29) u112 112),Z776,Z776⟩,Z1959,(R u128 (R u126 Z3195 126) 128),Z4652⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4959 u22 22),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1140,(R (R Z6248 u16 16) u88 88),Z1140,Z1140⟩,(R u43 Z2244 43),Z3800⟩,⟨⟨Z348,Z5252,Z348,Z348⟩,⟨Z1397,(R (R Z6920 u16 16) u88 88),Z1397,Z1397⟩,(R u49 Z2526 49),Z4093⟩,⟨⟨(R u107 Z548 107),(R Z5446 u22 22),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1754,Z7749,Z1754,Z1754⟩,(R u120 Z2816 120),(R (R Z4351 u22 22) u112 112)⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R Z5726 u29 29),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,Z2043,Z3433,(R Z4746 u112 112)⟩⟩,⟨⟨⟨Z164,(R Z5001 u127 127),Z164,Z164⟩,⟨(R u23 Z1160 23),(R Z6356 u88 88),(R u23 Z1160 23),(R u23 Z1160 23)⟩,(R u45 Z2309 45),Z3866⟩,⟨⟨Z381,(R (R Z5316 u22 22) u29 29),Z381,Z381⟩,⟨(R u60 Z1433 60),(R (R Z7308 u16 16) u88 88),(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R u113 Z2602 113),(R Z4203 u26 26)⟩,⟨⟨Z606,(R (R Z5493 u22 22) u127 127),Z606,Z606⟩,(R u107 Z1827 107),Z2942,(R (R Z4467 u26 26) u127 127)⟩,⟨⟨Z970,(R Z5838 u112 112),Z970,Z970⟩,(R u120 Z2078 120),Z3500,(R (R Z4800 u22 22) u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4848 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1001,Z6064,Z1001,Z1001⟩,Z2201,Z3649⟩,⟨⟨(R u65 Z239 65),(R (R Z5050 u112 112) u127 127),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1286,(R Z6476 u88 88),Z1286,Z1286⟩,(R u45 (R u14 Z2338 14) 45),(R Z3989 u22 22)⟩,⟨⟨Z459,(R Z5358 u112 112),Z459,Z459⟩,⟨(R u32 Z1579 32),(R Z7377 u16 16),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u49 Z2682 49),(R Z4263 u26 26)⟩,⟨⟨(R (R u14 Z693 14) u16 16),(R Z5626 u26 26),(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,Z1888,(R (R u60 Z3074 60) u64 64),Z4592⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4937 u22 22),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1042,Z6144,Z1042,Z1042⟩,(R u107 Z2230 107),Z3761⟩,⟨⟨(R u23 Z308 23),(R Z5216 u22 22),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1353,(R Z6769 u16 16),Z1353,Z1353⟩,(R u113 Z2507 113),(R Z4032 u112 112)⟩,⟨⟨(R Z511 u78 78),(R Z5403 u112 112),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u32 (R u30 Z1636 30) 32),(R Z7660 u88 88),(R u32 (R u30 Z1636 30) 32),(R u32 (R u30 Z1636 30) 32)⟩,(R u120 Z2772 120),(R Z4312 u127 127)⟩,⟨⟨(R (R Z828 u96 96) u112 112),Z5681,(R (R Z828 u96 96) u112 112),(R (R Z828 u96 96) u112 112)⟩,Z1967,(R Z3234 u64 64),(R Z4674 u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4979 u26 26),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1147 u88 88) u94 94),(R Z6272 u16 16),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,(R u60 (R u43 Z2248 43) 60),Z3814⟩,⟨⟨(R Z352 u87 87),(R Z5262 u29 29),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1409,(R Z6978 u88 88),Z1409,Z1409⟩,(R u49 Z2531 49),(R Z4102 u112 112)⟩,⟨⟨(R u107 Z557 107),(R (R Z5453 u22 22) u127 127),(R u107 Z557 107),(R u107 Z557 107)⟩,Z1772,(R u128 (R u120 Z2868 120) 128),(R (R Z4425 u26 26) u29 29)⟩,⟨⟨Z923,(R (R Z5737 u29 29) u127 127),Z923,Z923⟩,Z2048,Z3454,(R Z4771 u26 26)⟩⟩,⟨⟨⟨Z176,(R Z5006 u29 29),Z176,Z176⟩,⟨(R u23 Z1166 23),Z6376,(R u23 Z1166 23),(R u23 Z1166 23)⟩,(R u109 Z2315 109),Z3881⟩,⟨⟨Z388,(R Z5321 u22 22),Z388,Z388⟩,⟨Z1453,(R (R Z7332 u16 16) u88 88),Z1453,Z1453⟩,(R u113 Z2616 113),Z4224⟩,⟨⟨Z613,(R (R Z5587 u26 26) u29 29),Z613,Z613⟩,Z1847,(R (R Z2971 u26 26) u62 62),(R Z4493 u112 112)⟩,⟨⟨(R Z983 u87 87),Z5960,(R Z983 u87 87),(R Z983 u87 87)⟩,(R u120 Z2085 120),Z3559,(R Z4805 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4882 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1006,Z6080,Z1006,Z1006⟩,Z2206,Z3684⟩,⟨⟨Z276,(R Z5197 u29 29),Z276,Z276⟩,⟨Z1304,Z6538,Z1304,Z1304⟩,(R u45 (R u43 Z2393 43) 45),(R Z3997 u26 26)⟩,⟨⟨(R u14 Z477 14),(R Z5366 u29 29),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u23 Z1589 23),Z7450,(R u23 Z1589 23),(R u23 Z1589 23)⟩,(R u113 Z2725 113),(R Z4269 u29 29)⟩,⟨⟨(R Z748 u16 16),(R (R Z5633 u26 26) u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,(R u109 Z1918 109),Z3105,(R Z4604 u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4943,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1088,(R Z6172 u16 16),Z1088,Z1088⟩,(R u107 Z2235 107),Z3765⟩,⟨⟨(R u23 Z320 23),(R (R Z5236 u26 26) u29 29),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R Z1358 u94 94),(R Z6819 u88 88),(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R u113 Z2513 113),Z4056⟩,⟨⟨(R u43 Z522 43),(R (R (R Z5432 u22 22) u26 26) u29 29),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z7664 u88 88),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u126 Z2777 126),(R (R Z4326 u22 22) u29 29)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5688 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1992,Z3325,(R (R Z4708 u112 112) u127 127)⟩⟩,⟨⟨⟨Z139,(R Z4984 u26 26),Z139,Z139⟩,⟨(R u23 Z1152 23),Z6296,(R u23 Z1152 23),(R u23 Z1152 23)⟩,(R u60 (R u43 Z2252 43) 60),Z3847⟩,⟨⟨Z360,(R Z5291 u127 127),Z360,Z360⟩,⟨(R u32 Z1418 32),Z7097,(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u113 Z2554 113),Z4190⟩,⟨⟨(R Z586 u16 16),(R (R Z5458 u22 22) u29 29),(R Z586 u16 16),(R Z586 u16 16)⟩,Z1781,(R u128 (R u120 Z2877 120) 128),(R Z4443 u26 26)⟩,⟨⟨Z928,(R Z5795 u127 127),Z928,Z928⟩,Z2053,Z3464,(R Z4786 u26 26)⟩⟩,⟨⟨⟨Z184,Z5023,Z184,Z184⟩,⟨(R u23 Z1170 23),Z6392,(R u23 Z1170 23),(R u23 Z1170 23)⟩,(R u109 Z2321 109),Z3885⟩,⟨⟨(R Z400 u88 88),(R (R Z5341 u26 26) u29 29),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R Z1465 u96 96) u124 124),(R (R Z7337 u16 16) u88 88),(R (R Z1465 u96 96) u124 124),(R (R Z1465 u96 96) u124 124)⟩,(R u60 Z2637 60),(R Z4233 u112 112)⟩,⟨⟨Z617,(R (R Z5593 u26 26) u112 112),Z617,Z617⟩,Z1856,(R u126 Z2990 126),(R Z4512 u127 127)⟩,⟨⟨(R Z988 u87 87),Z5980,(R Z988 u87 87),(R Z988 u87 87)⟩,(R u120 Z2094 120),Z3575,(R (R Z4812 u22 22) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4831 u26 26),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z994,Z6020,Z994,Z994⟩,(R u109 (R u107 Z2140 107) 109),Z3616⟩,⟨⟨(R u1 Z195 1),(R Z5031 u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1275 u26 26) u29 29),(R Z6452 u88 88),(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,(R u109 Z2328 109),(R Z3970 u127 127)⟩,⟨⟨Z406,(R (R Z5347 u26 26) u112 112),Z406,Z406⟩,⟨(R Z1515 u94 94),(R Z7351 u16 16),(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u120 Z2660 120),(R Z4252 u127 127)⟩,⟨⟨(R u109 Z659 109),(R (R Z5602 u26 26) u29 29),(R u109 Z659 109),(R u109 Z659 109)⟩,Z1863,(R u60 (R u43 Z3009 43) 60),(R Z4532 u29 29)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4922 u22 22),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1025,Z6112,Z1025,Z1025⟩,(R u43 Z2222 43),Z3719⟩,⟨⟨(R Z297 u78 78),(R Z5203 u112 112),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1337,Z6612,Z1337,Z1337⟩,(R Z2457 u16 16),(R Z4007 u29 29)⟩,⟨⟨Z500,(R Z5385 u112 112),Z500,Z500⟩,⟨(R (R (R Z1620 u87 87) u96 96) u127 127),(R Z7507 u88 88),(R (R (R Z1620 u87 87) u96 96) u127 127),(R (R (R Z1620 u87 87) u96 96) u127 127)⟩,(R (R Z2757 u22 22) u56 56),Z4289⟩,⟨⟨Z773,(R Z5654 u29 29),Z773,Z773⟩,Z1943,(R u126 (R u109 Z3141 109) 126),(R Z4632 u112 112)⟩⟩,⟨⟨⟨Z88,(R Z4954 u22 22),Z88,Z88⟩,⟨Z1127,(R Z6236 u16 16),Z1127,Z1127⟩,(R u107 Z2240 107),Z3794⟩,⟨⟨Z335,(R (R Z5242 u26 26) u112 112),Z335,Z335⟩,⟨Z1383,Z6841,Z1383,Z1383⟩,(R u49 Z2523 49),(R Z4077 u29 29)⟩,⟨⟨(R u107 Z542 107),(R (R (R Z5442 u22 22) u26 26) u127 127),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1742,Z7742,Z1742,Z1742⟩,(R u23 Z2803 23),(R Z4344 u22 22)⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R Z5719 u29 29),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,Z2020,Z3395,Z4739⟩⟩,⟨⟨⟨Z161,Z4995,Z161,Z161⟩,⟨(R u23 Z1157 23),Z6332,(R u23 Z1157 23),(R u23 Z1157 23)⟩,(R u45 Z2301 45),Z3861⟩,⟨⟨(R Z378 u16 16),(R (R Z5306 u112 112) u127 127),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u60 Z1423 60),(R Z7184 u16 16),(R u60 Z1423 60),(R u60 Z1423 60)⟩,Z2575,(R Z4196 u22 22)⟩,⟨⟨Z602,(R (R Z5487 u22 22) u127 127),Z602,Z602⟩,(R u107 Z1815 107),(R u49 Z2911 49),(R (R Z4452 u26 26) u112 112)⟩,⟨⟨(R u23 Z941 23),(R Z5823 u112 112),(R u23 Z941 23),(R u23 Z941 23)⟩,Z2064,Z3495,Z4793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4838 u29 29),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z998,Z6044,Z998,Z998⟩,Z2176,Z3620⟩,⟨⟨(R u65 Z231 65),(R Z5041 u127 127),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1281,(R Z6466 u88 88),Z1281,Z1281⟩,(R u45 (R u14 Z2333 14) 45),Z3986⟩,⟨⟨(R u65 Z437 65),Z5355,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1572,(R Z7358 u16 16),Z1572,Z1572⟩,(R u120 Z2673 120),(R Z4256 u22 22)⟩,⟨⟨(R Z665 u78 78),(R (R Z5620 u26 26) u112 112),(R Z665 u78 78),(R Z665 u78 78)⟩,Z1885,(R (R Z3047 u124 124) u127 127),(R (R Z4536 u29 29) u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4931,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1038 u88 88),Z6128,(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u107 Z2227 107),Z3758⟩,⟨⟨Z302,(R (R Z5211 u22 22) u29 29),Z302,Z302⟩,⟨Z1347,Z6676,Z1347,Z1347⟩,(R u49 Z2499 49),(R Z4029 u112 112)⟩,⟨⟨(R Z507 u78 78),(R Z5396 u127 127),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1624 u87 87) u127 127),(R Z7644 u88 88),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,(R u120 Z2763 120),(R Z4295 u112 112)⟩,⟨⟨Z808,(R (R Z5662 u29 29) u127 127),Z808,Z808⟩,Z1962,(R u128 (R u126 Z3196 126) 128),(R Z4655 u112 112)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4960 u22 22),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z6256 u16 16),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,(R u60 (R u43 Z2245 43) 60),Z3810⟩,⟨⟨(R Z349 u87 87),(R Z5253 u112 112),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1404,(R Z6926 u16 16),Z1404,Z1404⟩,(R u49 Z2528 49),Z4095⟩,⟨⟨(R u107 Z551 107),(R Z5447 u22 22),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1755,Z7750,Z1755,Z1755⟩,(R u120 Z2819 120),(R (R Z4352 u22 22) u112 112)⟩,⟨⟨Z920,(R (R Z5731 u29 29) u127 127),Z920,Z920⟩,Z2044,Z3434,(R Z4750 u127 127)⟩⟩,⟨⟨⟨Z172,(R Z5003 u29 29),Z172,Z172⟩,⟨(R u23 Z1161 23),Z6360,(R u23 Z1161 23),(R u23 Z1161 23)⟩,(R u45 Z2311 45),Z3868⟩,⟨⟨Z383,(R Z5318 u22 22),Z383,Z383⟩,⟨Z1441,(R Z7310 u16 16),Z1441,Z1441⟩,(R u113 Z2603 113),(R Z4204 u26 26)⟩,⟨⟨Z608,(R (R Z5494 u22 22) u112 112),Z608,Z608⟩,(R u107 Z1828 107),Z2946,(R (R Z4468 u26 26) u127 127)⟩,⟨⟨Z971,(R (R Z5846 u112 112) u127 127),Z971,Z971⟩,Z2079,Z3536,(R Z4801 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4853 u29 29),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1002,Z6070,Z1002,Z1002⟩,Z2202,Z3654⟩,⟨⟨Z247,(R Z5193 u22 22),Z247,Z247⟩,⟨Z1287,(R Z6480 u88 88),Z1287,Z1287⟩,(R u126 (R u109 Z2361 109) 126),(R Z3990 u22 22)⟩,⟨⟨(R u14 Z466 14),(R Z5362 u127 127),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u32 (R u23 Z1580 23) 32),Z7403,(R u32 (R u23 Z1580 23) 32),(R u32 (R u23 Z1580 23) 32)⟩,(R u113 Z2708 113),(R Z4264 u26 26)⟩,⟨⟨Z724,(R (R Z5627 u26 26) u112 112),Z724,Z724⟩,Z1889,(R (R u60 Z3075 60) u64 64),Z4596⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4939 u26 26),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1076,Z6148,Z1076,Z1076⟩,(R u107 Z2232 107),Z3762⟩,⟨⟨Z309,(R (R Z5217 u22 22) u112 112),Z309,Z309⟩,⟨(R Z1354 u94 94),(R Z6794 u88 88),(R Z1354 u94 94),(R Z1354 u94 94)⟩,(R u113 Z2509 113),(R Z4048 u127 127)⟩,⟨⟨Z512,(R Z5407 u127 127),Z512,Z512⟩,⟨(R (R u32 (R Z1650 u16 16) 32) u64 64),(R Z7661 u88 88),(R (R u32 (R Z1650 u16 16) 32) u64 64),(R (R u32 (R Z1650 u16 16) 32) u64 64)⟩,(R u126 (R u120 Z2774 120) 126),(R Z4321 u22 22)⟩,⟨⟨(R (R (R Z829 u78 78) u96 96) u112 112),(R Z5682 u112 112),(R (R (R Z829 u78 78) u96 96) u112 112),(R (R (R Z829 u78 78) u96 96) u112 112)⟩,Z1968,(R Z3235 u64 64),(R Z4676 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4980 u26 26) u29 29),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u23 Z1149 23),(R Z6276 u16 16),(R u23 Z1149 23),(R u23 Z1149 23)⟩,(R u43 Z2249 43),Z3817⟩,⟨⟨Z353,(R (R Z5263 u29 29) u112 112),Z353,Z353⟩,⟨Z1410,Z6994,Z1410,Z1410⟩,(R u49 Z2532 49),(R Z4103 u112 112)⟩,⟨⟨(R u107 Z558 107),(R (R Z5455 u22 22) u29 29),(R u107 Z558 107),(R u107 Z558 107)⟩,Z1778,(R u120 Z2869 120),(R (R Z4427 u26 26) u29 29)⟩,⟨⟨Z924,(R (R Z5738 u29 29) u112 112),Z924,Z924⟩,Z2049,Z3460,Z4778⟩⟩,⟨⟨⟨Z178,(R (R Z5007 u29 29) u112 112),Z178,Z178⟩,⟨(R u23 Z1167 23),Z6380,(R u23 Z1167 23),(R u23 Z1167 23)⟩,(R u109 Z2316 109),Z3882⟩,⟨⟨Z390,(R (R Z5322 u22 22) u112 112),Z390,Z390⟩,⟨(R (R Z1461 u96 96) u124 124),(R (R Z7333 u16 16) u88 88),(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,(R u113 Z2617 113),Z4228⟩,⟨⟨Z614,(R Z5590 u26 26),Z614,Z614⟩,Z1849,(R u126 Z2978 126),(R Z4494 u112 112)⟩,⟨⟨(R Z984 u87 87),(R Z5968 u16 16),(R Z984 u87 87),(R Z984 u87 87)⟩,(R u120 Z2087 120),Z3560,(R Z4806 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4889 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1007,Z6084,Z1007,Z1007⟩,(R u43 Z2212 43),Z3707⟩,⟨⟨Z285,Z5199,Z285,Z285⟩,⟨Z1305,Z6540,Z1305,Z1305⟩,(R u45 (R u43 Z2394 43) 45),(R Z3998 u26 26)⟩,⟨⟨Z488,(R Z5367 u29 29),Z488,Z488⟩,⟨(R u23 Z1590 23),(R Z7489 u88 88),(R u23 Z1590 23),(R u23 Z1590 23)⟩,(R u113 Z2726 113),(R Z4271 u29 29)⟩,⟨⟨(R Z749 u16 16),(R (R Z5637 u26 26) u127 127),(R Z749 u16 16),(R Z749 u16 16)⟩,(R u109 Z1924 109),(R u45 Z3117 45),(R Z4620 u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4945,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1089 u87 87),Z6180,(R Z1089 u87 87),(R Z1089 u87 87)⟩,(R u107 Z2236 107),Z3767⟩,⟨⟨Z328,(R Z5238 u26 26),Z328,Z328⟩,⟨(R Z1359 u94 94),(R Z6821 u88 88),(R Z1359 u94 94),(R Z1359 u94 94)⟩,(R u113 Z2515 113),Z4057⟩,⟨⟨(R u43 Z525 43),(R (R Z5435 u22 22) u26 26),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7667 u88 88),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u126 Z2778 126),(R (R Z4327 u22 22) u29 29)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5692 u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1993,Z3328,Z4734⟩⟩,⟨⟨⟨Z141,(R Z4985 u26 26),Z141,Z141⟩,⟨(R u23 Z1153 23),Z6300,(R u23 Z1153 23),(R u23 Z1153 23)⟩,(R u107 Z2270 107),Z3854⟩,⟨⟨Z365,Z5292,Z365,Z365⟩,⟨(R u32 Z1419 32),Z7101,(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u113 Z2555 113),Z4192⟩,⟨⟨(R Z588 u16 16),(R (R (R Z5459 u22 22) u29 29) u112 112),(R Z588 u16 16),(R Z588 u16 16)⟩,Z1782,(R u128 (R u120 Z2880 120) 128),(R Z4444 u26 26)⟩,⟨⟨Z931,(R Z5802 u112 112),Z931,Z931⟩,Z2054,Z3465,Z4787⟩⟩,⟨⟨⟨Z185,(R Z5024 u112 112),Z185,Z185⟩,⟨(R u32 (R u23 Z1206 23) 32),Z6396,(R u32 (R u23 Z1206 23) 32),(R u32 (R u23 Z1206 23) 32)⟩,(R u109 Z2322 109),Z3886⟩,⟨⟨(R Z402 u88 88),(R Z5343 u26 26),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1503,(R (R Z7338 u16 16) u88 88),Z1503,Z1503⟩,(R u60 Z2642 60),(R Z4234 u112 112)⟩,⟨⟨Z618,(R (R Z5597 u26 26) u127 127),Z618,Z618⟩,Z1858,(R u126 Z2991 126),(R Z4517 u29 29)⟩,⟨⟨Z989,(R Z5984 u88 88),Z989,Z989⟩,(R Z2097 u112 112),Z3578,(R Z4826 u26 26)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19449 ok19449)
