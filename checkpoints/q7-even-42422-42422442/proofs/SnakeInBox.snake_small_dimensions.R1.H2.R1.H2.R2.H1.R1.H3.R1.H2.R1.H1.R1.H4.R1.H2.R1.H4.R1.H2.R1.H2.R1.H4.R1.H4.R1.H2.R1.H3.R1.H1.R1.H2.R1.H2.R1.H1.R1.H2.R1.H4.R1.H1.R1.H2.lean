import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s30443 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375433) (lf 1153052358302613552) (lf 57349)) (node (lf 22542605918217) (lf 9371900831738748370960) (lf 22542605918217) (lf 22542605918217)) (node (lf 141300197695665) (lf 9372026963314640552008) (lf 141300197695665) (lf 141300197695665)) (node (lf 7449944167) (lf 1153049057485979662) (lf 7449944167) (lf 7449944167))) (node (node (lf 92919001325703) (lf 3539325) (lf 1153051260133146692) (lf 92919001325703)) (node (lf 130304007577771) (lf 8855446045267516456984) (lf 130304007577771) (lf 130304007577771)) (node (lf 15906513099) (lf 9126903816) (lf 15906513099) (lf 15906513099)) (node (lf 110620845065368920025317422) (lf 104465013653546) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 44533509398537) (lf 878301994438541356) (lf 44533509398537) (lf 44533509398537)) (node (lf 1080969475564863632) (lf 819747494782418984) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1728659) (lf 9932275724) (lf 1728659) (lf 1728659)) (node (lf 17114783987) (lf 6789167521225479897124) (lf 17114783987) (lf 17114783987))) (node (node (lf 972878684850667656) (lf 6346364587667236257808) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 106115288719529) (lf 1080963973643681838) (lf 106115288719529) (lf 106115288719529)) (node (lf 1728667) (lf 936853181466918924) (lf 1728667) (lf 1728667)) (node (lf 3457297) (lf 140753864278054) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1335443) (lf 3490133) (lf 1099008063396741170) (lf 1335443)) (node (lf 57728185999369) (lf 756688303369289752) (lf 57728185999369) (lf 57728185999369)) (node (lf 13490495621) (lf 140751649488910) (lf 13490495621) (lf 13490495621)) (node (lf 7584161865) (lf 1098968478964285460) (lf 7584161865) (lf 7584161865))) (node (node (lf 7379454317793767399556) (lf 878307490117713936) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 61026184060971) (lf 7822194193255813709854) (lf 61026184060971) (lf 61026184060971)) (node (lf 114912858267791) (lf 107761266884616) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129856913457) (lf 101167015591986) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12013756563) (lf 116561319460910) (lf 12013756563) (lf 12013756563)) (node (lf 3422855189) (lf 7822320299542938452008) (lf 3422855189) (lf 3422855189)) (node (lf 778263) (lf 15570108428) (lf 778263) (lf 778263)) (node (lf 3113052) (lf 8707664933691781955620) (lf 3113052) (lf 3113052))) (node (node (lf 1540244) (lf 7600770206279531741200) (lf 1540244) (lf 1540244)) (node (lf 1564735) (lf 1008922871206674478) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 96766553096206) (lf 1843297) (lf 1843297)) (node (lf 3195173) (lf 1153022671085568042) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074183301) (lf 3211625) (lf 8707908139066776682552) (lf 11074183301)) (node (lf 128104984289417) (lf 819738698689396760) (lf 128104984289417) (lf 128104984289417)) (node (lf 44535120437257) (lf 1062972118612672548) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449976939) (lf 1098979474080727060) (lf 7449976939) (lf 7449976939))) (node (node (lf 1206988890263601156) (lf 1008895936929988632) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 35737416622125) (lf 8855256897381701435422) (lf 35737416622125) (lf 35737416622125)) (node (lf 62128917192777) (lf 846770197561163784) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507191877809) (lf 12752224318) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2080579607) (lf 927848738507571264) (lf 2080579607) (lf 2080579607)) (node (lf 105015777091735) (lf 7084369473998944649260) (lf 105015777091735) (lf 105015777091735)) (node (lf 2023623) (lf 1044926379994693644) (lf 2023623) (lf 2023623)) (node (lf 9445881521099733975230) (lf 1153025969217847332) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 417827) (lf 7379472327789397770256) (lf 417827) (lf 417827)) (node (lf 8523341855) (lf 7822347328837284118582) (lf 8523341855) (lf 8523341855)) (node (lf 1892581) (lf 846767998940528654) (lf 1892581) (lf 1892581)) (node (lf 3178801) (lf 1153049059365027882) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1122313) (lf 3252619) (lf 1044942878306795588) (lf 1122313)) (node (lf 128654337392778) (lf 7600923333064909127704) (lf 128654337392778) (lf 128654337392778)) (node (lf 128106595131529) (lf 1062972119954849848) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584194661) (lf 127554355527716) (lf 7584194661) (lf 7584194661))) (node (node (lf 711647915559436422) (lf 1080953531370700830) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 91880723694654925561987088) (lf 9371873817837565493278) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 15101206729) (lf 1153025967338799112) (lf 15101206729) (lf 15101206729)) (node (lf 16443662515) (lf 16376266832) (lf 16443662515) (lf 16443662515))) (node (node (lf 10330428896601853558792) (lf 1144024269602144328) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362543159) (lf 8855337969871575646252) (lf 4362543159) (lf 4362543159)) (node (lf 14564368585) (lf 1044931877552914444) (lf 14564368585) (lf 14564368585)) (node (lf 3252619) (lf 1098976176753754150) (lf 3252619) (lf 3252619))) (node (node (lf 88858040197222780681601030) (lf 8264961079325340647440) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 35738356228145) (lf 8265069192104676802624) (lf 35738356228145) (lf 35738356228145)) (node (lf 7315726437) (lf 855787292823371790) (lf 7315726437) (lf 7315726437)) (node (lf 3473723) (lf 1153022671488221232) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1106053) (lf 3490121) (lf 8707691962986127622194) (lf 1106053)) (node (lf 57727649128487) (lf 6198817661073102192664) (lf 57727649128487) (lf 57727649128487)) (node (lf 1153027620231119024) (lf 8855446078252865290324) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16577798375) (lf 90169885884436) (lf 16577798375) (lf 16577798375))) (node (node (lf 92918464454789) (lf 3441023) (lf 1153052360450097232) (lf 92918464454789)) (node (lf 103915728511141) (lf 756691601904173086) (lf 103915728511141) (lf 103915728511141)) (node (lf 13960298692) (lf 78074452492296) (lf 13960298692) (lf 13960298692)) (node (lf 140203773452495) (lf 130853293113386) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 114910844559503) (lf 878307491996762156) (lf 114910844559503) (lf 114910844559503)) (node (lf 450611) (lf 1144006672784932904) (lf 450611) (lf 450611)) (node (lf 119311307415701) (lf 1062930883167813644) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577781943) (lf 8781415881189735350308) (lf 16577781943) (lf 16577781943))) (node (node (lf 2080595979) (lf 7379382255796850196496) (lf 2080595979) (lf 2080595979)) (node (lf 105565532897448) (lf 954868679756480558) (lf 105565532897448) (lf 105565532897448)) (node (lf 1126021966727823514) (lf 1062963868517138444) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3375385) (lf 8707655929791062081578) (lf 3375385) (lf 3375385)))) (node (node (node (lf 872488965) (lf 3490139) (lf 855787295641944120) (lf 872488965)) (node (lf 128104447402149) (lf 8264898033328603856920) (lf 128104447402149) (lf 128104447402149)) (node (lf 8412670170696942895236) (lf 14966620196) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132506789404873) (lf 8707628896098669903892) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 2885804043) (lf 1144003925214478352) (lf 2885804043) (lf 2885804043)) (node (lf 61026184060943) (lf 819741997224280094) (lf 61026184060943) (lf 61026184060943)) (node (lf 8781650092566125297862) (lf 130851011411976) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129722499121) (lf 129754318340146) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5704458261) (lf 139648916504622) (lf 5704458261) (lf 5704458261)) (node (lf 169328146415636) (lf 8265096200508301541416) (lf 169328146415636) (lf 169328146415636)) (node (lf 103367511432038938879508502) (lf 2097164) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2089087) (lf 8560118002699601379364) (lf 2089087) (lf 2089087))) (node (node (lf 10551960982613777399822) (lf 9371657637358869921808) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8523358271) (lf 1144037459110920238) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401457348688) (lf 114358739402766) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3162407) (lf 1044938479052324906) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1006706695) (lf 3195245) (lf 1099008063799394360) (lf 1006706695)) (node (lf 8560081976655523119240) (lf 954846689523777560) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 99135754527527676485877828) (lf 140752454991910) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040960235) (lf 1153025968144105492) (lf 16040960235) (lf 16040960235))) (node (node (lf 43432789811215) (lf 1144021517937393688) (lf 43432789811215) (lf 43432789811215)) (node (lf 26941189333009) (lf 7822284265248361283614) (lf 26941189333009) (lf 26941189333009)) (node (lf 12396716473473078771728) (lf 8560081958509419560968) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 141303419347153) (lf 15839232108) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10671562903) (lf 1008911880586788928) (lf 10671562903) (lf 10671562903)) (node (lf 105015642841255) (lf 8264961094718503436332) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777753) (lf 828755793682972684) (lf 1777753) (lf 1777753)) (node (lf 141304358904033) (lf 1099005863433928740) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 1466531) (lf 9371720687753653223440) (lf 1466531) (lf 1466531)) (node (lf 69823216607263) (lf 8265096208204882935862) (lf 69823216607263) (lf 69823216607263)) (node (lf 1876131) (lf 7674611224670521081870) (lf 1876131) (lf 1876131)) (node (lf 3391797) (lf 140753864310826) (lf 3391797) (lf 3391797)))) (node (node (node (lf 22541666230281) (lf 3449251) (lf 1062963873886077008) (lf 22541666230281)) (node (lf 59926672416811) (lf 9371810764144247308312) (lf 59926672416811) (lf 59926672416811)) (node (lf 7969930299079227113608) (lf 140751649833016) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906726061) (lf 93469628776486) (lf 15906726061) (lf 15906726061))) (node (node (lf 927828394321764486) (lf 774711505823563816) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 106114751766697) (lf 8855446048566051340318) (lf 106114751766697) (lf 106114751766697)) (node (lf 15101206673) (lf 1153049057083326472) (lf 15101206673) (lf 15101206673)) (node (lf 134706416615636) (lf 16376463464) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10330573028832560988168) (lf 1144027568137027662) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35737953558553) (lf 9371873825534146887724) (lf 35737953558553) (lf 35737953558553)) (node (lf 14564270233) (lf 1062947375842476044) (lf 14564270233) (lf 14564270233)) (node (lf 3514795) (lf 1098979475288686630) (lf 3514795) (lf 3514795))) (node (node (lf 100616656707719) (lf 7600923328666862616592) (lf 100616656707719) (lf 100616656707719)) (node (lf 175926223028272) (lf 8855392024062220468288) (lf 175926223028272) (lf 175926223028272)) (node (lf 7315693605) (lf 1062952875682791438) (lf 7315693605) (lf 7315693605)) (node (lf 3375425) (lf 1044938479454978096) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597573) (lf 3457359) (lf 1062952878098710578) (lf 1597573)) (node (lf 31339370061861) (lf 7084261376612771282968) (lf 31339370061861) (lf 31339370061861)) (node (lf 1630403) (lf 140751649439752) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 12617678868) (lf 16040911015) (lf 16040911015))) (node (node (lf 110511187435657) (lf 878285499884830736) (lf 1153051262549065832) (lf 110511187435657)) (node (lf 846773498580123812) (lf 7600815249972386922526) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1695823) (lf 1153002877594271752) (lf 1695823) (lf 1695823)) (node (lf 1144046262788374734) (lf 12617908272) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 114361021636750) (lf 100066497314862) (lf 114361021636750) (lf 114361021636750)) (node (lf 7717937171) (lf 8264961092519480180776) (lf 7717937171) (lf 7717937171)) (node (lf 972894631594852500) (lf 11140382732) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 206716105588792) (lf 6789194542823244169252) (lf 206716105588792) (lf 206716105588792))) (node (node (lf 1269899) (lf 8855121781696298680336) (lf 1269899) (lf 1269899)) (node (lf 105565532782744) (lf 927851479636181038) (lf 105565532782744) (lf 105565532782744)) (node (lf 794719) (lf 134155988697100) (lf 794719) (lf 794719)) (node (lf 3522841) (lf 7010564482205951082538) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1409392645) (lf 3440993) (lf 8560145035292481929272) (lf 1409392645)) (node (lf 101716705222821) (lf 6715389545532692463640) (lf 101716705222821) (lf 101716705222821)) (node (lf 15503794375) (lf 14161428530) (lf 15503794375) (lf 15503794375)) (node (lf 128108474212521) (lf 6789194534027151147028) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 13624270987) (lf 107212584632344) (lf 13624270987) (lf 13624270987)) (node (lf 34637770743823) (lf 1008893184392413214) (lf 34637770743823) (lf 34637770743823)) (node (lf 8781650092016033906830) (lf 6493992579054663139336) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577312605488242360368) (lf 104465953177656) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 117108257235091) (lf 900827140072210486) (lf 117108257235091) (lf 117108257235091)) (node (lf 93694038668630720082395158) (lf 819749693805674540) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2023641) (lf 828752495148040204) (lf 2023641) (lf 2023641)) (node (lf 14093884494345342271550) (lf 855787294299766820) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 999886538786652302) (lf 7084306408210998558736) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 35738356146207) (lf 7822284278442500816950) (lf 35738356146207) (lf 35738356146207)) (node (lf 123709958062288) (lf 16375726094) (lf 123709958062288) (lf 123709958062288)) (node (lf 3162411) (lf 7674701312056231444522) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10134560903) (lf 3342703) (lf 140753864425528) (lf 10134560903)) (node (lf 1400875) (lf 7084369463003828371480) (lf 1400875) (lf 1400875)) (node (lf 99135754527527676485861384) (lf 1004403883784994864) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16846282987) (lf 140753864130580) (lf 16846282987) (lf 16846282987))) (node (node (lf 81605370723237347941498886) (lf 864780749256523806) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 26941055115281) (lf 7600959365160463040542) (lf 26941055115281) (lf 26941055115281)) (node (lf 16174948559) (lf 8560117987306438590472) (lf 16174948559) (lf 16174948559)) (node (lf 141303419314353) (lf 114361960628286) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12282159251) (lf 1080971125838446656) (lf 12282159251) (lf 12282159251)) (node (lf 135802505322663) (lf 7600923344060025405484) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973385241) (lf 1062942977795899404) (lf 5973385241) (lf 5973385241)) (node (lf 141304291786976) (lf 6494019617145101828134) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 95119098552453) (lf 954842291477266448) (lf 95119098552453) (lf 95119098552453)) (node (lf 140200551833759) (lf 9371954895824997842998) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892515) (lf 846773496498749454) (lf 1892515) (lf 1892515)) (node (lf 3359031) (lf 1098976177424842800) (lf 3359031) (lf 3359031)))) (node (node (node (lf 79790579942186610048679940) (lf 3187075) (lf 17181868220) (lf 79790579942186610048679940)) (node (lf 26941055082509) (lf 8855337958876459368472) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560262142083443753096) (lf 140752455188542) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906676909) (lf 114360350015526) (lf 15906676909) (lf 15906676909))) (node (node (lf 26939175854093) (lf 864783491928686632) (lf 26939175854093) (lf 26939175854093)) (node (lf 132504104607917) (lf 6715389554328785485864) (lf 132504104607917) (lf 132504104607917)) (node (lf 132505178546321) (lf 738668406630367244) (lf 132505178546321) (lf 132505178546321)) (node (lf 134706416615636) (lf 17181802604) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 101715094446217) (lf 1144030866671910996) (lf 101715094446217) (lf 101715094446217)) (node (lf 3825655833) (lf 8855446056262632734764) (lf 3825655833) (lf 3825655833)) (node (lf 680011) (lf 134152767078412) (lf 680011) (lf 680011)) (node (lf 3293449) (lf 140750106181670) (lf 3293449) (lf 3293449))) (node (node (lf 819747502366670982) (lf 9371810759746200797200) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 106115691421873) (lf 9372026958916594040896) (lf 106115691421873) (lf 106115691421873)) (node (lf 15638241477) (lf 1098982772213006350) (lf 15638241477) (lf 15638241477)) (node (lf 3506497) (lf 1153025970023153712) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597575) (lf 3375445) (lf 1153025970157371442) (lf 1597575)) (node (lf 57727112224777) (lf 8264852997332330070040) (lf 57727112224777) (lf 57727112224777)) (node (lf 11953940559313576148996) (lf 14161510412) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1908841) (lf 16375775252) (lf 1908841) (lf 1908841))) (node (node (lf 7379382255801213173892) (lf 878296495001272336) (lf 1153052362329145452) (lf 7379382255801213173892)) (node (lf 1062952877965025444) (lf 9371702681051725103134) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 100949364644900102929465358) (lf 96766150443016) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856946281) (lf 129754184122416) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10134659219) (lf 109962102112302) (lf 10134659219) (lf 10134659219)) (node (lf 1089971177395601554) (lf 7822284270745919422504) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 974937) (lf 1540108) (lf 974937) (lf 974937)) (node (lf 17114816747) (lf 1098975077107892260) (lf 17114816747) (lf 17114816747))) (node (node (lf 1261716) (lf 711647909048991760) (lf 1261716) (lf 1261716)) (node (lf 172627486654490) (lf 1144024264971190318) (lf 172627486654490) (lf 172627486654490)) (node (lf 1843423) (lf 17181868044) (lf 1843423) (lf 1843423)) (node (lf 3473695) (lf 846777896424374314) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630814725) (lf 3539297) (lf 1098986073566511160) (lf 4630814725)) (node (lf 128105521160357) (lf 7822194189957278826520) (lf 128105521160357) (lf 128105521160357)) (node (lf 1646665) (lf 14966833214) (lf 1646665) (lf 1646665)) (node (lf 8855486620552901755048) (lf 8707664924895688933396) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9887652990688889487364) (lf 864774695835664408) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 61026049777679) (lf 7379517371482252951582) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535523123217) (lf 6494001586253917896712) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507192107185) (lf 129754720993336) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 117108257235077) (lf 1144014371850010678) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015777091763) (lf 954857684640055340) (lf 105015777091763) (lf 105015777091763)) (node (lf 1728663) (lf 1071946878649925644) (lf 1728663) (lf 1728663)) (node (lf 141304358953151) (lf 1071960076413943844) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 8191210140077751713934) (lf 8264898028930557345808) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228309023) (lf 7822320307239519846454) (lf 4228309023) (lf 4228309023)) (node (lf 843877) (lf 7674584203072756809742) (lf 843877) (lf 843877)) (node (lf 3326251) (lf 8560226092389193351210) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11208351879) (lf 3457393) (lf 1071961177536184382) (lf 11208351879)) (node (lf 94569476931722) (lf 8264961083723387158552) (lf 94569476931722) (lf 94569476931722)) (node (lf 128106595147913) (lf 1062972119552196658) (lf 128106595147913) (lf 128106595147913)) (node (lf 15772246187) (lf 97867541135396) (lf 15772246187) (lf 15772246187))) (node (node (lf 113809185431687) (lf 927848736225869854) (lf 113809185431687) (lf 113809185431687)) (node (lf 35737416572945) (lf 9371846796239801221150) (lf 35737416572945) (lf 35737416572945)) (node (lf 114912858284177) (lf 936852085713534984) (lf 114912858284177) (lf 114912858284177)) (node (lf 9445818463007429755056) (lf 129755526299716) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 6715326495144419672198) (lf 1008916278633300040) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076626847213796245654) (lf 9371810775139363586092) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 729161) (lf 801737494051029004) (lf 729161) (lf 729161)) (node (lf 1157564758318907584) (lf 6789194543922755797030) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 8412490009117514285188) (lf 7084369458605781860368) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 139650863194270) (lf 8265042170506912530496) (lf 139650863194270) (lf 139650863194270)) (node (lf 1990851) (lf 8781442890692871716878) (lf 1990851) (lf 1990851)) (node (lf 3522871) (lf 8560118009296671146032) (lf 3522871) (lf 3522871)))) (node (node (node (lf 79791760605869320014209028) (lf 3416479) (lf 1153051259730493502) (lf 79791760605869320014209028)) (node (lf 11068532859376786292772) (lf 9371873814539030609944) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1663115) (lf 134156258009196) (lf 1663115) (lf 1663115)) (node (lf 69826572574767) (lf 17181229094) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 44533509398543) (lf 1008898686447255592) (lf 44533509398543) (lf 44533509398543)) (node (lf 132503030800529) (lf 7822194198753371848744) (lf 132503030800529) (lf 132503030800529)) (node (lf 942163) (lf 936826793187459084) (lf 942163) (lf 942163)) (node (lf 1040503) (lf 6494001601647080685604) (lf 1040503) (lf 1040503))) (node (node (lf 828746454143238280) (lf 1144037463741677664) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 466969) (lf 900819985864507438) (lf 466969) (lf 466969)) (node (lf 2056415) (lf 114361826410508) (lf 2056415) (lf 2056415)) (node (lf 3293453) (lf 8781695105466144456742) (lf 3293453) (lf 3293453))) (node (node (lf 1035927981061849222) (lf 9371846788543219826704) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 141300197744817) (lf 8855392028460266979400) (lf 141300197744817) (lf 141300197744817)) (node (lf 15906676901) (lf 8781587005880947834894) (lf 15906676901) (lf 15906676901)) (node (lf 3195205) (lf 1099005864239235120) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 90117) (lf 3408201) (lf 140753864359984) (lf 90117)) (node (lf 57727112241189) (lf 8855446040869469945872) (lf 57727112241189) (lf 57727112241189)) (node (lf 869299194305118384) (lf 8855392031758801862734) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7047274535) (lf 8781713106670514438158) (lf 7047274535) (lf 7047274535))) (node (node (lf 110511187370119) (lf 3359103) (lf 140753864523844) (lf 110511187370119)) (node (lf 103915460059301) (lf 9371954879332323426328) (lf 103915460059301) (lf 103915460059301)) (node (lf 15906463941) (lf 103363219914760) (lf 15906463941) (lf 15906463941)) (node (lf 140203907735787) (lf 107763548586026) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10035389090457605750796) (lf 864785690750451747) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1080969475564830864) (lf 864783491727212584) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 1744981) (lf 738671705165299724) (lf 1744981) (lf 1744981)) (node (lf 16577880247) (lf 846770199440212004) (lf 16577880247) (lf 16577880247))) (node (node (lf 972878684850651272) (lf 684626311284719632) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 106115288719513) (lf 1144014369366392878) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056395) (lf 140750239547404) (lf 2056395) (lf 2056395)) (node (lf 3490065) (lf 6567833617236861780010) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1597587) (lf 3359063) (lf 1153051258925187122) (lf 1597587)) (node (lf 97318121824421) (lf 7084306412609045069848) (lf 97318121824421) (lf 97318121824421)) (node (lf 117111478853765) (lf 14161182740) (lf 117111478853765) (lf 117111478853765)) (node (lf 7584161833) (lf 1153011674492731412) (lf 7584161833) (lf 7584161833))) (node (node (lf 1138699) (lf 900827137522073616) (lf 1138699) (lf 1138699)) (node (lf 26941189316623) (lf 8264916051025648255006) (lf 26941189316623) (lf 26941189316623)) (node (lf 131405666967695) (lf 114358336749576) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856716849) (lf 12617924658) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7748434236364146507923) (lf 123156241842222) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825508373) (lf 8265042157312772997160) (lf 3825508373) (lf 3825508373)) (node (lf 974919) (lf 15838576652) (lf 974919) (lf 974919)) (node (lf 25502253148) (lf 1098976176619536420) (lf 25502253148) (lf 25502253148))) (node (node (lf 1302559) (lf 7822131135164449013776) (lf 1302559) (lf 1302559)) (node (lf 4362592311) (lf 1080980466318344238) (lf 4362592311) (lf 4362592311)) (node (lf 12986944728738600517712) (lf 101164599672846) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227941) (lf 855787294702420010) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221666949) (lf 3309929) (lf 1099005864776106040) (lf 13221666949)) (node (lf 128105521160329) (lf 864774695634190360) (lf 128105521160329) (lf 128105521160329)) (node (lf 48933166948361) (lf 134154579902500) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315742763) (lf 1153022669609173012) (lf 7315742763) (lf 7315742763))) (node (node (lf 1206988890464952324) (lf 1008913529116033048) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 26941189365777) (lf 9371765731446508404766) (lf 26941189365777) (lf 26941189365777)) (node (lf 53331750363153) (lf 1153014972222357512) (lf 53331750363153) (lf 53331750363153)) (node (lf 141303419347177) (lf 13154877508) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3691192343) (lf 954868685058244672) (lf 3691192343) (lf 3691192343)) (node (lf 135802505339063) (lf 7379517379178834346028) (lf 135802505339063) (lf 135802505339063)) (node (lf 1630359) (lf 140748628738060) (lf 1630359) (lf 1630359)) (node (lf 9445881521099197104318) (lf 8781587017975575740452) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1351843) (lf 7600833256674315042832) (lf 1351843) (lf 1351843)) (node (lf 34638307647519) (lf 8265069186607118663734) (lf 34638307647519) (lf 34638307647519)) (node (lf 1925349) (lf 8560036925811680657422) (lf 1925349) (lf 1925349)) (node (lf 3211569) (lf 8781713122063677227050) (lf 3211569) (lf 3211569)))) (node (node (node (lf 40133315338247) (lf 3375481) (lf 1071964476071067716) (lf 40133315338247)) (node (lf 1417261) (lf 7822284261949826400280) (lf 1417261) (lf 1417261)) (node (lf 119311039013001) (lf 134154580066360) (lf 119311039013001) (lf 119311039013001)) (node (lf 7584194605) (lf 129753378816036) (lf 7584194605) (lf 7584194605))) (node (node (lf 7600770206283894702214) (lf 1080971123556745246) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 91882494649641645491191848) (lf 8265096195010743402526) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 16174948553) (lf 1153029265873731592) (lf 16174948553) (lf 16174948553)) (node (lf 16577880243) (lf 17181573200) (lf 16577880243) (lf 16577880243))) (node (node (lf 10330573011789929414664) (lf 954876383787122766) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 3825655849) (lf 9371846803936382615596) (lf 3825655849) (lf 3825655849)) (node (lf 14564368537) (lf 1062946276330831884) (lf 14564368537) (lf 14564368537)) (node (lf 3293443) (lf 1153019372282200102) (lf 3293443) (lf 3293443))) (node (node (lf 88859811120685952419553314) (lf 8855256889685120040976) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1441187619047669808) (lf 8855365002464456196160) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7047258181) (lf 882808890587643918) (lf 7047258181) (lf 7047258181)) (node (lf 3506491) (lf 855787295105073200) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138821) (lf 3359055) (lf 1098979476093993010) (lf 1138821)) (node (lf 31338833174537) (lf 6346391613663047041048) (lf 31338833174537) (lf 31338833174537)) (node (lf 1153027620096901296) (lf 9371954912317672259668) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15638257863) (lf 93468420816916) (lf 15638257863) (lf 15638257863))) (node (node (lf 110510650499205) (lf 3473791) (lf 140753864622160) (lf 110510650499205)) (node (lf 130304007577765) (lf 6715371534432717832222) (lf 130304007577765) (lf 130304007577765)) (node (lf 15839396042) (lf 846754804398145544) (lf 15839396042) (lf 15839396042)) (node (lf 9372026984762366017742) (lf 16375955498) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 114910844559497) (lf 1008900885470511148) (lf 114910844559497) (lf 114910844559497)) (node (lf 417811) (lf 7084369471799921393704) (lf 417811) (lf 417811)) (node (lf 134704738771093) (lf 134150350864396) (lf 134704738771093) (lf 134704738771093)) (node (lf 1144050111280365750) (lf 1098971778572959780) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 253979) (lf 7600743184681767469072) (lf 253979) (lf 253979)) (node (lf 105565532897432) (lf 1008911876090232878) (lf 105565532897432) (lf 105565532897432)) (node (lf 6510321749) (lf 1071971067906097164) (lf 6510321749) (lf 6510321749)) (node (lf 3408153) (lf 1098975077510545450) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1409359877) (lf 3318163) (lf 1044938479991849016) (lf 1409359877)) (node (lf 101716705222823) (lf 8855193843688383250456) (lf 101716705222823) (lf 101716705222823)) (node (lf 5302198343) (lf 14161362986) (lf 5302198343) (lf 5302198343)) (node (lf 132506789404841) (lf 1098971777499217940) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5033517067) (lf 1144021517400522768) (lf 5033517067) (lf 5033517067)) (node (lf 34637770743847) (lf 864777994169073694) (lf 34637770743847) (lf 34637770743847)) (node (lf 8191291231262545068174) (lf 16375676936) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577312605488510992464) (lf 16376021042) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5704425477) (lf 139651063988270) (lf 5704425477) (lf 5704425477)) (node (lf 169328549068820) (lf 8855392010868080934952) (lf 169328549068820) (lf 169328549068820)) (node (lf 1777875) (lf 765702099425329164) (lf 1777875) (lf 1777875)) (node (lf 1720444884563640414) (lf 8707691955289546227748) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10551960982613777367054) (lf 6346436645261274316816) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738356211759) (lf 1144046255204073518) (lf 35738356211759) (lf 35738356211759)) (node (lf 1585320401457315920) (lf 127552879132686) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3211559) (lf 1062952877561839658) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617319431) (lf 3244397) (lf 1153051259327840312) (lf 2617319431)) (node (lf 8560118005452542083208) (lf 1008889885857529880) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 99135164195684672269221896) (lf 134154579951658) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16846266603) (lf 1153049057888632852) (lf 16846266603) (lf 16846266603))) (node (node (lf 43433863553039) (lf 878296495940796446) (lf 43433863553039) (lf 43433863553039)) (node (lf 35737416622097) (lf 8265006123018195828766) (lf 35737416622097) (lf 35737416622097)) (node (lf 12396716473473078722576) (lf 1098975075228844040) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 141303419347121) (lf 15973449838) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10268893319) (lf 1008911876090257472) (lf 10268893319) (lf 10268893319)) (node (lf 105015642841239) (lf 8855256905078282829868) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510288981) (lf 103365501861900) (lf 6510288981) (lf 6510288981)) (node (lf 141304358904001) (lf 1099008062457217060) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 1351717) (lf 819734300642885648) (lf 1351717) (lf 1351717)) (node (lf 106115691372703) (lf 8855392018564662329398) (lf 106115691372703) (lf 106115691372703)) (node (lf 1925351) (lf 8560054940210190172174) (lf 1925351) (lf 1925351)) (node (lf 3424565) (lf 6789203556619568693296) (lf 3424565) (lf 3424565)))) (node (node (node (lf 40133852274697) (lf 3473785) (lf 134155989385320) (lf 40133852274697)) (node (lf 24741897609229) (lf 7600959361861928157208) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560226109437932765320) (lf 140752455139384) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16175177957) (lf 96768163708966) (lf 16175177957) (lf 16175177957))) (node (node (lf 927828394254614662) (lf 878296496611885096) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 97318390276241) (lf 9371954882630858309662) (lf 97318390276241) (lf 97318390276241)) (node (lf 16174948497) (lf 1153051256106614792) (lf 16174948497) (lf 16174948497)) (node (lf 16443654372) (lf 17181769832) (lf 16443654372) (lf 16443654372))) (node (node (lf 10330573028832560971784) (lf 1008922875703066708) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4362543159) (lf 8265096202707324796972) (lf 4362543159) (lf 4362543159)) (node (lf 1008925627771322520) (lf 134152364376076) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3547567) (lf 1153022670817132582) (lf 3547567) (lf 3547567))) (node (node (lf 127005875314855) (lf 7822284257551779889168) (lf 127005875314855) (lf 127005875314855)) (node (lf 1441187619047669808) (lf 9371900858127027437632) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6778560549) (lf 1071960074937548814) (lf 6778560549) (lf 6778560549)) (node (lf 3408193) (lf 1062952877964492848) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138823) (lf 3490127) (lf 134153036513330) (lf 1138823)) (node (lf 26940786647049) (lf 7379409281792660979736) (lf 26940786647049) (lf 26940786647049)) (node (lf 1663171) (lf 140752454746120) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 104463537258516) (lf 16577781927) (lf 16577781927))) (node (node (lf 110512261177481) (lf 734173610343907344) (lf 1099009166532264040) (lf 110512261177481)) (node (lf 1062946280693907620) (lf 7822176178857304195102) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 61028331806735) (lf 90169080578056) (lf 61028331806735) (lf 61028331806735)) (node (lf 1144046262788341966) (lf 104465416306736) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 936845489248256136) (lf 107214597963822) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 133602945163411) (lf 9371765736944066543656) (lf 133602945163411) (lf 133602945163411)) (node (lf 1098997070630109332) (lf 11408850956) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1693418338057388088) (lf 846773497975144484) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 10671579283) (lf 9371630615761105649680) (lf 10671579283) (lf 10671579283)) (node (lf 4228276267) (lf 954873077803057198) (lf 4228276267) (lf 4228276267)) (node (lf 778319) (lf 140753058463756) (lf 778319) (lf 778319)) (node (lf 3359007) (lf 8707664936990316838954) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483134469) (lf 3473761) (lf 8707718987882426777656) (lf 2483134469)) (node (lf 97318121808009) (lf 7084324427007554584600) (lf 97318121808009) (lf 97318121808009)) (node (lf 13490512007) (lf 14966734898) (lf 13490512007) (lf 13490512007)) (node (lf 132506789159081) (lf 8707655917696434176020) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 11476885643) (lf 878301993096364056) (lf 11476885643) (lf 11476885643)) (node (lf 61027123585067) (lf 1080950779504082974) (lf 61027123585067) (lf 61027123585067)) (node (lf 1712209) (lf 846766899026231304) (lf 1712209) (lf 1712209)) (node (lf 13577312604388730732592) (lf 107764488110136) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14295408787) (lf 927848737836482614) (lf 14295408787) (lf 14295408787)) (node (lf 93696104730989123407855654) (lf 864785690750468140) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1777815) (lf 103365099159564) (lf 1777815) (lf 1777815)) (node (lf 141304358985975) (lf 936852087592583204) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 999903581552459926) (lf 7379454313390888255504) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 69823350956079) (lf 8265006136212335362102) (lf 69823350956079) (lf 69823350956079)) (node (lf 140752589668568) (lf 17181032462) (lf 140752589668568) (lf 140752589668568)) (node (lf 3195179) (lf 1098982774092054570) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11208302727) (lf 3375473) (lf 882809993186279486) (lf 11208302727)) (node (lf 3154485291) (lf 7379517368183718068248) (lf 3154485291) (lf 3154485291)) (node (lf 128106595147973) (lf 116011094638640) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943819) (lf 91270471270436) (lf 16040943819) (lf 16040943819))) (node (node (lf 87420906365067) (lf 878307491057238046) (lf 87420906365067) (lf 87420906365067)) (node (lf 62125695672361) (lf 7822320294045380313118) (lf 62125695672361) (lf 62125695672361)) (node (lf 14027448465) (lf 1098979473275420680) (lf 14027448465) (lf 14027448465)) (node (lf 141303419117745) (lf 127556100358206) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10671546503) (lf 1144019869408149568) (lf 10671546503) (lf 10671546503)) (node (lf 7010591510958326464662) (lf 7822284272944942678060) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288969) (lf 1071950177184858124) (lf 6510288969) (lf 6510288969)) (node (lf 141304291786944) (lf 6567806593440074252326) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 125905692598437) (lf 1008885487811018768) (lf 125905692598437) (lf 125905692598437)) (node (lf 105565935550622) (lf 9372026953419035902006) (lf 105565935550622) (lf 105565935550622)) (node (lf 1990891) (lf 7231916388498450808846) (lf 1990891) (lf 1990891)) (node (lf 3408183) (lf 1153019372953288752) (lf 3408183) (lf 3408183)))) (node (node (node (lf 79791760605864921497911300) (lf 3219847) (lf 8560226103384309628990) (lf 79791760605864921497911300)) (node (lf 59926672416805) (lf 9371846792941266337816) (lf 59926672416805) (lf 59926672416805)) (node (lf 1663051) (lf 140752455237700) (lf 1663051) (lf 1663051)) (node (lf 1080994218402152620) (lf 127554489745446) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 44531361898509) (lf 878307491728326696) (lf 44531361898509) (lf 44531361898509)) (node (lf 132503030833297) (lf 7084324435803647606824) (lf 132503030833297) (lf 132503030833297)) (node (lf 132506252353681) (lf 765690004797243404) (lf 132506252353681) (lf 132506252353681)) (node (lf 16443539668) (lf 16376512622) (lf 16443539668) (lf 16443539668))) (node (node (lf 119307280490633) (lf 1080987066810892384) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362543129) (lf 9371954890327439704108) (lf 4362543129) (lf 4362543129)) (node (lf 679963) (lf 140749836845068) (lf 679963) (lf 679963)) (node (lf 3326217) (lf 1098982773823619110) (lf 3326217) (lf 3326217))) (node (node (lf 1035927981128999074) (lf 7822320286348798918672) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 141300197744829) (lf 7822347338732888768584) (lf 141300197744829) (lf 141300197744829)) (node (lf 15638241445) (lf 1153025967741452302) (lf 15638241445) (lf 15638241445)) (node (lf 3522881) (lf 1098986073029640240) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204363) (lf 3391829) (lf 1153035865762168882) (lf 1204363)) (node (lf 31339370061833) (lf 8855148807692109463576) (lf 31339370061833) (lf 31339370061833)) (node (lf 11953940565910645915652) (lf 16376291340) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7584161895) (lf 17181081620) (lf 7584161895) (lf 7584161895))) (node (node (lf 7379454313395251101828) (lf 107212047761424) (lf 140753864851564) (lf 7379454313395251101828)) (node (lf 26941189349415) (lf 774706000413687838) (lf 26941189349415) (lf 26941189349415)) (node (lf 100949364644900102929432590) (lf 101164197019656) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856946257) (lf 130853695766576) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10403094675) (lf 109964249595950) (lf 10403094675) (lf 10403094675)) (node (lf 133052920774802) (lf 8265006128515753967656) (lf 133052920774802) (lf 133052920774802)) (node (lf 729111) (lf 12751192076) (lf 729111) (lf 729111)) (node (lf 139654823035114) (lf 1153018272636338212) (lf 139654823035114) (lf 139654823035114))) (node (node (lf 12617728148) (lf 6715326490739862650896) (lf 12617728148) (lf 12617728148)) (node (lf 172626681348122) (lf 1008919572671741998) (lf 172626681348122) (lf 172626681348122)) (node (lf 1827023) (lf 1153002877996924942) (lf 1827023) (lf 1827023)) (node (lf 3490079) (lf 7010591503803715354666) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10000343173) (lf 3162467) (lf 1153029269094957112) (lf 10000343173)) (node (lf 128104447385737) (lf 8264916047727113371672) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259987013) (lf 13959323728) (lf 57729259987013) (lf 57729259987013)) (node (lf 1049465172316979368) (lf 1098976175545794580) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1206973497100812292) (lf 878307490654584856) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 91277957943850287122169870) (lf 7600878300367170224158) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62128917192783) (lf 6789149491433807593480) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303419363561) (lf 130854232637496) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14295408773) (lf 1144021519950659638) (lf 14295408773) (lf 14295408773)) (node (lf 101717107957911) (lf 1008900880973807660) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827015) (lf 134151424737292) (lf 1827015) (lf 1827015)) (node (lf 141304358887615) (lf 134153036398628) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 303139) (lf 9371702673355143708688) (lf 303139) (lf 303139)) (node (lf 8523341879) (lf 8265042165009354391606) (lf 8523341879) (lf 8523341879)) (node (lf 876645) (lf 8560027918612425900046) (lf 876645) (lf 876645)) (node (lf 3391789) (lf 8781587021274110623786) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355835527) (lf 3482023) (lf 134153170812990) (lf 13355835527)) (node (lf 128654404575394) (lf 8855256894083166552088) (lf 128654404575394) (lf 128654404575394)) (node (lf 128107132035269) (lf 134154580017202) (lf 128107132035269) (lf 128107132035269)) (node (lf 9224444023324234301610) (lf 101166076067876) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 113810124972175) (lf 954870333990141982) (lf 113810124972175) (lf 113810124972175)) (node (lf 62126769446953) (lf 7822347315643144585246) (lf 62126769446953) (lf 62126769446953)) (node (lf 132506252353743) (lf 1044938476770623496) (lf 132506252353743) (lf 132506252353743)) (node (lf 1666396741031313458) (lf 16376168516) (lf 1666396741031313458) (lf 1666396741031313458))) (node (node (lf 1253401) (lf 1008916280780783688) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651826838) (lf 7600959372857044434988) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973286937) (lf 828759092217905164) (lf 5973286937) (lf 5973286937)) (node (lf 141303352131776) (lf 8560081975002093977638) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1026913085091496068) (lf 7379517363785671557136) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1144019871287656606) (lf 8855337980866691924032) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1990819) (lf 1153019370671587342) (lf 1990819) (lf 1990819)) (node (lf 3359035) (lf 8707691961886615994416) (lf 3359035) (lf 3359035)))) (node (node (node (lf 84122371432583) (lf 3441021) (lf 1153052359242137662) (lf 84122371432583)) (node (lf 11068532859376786243596) (lf 8265096191712208519192) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 15772278987) (lf 134156392226926) (lf 15772278987) (lf 15772278987)) (node (lf 62129856700463) (lf 96768432144426) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 26939175837705) (lf 1008913530189774888) (lf 26939175837705) (lf 26939175837705)) (node (lf 132504104607889) (lf 8264916056523206393896) (lf 132504104607889) (lf 132504104607889)) (node (lf 1745107) (lf 1044913185854963724) (lf 1745107) (lf 1745107)) (node (lf 974951) (lf 6789149506826970382372) (lf 974951) (lf 974951))) (node (node (lf 972861642219094152) (lf 1144046259834699888) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362543145) (lf 927841584031383598) (lf 4362543145) (lf 4362543145)) (node (lf 1826971) (lf 127555966140428) (lf 1826971) (lf 1826971)) (node (lf 3326221) (lf 1099005863568146470) (lf 3326221) (lf 3326221))) (node (node (lf 1384489) (lf 8855364976076177129488) (lf 1384489) (lf 1384489)) (node (lf 106115557171377) (lf 9371900862525073948744) (lf 106115557171377) (lf 106115557171377)) (node (lf 16443547845) (lf 8707908115977032499214) (lf 16443547845) (lf 16443547845)) (node (lf 3227973) (lf 1153049059767681072) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 90119) (lf 3424585) (lf 846777896961245234) (lf 90119)) (node (lf 31339370061863) (lf 9371954874934276915216) (lf 31339370061863) (lf 31339370061863)) (node (lf 1153027620231151800) (lf 8855446074954330406990) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449927719) (lf 1153051256509267982) (lf 7449927719) (lf 7449927719))) (node (node (lf 110512261111943) (lf 3383707) (lf 8781695128555888640080) (lf 110512261111943)) (node (lf 130303739125925) (lf 9372026936926361485336) (lf 130303739125925) (lf 130303739125925)) (node (lf 15906513093) (lf 855758700151930888) (lf 15906513093) (lf 15906513093)) (node (lf 140203907735783) (lf 127554758180906) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10035389090457605750792) (lf 864785697394393132) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 8855301943827363070096) (lf 1008898681950552104) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 12544200349672429731908) (lf 765693303332175884) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 17114783975) (lf 7674611236765148987428) (lf 17114783975) (lf 17114783975))) (node (node (lf 1269787) (lf 6715299469142098378768) (lf 1269787) (lf 1269787)) (node (lf 101717107875993) (lf 900825483422728238) (lf 101717107875993) (lf 101717107875993)) (node (lf 1663131) (lf 140750642249740) (lf 1663131) (lf 1663131)) (node (lf 3522833) (lf 6789194546121779052586) (lf 3522833) (lf 3522833)))) (node (node (node (lf 7158066364012550996100) (lf 3424599) (lf 1153052358436831282) (lf 7158066364012550996100)) (node (lf 101716168335525) (lf 7379454317788934766616) (lf 101716168335525) (lf 101716168335525)) (node (lf 15369674949) (lf 14966489108) (lf 15369674949) (lf 15369674949)) (node (lf 7047028777) (lf 1153012774004375572) (lf 7047028777) (lf 7047028777))) (node (node (lf 1006739467) (lf 1008913528579162128) (lf 1006739467) (lf 1006739467)) (node (lf 61026184060967) (lf 8855211861385427648542) (lf 61026184060967) (lf 61026184060967)) (node (lf 113813078204559) (lf 127552476479496) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129722695761) (lf 104465550524466) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1220629) (lf 123158389325870) (lf 1220629) (lf 1220629)) (node (lf 1387139474911428628) (lf 9371846801737359360040) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 581655) (lf 15972810764) (lf 581655) (lf 581655)) (node (lf 25502253148) (lf 1153019372147982372) (lf 25502253148) (lf 25502253148))) (node (node (lf 10551960965571011592206) (lf 8264852992934283558928) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592303) (lf 1144030862041055278) (lf 4362592303) (lf 4362592303)) (node (lf 12986944728738600517712) (lf 12617629710) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3309861) (lf 882808892466692138) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221798021) (lf 3342697) (lf 1153049060304551992) (lf 13221798021)) (node (lf 6789194545579406164104) (lf 900803493190025240) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 57729259970569) (lf 134155385208868) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960491) (lf 855787293226024980) (lf 7449960491) (lf 7449960491))) (node (node (lf 1171471) (lf 1080953530968047640) (lf 1171471) (lf 1171471)) (node (lf 62125695688749) (lf 7379562407478526738462) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843385361) (lf 6789194527430081380360) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507057856721) (lf 13960183888) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3691241495) (lf 954870336271843392) (lf 3691241495) (lf 3691241495)) (node (lf 101717107859607) (lf 7600878308063751618604) (lf 101717107859607) (lf 101717107859607)) (node (lf 2023575) (lf 792726996127137804) (lf 2023575) (lf 2023575)) (node (lf 9445881518900173848766) (lf 1153035864822644772) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1368227) (lf 8264916043329066860560) (lf 1368227) (lf 1368227)) (node (lf 69823216672815) (lf 8855364996966898057270) (lf 69823216672815) (lf 69823216672815)) (node (lf 1990885) (lf 6494019603950962294798) (lf 1990885) (lf 1990885)) (node (lf 3244337) (lf 1099008062859870250) (lf 3244337) (lf 3244337)))) (node (node (node (lf 40133852209159) (lf 3408249) (lf 140750643232836) (lf 40133852209159)) (node (lf 26941055131685) (lf 8265006119719660945432) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107132035209) (lf 134155385372728) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315693613) (lf 16375906340) (lf 7315693613) (lf 7315693613))) (node (node (lf 927820697673220230) (lf 1144003926154002462) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 91882494582086001678942224) (lf 8855392005370522796062) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14027399313) (lf 1153035862943596552) (lf 14027399313) (lf 14027399313)) (node (lf 16846315699) (lf 129757942218856) (lf 16846315699) (lf 16846315699))) (node (node (lf 10330573028832560988180) (lf 1008919579315667022) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 3825655833) (lf 7822347323339725979692) (lf 3825655833) (lf 3825655833)) (node (lf 15101272265) (lf 134152230141964) (lf 15101272265) (lf 15101272265)) (node (lf 3350935) (lf 8560118003799113007142) (lf 3350935) (lf 3350935))) (node (node (lf 88859811084653856798556166) (lf 9371765723749927010320) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1441187619047669808) (lf 9371873836529263165504) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7047258149) (lf 936852086116188174) (lf 7047258149) (lf 7047258149)) (node (lf 3522875) (lf 882808892869345328) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204357) (lf 3408207) (lf 1153022671622438962) (lf 1204357)) (node (lf 57728185999399) (lf 711652307095502872) (lf 57728185999399) (lf 57728185999399)) (node (lf 565315) (lf 9372026969911710318676) (lf 565315) (lf 565315)) (node (lf 15638257831) (lf 97866467393556) (lf 15638257831) (lf 15638257831))) (node (node (lf 92919001325701) (lf 3506559) (lf 8781713156148537688168) (lf 92919001325701)) (node (lf 130304812916909) (lf 7084306415907579953182) (lf 130304812916909) (lf 130304812916909)) (node (lf 15839346884) (lf 7010402333927667777544) (lf 15839346884) (lf 15839346884)) (node (lf 1144046262788374758) (lf 17181261866) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 96766755192968) (lf 1008913530458210348) (lf 96766755192968) (lf 96766755192968)) (node (lf 942131) (lf 7379517376979811090472) (lf 942131) (lf 942131)) (node (lf 134704470204565) (lf 140747420631052) (lf 134704470204565) (lf 134704470204565)) (node (lf 206716105719896) (lf 1153014974101405732) (lf 206716105719896) (lf 206716105719896))) (node (node (lf 1302683) (lf 7822104113566684741648) (lf 1302683) (lf 1302683)) (node (lf 101717040758936) (lf 1080969471201902638) (lf 101717040758936) (lf 101717040758936)) (node (lf 794717) (lf 1062977062656868364) (lf 794717) (lf 794717)) (node (lf 3424537) (lf 1153018273038991402) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483101701) (lf 3375457) (lf 134153036562488) (lf 2483101701)) (node (lf 97318121824393) (lf 9371702677753190219800) (lf 97318121824393) (lf 97318121824393)) (node (lf 6912811079) (lf 14161412144) (lf 6912811079) (lf 6912811079)) (node (lf 128108608430249) (lf 1153014973027663892) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10403045515) (lf 734173610880778264) (lf 10403045515) (lf 10403045515)) (node (lf 25841409253391) (lf 900806791724908574) (lf 25841409253391) (lf 25841409253391)) (node (lf 8781650092566125297806) (lf 17180983304) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13577312605488510992432) (lf 17181327410) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10182981044251920580612) (lf 864791194952532022) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1499191) (lf 8855446054063609479208) (lf 1499191) (lf 1499191)) (node (lf 1827033) (lf 792723697592205324) (lf 1827033) (lf 1827033)) (node (lf 1720444884563509310) (lf 1098979475154468900) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 86441664369572064459407374) (lf 756683905322778640) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738356211743) (lf 7379562420672666271798) (lf 35738356211743) (lf 35738356211743)) (node (lf 141302345441489) (lf 129751902421006) (lf 141302345441489) (lf 141302345441489)) (node (lf 3227943) (lf 1071960076816597034) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2617368583) (lf 3309933) (lf 1099009163311038520) (lf 2617368583)) (node (lf 8560118009301034123400) (lf 1080947480969199640) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 99135754527523827993837576) (lf 140752455024682) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15906726091) (lf 1099008061383475220) (lf 15906726091) (lf 15906726091))) (node (node (lf 43433863667727) (lf 107212987285534) (lf 43433863667727) (lf 43433863667727)) (node (lf 62126769446959) (lf 8855301933377975222302) (lf 62126769446959) (lf 62126769446959)) (node (lf 14027448521) (lf 1153018270757289992) (lf 14027448521) (lf 14027448521)) (node (lf 132507057660081) (lf 1999036) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12282175639) (lf 1008913531800387648) (lf 12282175639) (lf 12282175639)) (node (lf 135802505322675) (lf 9371765739143089799212) (lf 135802505322675) (lf 135802505322675)) (node (lf 5973385289) (lf 936842186350477324) (lf 5973385289) (lf 5973385289)) (node (lf 141304358772929) (lf 1153051257985663012) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 3020234789) (lf 864770297587679248) (lf 3020234789) (lf 3020234789)) (node (lf 140200686117047) (lf 9371900852629469298742) (lf 140200686117047) (lf 140200686117047)) (node (lf 1990887) (lf 8707628892800135020558) (lf 1990887) (lf 1990887)) (node (lf 3506485) (lf 8560090987698906873904) (lf 3506485) (lf 3506485)))) (node (node (node (lf 40134926016521) (lf 3506553) (lf 140753059151976) (lf 40134926016521)) (node (lf 59926403964965) (lf 7822320290746845429784) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560262138234951729288) (lf 17181597884) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132507057823917) (lf 101166210285606) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1187857) (lf 92369915854888) (lf 1187857) (lf 1187857)) (node (lf 132503030833321) (lf 9372026940224896368670) (lf 132503030833321) (lf 132503030833321)) (node (lf 132506252353737) (lf 140753864032264) (lf 132506252353737) (lf 132506252353737)) (node (lf 16443654356) (lf 130857722298476) (lf 16443654356) (lf 16443654356))) (node (node (lf 84122774184073) (lf 1008922877850550356) (lf 84122774184073) (lf 84122774184073)) (node (lf 31339772715033) (lf 8855392013067104190508) (lf 31339772715033) (lf 31339772715033)) (node (lf 761931) (lf 140749434142732) (lf 761931) (lf 761931)) (node (lf 3178761) (lf 855787294433984550) (lf 3178761) (lf 3178761))) (node (node (lf 127004935774343) (lf 8265006115321614434320) (lf 127004935774343) (lf 127004935774343)) (node (lf 175926222979120) (lf 8855446067257749012544) (lf 175926222979120) (lf 175926222979120)) (node (lf 15906709733) (lf 134153036218382) (lf 15906709733) (lf 15906709733)) (node (lf 3440961) (lf 134153036496944) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204359) (lf 3539279) (lf 140750106279986) (lf 1204359)) (node (lf 57727649128485) (lf 7600770210677578252312) (lf 57727649128485) (lf 57727649128485)) (node (lf 1613893) (lf 1826828) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 114359142055956) (lf 15503777959) (lf 15503777959))) (node (node (lf 110512261243017) (lf 878288798419763216) (lf 1153052362060709992) (lf 110512261243017)) (node (lf 1062952877965025450) (lf 8264898036627138740254) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 100949364644900102929465414) (lf 91268592222216) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1144045712696983758) (lf 114361021104176) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 114361021636744) (lf 105564055535662) (lf 114361021636744) (lf 114361021636744)) (node (lf 100067571941522) (lf 7379562412976084877352) (lf 100067571941522) (lf 100067571941522)) (node (lf 1098995421161226388) (lf 11811553292) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 206715166064696) (lf 8560081973902582349860) (lf 206715166064696) (lf 206715166064696))) (node (node (lf 10671579275) (lf 6198817656675055681552) (lf 10671579275) (lf 10671579275)) (node (lf 172627486720042) (lf 1008916274136809518) (lf 172627486720042) (lf 172627486720042)) (node (lf 1040479) (lf 134156257165324) (lf 1040479) (lf 1040479)) (node (lf 3408159) (lf 1098976177022189610) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630618117) (lf 3490145) (lf 1098982775031578680) (lf 4630618117)) (node (lf 128104984289445) (lf 7379472332187444281368) (lf 128104984289445) (lf 128104984289445)) (node (lf 13893165191) (lf 12348809272) (lf 13893165191) (lf 13893165191)) (node (lf 1080992019110461640) (lf 1098975076034150420) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13624500363) (lf 864774695634100248) (lf 13624500363) (lf 13624500363)) (node (lf 61026049810447) (lf 1144001175226794014) (lf 61026049810447) (lf 61026049810447)) (node (lf 53331750412361) (lf 8560027915313891016712) (lf 53331750412361) (lf 53331750412361)) (node (lf 141303419363565) (lf 114361557975096) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10268876933) (lf 1008906383028650038) (lf 10268876933) (lf 10268876933)) (node (lf 93696104730989123407855638) (lf 900814488306303020) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728711) (lf 936838887815544844) (lf 1728711) (lf 1728711)) (node (lf 141304358985967) (lf 1044938478649671716) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 999903581552459918) (lf 7600815242275805528080) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 69823350956063) (lf 8855301946572114755638) (lf 69823350956063) (lf 69823350956063)) (node (lf 140752589668560) (lf 6493992582353198022670) (lf 140752589668560) (lf 140752589668560)) (node (lf 3244331) (lf 1153025969620500522) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13355786375) (lf 3408241) (lf 1044939579771912254) (lf 13355786375)) (node (lf 25841543503883) (lf 7600878297068635340824) (lf 25841543503883) (lf 25841543503883)) (node (lf 110514274869385) (lf 140751649767472) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943787) (lf 93469494558756) (lf 16040943787) (lf 16040943787))) (node (node (lf 113809185431691) (lf 900809546275553310) (lf 113809185431691) (lf 113809185431691)) (node (lf 35737416605713) (lf 8265042151815214858270) (lf 35737416605713) (lf 35737416605713)) (node (lf 123709085573321) (lf 1153022668803866632) (lf 123709085573321) (lf 123709085573321)) (node (lf 9445818464107210014896) (lf 16376119358) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12282224791) (lf 1144021520621748288) (lf 12282224791) (lf 12282224791)) (node (lf 9076653869361651925158) (lf 8265006130714777223212) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 794713) (lf 134151827439628) (lf 794713) (lf 794713)) (node (lf 141304291655872) (lf 846770199574429734) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 774711505958748292) (lf 1080943082922688528) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 139650863194294) (lf 7600959383852160712768) (lf 139650863194294) (lf 139650863194294)) (node (lf 1925315) (lf 8560081961807954444302) (lf 1925315) (lf 1925315)) (node (lf 3424567) (lf 846777896827027504) (lf 3424567) (lf 3424567)))) (node (node (node (lf 79791760605869319544422404) (lf 3375485) (lf 1153049060707205182) (lf 79791760605869319544422404)) (node (lf 59926672416781) (lf 8265069170114444247064) (lf 59926672416781) (lf 59926672416781)) (node (lf 1695947) (lf 1071984262045827155) (lf 1695947) (lf 1695947)) (node (lf 1957999) (lf 129753513033766) (lf 1957999) (lf 1957999))) (node (node (lf 26939175854089) (lf 900827139132686376) (lf 26939175854089) (lf 26939175854089)) (node (lf 106114751733905) (lf 7379472340983537303592) (lf 106114751733905) (lf 106114751733905)) (node (lf 8855446076609906933904) (lf 103363622584332) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2023543) (lf 17181818990) (lf 2023543) (lf 2023543))) (node (node (lf 119309428007061) (lf 1080987068958376032) (lf 119309428007061) (lf 119309428007061)) (node (lf 532537) (lf 9372026947921477763116) (lf 532537) (lf 532537)) (node (lf 614427) (lf 104466221613068) (lf 614427) (lf 614427)) (node (lf 3178765) (lf 1153025969352065062) (lf 3178765) (lf 3178765))) (node (node (lf 1035920284480454790) (lf 8265042144118633463824) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 106115691389105) (lf 8855365006862502707272) (lf 106115691389105) (lf 106115691389105)) (node (lf 16443613413) (lf 8560226076996030562318) (lf 16443613413) (lf 16443613413)) (node (lf 3547567) (lf 1153029268558086192) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335435) (lf 3424597) (lf 1099005864373452850) (lf 1335435)) (node (lf 57728186064937) (lf 9371657641756916432920) (lf 57728186064937) (lf 57728186064937)) (node (lf 14295834821) (lf 17181597708) (lf 14295834821) (lf 14295834821)) (node (lf 62129454227529) (lf 6493992585651732906004) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 7379454317793297612932) (lf 878301992559493136) (lf 140753864867950) (lf 7379454317793297612932)) (node (lf 34637904994347) (lf 7084324430306089467934) (lf 34637904994347) (lf 34637904994347)) (node (lf 100949364644899552838074382) (lf 12617580552) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129856946225) (lf 16376004656) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12013707411) (lf 113260637044782) (lf 12013707411) (lf 12013707411)) (node (lf 3825623077) (lf 8855301938875533361192) (lf 3825623077) (lf 3825623077)) (node (lf 974931) (lf 13153894412) (lf 974931) (lf 974931)) (node (lf 25502253148) (lf 6789203550022498926628) (lf 25502253148) (lf 25502253148))) (node (node (lf 1540250) (lf 7084261372214724771856) (lf 1540250) (lf 1540250)) (node (lf 12953559213) (lf 1080977167783411758) (lf 12953559213) (lf 12953559213)) (node (lf 2089183) (lf 90169483231246) (lf 2089183) (lf 2089183)) (node (lf 3522847) (lf 8707691958588081111082) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11074084997) (lf 3309923) (lf 1098992670636376120) (lf 11074084997)) (node (lf 101716705222793) (lf 8855211858086892765208) (lf 101716705222793) (lf 101716705222793)) (node (lf 40136939708425) (lf 2097375) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080992019110232232) (lf 1153019371074240532) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 9887652990688889487364) (lf 900827138058944536) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1450033) (lf 7822239229252087496734) (lf 1450033) (lf 1450033)) (node (lf 53331750412305) (lf 8560036922513145774088) (lf 53331750412305) (lf 53331750412305)) (node (lf 141303419363537) (lf 16376070200) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 954846693886673028) (lf 900825489529700416) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 135802102669491) (lf 1080958476085477420) (lf 135802102669491) (lf 135802102669491)) (node (lf 2023647) (lf 140748494503948) (lf 2023647) (lf 2023647)) (node (lf 140204578824383) (lf 140750106165284) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 319523) (lf 774698303832293392) (lf 319523) (lf 319523)) (node (lf 4228243487) (lf 8855337975369133785142) (lf 4228243487) (lf 4228243487)) (node (lf 876647) (lf 8781388847497343172622) (lf 876647) (lf 876647)) (node (lf 3457325) (lf 8781695107665167712298) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11208417415) (lf 3506545) (lf 140750240579646) (lf 11208417415)) (node (lf 1053936882281627786) (lf 9371765728147973521432) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 114912455598217) (lf 134155385323570) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941613) (lf 12617809956) (lf 1941613) (lf 1941613))) (node (node (lf 113810124955787) (lf 1008895937332641822) (lf 113810124955787) (lf 113810124955787)) (node (lf 62125695639569) (lf 8265069173412979130398) (lf 62125695639569) (lf 62125695639569)) (node (lf 123709085573265) (lf 140750105935880) (lf 123709085573265) (lf 123709085573265)) (node (lf 16577896691) (lf 17181474884) (lf 16577896691) (lf 16577896691))) (node (node (lf 13745439023113) (lf 1080973872671359048) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653868811560468630) (lf 7822320301741961707564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 729113) (lf 103365904564236) (lf 729113) (lf 729113)) (node (lf 3162371) (lf 8781442903887011250214) (lf 3162371) (lf 3162371))) (node (node (lf 1026915284114751620) (lf 7600878292670588829712) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 139650796011678) (lf 9371846814931498893376) (lf 139650796011678) (lf 139650796011678)) (node (lf 8929278100447367282850) (lf 846777894545326094) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391803) (lf 8781478938181588418608) (lf 3391803) (lf 3391803)))) (node (node (node (lf 92918464454791) (lf 3473789) (lf 140753864474686) (lf 92918464454791)) (node (lf 97318390292645) (lf 8855392002071987912728) (lf 97318390292645) (lf 97318390292645)) (node (lf 15772246155) (lf 17181868243) (lf 15772246155) (lf 15772246155)) (node (lf 69826438094895) (lf 101166478721066) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 44531361882121) (lf 1080971124227833896) (lf 44531361882121) (lf 44531361882121)) (node (lf 864788446778294416) (lf 8855211866882985787432) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1728707) (lf 1062927584632881164) (lf 1728707) (lf 1728707)) (node (lf 974903) (lf 8560036937906308562980) (lf 974903) (lf 974903))) (node (node (lf 972878684850667668) (lf 5829855753602429288464) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4362543129) (lf 954863182198259758) (lf 4362543129) (lf 4362543129)) (node (lf 1728715) (lf 129754989428748) (lf 1728715) (lf 1728715)) (node (lf 3293455) (lf 1153049059096592422) (lf 3293455) (lf 3293455))) (node (node (lf 26940786663461) (lf 8265096187314162008080) (lf 26940786663461) (lf 26940786663461)) (node (lf 141300197728441) (lf 8855446071655795523656) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443547813) (lf 8781695092272004923406) (lf 16443547813) (lf 16443547813)) (node (lf 3293509) (lf 1099008063262523440) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457353) (lf 7010591508201761865778) (lf 77978150488493595035746308)) (node (lf 26940786663433) (lf 9372026932528314974224) (lf 26940786663433) (lf 26940786663433)) (node (lf 1153027620231151792) (lf 9372026966613175435342) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16040927463) (lf 140753864081422) (lf 16040927463) (lf 16040927463))) (node (node (lf 84122371432581) (lf 3408255) (lf 1153049061915164752) (lf 84122371432581)) (node (lf 130304812884139) (lf 6346436652957855711262) (lf 130304812884139) (lf 130304812884139)) (node (lf 129756332376260) (lf 140746615259144) (lf 129756332376260) (lf 129756332376260)) (node (lf 140203907735759) (lf 129753781469226) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 114908697059465) (lf 864785690951942188) (lf 114908697059465) (lf 114908697059465)) (node (lf 1466419) (lf 1080956277062221864) (lf 1466419) (lf 1466419)) (node (lf 12544200349672429731860) (lf 792714901499052044) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 17114783927) (lf 8707628904894762926116) (lf 17114783927) (lf 17114783927))) (node (node (lf 2080595987) (lf 7084234350616960499728) (lf 2080595987) (lf 2080595987)) (node (lf 106115288604825) (lf 927847081589604398) (lf 106115288604825) (lf 106115288604825)) (node (lf 2056347) (lf 1044949469739221004) (lf 2056347) (lf 2056347)) (node (lf 3227925) (lf 846773498377797674) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1089541) (lf 3359067) (lf 140753864376370) (lf 1089541)) (node (lf 92919941079177) (lf 7822176175558769311768) (lf 92919941079177) (lf 92919941079177)) (node (lf 14295801989) (lf 14161313828) (lf 14295801989) (lf 14295801989)) (node (lf 108807456308923179341512744) (lf 6494019607249497178132) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 2885787659) (lf 1080971122617221136) (lf 2885787659) (lf 2885787659)) (node (lf 61027123601455) (lf 9371720695450234617886) (lf 61027123601455) (lf 61027123601455)) (node (lf 131405532684431) (lf 129751499767816) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129722695729) (lf 107764085456946) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5704425491) (lf 131954482479150) (lf 5704425491) (lf 5704425491)) (node (lf 169328549183508) (lf 7822347321140702724136) (lf 169328549183508) (lf 169328549183508)) (node (lf 974871) (lf 1998860) (lf 974871) (lf 974871)) (node (lf 25502253148) (lf 846777896021721124) (lf 25502253148) (lf 25502253148))) (node (node (lf 10551960982613777399830) (lf 8855148803294062952464) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592287) (lf 1080987063388209198) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401457348696) (lf 104463134605326) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3326245) (lf 936852087995236394) (lf 3326245) (lf 3326245)))) (node (node (node (lf 882795696851320965) (lf 3178861) (lf 8781713129760258621496) (lf 882795696851320965)) (node (lf 8560118009301034123428) (lf 927825091356901400) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 57729796874249) (lf 140752454975524) (lf 57729796874249) (lf 57729796874249)) (node (lf 7181262891) (lf 134153036267540) (lf 7181262891) (lf 7181262891))) (node (node (lf 25840603766799) (lf 1080971123154092056) (lf 25840603766799) (lf 25840603766799)) (node (lf 35737416622121) (lf 7600923336363444011038) (lf 35737416622121) (lf 35737416622121)) (node (lf 62128917192721) (lf 846773496096096264) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507057856689) (lf 15570796648) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10268893331) (lf 1008911876090232867) (lf 10268893331) (lf 10268893331)) (node (lf 135802102669479) (lf 7822239236948668891180) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002143725928598) (lf 801734195516096524) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 9408965512754617893054) (lf 8781695104366632828964) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1400995) (lf 8855211853688846254096) (lf 1400995) (lf 1400995)) (node (lf 69823216672799) (lf 9371873831031705026614) (lf 69823216672799) (lf 69823216672799)) (node (lf 1876163) (lf 846770197963816974) (lf 1876163) (lf 1876163)) (node (lf 3375413) (lf 1153051258388316202) (lf 3375413) (lf 3375413)))) (node (node (node (lf 22541666164741) (lf 3424633) (lf 1044949475376562256) (lf 22541666164741)) (node (lf 26941055131661) (lf 8855301930079440338968) (lf 26941055131661) (lf 26941055131661)) (node (lf 8560262142083443769540) (lf 140749837066296) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13429734148749317144620) (lf 17181212708) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 927828394321764490) (lf 1144021518340046878) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 91882494649641645356941328) (lf 9371900839435329765406) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 16175079633) (lf 1099005861554880520) (lf 16175079633) (lf 16175079633)) (node (lf 9224480056519836713138) (lf 130857453863016) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 84628054252196339615170568) (lf 1144027565989544014) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 466999) (lf 8265069181109560524844) (lf 466999) (lf 466999)) (node (lf 15101272217) (lf 140749299908620) (lf 15101272217) (lf 15101272217)) (node (lf 3482023) (lf 8781478932684030279718) (lf 3482023) (lf 3482023))) (node (node (lf 88859811120682653817520134) (lf 7379562399781945344016) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 175926223028280) (lf 8265096213702441074752) (lf 175926223028280) (lf 175926223028280)) (node (lf 7315693637) (lf 1044938477173276686) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 936852088397889584) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3440975) (lf 855787295239290930) (lf 1335429)) (node (lf 57727112241161) (lf 6715326495137909162008) (lf 57727112241161) (lf 57727112241161)) (node (lf 1614019) (lf 9372026976508780085344) (lf 1614019) (lf 1614019)) (node (lf 16577847527) (lf 101165002326036) (lf 16577847527) (lf 16577847527))) (node (node (lf 92919001391241) (lf 3539327) (lf 1099008067020619880) (lf 92919001391241)) (node (lf 130304812884133) (lf 7379454321087469649950) (lf 130304812884133) (lf 130304812884133)) (node (lf 15839396036) (lf 8559928836122088685576) (lf 15839396036) (lf 15839396036)) (node (lf 1080995317913796814) (lf 101166881374256) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 114358941237384) (lf 1144021519279570988) (lf 114358941237384) (lf 114358941237384)) (node (lf 63225610002451) (lf 7822239234749645635624) (lf 63225610002451) (lf 63225610002451)) (node (lf 1098997070630109380) (lf 11006148620) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 206716105719864) (lf 6567833613938326896676) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 1269907) (lf 8264825971336519286800) (lf 1269907) (lf 1269907)) (node (lf 864792845495894168) (lf 1144019866924613678) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 761941) (lf 1071984262045827084) (lf 761941) (lf 761941)) (node (lf 3490073) (lf 846774597889441834) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630585349) (lf 3408225) (lf 140750106329144) (lf 4630585349)) (node (lf 101716168335497) (lf 774702701878804504) (lf 101716168335497) (lf 101716168335497)) (node (lf 13893181639) (lf 14966718512) (lf 13893181639) (lf 13893181639)) (node (lf 132506789388457) (lf 6567833605142233874452) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11476787339) (lf 878288798956634136) (lf 11476787339) (lf 11476787339)) (node (lf 61026049810471) (lf 927828389891784734) (lf 61026049810471) (lf 61026049810471)) (node (lf 8781650092566125265038) (lf 6125057697579801018376) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13577312605488510795824) (lf 12617973816) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10268876947) (lf 878307492667850806) (lf 10268876947) (lf 10268876947)) (node (lf 31339772796967) (lf 9372026945722454507560) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777863) (lf 801730896981164044) (lf 1777863) (lf 1777863)) (node (lf 1720444884026638398) (lf 1153022670682914852) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 105014032031887) (lf 6715371526736136437776) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823350956087) (lf 7600923349557583544374) (lf 69823350956087) (lf 69823350956087)) (node (lf 1153045214564909264) (lf 130851414065166) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3326247) (lf 140750106214442) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9597689991) (lf 3342701) (lf 1153052358839484472) (lf 9597689991)) (node (lf 8560118009301034107016) (lf 1143997876691910680) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 99135754527527676485877768) (lf 1004400585250062384) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906726059) (lf 1153051256911921172) (lf 15906726059) (lf 15906726059))) (node (node (lf 81604190059559036492267526) (lf 878301993499017246) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 62125695688721) (lf 9371810767442782191646) (lf 62125695688721) (lf 62125695688721)) (node (lf 15101206735) (lf 1153019370268934152) (lf 15101206735) (lf 15101206735)) (node (lf 141303419314385) (lf 2097340) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10671546515) (lf 1080969474624847936) (lf 10671546515) (lf 10671546515)) (node (lf 105015642742935) (lf 7379562415175108132908) (lf 105015642742935) (lf 105015642742935)) (node (lf 729173) (lf 1044928579017981964) (lf 729173) (lf 729173)) (node (lf 141303419248833) (lf 140753864261668) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 88255274378863047984037892) (lf 900799095143514128) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140200686117023) (lf 8855446061760190873654) (lf 140200686117023) (lf 140200686117023)) (node (lf 1892547) (lf 8781415869095107444750) (lf 1892547) (lf 1892547)) (node (lf 3522869) (lf 8707664940288851722288) (lf 3522869) (lf 3522869)))) (node (node (node (lf 40134926082057) (lf 3539321) (lf 140753461805166) (lf 40134926082057)) (node (lf 59926403964941) (lf 8265042148516679974936) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560262142083443769480) (lf 134155385421886) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16175177901) (lf 12617826342) (lf 16175177901) (lf 16175177901))) (node (node (lf 9346855575561) (lf 819747502097350696) (lf 9346855575561) (lf 9346855575561)) (node (lf 106114751766673) (lf 774711497971826728) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085524113) (lf 9529573388) (lf 123709085524113) (lf 123709085524113)) (node (lf 134706416615636) (lf 16376496236) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 101715094462613) (lf 1080980471888609364) (lf 101715094462613) (lf 101715094462613)) (node (lf 3825655849) (lf 9371900847131911159852) (lf 3825655849) (lf 3825655849)) (node (lf 761883) (lf 1062950674377408524) (lf 761883) (lf 761883)) (node (lf 3227913) (lf 882808892198256678) (lf 3227913) (lf 3227913))) (node (node (lf 127005875298439) (lf 8855301925681393827856) (lf 127005875298439) (lf 127005875298439)) (node (lf 106115691421881) (lf 9371954901322555981888) (lf 106115691421881) (lf 106115691421881)) (node (lf 16443580645) (lf 7674701296663068655630) (lf 16443580645) (lf 16443580645)) (node (lf 3473729) (lf 140750106263600) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335431) (lf 3342673) (lf 1098982774628925490) (lf 1335431)) (node (lf 57728185999397) (lf 7822131139562495524888) (lf 57728185999397) (lf 57728185999397)) (node (lf 55531042054213) (lf 122606552645644) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076870068535266164902) (lf 129752305074196) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 6198790635083801870468) (lf 774708755769425936) (lf 140753864818792) (lf 6198790635083801870468)) (node (lf 1062952877763674276) (lf 8855193846986918133790) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100948774286038799349235726) (lf 93467615510536) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1974385) (lf 127555160834096) (lf 1974385) (lf 1974385))) (node (node (lf 3422724115) (lf 107215269134382) (lf 3422724115) (lf 3422724115)) (node (lf 133053122240674) (lf 7600923341861002149928) (lf 133053122240674) (lf 133053122240674)) (node (lf 729159) (lf 12348489740) (lf 729159) (lf 729159)) (node (lf 17114816755) (lf 8707655926492527198244) (lf 17114816755) (lf 17114816755))) (node (node (lf 12684845205) (lf 6346391609265000529936) (lf 12684845205) (lf 12684845205)) (node (lf 172627486720026) (lf 1080973869248479278) (lf 172627486720026) (lf 172627486720026)) (node (lf 778271) (lf 140753326931980) (lf 778271) (lf 778271)) (node (lf 3440927) (lf 1153019372550635562) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483200005) (lf 3514795) (lf 1153025970560024632) (lf 2483200005)) (node (lf 101716168319113) (lf 7600833261072361553944) (lf 101716168319113) (lf 101716168319113)) (node (lf 8486430125394151096454) (lf 14966784056) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1080992019110461608) (lf 1153018271562596372) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 909820593553129611) (lf 864780748853870616) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 34637770711055) (lf 7084369466302363254814) (lf 34637770711055) (lf 34637770711055)) (node (lf 62127843434569) (lf 1153011673687425032) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507192107217) (lf 127555697705016) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14295441557) (lf 1008913531129298998) (lf 14295441557) (lf 14295441557)) (node (lf 93696104730989123407757334) (lf 927836086473179180) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2023635) (lf 1062939679260966924) (lf 2023635) (lf 2023635)) (node (lf 141304358985919) (lf 1062952877159186468) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 999903581552427150) (lf 7822176171160722800656) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4228309039) (lf 9371810780636921724982) (lf 4228309039) (lf 4228309039)) (node (lf 1153045214564909264) (lf 846766899428884494) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3309867) (lf 1153029268155433002) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10134610055) (lf 3441009) (lf 1062953978281427006) (lf 10134610055)) (node (lf 90068884478223274941366282) (lf 7822239225953552613400) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912455614601) (lf 140752455073840) (lf 114912455614601) (lf 114912455614601)) (node (lf 16846250155) (lf 96768029491236) (lf 16846250155) (lf 16846250155))) (node (node (lf 87420906365063) (lf 900827138461597726) (lf 87420906365063) (lf 87420906365063)) (node (lf 62125695672337) (lf 8855337962174994251806) (lf 62125695672337) (lf 62125695672337)) (node (lf 132505178595529) (lf 882808890184990728) (lf 132505178595529) (lf 132505178595529)) (node (lf 8892402629997261095088) (lf 17181425726) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12282159239) (lf 954873085252239432) (lf 12282159239) (lf 12282159239)) (node (lf 9076653869361651925142) (lf 8855301941074556616748) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288921) (lf 140748897206284) (lf 6510288921) (lf 6510288921)) (node (lf 1157564758318907584) (lf 1153014974235623462) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 1026915284316102818) (lf 1143993478645399568) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1144019871287656606) (lf 7822320312737077985344) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1925283) (lf 8707655914397899292686) (lf 1925283) (lf 1925283)) (node (lf 3506487) (lf 7010591507102250238000) (lf 3506487) (lf 3506487)))) (node (node (node (lf 79791760605869320014209030) (lf 3391869) (lf 1099008064202047550) (lf 79791760605869320014209030)) (node (lf 59926403915789) (lf 8855364980474223640600) (lf 59926403915789) (lf 59926403915789)) (node (lf 1925323) (lf 134155989573736) (lf 1925323) (lf 1925323)) (node (lf 69826572574799) (lf 130853024677926) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 44531361898505) (lf 927848736896958504) (lf 44531361898505) (lf 44531361898505)) (node (lf 132504104607913) (lf 7600833269868454576168) (lf 132504104607913) (lf 132504104607913)) (node (lf 696403) (lf 855761998686830604) (lf 696403) (lf 696403)) (node (lf 974963) (lf 2097396) (lf 974963) (lf 974963))) (node (node (lf 119309428007049) (lf 1144037461594194016) (lf 119309428007049) (lf 119309428007049)) (node (lf 466985) (lf 864791188308672558) (lf 466985) (lf 466985)) (node (lf 12765570287955020955674) (lf 107764756545548) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3244301) (lf 1153029267886997542) (lf 3244301) (lf 3244301))) (node (node (lf 8486322021408760414342) (lf 8855337954478412857360) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 141300197744825) (lf 8265096218100487585864) (lf 141300197744825) (lf 141300197744825)) (node (lf 15906676933) (lf 8707800029585975410702) (lf 15906676933) (lf 15906676933)) (node (lf 3178821) (lf 1153035865627951152) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597579) (lf 3473749) (lf 1153049059901898802) (lf 1597579)) (node (lf 57727649128457) (lf 6346436649659320827928) (lf 57727649128457) (lf 57727649128457)) (node (lf 15369576645) (lf 17181696012) (lf 15369576645) (lf 15369576645)) (node (lf 7047258185) (lf 8707601874500905631764) (lf 7047258185) (lf 7047258185))) (node (node (lf 7379454317793767399558) (lf 864780748316999696) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 26941189349391) (lf 7379472335485979164702) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912858300559) (lf 104462731952136) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129856913489) (lf 17181311024) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12013723795) (lf 113262784528430) (lf 12013723795) (lf 12013723795)) (node (lf 3825623061) (lf 9371810772940340330536) (lf 3825623061) (lf 3825623061)) (node (lf 679959) (lf 13959299084) (lf 679959) (lf 679959)) (node (lf 3113068) (lf 846774597486788644) (lf 3113068) (lf 3113068))) (node (node (lf 12617728148) (lf 7379409277394614468624) (lf 12617728148) (lf 12617728148)) (node (lf 12886450348) (lf 1144027563506122798) (lf 12886450348) (lf 12886450348)) (node (lf 1826975) (lf 91268994875406) (lf 1826975) (lf 1826975)) (node (lf 3178789) (lf 1098979475557122090) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221568645) (lf 3178857) (lf 1153035866164822072) (lf 13221568645)) (node (lf 128105521225897) (lf 9371720692151699734552) (lf 128105521225897) (lf 128105521225897)) (node (lf 57729796874309) (lf 1004399484933111844) (lf 57729796874309) (lf 57729796874309)) (node (lf 1080992018976014504) (lf 8707691946493453205524) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1206988890464952330) (lf 927848735823216664) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 26941189365801) (lf 8264961087021922041886) (lf 26941189365801) (lf 26941189365801)) (node (lf 62127843434513) (lf 1153012773199069192) (lf 62127843434513) (lf 62127843434513)) (node (lf 141303419363505) (lf 17181376568) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1237015) (lf 900827140743299136) (lf 1237015) (lf 1237015)) (node (lf 105015777091751) (lf 1144008871808188460) (lf 105015777091751) (lf 105015777091751)) (node (lf 1826967) (lf 103365233393676) (lf 1826967) (lf 1826967)) (node (lf 9445881521099734106334) (lf 7674701308757696561188) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 352291) (lf 7084324422609508073488) (lf 352291) (lf 352291)) (node (lf 8523341871) (lf 9371846809433940754486) (lf 8523341871) (lf 8523341871)) (node (lf 106994141370981130044981282) (lf 6494001589552452780046) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457327) (lf 1099005863836581930) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13356032135) (lf 3391859) (lf 936856487249707076) (lf 13356032135)) (node (lf 1053936882281627786) (lf 7379562404179991855128) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 119310502109321) (lf 140752455090226) (lf 119310502109321) (lf 119310502109321)) (node (lf 7584194667) (lf 114360215797796) (lf 7584194667) (lf 7584194667))) (node (node (lf 113810124955783) (lf 1008913529518686238) (lf 113810124955783) (lf 113810124955783)) (node (lf 62126769446929) (lf 8855364983772758523934) (lf 62126769446929) (lf 62126769446929)) (node (lf 132505178595473) (lf 7674701293364533772296) (lf 132505178595473) (lf 132505178595473)) (node (lf 16846332147) (lf 127557308317776) (lf 16846332147) (lf 16846332147))) (node (node (lf 31337759285257) (lf 1080973874818842696) (lf 31337759285257) (lf 31337759285257)) (node (lf 1515577) (lf 8265042159511796252716) (lf 1515577) (lf 1515577)) (node (lf 15101272277) (lf 882802288551657484) (lf 15101272277) (lf 15101272277)) (node (lf 3227907) (lf 1153018272770555942) (lf 3227907) (lf 3227907))) (node (node (lf 30239724216359) (lf 7822239221555506102288) (lf 30239724216359) (lf 30239724216359)) (node (lf 1581121) (lf 7822347334334842257472) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 1153022669206519822) (lf 1876069) (lf 1876069)) (node (lf 3440955) (lf 1098979475959775280) (lf 3440955) (lf 3440955)))) (node (node (node (lf 110510650499207) (lf 3506557) (lf 1153049061109858372) (lf 110510650499207)) (node (lf 103915728511147) (lf 9371900836136794882072) (lf 103915728511147) (lf 103915728511147)) (node (lf 14027415749) (lf 17181868255) (lf 14027415749) (lf 14027415749)) (node (lf 110621361578709332567834670) (lf 12617859114) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 44533509398541) (lf 107213926809644) (lf 44533509398541) (lf 44533509398541)) (node (lf 1080969475564863656) (lf 9371720700947792756776) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1990867) (lf 1071934784021839884) (lf 1990867) (lf 1990867)) (node (lf 8523800631) (lf 6494019616045590200356) (lf 8523800631) (lf 8523800631))) (node (node (lf 7969822186296669536392) (lf 6198790635077291409424) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3825541145) (lf 1008906378532012078) (lf 3825541145) (lf 3825541145)) (node (lf 2056403) (lf 130854501072908) (lf 2056403) (lf 2056403)) (node (lf 3440913) (lf 1153051258119880742) (lf 3440913) (lf 3440913))) (node (node (lf 31338833174565) (lf 8855391997673941401616) (lf 31338833174565) (lf 31338833174565)) (node (lf 141300197728433) (lf 9371954905720602493000) (lf 141300197728433) (lf 141300197728433)) (node (lf 15369543845) (lf 1099005861957533710) (lf 15369543845) (lf 15369543845)) (node (lf 3342661) (lf 1153051258790969392) (lf 3342661) (lf 3342661)))))))
set_option maxRecDepth 524288 in
private def p30443 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x326291ec523089d48ee27385aea47301ac0b15237a3c6050441c81a70f3b1fd43ce523589d216c2919c107030148c619a87d590d21f52917c831245b21a43c6522b826600928f7d1ef07cd48a61f391e98fd21fc444288370f2620d40d3856f0b4d477e1d791df23d146a68d48882a44f16741e787410b0e06ca8ffc59103161694416888502820ef48ff52258b3a0f3c8555201a4021e4a911c7190e2e1772910c4ff0e2e1b9a90fc79b23de0fa2289c4fb0a25143e20e850ea43b134c23a8488a4373a6c73d82af1cd548660a291cca42f16342c887e9105a21d41f485a90d521c8a90ac7f1236206a2909c5ed0ce5484627d850ea41f20dc41a520d826e144a905c11d062943168628164814310cc2a3409f813e002405052098252141a8ead1d507d5481e184900ea40b1a0c34285dca4070d9419a51fb8b2a47ea900c885105946de2ca91b6a3ff1e4c0d351fd8b3e0f2c0aa81b2a3f7169c4168885236f1e4c44191b6a3f301ec04390e2a3b716548ed50f582a643d28fbc19501a606c28ddc55109ee46ea3ecc7f50fb147d685691f387ce47c641a91ef906e1fc28ded1bd103547b641691eb910a220a8f4c5950dfe0ebc39651e7826e066a8f2c5950dfe0f1c39651e38aae169a8f0c72d23bf220c44291dd8fd20f9a8edc58d0e4246fc43b851910f220bc2d351d9826a04bc01251d782aa42aa8eac2cd15dd474e2cc85b2a3a310bc23750d9a1b21c828e7c87910ed47362cb83a70316069a8e5c309064d47264108837238f21fc39051c58e424364856481d90d220728e1c4f70a96470628390df215946fe2ca87210e5a21dc8dec879110d46ee28381652373206c43c878aa36f069c293872ca36b05240be51b38e42169c86cd0d910ed46c641b879aa35f20d441b886ca35b0f9c8d5c793235322143f451a7829a1c1c1ab51a5875a0dac75851a38b3244728d0c1950365073e01c81cea33f1584288519d883a14423d4c37d0aba05a230ac0730f5221c43b646138c2a184c2a3519b8e0e1d028c0c1c507120d1c2a38615230144462e985d7222146664369197906e1e3a8b7c5fb22dd46562f68636a2ab17bc31b47a1a2aa1e828b4c60d22d1464e308868ca32302cc2c4518f8c9e096a8c6c5d30ce5462e1ff839e909f072442751898c8a0ad40548256a30f03848c2c0570a8d460e05482ad04ad460602f81f4a2ff02bc12e441b881a106a8bec7b10f3d45ee0e486e106311ff641587fca2f3453c3cf5177886600928bac0a7018145ce2f79146a2e315842a3516f8a1a1bca8b6c6e1062d45ae3248672a2d301640fc51678f6a1d8488c475d8eba001a8b2c5f90ce5458e32b8588a147070c8514791890616223b5c76b0f2145862c1848a83b7070c2f981daa2bf17e48aec1c303b5456e02d8546a2b3017c2a3511f8c8606fc053911ea2af01640fa515590e61f0a8a9c5fd03af070c0eb511fa23e095a8a8c035014e44b4333484f823a449a3b2c765109d453e43887a88f5b070c02285ff03b51d863b087aca29b192c3268588a2971ea443887c083df177401281ef0bba0094384914982ae0d6a0eec1c30bfa1b840ee800d0631451e37086eaa28b1eac3d9c8730f6544d611181c3228a07642e085c322694516004800b03ea172c12e51438c9e09728a0c6cb0ce544fe0e181dca27b1ec43ba513b8e761d6289cc40f008a17fc2145137838617cc0eb47b190e21ec289ac1f500260972899c53306b544c6207802508f2122a897d0e3033d44b6060912b909a1de64158778a2531ddc3fdc8610ff5449e370831aa24b029c13780c083ab070c0ea5123838601142ff81d89097212c3d1c8610f45097e32c80b504bd44863ba80c0a23f199c423c7b110e2211a88ec55f0b61446e1468672a23306fc02682ad03c9445e4428792a22b17c431a40e98b0a1222073c0e7002603a2889c1c92223063c18d510f8096180c0f2510d8392438c012811d0331442e31a82350bda0a5a884c191016a1622883c52d0a5602b40588588a20b02bc3278260a2070fac880c86710d21fb287fca2f02522ce2879c2f302211da68798a8f0c462b5a3b3c86b10da1d9c3b488070f1e113c2928166a1fb21ac87dc85b100d43e62cc856509de16c287bca130c42286a87ac0d721cd43ce3128621152d18fe367863d8c7e170431e50f18da60c0a877c2cf05862d5a876c59909f6157c2a350eb841207f465a50e98b32133c23a84aaa1cf06340d850d18b36434285dd0bb037211c60ca802488d711c4297846aa1cb070c2ff81dc8ca7031c87246518ca619442c450e5941a032c50a50e3831e064401250e18ad2060286fc82f21bb21e440d50db832a02da86cc879105d435e0e181c5049543562ce85470e661622409c7691025148629385210e59434e2cd842f08ea133425550d1885e12ba867c59909c216ba866c475090d432e372831aa19332e4662820d19911a4e32a82608d231a4c2e58690a18f05a4862c793110a1e22861c70707b143062cb818b035242fe39681838f3620dc4464179830614cc0bc50bd8166097a85dc14f032606e285cc5ef0c6942de1ba83e6a16b0d841d190b386120cd2858c09508d942be2ae83710e2142b62c8854b0b16169a855c18d036542a62c884c70aae16aa853c5570b4542962eb85c3214701040ee50a1823a0c6284fc1bb039d) (ReplayFast.packedGroup 6 0x4ae609d8198a56f18942265289969e28cc24f928921594ad631e9044a5671f743ca52b182fa06040988af0a3ef167c8fb52af8b3213842d852ad893e2d3c5ab8a3300de166491a89bf060a027c16e8c98a557208443f523b8b3248ea8f1c59123c64a2641a8831106e21a4436878d25111136037855d06fe1134293878f82d21e3c41b886d0e29035e06980d700494aa627889bea51315741bf806f0c4a4a22953c5910b4d4a962aa8876a5470d5439051b7828246da226c4fb0aba0dfc31292a30e261494435886d10b620dc403878f089a058420a81250a214a8e2ae837f00de18940b491990e254a86267848690ef21dc390529f90ca1c3294ec5970282069a94dd1a907d520164348804a5331e3443487ed07cd4a269448168a52f0524048817aa4bb165492e52958e26218c2d9c8850b2a16ca949c59507761bfc3964193832611c2948c67b166547ee2aa83c123f54a3e1b7928d8dfa1c4a8cdc59f07a2466a945c72d077e2cca92dc59724b54a262938712a50f188c3128b60a50b10ac22752838d664a06433886910ad43461da86f906f6165c0a0855d21a216ca3b1c00710561d8a91bc597246d49fe0a08164a4fb01a40b4524d896612f49268b50a4f71b2c08a527982f205ec0a68388a4ef03345994821906e208293ac63d1dd51e163fa8784a4e3127c04f9271199949ce02d80e490172214405527180d201b451a51438b2a1be4938416b838e450a0b0c16b0a36058219bc3c5066d49c633c86b10e6249be8f58852a42b059491687ec8a1f13ec28751e189f646727aec6250ab201b421584b9089d3d463f983ec90b3216c42c4dbf9ea236fc15a8f5ca1933d6c11090c8a1a322143f488630f120fac389821f02d10cde0ef833689af135c86847bf90b61efa8dbc6f915f521de388835586aa21da8d5c3a702820f9c8d591cca17f165c16580c7242a0fa285bd0b715ff1c8457ed1cf0fd52bee1e08af98b2a42fa579c55d24dd2a1e8b68710943f16548f048838a8615041ab479b88ea16222d9c8830e59127e24f8af315f6166450f879b15fe1d3438387410b663bdc38b855f0dd91e6e50f8af315f2127c8fe8a870316165c57d86f9078246dc3968ed7110a22343a783ff10c621d441b8afd1d261c7c3cd86a7034e146c3864af995f62bcc57c8aff0e9a3b3a57cca1f15e6127c8fe8a8707823b0250fcaf3093e47f45438afb079a49c457f91b7027e05044428a1f1032159c1c18af902f949c6579849f23fa2a1c0c5859707420f340d38aff0f361be441b888d0e5948662c79218a4df0594936d1990e210d5643c886486a70d4c2a28354a4331be427b854f24312bee8fc8afaa36716448d9526b90f221dc39052698e96101291ed23d0e1942fe85f81a6a4a304dc92852678c7a3b1a928c14d0ac605f2283c4f70a0d2bce9288a8715e649961ba83a70f2742dc3f487ed110a21a43c98867239a498e28d925f8a4e1c4257cc125026e2be2928d2630b322bcc24f815521560e841e88aff0b2a497c928526395e62bec2c885550b1a169c41688850f26220c9318a1f24a22a1c0a091cca4a3127c0aa9250a4c715542c8858d0b4e20b44428883093e05349289263150d49462cf92512155498e57991e9874e15542c88375216e1fb48f4926190d2149c4338710a4bf220c44287e9216d497637c83a923c1496e0d39259a3560faa92bc4a301cd494e8d483e8a4a3127c1d083d115fe1be439652298122438290cc5071036208443c883710ca221c43f870d0e561a6438e51bfa1c606628b6d0dd10c92bc6043807b004923a637c91be893f23a457886fd093e0d9c18491f915f645b454381450772062c8f7516da35a0e3475e916d1d4147e62c88555236716348d951ef866a0e5c3e987dd90f21f7257ccaf923ab13dc2a7858f0a0d1f4644287d0a387219438851c18612401a8d6c18d0b3e05242b390ab0b660fcc0ce51a589ee162c8e04c35a3f205e257bd1eb10c5208e44288230a512bd638087050bb926ae2ce9225079e15143a043ad875a46b490c48eb8b3213b42b285ae893f2bc4579836b093e2a1c57b838f234a3afc47589ab0e920f5a4d5cafd135643e457a863d0c423ada475caf115e60dac4758af795ee2bec2cc856715e22bcc24f8a870b62139c57e836b0dfa30d4388855915ea13bc1c489aa986b0eb41b5886710d21fb48ea4af795e22bcc24f8a87075a05142cb836b0aaa48a2577c58b2385127e5788af306d6127c1c78ebf15de494c4d5874923be2bfa4d5c9ab15e62bf418282df1d1d2bbe5788af306d6127c475c38f186a287c2ae8afb0b1a169c41a83a323dd1fce3fa87f2893f06342cf8af311d223ac0a490ab21ce495c2b385b30b6249444d584e715fa0c143a982df0e761cdc6168e9b15de162433d849f15ed495e57d85550b22167c0a490ab07422bc4579836b0b1a47cc2d352518b3e052487390f501a6494292ac88b1023216c40852538b3e2bc437e90f915ea156427491a30b622be4299856709ee439c50f80db02862bdc2c9842b0a52208c4428863215d49468ec838902f9493e0358168a49b1a1c2178475095142ce37e83672165492e2c886fd07761cb48f685a6a49303ec74f52478ab2188438951b78782062c8db51fd831a47f2922c5530982168a906c4fb2419490e01d807b2483438c0ce523f80d6)) (q (ReplayFast.packedGroup 6 0x1945a94007800e0c1407681fb1d6a328c1218237047a024c76f8e5f1d2a2d3c30f80370c42427c3d082e6800f2d54003802b153a4b145a9890512123ad40328e14822715d424b4065a1ea04ec0998025071605548fb402b9466155c0a0927702c9001e9628b5300c228cc5aa8557060a04940ae8eb5000e2a7461d8b550b2216342d28ee3105a1d6c40582f925763a540898b4f018a036c5a88b330856208c24d86fd054e0a945a08ed1067e39c2003d2c516a600ac519815d024a01845aa855701da0c140fd8907120616342d28ee3105a1d6c88b869705f24aec74a8113169e0b9c06280650f8a06940c38189000d4b165aa911f2583162c519855725814b0e2c592c18b4a437c28352bf8ca21a3a3b1c76310494af6383874082c746e40b1514983d24522958d2b10e194aee2b091e0a54b20a49525131969e44c45a850e5808a439293bca330aba48b493b52b18a461122952c6210e2949de41885aaa497445c41685aaa3ff15742d551fba23e2d4a8e2c65d091546de2408588a31f11e4012518b800e1dda8c1c7a50ef2030a898c42b24ee319a88fc1291465446e01d803f0a21443e0ab910b80aa151a877c151004943ae0219130a183442c31e4c678b26319a85dc563256122162c692a490f316348e247678ab61d9a439c59f217521c60c591b690d3062c8fd43378dfe0cda433c55723fd21862aa924a90bf09bc88f485b878243020e7c5eb039d21460e3918e909306f48c148458bce106a41ec28d2315192e325911a9077081c8754837859643ba3fac20f221d06a62cb81a883c306f40f045ab8b2216aa0f2c1bd03c9078e0de81e284af06fc12b4419881a106224bc593092d141627b85048b5316442d4472d8b2a1cb20d6c597035906962cb81a48357165c0d5472f8b2a1cba395c5950e5512762c9849c8937164c24d44958b26125224cc59309311f963fa87e48f9f1fd43e74577906e15da3c1c8370f05202641b8808800f2184003478790c21e1a3b7c8610edd1fe643987f8905721cc42447bd90b61ef23c0c85b0f0114a64348528905321a443347cb90d21f2a36dc8790db51f2643c87c88f7721e43dd475f910a1d7a3edc8850fb51f9e3f38850904f1f9c42248178fce205a3ffc7e70ffd1df6415877c8ee320ac3b845bf90e216fa3aec8710eb91b6e42f86da8b7f20ec2df4825907a16fa2bbc8290aed1d7e41385768a53209429440078ebe001a957c6f915f7062c57d41e7837a079a922c59124894ab62f786eaa52f05140d3c597034d49c62ab85a58b22169291ac01b0635143e2b0850ea4430634905c14903651cc62ca8730a15f1bf485751a18b3248d28cfc569252d46262cf91a0a2ff0724905516989f6467a8abc1c522d144d60df9188a24f071c8bf511d838a455a87ac59f21e9439e2cf90e6a20b071c88250cf8392449a865c1c921951a4e0e386928853103c21446e789fe1b9a85ec1c72179048e280812283b3070c0ec41f7838a07da0fcc1c503f109660e382588b6b16642da45b18b3216c20fac1c503e907ce0e281f283e307140f8451589f61452288c4fb0a2112ae2cd84aa8b6f16642db4437882210da130c1c704c1096e0e3825a84bb071c12e44ad8b3612b2254c59b095112be2cd84ae8963166c25847478b3a1d1a39fc59d0e7d1d0e2ce87428637072418d431983920c6218ac1c906290c5e0e48316a143072485041b78b3e06da0d8c59f036106ce2cf81b2836b167c0da47418b3a1d023a2c59d0e8931a6380922084bf071c12f480784fa44d22d7c565219d113601291d9028e05ea182c44d1466127c18285af137e01a48f1809f195a0dfc2d789bf23c62d3c312855d0b321d245ac86f90e262194435887910b6201c7ae8b5109b644745a984f70b1e31a28f1c5990aca13b42d845af8aba0dfc2cc90f909e62d3c88e862516a613dc2c7871510ca21e463443058b3228cc24f8b570c46478c95489bf060a01a416e9271199a3fec2b284650b5d4aa62cc84e90b69478e24f8b570c4628cc8f189bf060a01a416e9289013e18f466452898aca4aba926c0e90331478e519849f21f22d3c037863d16ae188c65291e30a5e16b476f84b716a243a490e80d9007e02728f1d0f92559475e01f84888373167c0dc50ab8b3e42aa8cec59d2499429e0a08143153a168c5a0504f824a0662633c1a50aea125a41ac0150279206e2ab859102d248bc853478d88ea122a303d28b16b111361c8844c8b4f2bdc38845a38b3a0f448eb444d893e28cc5aa844d0b462d3c2c691e28b47127c519837f16aa15845a985a30c0e4aa22d1c56116a62d54519849f0c0e1d6a226c49f14662d5422685a30eb616343038b5309f6127c1bf85570b22169c41a8831106e21a4436878d0e22149c0b281252339181e27b858d0aae42b44178835106221e441b8869103621b43c692888b47127c1bf85570b2216346338b570c46411482887150bde219c31b88690b96181c4188673209e168c34d904aa553127c5ab8623208a41442f786e90b9a18da904c58d0df24a92634c81b2411319e24f837f18ce31a42c685570b22169c4178835106221e441b8869103621b43c6928916a61c4438a852702ca05a409282190a22448c797528986fe14143888715082a149c30c816900c201a4954846a889b127c5198b55169e1894944844d16a5) (ReplayFast.packedGroup 6 0x49dc24d527d86fe49f298ec4130b114c6e20a8488a5230f2494853118b161692983c687095142b690090aca5a70b3c0638104a59301ac31090dea4bf0efc92f5291818e06aa8cec3bd0351209631686310bb91ff641287fd083144be005912ea2db01a4771837f10da465c0b44ee386fe188c38a4b5781924b4c24c4b5581920692519c18b14652d4e0ec800903e92bce37e814315e526fe3ff87a6800f001c98889be81bb065406e81b096a310dc2a3402b828a00aa57cc0c915f12d3e8b6870c953b20a440285290e26113c09f835f260d26fe5aa9289169e2d4c2a6858f259204944df8a9d0a0e2064405800702922d549448b4f0ace16c42678b510856139c5ab84b3233a439a4dfd2c916a62d5400385670b62133c5a891a1137e03242c79289169e10ac2738b570a9a12cc9488ee310314b6e96d81a4a63317bc85c93178b9a1baa98ac3970fca2202989c47909192d560038b55262304dc964530fa41e4a9a986c6df0dd54c2e2138510a3c3158c09b91e0a6130d9c388530780c20602982c14d03014c0e21784a8a603020497fc14b02f54b7e31192dea5fb02440bc52fb89d6122a97cc5310a8a05ea97bc58509154bd62fd8428a5db03240d44b5596aa4bb496440d981b20092979c475026a4874245866b08514bc690e847525df10a42fb848aa5db2d4c856882f21ba2d4c2c5854b25214bae312928ea19b1344866523d80da189491e52e9811e05e2973c14923ee43d48ec52e5893603d435852e38dfe1cb2483c8051052241a970c14921cd4b7e1bb8714a5bb15140c052db8a4a125a96cc3b903164a5a96bc14b08994b5633b849b09321494969c57503494b4633b872b0a46126a967c3b921654a460928506a387014c123519d818a4a4424d511f87a206ca874c3790e212d66064885a96832a1c2834b3380d6241a519c3c1253920de955871c82c7470c44540079466058c25980070aa2155c5a991a316a9001e41b8b570966001c4df8b3316aa468c8f185b10b6a2d4c5a7852f0e92163c25c8b5916a21be423a84a90cea1ad43958487110e10548744b338966001c4df858d098612f45a78b51233a10bc23a8b59095219d49538b33105a47ac1df872e906f12cc00389bf098e13145aa8b41169d058e519855d02c5206e24a92550e55058e0b18b53223e20dc40d8b552597139c8d1481b9466163440d511f94662d5c41b911f0b1a2d5494492caa23f20dc5ab8a33223e4b2e5a792c9024a0de431087670e293b7e9168edea5930e7c0d0511fa51220dc5198b5510371694418882906f21c44293881a906f4b2c5aa858d1466001c4df806b169e058c5a9856116aa16944188829245a48ac09291e082c728cc2c78837223e04a40b18141153a06341cf819ca23f163c00389bf146601ac5a791e325912d062b285b0906f001c4df8a33223e39c45a092cf031a05540d983d10ea62ccc18088371d3d4b3e88f858f14662a740a0812902c7058c28352cd8132054c02790e6a5934b245aa511fa23e2d54965ca33000e26fc0359289169d447e2c7911ea593169441790dd258f163c0948506a58b14940b452c18b061232946c1eb0e12185a88fc5ab105e437488f8506a5171c1c1e887468057062c01551ff8df247fa633c1410192319a93bc8110f31028602b80a0a4bf19e4397522b86f2497c0b251ff8cee1caa8dcd1b902c12bce1bc812915e547ee2af85b6905719042f086270cce20ac42051c3902212628c7c6f90e5544c606383c90356060c39650efa3ca2bdc85750e9a1ba141286fcc3b2332397a853c03b01312426383910f12113b8e948880b09353b7e3cb880f18cd3b468c785889ce330ec8cc90ae9cbf0dc49464e1588f2122261dc14306e205a257cc42b092d242688d8098920f188491e49038bea19ca409c4150a090c160ab90ee800f204c00384b3060a28cc8d191a10b6a2d4c2a4890305f21d245ac858f03121be440c90dd103a47ac432887b0e561c3438e86750c32197436b4903a34212cc8d18b530b6a1524297852b25122d3c2cc8b57096e2d4423a90e90952031406d8903153924168d881aa920705043a987350b1206140c48907103106262c785070a0a04940c44813860a240c5aa8007096624144848af9169e12d45a882f9022a01f4044881295f30c144818b55000e12cc51980930c6611ac20a841d16a6155c2c590ad21be1412481cb55000e12cc5ab84c109762d3c5a8842f08ea240c2544907a22e0692481d21d0916107c8b5481388ea4874871848b0222066433580d5245610a2376d1ed254d187e3e890b28b23126c92a872e800f001c27485908c0f204c42e459194662d548ff882d101647ac303813f0a4a149c0a1814116822a742c88b5907a21c1c0db81b3018a036c2c38b510dda1d1a2c8c5912515181e5198b550aae47fc418922d0c0e0de40b2460794662d548ff882d23d6164430f8527214e181a30fc1250c3e2a743e2c18d03311e860a780248c3f28cc5aa800723fe20b440591170c3d1bce37c872c8ddb19d424d461f89ca134c89842e78a66439a003ca3306f2001a153d16d0a09062620a924c830f11d4254415d8cf6126a01bc6f30b8a1bb2003c037000e28cc8d18b5300cb15442c785072376437429391c2806f001c8d191fa80570ee457c400796aa001c0158a9d120a242475a8e152582))) (q (q (ReplayFast.packedGroup 6 0x508e0259422a877170c1305439845a014ca1bc61103e950d62ce859f07b150ce02581e6a86303b4073542f809e03aaa16c59b0b3a1a42a15c64504ad50a63008626809b013415c9422a84f0bc43a8542596120f0454454238c0a0792a10c64505c1507e33485dca83b01641ad5119a232451489a541b8b361674a0ac6552829506635e8690a82f02bc34953118a964c42a0ac6110d294ff6054829f05c34ff417054138b36167434b8690a823184488e540f8ace474aa06c3bd0316492aa05c3231e750cce7969043042a3f7a198c3330a4e0cc2a04c16d023102ee01a8419225202eaa03c02d213d501602f80590955212e2f494011096199aa01c60128054ffe05393fea80717949c994018066427a9ffc64505420b949fec7b304ad16e62dc85bd0ccd4fee3ff8772a7f3029c14d8256a7ef159c8d0524b819212f492581a8a7eb19f439753f3885612d424b53f18ace05f29f7c323063e3c3a804d00906460c7c79050099e560c8480453ed9c36399c1918ebea7d711842f8803f08514fa62a984b50b494f9e08d80ad00494f962a985aaa7c7137c17986d6a7c304dc0cc53df9aba3c4c13b8feaa7bb188c3108b229ddb3bb474d86a71dcd4e8e37c93a2a78b04dc2884cb990b220ca658c4390c6932be65882150412087c6574cb1996208641018cb899634f146585287a50e127a9edc03b01394f66799826b1af14f569ec93d51a9609b469953d584de4f529eccd7d1e6e09ac7d553d78c42256a9eac2771e054f4e4d5838c9e973f4c7f0831f063a400c71b93731e353c2e7858f4b04d23c6269dcd3b1e9609d478c53d19e3634f413a8f4ca79f0e4c74653cd863a399a9e5d0bd0b114f267da8ff104ce360a8d7d1af0e254f1e32a825aa78b083c77c4e8184a60ef474053c384660752791c5f921453c761b18f1c9c77402c79183231c754f062fc81d6a77f157c8e953bd838a070c12453bb808214529dcc041008a14429dbc5c30d1d4ed60fc87050c221d1a9d9c829215d4ec63cc88110f2e165c064842b0a5215c424b53af8aba0592964c55d25914eb637093ab8bea1baa9d4c3170dca1b8c3a053a78dd617ec28853618dfa157496cd2d926c21e5a9d2c5f90ce6174c85284850dd614529d1c71115ee1caa9d0c61303f10a8e1518e76a73f04ec0d040d7a716035c238d38b036e06d40a98470a73b2bd43a2539b8322063c9ccc08900fa00929cbc4e502294e562ab92a6a727189c41387a6a52f14cc2a1846ca15b42b494b520981264822859cea31c220c8472e47d9a5261f6485953919d460ff4756538f937e10629c6c4f102291c9e38883550e4d4e2e0a790aaa71306340cd53878fae2f22967c627108701cc3b888428faf4b3c3eb92d8887710ec28247a182a61e829c2c54f0ab229b2913c74d23a614c42999226987715740358c3a950f2a1c28252cf828a4b3a9bcc58f10ed3f363108fcca63f0c241dc900e8faf46c43eb51bb819a469698f81aca02f063c0cd49ab935600dc0d083fd1ded2af609491ba93572af44d583870702182c80b9379234a472450751a587020e1c80b93790c1604941af91a5237629629bcd1f91791405e1c3860b135600dc1c0917f024a0d7c37e938727124e149bc9016a7131bf41af9344a70f1bf4305937d15c64e162c68876a70715dc43f50178772405a8ddc1410b1e46ea55ecabd27031d349ad537f81d61374070537d8dfa4d129bdc7190e8d4d0e12c8158a6631e8c3bb49ab870e2af41e7818d036a48940a7813d00824cc40218533006e4dac1c0917f024a0d7c9b683fd1356474c38c825d26864dec2c6858f17922dac9bc8f9117414dee392887b0f960c9c83e83931f914de61848bc8a6870ff44d585830cba12329a0c5512393163c8e492c6a6630ba41ce91058522441414c4f91876e094c7c852098c6613c42354abda41204941c3838106be4d0437c9345157a15743e38a56957b0d7c09293410df24d1438887c710c647ac39683a107822af40c6936d03660ff429991d2a4130e041c381250c160d7c9a09209266121862c68860a6631be49989343179105660ac937b26f23e1a9bdc26504e2352a9bcc26b1ab9056678981591e054dde13282731f554dd61368fea82b3099c69941198232056241ac00910694dce02093718bfa44fa9b7c3bf07822aa29b6c18d03394dae005801b0279182e2aa860aa18b0504862929ca6d32bdc389460b8a9e157453d46098c1618242a353678b16141a9b2c30913c14d8e26684888b6716cc2d2536190521c429afc14302c94d7608e813ca6b700dc77b53599d820fdc76753578df24d129aac5a70e594d4e90785a4a6a31c448d7d1af0b494d3e37c86fd17a14d362ae8829245a1c4c2938164a1431b84850534b801609729a4c06b19554d1e26d85b48fb31f6444753458a9e4d0e2c78b408f8f472c94991eb0f8d4d0699e8a7f179a4cfe85791cb0f9e21ba99ec54f2677163c99cd1c90a0d4cde41087cca66b139c2da50b3877642ca918d2930dfe0eec9188888a02f405c1f790128f870b8c3d9c7b30f854cce37e93318b4e4a4a997ccef191203ec6d0532d898e16a28b4c095070a05348704423884604ec8b4532b8eca199a423c667108e095a2d9c5b310594ca630681f8a64f002c04c5325859e19e43585323815e0092990c4a309e945963279164a63f) (ReplayFast.packedGroup 6 0x44c202ec1f103e601743095559aa6e0982aabc3f51dad55562ae814102cd02d605a8260aaa710cc8b8555184be1622aa7d3dd212d55360e181c70521552e1c0824eaa930f041dc8bd0a173093c122860d2171450e1679142aa8f188c59055458816100c1e68750a54b156495255438bde4c5c31b55418c9e0982a9fc041027954f64388a7caa771d3c178840aaa7314c42998356aa1f14cc2988359299a543aa9bc5c30ba61baaa9ac0c9092d1b7e36f871b0b864c32a30c3c128c154ce3a692bd879a4af2823d0471d7153f637e94fca9d70dfc75f50479c2e057c653504186f20ddc514415186a60d6c0a8831aa01317340fa4e3f9fb6410435090469c73091ca75824e96ab05045aa4e1fa01238fc70f831d1c710d361a6834b0a8d54c61678b7eaa5f1c1c3a2549da93a1bcaa96c52d0b1154ae37094f6aa5317d42fb8514aa4f21f442c86b3058a292aa92c74f2a474efc9ad54c58b2e5312a90c54f0ab22fdaa8fc54f26a954761e3951b86ce4d5206cc5f9227d035606a80d8aa3317f48ae53558df24d52a8bd19724fd54561db8ab0aa2717d43745511886a12c29d3d3a70a25543e0f48024aa1b2bdc379550ba2622dfa8e1d1c3049d54261ce81a0aa0f0ef4a2a5505873a52baa79d4f30e41540e3ed8398a26714c489951c3a3860262a80c3c10de549a61e69268a33f4b9c8cf54ff82861f62a7ec6f917a553ee06d90e6a9f320a4984c6fd2611014e029809aa9ef17f437554f5877a2e9aa79c87529e30f048f586f2a9df0ef4a7454ed877a2932a75c05303f14b661b392d8a41b158c906535389664d4aa74c2530731539e1bc836714b5539693f922f2729538e88d817aa9c30d5438747ef859a0e9433d83e50d6221643f754df82822beaa6ec18b217d4a6e1d9929aa5070f9457e871ea3a30b3437c8679076646a226ac56509aa474292cc0c7076249640d54713a5061c4aa6dc3b5143d496e0c583a724b55366099813b0049535e1d4929ba53652daa6ac62b0c5e488a82bc1910339404682b8fab07264042a69c41109fa151a9dec5c90ba218d49de42a78a9e0a9a96bc53325ad011e11c845b008d3c2e78594d304e609947e254d39ffa09b47c554d18b86172c31d4123828e048aa67c5870331340e6848d0304e6341aa66c1c9038a0d62a65c53709fe0c6c1ac54ad829a52b40c0543d874e50f2a64c54f0e211c5644387dd072d01e68e985b109da1d4a03bc077000201e2387c70f0a321c52a63c7d717710a9e1538714a98b062c3af52d98dfa4b62a61c14d011e0e140c048378a9e20daa60c14b010605eaa5fc5330b614aae9558504a97b14bc2d8546785aa0f9226ec4dd0b6214bc29984ab0b0a06c2a27c6230c422892a1ec3a307522b0a425c277109549f62ae927c9ce315747384ee38aba3b8a86fc55d21bd42fe1d890bea7f3513ca1e537584ce4fe29b7c26526e9397e1dd936e8db7157472f44f989f21b6aa04c5fb28cd4f0e0289408a70b00f49e152c78aba4e1288fc0af04b115460aa911e839f154496341bb8376073a422c035108952ee37185d30b9a1a3c3728746a433165490c54b98abe1442a5bc3a90de551fe1c1814d27e11f8e1cb87e30fba46c4443947ea43f487c0d447058e0a1c0491192050e8545c627d9170a96b015422a8436a92b103c2ec85c7292952cea588917076e24baa58c3a50746244aa57c2ef053152b62988358a91b5234a5354ab81d60442a54c6cf022918e60478638a94f17542e3948b294619caa52c65d2915528e207841309d61222a46c2ef073a103c90e936d29195286390887f1042527e2a78506a93b221c8e7871ca93749ac44352a1881e104c95054998abe4842a44c4130baa10442e784dd291113be20784110b9e171c2b284ef08ce11a40498636a92f103c2ec85c70ac652563759210a92713a424454918e361622a47d0d927c9523600885d5003e171c00c826101d60a44086808f22b9522e20784130919522634684a89c8313942444e219c76390418e8e20a90f1a34258548584660762a41c621117951d6a37897b0cfa249aa37c67b0cee24aa9ebd3d712e932be2789474907732bca37883b1dfa084c65e5481881e10442b4846ca7b34f647d3547f83160f043968527034d51f6a3d8f9d04e63e12a3dc26504da3f6aa3cc569081e104431990b0a8ef167427e841128db1c1ca3652ed87824bb29e2c563278951d62078411012215a423454739ab635bc1348d48a8e3104c2089306a8df32bc6648f1504023d6aa36c14d0a8d3c761848f1ca8d744fc174915ca8d30df49d748378b1e20dc28354678a1a10a2a32c2d70cc61abaa31d463166e031c4e15463819a518a961c55525854d861b89360a8c703244de5461877227925a9c60d044617cc5a9545d84b2096c005945ca8bf10a424447f5837a1fd28d4c3eb23521cc2a2ec5c303b1516e626826b183d5166628827518c1515e009825ca8ab062c94e477180e61dc43d253ff84ce4ffaa29c3b9159d217e2f3885ea8a3190c12b544fa8860efc2ce859f077a2b3aa26c58b10d1512e30881f2a89301640f85443874a510aa23cb8701922732a22c6410ccd510e2ce859f074e0ea455a544180a607d29c1c05303e11c9607780b880e303bc02480708c8f191c9c1872480571bfc015543f8f4a1de405c543d8b3a167c55583c1171d)) (q (ReplayFast.packedGroup 6 0x560232fc67517fa043408a80c5094612cc602842b29ea469228ec199031e06442c29509294e4aec27582fb25f6045408884892a52013c28e8427221a02742ed86eb0fae144c49a83812a1d15de1e0935482bb10ac0ae451d820e013c2c290e3084e1222216c141218e0692186c08906f216349ca8831245a20b488b855d028253940b4812500c206640d08185034a031408683fb07fe3afa044d265061a29942aa808914c658fcb208a5e811315542c692650e4221fc90785a5117622dc21683771446022453392450976297c53084752c8d10b6932858d0e4221ec414887f241e21d445d88b7110a1c3c28e94c508e6591c52f92450c4a299c0448a22861b49942ae9645061a47245f3430da4ca59141bc818b0aba05042cb81a30aee15b4a17875b17da562c092842d0e3e0c341c88b1b20a2188c98b9155208910b643f887b232e20a4aaa870f00c218643108bd909ca583a186c1fb024a49941bc89471296198c32f8661000e0bacb248ff70e1e218c432886d10161f248cb832706565554186802d213e01843cf810d022a4e5c2df80c509a62f64216849717c13fde31086a717b213947fb56498cba12cc354848f22de400aac5d2650fae2ecc0c58199299e4aec2c28bd90c42570c3878bef10c6219443587070e7e445c3ed91cf10b22e2cac586750e3e06b41cc865d053e122c25986b0a85f25344a4808907222c6cb0a813b285e457c337839f000e0734793542f89d6122c2c28475285e0672b0ac4eb2c2915de4a6894910ee1c8428e887f10f615dc41484730e1e591c5ec86210c4a2fb40448b1aac8f139420e8488ac8b1634961d0d92729461602d9184a38b4b0c41b84b3238948de2c69236ac871b443ad56418b1a15545778721024a21fc955920f09664f92b1fca6514c6163427292ab2c7b0494577559ba5ee0672955d2ab033153962c694e4a55716142448721082a4aaa335d0f92b3613a495481990ea6161497d84890cd61b2c214803f022958ee2a7858f2546565a975c55925d558e62758114ac6f19d4afe52efa5de1222b1ac6190e1d58ce8958666ac630b2c082562f8b8e0092b16c4eb022158ae23a84d3091558a63f983e8ac4f139c2d852ed83164bb2b12c2d507d1588e06480e71b6558862158448a68b04949a2561f8cc61c7ab0ec0930229586e2aa94b4ac3304948ea56178c4a1c3aa4fc567281e16c42738752854f163c38782a710ca105486e8489293e161482752ffa7c2158c09b93c50322063c213802515e24bfab0ac19903421614afa56138fae2962b08c41d0ac245dc03f8468ac1f1074235527b89d649ecafa8475285d49ee275819d20e240b40d0858502e249ec97d542f89d60e7cafa82f321e611e4a178114a207440c387560d812211aab05c41d25763854abf408989d60be408a808900fa438c0ce819929b2582623c95f4aa9f18f4aa7560790f6581641495b8ac07163c39056018c7a4152affc80f093557f626794bd030d487e16f80c9243d57ee26785b0abf31094a4c55f79d7a4c6475b557f884655fca6c55f1806e160c98684252be157d61cf95f38cde122aaf8c5f5090d57be2b68720a96b163495353518b1a15549a846078d62181c24d4f518bb652d48df814b21d90b6e1ba95b905b63d4443755ed82520192af5c749266957a627491a28f270dd43c955e790b221f2af2c2df1395498628d9260abc718f4774954717f2189459555e18ab2577e31095c2ab730ddcadc55478c42551aaeec3671769576e1658b94abb30b7c5d355d786f60dac58855d585960b6458255d38eb631f2958c559256157461ba9034ab9f05341c2817eab9b0f4c3a055cb95fa0f92ae4c6fd0e4d571e179938ca0330d7c1b39229029a2eca724d0191c920c847a055c5818e03245234b598df22d62ae1c6f907821bccae0c88910521c32adfc0cd130556f63b08776ab770dd492e52b18a0a207c86e90fb10ca4ac2adcc6230e1d56de8818710ab6b0b7c1f6529b85964a6aad9c415089156c6955871e90b71be442d46db8c321b6a19dc33b0a8d56be2b7926aab5b157c2895177882245daad5c0371d7956a632e871e80f3159403c55a7859e2e12ad2c23f0721568e31086b2a68f1d249a355a18e0e1cfaacfc3bd171d554e18287072aa51e3e2ae806b0c421e3aacec2651e79566e9df91a309e61d4aaccc8292b2f1bf41b58710ab2b17b431a46158fea012c30a5593859649629d9d3b30fd9564634980b503221622940c70f25021aaaac7c5c92b1b176c375558b874e56261de8b8a8cdb170c33682610525561e075810cab0b00540f48157219e0d72ac1c06f02d14c5e2e09316ab03189475b557f860a554aabec37d23554c5698a8720aaf7171c2ec86ea9ef70ccc7a481ff1ef51c2e2e785d90e16534aa48c5d90baa104ca4855798b92174431a55778b8e173c31a46098c1218d28abc24522ae093aa66c1910b020534a6694d3221e4762a43c5cf082217542099486aaeb17242e886369683153c5a05573809e0382a8dc54f2a3555c61ad83530e060c6a9c6c091271955be513806d131955b64d582e9081555ae0738da0aad301b467446b78d6e1cfaab3c6f907824a52ab2c5c30b9618daab1c04122b91196232863caac3170c2e2871aaabf047418d555d8df21bcc3119368a28718848a1555b8aba49b4aaa41f18282) (ReplayFast.packedGroup 6 0x4e1c59384eb267a1394092841f07fa068220fc63d2a9e425c5fe862516590a9e932812d011210f480c84e5012215a44a6894925fe2f9c2c7854f054e1864235846f082a108420f85350a7610cc2188a87089a438c37c847917de488c2c4443da4ca04b40448949129a4bfc5f3858f087a2f0c239c125294110f6096926517b202244a6894925fe2f9c2a780370b1e13dc2cb835f08e62fcc3ad8bed2a9e1884047838525621c3c6768bb310c610f437e814510452fce4a6894925fe2f9c27582a70c4a0c3458d447386be25344a492ff17ce163c2a784b3054e10fc3128a8716361bf41c28bb2825b02240968b67006e11cc2b4809109ca4e5c59382fb05de0bd497e9229025e150c0a5846908de107caba863721d622de2e5867288e704b40448b67006e16342aa88b717e611cc3c34c358ce63c2a239d48d0966356c09284728f970bec08a812f15e211e43e54bf38b1a155459384b30f0d2c9e61a8171022a0fec2009070916f04b40448b67006e16342aa8cb50f0e52342598d5b026a22dc9788b27098212d46014b2797f212ec5f948b7a91a12cc6ad858d05f64bcc08a808f1f3612d445b8b269f372c84a79837717f61d2c8284d5b833205e45e18585010e1724a2f4cb596ce00dc2c685550706531c3c383830966130461a817122fe045417d83fb07ea4c7c5e54c35870e0e0c0cc81a10b0a063c1fe8489062a394481387ad180b0c847a74473a3aa206427b858d298a11cc8e24bc3986a06623c3d0d90b4904b6044878702590c36047830c8f0f04942c694a116ce00dc2c6855524ca068c3eb8721176221fc43d814d241e20a42d2878722d248a458c835f2b7249ec5f4478789662f5c26084b517d24bcc5ef412d81122d9c01b858d0aaa03b49328199299e06842c28191031e0e7cb0a82630eb639446cc803101861ddc3c3812d238e0c2e90788210b4a1414259931a825b39440ad8945128604b457887d729e60c2c0bc92f917622fac81383390e812d9e9e2920d292e4bfc212958c92cf0ddcb0b48b78e4218941bb94e08fcb193c85e47cb89d64bec244865d082a56c2305c6f3237a4752186c2f902290226044830d23f2062c30582fb05de0bd45408a4b147628a41de82532b720e643f2886e8c170c348fc96130112182c25984eb09ca2a045378621116e0e743e58a3a916f55141c092668f97188433195270e3d182e18691f91182230c04481150222013c32f819d033204943e5860b267629ea3e5c39d1476013c46088c329b2292c70a80af077a094c8b78fc907e63eca32fc58523ae438a28ec66f033a161497d449d8b0a0672186c0890aba0c3424e80370a3a04943e582fb05de0bd432f89670cc61c7c43f887b104220a48ea92df16511f2e24e8089061a00dc2ae851d106a4dac0928379034622dc32f87cb12ce0e740ce818f027a010c01d921d2b0d259e99d8b6a916f0494275811500c25554aad878b0ed61be486e91cf10de47543878c0b0c321c7c3a5865d0db114761bc855d2a1206640d094a70a3a197c45b83fb07fe414245bd4a70a3a161445b84e5272e01fc045848b0912438c20f85d70ce522de1bc855d116e198c3e5871f025221ec9528bf6928f1884387451d85f6147232fd1c9181114762c284eb25f6045408884890cba013c01f871f21c621fc4b58821039d127618680890a3a049424e865f128e0bbc17a89670a1e139420e95371206123a4b3c37927ba1c3c432886d239e465caaa871f0cc6127c0378b5e928f0224186851d0cbe12740928379128e0e740ce85852c8e259c03095550ed621bc38793d70c424f744ac939a92cf0224186851d0cbe251c1ce819d0b0a591c0c2849d06f205040868115018a12cc269896702821f5c5e18bbb16fe10ac591c3bd0cf646924b3c11509660434062839d033a161c2c281852a8a0e049ee870f10c6445c0d683a1080e1d4438387470cea4a0432e94af12971eb42464947824a1f2ca5389468f970de42ae86630e3e21fc43d91970f9620a4aaa832b0e1e42bc96f80610396186431093971776552c5914947824a0de42ae87d70aee2d245b9894700c255543b5886f0e1e4b7c310849f01262d7a4a3c707079a242c09d9397021a22dc2c1858508f21d040ce94d9060a0ff4a0e465f893a04941bc818b0cbe0bbc17a8ba716e22cb41de8253039a0e6419587cb0fbd197e24e87d7179e15741bc8577181e1c1c2ce897312ea04ec09284fb0cbe0e7482b92412a8a55fc1c08bfd165a18f4312806f20d6336c285910e8cbf15741bc8577181e1f5c5e78b710cbe0184aaa878b0f92473c195871f04e609dc0e68d5b07022cb232fcb71079a0de49cb810d223e197c1c08ba7077a094c7cd47898cba51cc13782751f09197e5fe8b71165a18f40ea8625039a01bc65a449d824a0de427594a305f604540888061018a013caaa955b0f121e2c3b585230df2202c8e7886f0e1e1864390871f0ada197497d86d70db211e423a86750e96536424e89668a3b022418683790aba0504a8481992576533c0d094a70b0a147432f87d7116e198c38f887b10521c3c30c862127ba2eec4ac939b0702411c17a824f274a045245bcb5f0c421c3c432886b239e43ec38f865d0916123425984d3082a58845b3465f830a25cc5fe87d70aee2f3c60783cd0e0e1d043a383fd07fe197c9cd8b2d0c7a)))) (q (q (q (ReplayFast.packedGroup 6 0x2cf287fd0ff28c71a5c39493bf0ea64ccc51794f928c62a6aa7cd3bf0d2e1ca4af48753137a4a2459a92c923fa2cc2a31d0ff2bd2468c26781a30d2e1ca434880e728c53cee8098f3b063a40b229fc179030204d429c853f029653e2a35c1c32b7e51aab40c59f031a4c7278ec1cd1e3959fe18481cd1e3d59f609a81a0acf749dc8f694b68e2315741be8710acf31d349df5677870649428dad22127120fbc8da5675895212b421a80e0ace700f40ed4f299e223ca41048efaace3395c72d821d1cc159be0c681b4a7bf59bc9ef82711af959be13b82731ab934ce79b8d3327bd59b6b36821504223adab36ce97042e3a3a5a8c61316a159ae1fe8390a5b3195c12d45a99016445c96c451790a62174405920f0b5216ac2b68517092959a6728905106463d3ab33c4fb09fe1bc296dc4c325b558fe3838746a3531c1c13086570e7d137606d84dc8e5b0e0c91445738e5a22244468529236215cc0d64b578cfa0ecc16591a8893312f45ab882d093258fab32c149036d598e2f793170c751eae3d587f908315986006800b050609742e9831aacbf00a42f0965d888a10620bac05700b6151c0ba838aacb70c5418b80150b9a07e2b2ccebf1d1e0ffc757565787460f9ab2ac37307cd594e3279126aca31d3420253338b2a159c37c93331672468c2599289099e2cd459b86210cee47fc2158889103615c454e53338ace48642a7812528fe2cc4b288a9b029205f41af9332aca31be48f2888910521c349448621166943fe0ad8b3921fe4862a31d463166e19dc6d7564f82ae0d5ab26c18b074e06a2b25c36107c52d5e405911716ad58fe2d485ab0ada58fa93bc58d0b51044e089882d24ed54862c6945ea7a74f4c1c554c18aaa5482a21c56929814fe6a2193f8816b196405a4a9d8ab22a72972c4bf25c9191e3218646a2db15748b6523d8ab248f2483c54d120d48ae2ae922aa24300d489053b189724ec2b24d39f2481107e20f8488ac8f11dc32d5641813e33b2b0bc0c9173d49de06484bd2c2e16ac2b7856d0a2e06a493b9534ac7f146c0d244998ade16a20d2c0c9034a1262b14d62910715886337848cac2f12f42d481131059585636786c3091d57de33784e30915477e1b091dea5230a548af82908a4347ac88b83c90a424a42699c2751a65578e0118011027956fe00885dc964326dc0358b20ab6317cc85153f58a1a56c2482c90527e956ce70a94d8920b22340668904aa230db419b528f88ea544286cd28f21b22f6a947c4c1251d53962ab94e4ab63240c246558da5222e020d5c019003e104407084aa8227202c88b80c9035606a42928112ab17155ca5a55878596278a9b3c55526cd29461bc836714a147c68f885aa9fef18847fb55818ad251daabac0ef19c1553e1e486f285930b24082554b87621e4a98ec4fd2639549e16083e8aa1f131c2d554f9a1c61622a7ac4bd17a953ce7868f4d04de34f235bc6c90d6d531e2e385d90ddd5316343875aa95f0de453354a188ea12b2a2fc6630e4550be1ba8710a83b11d4268848a931756fc4c5540989c61b5a9f2c63308cd4e96099813b060a55c23cdc59b0f354b5606492d485770b3c06383c90cf20aea9cdd2bb109e143a9cac627270f106499cc7f910812d5e0648b56a63f1554a5a94f910614c6e21595b2a61f16ac983c82f25fb473c96f4b5796ae149424d46b38cc60b5c35952f38ce20a642ff848ca5e30ef491b52df8b1a1c828cec18b23394b761de8b80a5b701ac08247458e0e0f343a252d981924b6a955c47509a24c1a8cec0c723394a561848bb0a1b3130486c43998732221a5a7cb4f0a0d4a3e25d8bd4a50316140cc527b839a3cba8ebc13702f147166349204a37b14c496e51a58c464a3a382c7050e810e663ee8398a1d7528c4a850d9896a2f8a86bd57921ad431e1bc837714453dee87c8f7aa033158c9808511084e00927fbc061089d3e6e1b5837d14b13dee274819d0b0a4bba6adc043281132e613b8e98996b1fc490793e4986b13042d54bfd8bfe10a25f9c7e70f5d2d9e3d68298964f4c3c3f84b238df24a52578c04103a92af626992f0950f153c96c496b99721ac22d3c6f90b4e52da47cc3e11d21205602095188cd704940bc4165811e0452044c1650a9e163c04484e90cd61f2e09293388cd7163c955416582ca4fdc044416582ca499453195e90111181e02c81f688e717dc2fa9210889b20d4075443d8cf6181a0d2c8150f3a0692219c4b7085603345914431ab2a17b445b441f8bee19ca0b2c08902ca49940b483792342157c94484e917d22f5c31080372bee578c7748243047e04520b4c379157905961bc80892bd64cd427991a3028249940b486f90aba49b40b2416997d619ac092806482cb13ac0b28169024a01840cc81150b0a1b2c24542a797ba0f245c2412d877248da044c089025a0a9c5b380370862107c97e9229024a053499e9386883f022409682a716ce00dc21884330b1e10f4239948d16ce00dca8492e903422f0c485841f07fe17240e181c70bae30d221ec58f2a42523417d84eb022a356c3e5808f0b9217440e281c312b223e431d86251ef510cea908431291a25ac9c38bf7178604bc2198c090c42570c60583cd234e0c6c2e285cd0c6a3ba2219d48d12d62f0c09782fb09d604540478af1165238541bb862527d6410a218c383070e) (ReplayFast.packedGroup 6 0x15bc390887710ea146c30f43978dfa0e5c8f792610fbd3d469328ac115ae2b941ba86fd0ab24de277fd26511c53b469328aa4999749945594c2da4ca269a03bd13700ed220e2ce858921aa1cdc8658882828f02c40724077a37e503c3a687490ace5aac2ce84e1277a01dc0c69221029206c40cc85510e721cdc0c08135025e534c61681751da101deb5584e1281e1d2403b8f512632483203bd1bf2d56138426793f703f6056c0a38135026e01dc939956a80ef00dc6b28ff9199600a403b8ff3090a10a47fe85ff1e3209dc8c189de828f503c3a491bf2d56138426793f70e9a159c0bd93010332573c0a38eff062a36849399279134e266c4cf83091f9949e693287d713b149ce68a80ef19312aa61d383a3074a2aa2918d129018102ee22280baa37f503c2b391370e9a49e409b8f50a3771674a365179831a234c46890e2a26f3d4459bd6ab0ace04dc90693a7262e1b742678b369ea300dc74e4eff815a06340714b3d967a395a59fc26f1dfd22de2e088b6967b39ec1358d149677115c02a8436966f159c9e29495274e446c7a84b35829646fa598caab07722dda54dca2f21ce0f4a517c14d02920f4a4dec6d30601128659d84a1145e4a2459a855b167e2cf459892a90b6a26f425984cf00d62cdc310842b250a200488b880b18ce2a6ca7c800706020b7c74f4b31967e2cf49448b35094228bc3108b310e9a001c1be9137167257a42af89bd060201ac16f92b719323a3c74b8243093d44de2508a2f06fa4a2459a8b3f167a1884387886521ba073a598cb3f167a12845988a2e967f128451796272a4a57ac2af8007167e2ce487fc37d0df253241d4950c966343fc59f44a19e6e12845988b3d0ace474c8bc800706d64a248d08b35137a4a9416f87ed07460f92250cb3d0ace474c8bc8007251246842508b35137a44dc036849ea2f34ccc3a68b3e8943159c8e985b109664a248d084cf166a2cdc2ac86210856113c40091eb23fe2cfc3a684a122f2001a89bd137167e12848bcd265153544de0a68567070a05f40928f37167a518c90c8b389e6f159cb134f138ace530a735d2d9278e1cfa590cb2126ee4dbc7c34b219e263cdc1348f02940308d489b49ff93fe0d9c1bc837716fe292c58283cb22d20f3417b8ab1172a2ea4af08ba693ff0fc41fa8eae93fb0f3438391a721961d024f9c02d286645e484f49eb85124e1202ece6b00b9277e2f482772801058e33e80cb02c61caa4dbc371248d268e21591ba931b062c97843af93be268c8fc89fd136e26340a083af255e28021d7c98d06f20ebc4f5874d006e41444d585af164259024dbc9fd075e27ac4db8a010e9a503a4dbc9fd075e27aca07874f251227fc4f98559136d277e4ef83af23fa27aa4efd23113be49cc4d15231a462268c4efc7d713bd48c64ef898d02860d9418492fd2462280297ec9df131a0ebc4f58365244e22144fe471586121c549495273875e27ac8d6814923fa27f491289df10c2280281bd2fd110d27464e8903707e20fbc7f0503793a240dc1fd8ff093a30ff41f983ff1fad0ebe9398a0113a20ecc1d791db13f9527e2ab92a710721fccb2a5273a4ca268c1d7818d0aa25aca8c4c3a507cd0ebe1d789a32d5a1e4a1d7c3af13fe4624b2b43afa312277c1b591e313e61564af58a01075e4d528c4c18d0aa2280437c94b7111220a48c48711131946260c6855107be527a250c56702aa166438383d10aa259948c485810b62151c2509272ad6b017c0fa565793be1bf41b596b32cae491c94489f2acaf21bc3f989df26bf0d84b2b4b278b1a155c593935ead67277c4fe96b186c2221637e8884ad5f0c2498a56ad87622742b55c5670b611bb62aa86ed296d5aa604191d8a3e3055485549b7ab861f5c311862113be27cc8b489b68107052c04190e0a2cf0dcc2ab91f107cd1ff620687fc91f33b0447c8eae9093459c42456a78e761a42ab7c29b05420a7c7368ebb2822368a590d56f164201bc03489f2aadf55bc53656a58be210a22dbc5670b6d46061908e649cd70d148c042a98cde123a151c2a91d360a8c6d742a9ad4a0aa415c8e6aad4b36841528d9ead472f6425c8be0ad4303cc68a569f9d3e36cc0788d288f5f1a6ca2240d1815244d4068877d0f6d00163d787b903ca001412b53e782aa58fc0dcc58703714d7e1b49656a49f0da49af408b8ab6493a03fc115022206740d0808b00fe4f9ab08c4e508464aec20e8e1502665844a6c569d873a4db27bdc4e91ef606740d08585008612227bdd5e91ef54f3e092947ea37304a48dc81ce9c873b5c9e78eac9c7b38f41918321201938f6721831d1c79386e70d83211d595a6e66e844520c9426635086a721315a6604882ef272d5a5e37e836f110959c649b87d711bd46be2aa91aeacdb59b4b3840778bc6111403b93fba7f61062b4ac01f003a004cb245693a2be0a540ea56919d6239f41c98ea0ad1f21fc9079310ac5f052491254e3838658bc8ae41398ac604e4a71568d8dc20c5ab45ce9b0e763a7ab44c18b028a0ee40d6568788ea1344af950db89f6167c0c690f526da0664a6c839d01a611e486d92d90b115a16024802901de01cab41c5e10c06111c35286268f57178c3d587f4abcb4414020915f22ba0a542e195bf815e09829efd5e5170134ce9ef8d328a4b146c292844ea9f3489c59f90ff2a4a)) (q (ReplayFast.packedGroup 6 0x13f4a484a5ba7d219f441691eb0e55278e1be926328d1268e2678488925b031c1e481a88fe300f40bc47e386e604a4862443ba81e017c3a94327925a10ec5608327176a1f8c52d83730fe222043f9918917011fc61938bb508762b043f18a5b06e606341c59603179657a494489e3177a0664035813b259a326a3f1c3272442017c1ea47838f061fc221dc327176a068c0c583a72afa296c21d8bcf00be2f4c1eb94f10fc61fa443a83e7063e580c7098137179510ee19391e917690c9e1938a5b087659145e7493da56653a221dc93d13c610ec5e9874d255110ee1938a5b0aba24f44f190f9177a15cc56081410b2e1be4af48bcb2a0213dc2c788871112570c86e843b0a5124f62b98ac1064e296c49e83a113462f4c54d879d111e1bca54dc1412b19268e49e83a10ae62b041938a5b0316268c91b8bce93470c9c52d8573158224f41d094550f2e48b40a0874d0b5e2ef4a73808a927b15cc560893d17a647e45e7874d25ba3b5a49ec57315820c9c4388a5a8ae715cc5e7858d064e4b0c52d4573864e296c2ae922717a62e04a7383bf26a90c9e19388e90ae62f3a474c077241915ce19381370ac646d456091e1177a24f44f18553098616ac416911711d10c9e5e589a3158224f44f183df0a9e2a6c5e796ab25120c9c2678bbd17a62f1421580c90ae604948ea881923d6553c5c0457387be0c9ca7e8bd30b2e54041e088890ae620a409f926306be4fc254dc879179528be8e7960293475a744d149bd9f0e0fe47d749a3a4422e040a491ad179e439c49e89e31696447c161825315de04949c483f307e23e324a7d2d70301250e0c692e7033124f69fb892da3f22f3a474d19d17011cc61df867d0e61220e251869090ef1274246484b877a0efc54c44598a8e11640c04849839207141a948238bc65972407c58f11d11cce92986f28ba31b942c44437874a549a213c37916810d3612f864f2795092e28784f482eb4744250416d863a408202fc05f00ef159c01b957b026e109c2ed93a680bf159c19387df281e5aac3a4874d00ee4fdc270805f031a161c0c2920d02da065c2e88437029a3ba47a8862115a62ae4554858f2d5d05b690681a1024a04d40b6863d2aee208a0b6c16d15ae2b940b7c559267505b68358621267a2b4a02fc567281e5aac3a4874d00ee0c9c9fb84e1099e06640978137006e05b42bf85830e661cdc8659221033204dc09a89bd21e2039c13181fb033a0a2441e827f2916123405b84292d4a05bc2e4880f21aa476402f835d049505b62b3940f2d561d243a6807727ee133c0cc8137006e0c9c2708199026a167498e90f1104626f40ce827f107a0a240fd8263101e05b41c2822b02ea4884073824b95523dcc83b8df11f66180c321884882eb167439d87391536092c2c48175028d092e63c8c1b1886312c63d86430d32212a0b6c199026a167498e90f1104626f40ce8289025e05b40c08081045a092c383835b06b2532c1a6831b0b9a2cea125c59d04962a6c07284790b120dd4631424ba4422aa4ae8416d829605340b68a2f276a092a411d579047e09040c0853f08f24b5a407cfbf1b223d2484780a70bd200cc84f93310181203632180a7018244f412b416f826a05bc0b690d725ad1f7e93283268ba317448784713828a496a2e8c17b047a05f22b7c4ff06350c9e9fb9289064d10de31e823f048205e2213c567084d0c9e2b3940f0e921d34b5584cf086e01dc25985d1064e27bc5f18bdb08561c4c5da8823159a48841d0856e8e270534878838524a205f47f98be8864f10dc259859d064e0534383947721e20e140c0817d010208b409794cd23b2532c23c88828a3f43f47ae4327857a0c9c4ec8bad175e1884215843d16ed11460a481b0887b032c21e4327857a1bf41b3851f2612163c43590fb064e16142c38191031a063c3ef86210e261974246948b082a11442248061085614fc5ef8389026e40623efc7d7158917462b3854f0ab224fc5eb8427a78a04dc59b8427166a05ea28fc3670dfa21da21bc017039217242e881c30bb624f44a795790dd610dc2ac862118ee483480e8f492376250c190892d0b1e1bf45a74077a5124fdc3ef80772d5612cca07874d0e92159c267851f031a48842a883a10ade203419385592b4e279a406c9d9059e2dda193c367261221943e490dd0332049409b832723aa4a522b7cbdb176a57742ac86fd061221dc1cbc56f072d147e28f89ef17c62f6c566842b0ab2208c5da814d1346203440790dd1052259c58e838524a205f4b0c8be8934727bc21580c92a6a126c2ba856d0e422e3443a83bd0542540a411c5930dfa051498488631016208c2b895348a3f147c7e648038d3a1c7a28fc803029a147c16789a3070a2e14928817d0ab22e247f9c1252675268e16e863d162a2c5c2ac8621019210ac400844f01f6348228fc9e713d22734215818b0c42165c1de80cd0cf6268c24d851f0a4e2a7440748038fae27645d68baf0ab21884064842b10021124227841501f64f1401b8d2690032004401880b239e57bc24b4fcd933a0b3c55547df80ee4fdc3ef82df059a3f340c692210aa20e8430f89ca9f9b01dc9fb87df05be0b349328998999749944cd47df80ee503c3a487df031a48842a883a10c3e561c9ef461f86ea0c2437e861e8fbf01dca078749185a0b2c665461f872e) (ReplayFast.packedGroup 6 0xf2c1e78929122216ce2a7929315ee4c221b1c3cf074216dc1b1835f166e2e942aa935486c716dc0a491f707960f3c1d0836311da154c59b8b7d174a1bfc2c685b291db48a448c891b21762e4a2dbd3f7166e2e821cbc56724665aaa1b1d3f706c6248c492894286c716dc0a4922906c60bec1cb8b9109762e5a1cbc4c1096a2e721b1c149245216dc25983cb072e045404788ed096a0d8c5bd48ed87960d8c5bc45b7829253ea1cbc4b3029247dc177811101b60e5c2db88ed27ee24922dbc1c3038e248c14883f30b6d23b60a491f705de12cc08880db072e0454047922907960f3c1d088ed0a92159c5108b7f172a2c141b78625164523b60a492e702f90e5e2598115010e48a41cb88ed123a2e4485d84c1173a19bc5fe848e91db12cc08a8087245223b425a84bb12322e5c85d8bfd97fa19b42144a2197322e7c25a8ba891db12cc25a84bb05522e5a1cbc91b096a247a1b1c39714420d8c0e481c311da59fc0e181c907de3c72510c3cf15810d8e4a1818d079e0e5c51083a1033a06641f983ef00820d8a510c3cf07420e5c9b683f307de07541b1ce851cea28841b1927a9d0b293c58481cd06ca3cba3e9c7d511124b8a1cbc49f1d0a0d8c0ef83b706120e5c198926b0fa53a16b4b84a09d070914994824e9ceb4a4c44487d50dfe28d2692c62116452f2e1be8b6096c718843f74b618282564a5aed10f2236025a5adc06b0c421314923886b10da43ec8cb8524968707fc7ec4a9f89e6468a51ac1430612480a4e0c383260905d62b3874f23a5040e9448103281e017cb558b63096605d400391ad0e9e2a7c5b093f7099e23a44e08b5b16ba2f2c0649219024a51fcb448b4282eb040c2b381752c4e2d820bac3df02061a5c21d4103a512040c5b095eb25122d8c0818b61146a3494003837d0aba589c299935524ca0e848558a9e82074a2451a8103153e050469280071cea270416f85a106fa49642504103a51216840ba8b5b020619ec250417582ea133cafe85b50b621cec29990aa82074a2469280071cea270416f86970b4212fc250830101960e9408141759a4a001c9448a350b4205d45b14e75a512349400391a101122a7caf48b5d0a924aa434b87530b46580c5a1959910f539ce2a795c89ca70ecc250472fa4a61cba0bac37d02e9385e9328a0a9a4b4a2451a8d251382385c54f92a90e9a21c45b14d259a4a2a7c70bd22723fa2d8ca7f8b429a4b0504692874d255e2d8a692c1a301da16d4267962316b534862ad92389a3b0f44a97408b819212e421581411dbe022a689d3b926e12d468ac8b509a2339cc10b8e52992f050ca8843578b9a1c2418d835698f71c0418b4823805e208a32dc6830cb5220e7b282151eb120fe1b991b88ffb139424547f78b0206723fac18b21891dfe01d813c885b173431d43e380d2062c21643358746481a187c7ed07c506be0d780ad2cea039a03acc970efe01d4689826f1c16347212ac6010c4e20fc8a782af0fe901d664b877f00ea344c1378d211a2609bc32e826314022f7a03acc971a2601d419a41dd8da61d6a03ac075088a385c68982690cba077474e89eb195501d6689826f04d2345403a8e171a261fdc137826304aa07544f581d7001232042e081f50f56344212ac41504de19741318255091e346c1f882fd09d60bfa12ac2ab05660ac46888d25282233ba03acd1304de325c03a802f1a1e09541378233190109561348255193101d664b8d1304d209bc03a8d151a1e180c18740759a2609bc1348d1500ea344c137830f0fef325c3bfcd13066b09bc687430f8446344203ac1fb00ea1eac2f38d1304de09a464b8c8104aa08cc11e8c7b08321fdc8a7836703c509561318e57007a4dc474e407583f6179c689826f0c8609a40df8c9704aa0ab415782ab00ea32049ca86970d4a040c1198d0e8207368474d8e931d2a5a2c441407580ea21043fc882280eb012c2f3840d2d06208c3fe87f70ffe1bdc8a7875d0ee650cc03a807302860c3c1b88103066a1f543bf47ab888a00bc3d54e178cba31e2705c26321c9344e32e8c971caa077474541e78096180c10781e69a0300f40ea4c9784da09dc6894c7b9cb609b473e41dd84c6454c9b9937103f6009c022803d1a02306c64b8a01044608c47058e871c2e3b6463d8ee5208e39d40df80a7081a180c02580750eda453c3ae9433022e0cb40ee8ea89c1709bc7058e831d0a39f473484452cbe057c02587ff0ee601d2680c1fb04c634045ef8d231a3a320450082230462179c6908d111a2e1114025815f27f601d263ccc791a313d4611e81710721325e653826f192d3d2601e94849b23557c8898198996b39fc1358e5c98f73b942228ed898f33b241378e7e98ef31dc68982651a1d31de13882671ca9312e21c80989837306c13a826f1cf5306e74382671d312f7e68a8d2304d2344a292c52501152f4e8809596979f1d4c8e947e3874e062c3f14bcb8f3a223c3cc881101924b424dfc9bf03752f160d094cf07fa1d025ded0a703312ed602293ba975f15442c3928a975b1e842a34b8187061c1c1ad4b77876a1cca0bfc1370ac605fa5a5c2f5011e043224dc42b0972126a2c8c67d0b212d0616583e8967712d459d93f31022222c3794b3b8aaa1be42b685b2966f04dc2b191b4966b0dac65a83ea963b439c00c801f01c92b060c6859f1537))) (q (q (ReplayFast.packedGroup 6 0x24e04b846880f30e3c4a6855503be024c45084bd00f223cc2c685a510721e1408982c91175044e049896302250e3e233805f08ce01e44798093114222ec034837f0032004404b81130b9e171c47585a312a218dc1c7862319a1119e56081138126228403c88f303be234c06483e31176044c4a687df10b62552089c0c907c622ec27e8411097a044c4a283c1077220c44aa892f100a46ec7ae8569127d0f8e2ae837f07c5024e03c8093129a247424c88f303be4aa43a4895109de119c311893f125e156425b92eb10d643ec942806f27ee22ea049c093123b2b0424c40938aaa01e447981df0126254425d84990b1a16944188829234a2472233c5d50b9e1a3c5d740938d2e43aa03cc1df00f2228404988bb08ce253452d840f241224fc25a9307128b103c98893c51289296e0ef80791142024c45d8467129a25442c9c4bb0a53155498744678b32159c789808911a6052402f870a812701e445090eb0baa007c1308079114215740498467125e1bf41b885930286245c49786fd0d2e077c2ea85cf003207e434785288b271a5c0ef84ef129a12ec2c691ae8a5319ec34b85932aee24fc7de8f7918ea10ac25b82ad0a5257fa233c0930d2e077c2ea85cf08ce10e4abb89170d1e19ec7734759a9724dcca4c4433831610ca233c079114224fc23385a309330224469446783be1a5c277894d097617542e789550d161d6433b84e52111024e03c88a1081e1864310893f01261394235416387a24f9a03cc1df02c6254403c859d0932017c45d840f0822296c30c8621127e1594270846694b71aac4a2858f0aba12fc3908a5b10fe21ec2b2880910522ccc49f4a5b8aba1c8428b88750dea148c37e91171016534c633892f02aa234a355c55f2929145e39091cf253d12660b1895100f2077c24c867b122d12664a8894d03be12fc28b8945262220b441888331016201442c8867127e126445d809529021864a5286aa8933077c4a884bf129a145c4a29311106220a424c88d3215e24762d1892e8a2f253425f840f278a22ec8548517105a20c4405880510ce52542b0893e80f3077c4a884bf12aa19dc8c7888d241e01e493b894c80f325440ef89550cee463c44488051116204442c886700f224fa433c4bf0ab21884215891c82c7077c433895502c62d642cc801109fa00648bc949082c7255437c894d12aa17542ec816328f222ec38d94df2d02234a0b1c4bd127e296c2b68163122d296e52d8916963b103c209962092e3103c208897090cf219c475894c92e3159427693e491d71d2407681df00220064a0788bb11d624fc04c84b900d6139c672486783be12f42c6886728f2523c49f48678b1a077c25e88bb24e220c441490af125e22ec48b88670b46234a0dcc3d1233605540dc42c980d2245c06582c88ae747f42b9496983162d524b2c40f082639024b1c1491639250620984fd1267065c2c448f783160cb401588f6923f0c8c75047cf8f9e2202480c155163923de4bc8971215a24ea46cc3a5124922fe2d18900890f103c20984868f97168ca58461f86120e8c80343438746187a0efc7cb12c6077c9a088be83bf077c4a0891f12d20d0c46c8397876a1e4a1a1c8f712ca159c2cc814929a62de449991f121ce2c741a1839696f323dc4b285990ace052448f832d0e1528bea648a2f10c9247e47b805f12c923de0ef894124ca236491083a111ee476c4b448f783be250493288d90b465ac449941df83be258c3e5c5d90b8e1bac207949923f225920efc0230bb20c6c2e780190a06531c3e5893306ce0c2480589ab11ee07dc7b081df123d1f2e2a780230bb20c6c2c78b790f96140ca6380110b8e2dec89f839d205a391c18f901296f738ec710831f06423cb25bcc54f0706472445f4b3b847659ca591c0e521cd2bde2cf815529a528d65038aed0192301a510cd311a9209b46b748ed874a2ea2430c64326e91bfe2c6968f0e410d8e1b188608797153c984436387420f2c1e79289173223b45cb86f3110e473c2d083631726163ca2f86fe86c70e841e583cf25122e644768b970de6222c42c8363139e16848d184b3099e2e4433b94650dff5a7425043cb879e1bfc1e591ad149d0f2e1e583cf0dfe2e0c4768bab06c64b244eb46ff8dfe23b41e583a114420c9c37986f915ee1532510d2930dfe26de2c7949a8a9b1534494c6210e19247697292848dff247447683cb079e2e8c5be8ba50dfe46b452446ff8dfe4a4c4448829136d2476476836307960f3c48e8b8313ae2eac59b92c9149d2476476836307960e84379891d11120c9c4ea922d166e30ec526491d8de6156437c86212b8124660788c8091db54944304885873a54ea430c86107960f3c1d090370de64c7c5c1486190c22cdc1e583cf07422dfc5d4951b174121861e583cf11da218448c8885170521865208861149d24661d091da91db0f2c1e78b7f175253fc52545b78fa228d21b1c3cf0b6e24645d483cb16fe23b41b14919a5520fcc9b64363879e0d8c52783cb14820e8438ad2930e2a56bc44345b786c60f3c1d085b70b1a2464527949b25c524662db888586ca2212476c3a11ce916de1b183cb1482155c48989112392436c5be43638b6e05241e583cf07420d8c5c1891321ce53ec8cf91ad018a2dec5bc8b3b16fd0d8e1e7836706c646b44428ba886c716cc1b145b786c6) (ReplayFast.packedGroup 6 0x15540ba809703160eb4011858d10d22324096893a8047008c2ec831900f2175400f874b03be0e847218ecf073a09720efc18b034601e40ef85d5003e173c00c924b04c203ac0fc8e8d1d9e36cc73c82ad073a529c44d43ad812605d404b807903be0eb42ea85d90046007c24c83cd04c20c6c72144998b1a586c434882d1192445c4b494a311550eb61d68497905a586a1d6c74b222e53c44649507125505d604b8093031605d41d68975118e48dc1de8926875b077c2c981750126025c4618141034601e40ef801f00324abc4bc83ad0c324f5c2db8965019212fc4b480e30f321e0424b9361126d125e20785d90822171c1e6849700c211b42b089250dd20ef46f84497a5a624921d6c1750126025c46183ad2a0e24921d6c175012e230c3cb882906f21c3a16cc2d90c42189447e42d992be188c47a41758d5617642e386e900f2025c04981df0baa173c77b874d0d163bcc0ba946f12f505d637c867729be231a04bc079291a05d420793c50126068c03c81df0baa007c2e7801901c60b6434583ad092e025c06494751b5d025e04b88aa892f103c9e285d50bb2171c2cc947f0dd21c6c4a08ecc875b0b6420793c5298e0eb42cc85670e1604fc6d892af092d0eb616c840f278a0eb41dc88f6875b0eb444e42d9881e4f143ef84990346531cb3882d90aea03246d845758dfe0eba24cc5d900460e0c1e6831b234d05d60498079004605d424c8575291a22ac3a584ee8aeb528c3eb889c89df0e0c4fe44ed877a249224cc0190126068c00f80ed01c6077c1d6c0c9081e4f14a638db082eb01e40ba840f278a024c0d181df003e0064a5180e3012e03241e0840f278a17642e386e91be2381c1f98dec812f2294a2683ae8127024c04b807923f2549446f4093812e01e427e801f0032167c0c68093075a0bec072966f079e52421d6c18d0b3e13f4a4891fd244a0f3c3a58533081252549e942c99fba0a6c7b341638472558a04bc07909fa025c2cc8163244e12620b1c079012e1aac0ef85d50bb2173c2e388e30dd24a2446b95770c42425c3a6868b11ce19dc849409783be025c46f859311c5025e03c948b0baa171cb4e8672812701e4a46896280f347e40b1807903be024c04b80ed0592068c064964d0f3a223ca5b92890aea56044bc42c982c64a2404b80ed012647e448088de812f47e42768162812747e4049816300f2077c04b82c90b6e13bc44e836b075916de4b288a485930b2425ec7d7064d0b260c583a7243d025e8fc8163012e4a2449b4097a3f2024c0b180790dfa0dac1d184ed01da025c4718963118e16dc8ee409780f2058c8fc84ed07460dac37e84bd0fda20a494482c92992152404b44ed92ca4a2445244bd85be0faa1a0c2df2c950b6625e84bb114d024e8fc94a302c60b64049807911b2058c16c809309da0d042b0896d00f2230c1be858f15fe0f9a2bac163068215844b68079118615743f188de868301e446188a506fa077c00f80190aea25e42ce870715ee534c46f80e3074e03246d183411b4d15d637c8b5712490b66276816300f213f4208856923c651e465791bb11f622944bc837b05b2535a276c16300f247e427691e328f232bc49b95d711f6229416c89630e26237a276c093126e230c234c55d05932f4c9af4093a1f2103c0088411003215944b884ed0125058e0b182c90eb655dcabd909723f24f5a164c59909fa0b242348499831a5242234c2c902c601e40ef846911c625eca5b888d236228cc46393f725da229a234c5d502c6173c164868b2aee01e40ef846911ae239c25b8621296e19dc444888b210a2014408885909d2219c44a446980f217540b185cf05921a2cabb81df08d202240ef801f0032038c3108ee71b5619dc24bc0c9115511a64b094b71116223440891b1146622f49fb96ab114612cc96a42c980f20b2402f88bd0aba1aac4ab957d2c06235c43d85a31052565c49842c982c601e41648467881e104ca4944379e9a365c1358fc68593007c00c82c92d020394873966f0a661cdc8e942c980be004400c80992aee077c2ec801f0b8e038c35586e9059255f444a88e300d6188467342c98bb2171c3749577112222bc46380c9290637fa0b1c07903be007c00c81630592528c233843701c6017c3a485d90b8e1aac3748469112222bc0648e0688d317642e386ab0dd2004400c805f01321d24abe889500d633b221bc749003e006421b44678bb2175438d96810d56139cb55846724ca22ba233d57d11ce236c1d4880e85930b24a5188a2859303b40b180790592235c27396ab2afa22f2164c01f00320b243a48437a3a614cc59142c9ab7625820b1c16323f2256a0b1c1632946077c25a855300f22c7416485ab10721fcc21b889b2cf6589449583a70f962332164c1df096a154c44c88ff05920e94a0682cb166a22fc465438f84ce34a2164d67b121d058ea518162855313ac154416383be10ac03c88a509720e3c16484670fd21fb43ed880b23d6201424b849b296e3d742ba897911f619d445285d5003e173c00c8261124a03941d282cb29ba53a446f890d02c60bb40fc8dc5055e36fa233c8a5003e006449280e5074a119c1b58937029a537487388de871f12e4461837d00d60e3c4924467a8ce2c74486438f874a0b2c06596310f060faa164c0cb1249044e27e84110ac646ea04bd49512d9)) (q (ReplayFast.packedGroup 6 0x2d3e1df83b716252d0e17491fd07192cf62009556966b021c0bc4b338ea616d2598c0b509152c8e17d9638960f063495c4aff829205ea57bc4cf0b692b064658f171f1209ac6b14aa98df24a8ca64461f86c2187a52dc6a710bd28ce18e8f4e93fb42f4aa849e398362f7a10fc277043d230e55488c3076e0ef455b497b944209bc13b8f0092f33f7c7e8831d1e3122ae37088aa92e30ff474f444b8ab6201491692c5089525b634c944492cb179c01a841890571a64415496392c6328c6d480f51d29258e4b180f9020232224b1cc9901ee36821dace95194603ec68f43b187620ecc1da8aac87632e641d88ad892c317e41458f49090a0a2c89c9123046a11ba4afc5e50432427a4adc645055e095a26dc0a7040209ac26d4615805218524abc0751a463a1c1358e6292ab2c1c26389ac92a308a4a0847b38bf20a3c85142e584d203d414f85b70f660b924a2c7852abe3cea49dd05d127640524a0c7170e3248149ce493d818e0f8a49dc3931f5d24c60b8883a925f3cbc18f8f2492570c9c493c7d715d124960a68b5106b91d16b0392de89df13bc3a248ff86ca23fa490c3652395247e83e903507fa416a2f8c5f10bde4842277c383117e13bc8d38409023a50e40bc491d86f24eba48dc00d01351cb60a6872c922f0c245884913874a2832487c563274d241602081da8adf14042b74901899e1e3247fc30920091a861438850854b0a9435048fd8afa13ec89c845b091513f60e384ff09fa193c2fc85dc91b745f4a2847e787e6236a2dec5bd26e91a8630281e28cff191447b86a10c021ee43f3867e91f70a84a1048f7854250aa47ac7ff0ef6030a479c23903b523ae2f282030c06189a473c439013d238e27d85010eff05c43bf46ef89fe13ec2f786ee91bf1ae4324868e91b71cec3a948d98a5654b2340c605009a2fcc34048d784c609a48518d0491a73fac6ae826f1f0d1e263c4947304ce3e72466c7891fb5232e465827104ea099c78348cb919234dc1328d50919309a41398d2a918f501c223939291631afc3ab41af895206bc252489b8b82170c346486789f61622419cf81212e083c676401f8032007c07044a58b3614d425285888f530f4cad083d88f0b40b4a058e468db7005400d80e08aa7430c1e944db8c8a0abca11914504ad0d261a4965a896312c416595d88963274c1668a02836731dc59e41aba4c61ea2082c023020a134408288831256008c2088413095219d40d589250aaa52d48f6918e8357008c08293471256104420984db095219d48c78887239e06ac490858f0e3a197443341ab804604149a3892b0822104c26d84a90cea463c444922d1052103c8fd94b9292e1d3c09288b113c6245a082c023081e104c4d181050227008c207921c820b044c0d58927124a226c082891b0aa620cc42c88390f0a131c0d980c506c65a7491088ff11620b5c96d41b3924e008c2098411096219d4a3281b28357173c2e38927124a226c082891b0aa620cc42c8831100a20a426380230826104400f801901c206ac25886750c6a188435886db118e525c45846db8c4217642e389210dd2241c07a8dfe820b008c00f8019020a03848694105924e226c08282d711fe5a7408941b3ad3a23fa082c113124a249c44d84c724ee20c441c88290f0a232444d840f003e006406280e1020a0d8c8fe818d00c248840d98913252e1b6c45848c9a1a6008a089c9251136229c49384c70046103c209841124ee20e4419878510b223244908113095612a40628675020a1ac403086190c4211ac48d48c9924e249444d84c70dfd044e48b8925096659ec495927710721fcc45383e907da52cc1be81131161231e259855d00461334599891a914f229c4a88917059e2282453c8c7124e0b2c45348c7859a0b7c44d40d1856a0342461caa916611a2e01c868a80e300a4038465b8e32196a45fc14d170122f63838e6a91772594b0847cb803e1f2a20dc5eb083516de13485b6915f0a148b248ab86720c5a44ec6dd255906ae20981aa9133521c0114891a912008a3f2c2870fc9220ea38802290cf4a84011485b85960b0c00345cba23a172c893454b8ab22cca185c54b061507be42481ee902315eca6646558caa56423f1c54f169d011e12180468fbf157487447cb803a44ba0d5c1ab0045154e2a98c348f3b155c93f479986ea431a3c1c58527c1106e01c841a8f031cac24dd25509351c4e0c5919d0e170ef449e468b8bd64e3c0dd4637823a1424021813c8b6f0a7c0549450843f087c99889de843f00cc07980bc82430484867420b84e609d468742099e5609d46984205840a0824864821d043632f2104c20519763d6410f8f64840b0814105820704123342105c205198a083c7ec4205840a08341058cc8842f085c2db8f29040a083478a42178c6e220c10882171eb518de77d8ef9043a3bf22dbc1fd04062d0a2c9c59f0b1214e40d94471838e002c00f80af08e1065688f81948aeb17a4a0341b59dda06d434e86a11dc906d674c86991d2d06560da819504b113b6190891e89330554ab843ad85c6452c0f1431985064dca0fcc1f91cee0a8473441f9854a0a6c74441df879224120bac2d516ed04b644491fe812f0ecc4074093abce1c8a03cc37f2699008e03c81752a4a025c01188c30126062c0ba84ed253a1e543ee8b1d121a53a449240238126) (q (ReplayFast.packedGroup 6 0x57ea70ec2711cb933967648ce51cb90c0613183009c2311cc6734b9384e22e4a0eacd0103aa01040bc4dff839a0ddc19542d1839a0b4472b4df1878a4b8a6e2c4a513a936fe79c8d7f04d63eb26d8d15d05313146a80888d236246742504681a6b23aba202d4270809144e2b186810a252d6e179962c962b031cb0b47d5851a24023c7c78f136201bc4f3478f80d601a458a452796b6149c3c7433791121f5419b4a9d88363aca429c4011d9d16561df8c4e8a3f147c4b3444f8c42156426286f918a204b42158853100a03d422745718df219dc2ca842b0ae1165637c85950c4204b42158a9c925315644944daf8c423fa498c8fec9afb0fdc1fc8fd49aab266416689a68e230df41f387110fda149c916891c9aa319bca044d4984ce34626a2c34313c134c60058d3098eb31d443142c7abaa274c16582c71371214e31088529a7b12dcad14c5986d6316269bc4c5120d34c623c92ee9a5f12fc310843c8fdf12cc4d087ef1331214e33b86b110a647ac8ff49f3a4ca284a388c3e722021c42100c20113e505ce0b881729a470f7c3cc496d8bc225b24b8c3fb12e1236e13688da919309d4464495f8802590a10fc0a5043d1cc61e687308f9700b44af468580261f2a341c6850d061a1c01185dc91db042492b458b90924e9222cc56908b1152e262854a8617162c18548118b1e39ca12ac20f04a905ce0b98810884f0ea447641298252109a415c6011055344e932897c92334cbc93980f5123131de16f8c7698cf319c4cc46818dc2243a15cc49305721a02688c5f10c11342634e90788eb343943ac4d078e1e1a9c38f472f8cfa0ecc165872e9a0b1e6c95f4cbd85be32f204dc45501352d760ab81e906b1287e27d8b5c8ca30c7c98a4519a2221942098ca1f07ce149c28c9214824704c409140df8746037a673d14d0ce5339613b8d1896830ecc5a04cc980763a0a309c5470c265ad265ec2cd13ad32ee14b848d0916138489c43ab8756275a65cc77d019d31d63e887db18e932be3a4923a990319c4a0f472384ea1c8a0aec4b702b9174e2e685d298ef0b2c5594c7586620a6c1ca468f896a29c22e9c5d30d1d037e1b49299249d037606e80df0049319e37c83b3143d3186165855d06fa0eac62cc6fd2b6d2b6e27395f2887b10ac21e4941896e2b6a496c14b030113be1e684ee8e630e0c8d3449b8e6219f4065849a830724b40c1954e8e0b25043824c518cee1e0221ec2cf0879313e262914295f753c4416950f0a36146457d4b518e763b2a2c8c591265918e60488638937f03ec747415d819a0572046c08d0489206e04f8cd48b230b7cb1443518cfa1e021a7c34f06a22d422b8c57110350d1e34c8fd8868b0d1c1a28b50894b0f240668590828f016c29a8589094a051a20dc9bf0835288610b8205007a457a4bdccd3041e3da2255c97b1f3a28841358f2a81b7036ca7d854308ea12aa620d0031e9e084c676416d988230fc139816c98830c7469d4a339466409a61fcd2f1e1e09d4790442d8b8a10b261dc38725d128ce5199050986b51249c1810c96f3012c30192ce966b099c7d448d39f5e56747f744a98822104c254802283b34d2c0ec46e791a61b9c59a82671af92cd67d586e784ea09a46a543138bb61c0c01283130dcd137e0ea803d021912ae26f84aa93bf277c5bc8f1085a707341698f10958307545788b3484172b041058e6304e2348a560ce5719723452465c8cb1581306e12c911f016606c260bc2751f052fce7cf8e2b063e3e525efcf8b1aaa09d47e24bd397a6099c1378e3297a7341c1348d08919b2e44b30913e8f131e244664baf9a2648425d2c26504e2355a59fcba51e352b065608baf04ee2cfa5d7cd2d04da35124efd47d1e0209a479548db814e236c4ef4bab97562ebc60b492f9c7a24bc7114baf975e09cc62c831d18c12ebe628831d189d2eaea2c8bab188209d461f4bab863a09dc62c4ba997522eac71883211f952eae191831d1c5d2ea678893ef1c392e967c6826b1acd2e8e7ff82771acd2e8669e8f1b04ce3c32104c2091e212e4e13a8f2a9723170c2e2923504b92e0e7a58fa104ce35ca5c0c5c304b52de6a3d8f8496b30af49e8827304e2365a5abce13063e3a92547c357080522fe1e688be83530ef40d4420d841a3444736420d841a3adc0ff8e60841b080c1068e5a92ab01ac547461186a618444aa4b558afe58fa5a7c7170dba1d1a5a1c6132881245e9ee8b2c902b205448b8b4f1d9a00348bd4917902a4284766435786ae0fc448b82e9109720544258ecd109e2d0a425c84b102b3abc751831d063e3b3472e88151c212d3e766951916873abc72e83231c21252e2c2894a92ab07cc0fa87072c9d212e76690cf001a546224cc0412abe17148ae435785d20bc4177891709322d0c4aa835710961d345aa83bd23f22a524aacb010e9a2d3c1b386fd076e25525a7d1f916212d0e24c83ff1d812cf61b391c0961340a47988b090646416c4278e448353031c0c581a9240249da584d0291e620c748074499922e0e742024357a71605540db849906ae447248bc4012a46245a425c84b2849245e59e83f508020ba45a18383122d2556582895526a1245e48b8b01969e2c041dd8b08922f4ea475691f9122d2d0e174838d05d22cf45a18b5707f610041fa884b0e0e1d042c3819c96af0ba45aad1f91609) (ReplayFast.packedGroup 6 0xdd427391a3006e3a746558ee1020203441d7409785962ad2016c097005a1b4c36587490e9e5aac067818d0432468c1d082b506f60be417980d30332001c12c839115e212ac1bf80a486f75aac8d1821907420ad48f184af06f5111e37c8e690de50fa603a8eee856b29a44078a62819f1b4cb5580970e921d3c1f482f921f216c48d180890a922a345678ac9019e0ad21f4c02d0d7e57f4073437b8f1e0e443cc803719a5025e36987490e9e025c1bd96ab234608641d082bd07d21fac8e7844706fa1244257c2ed073d12461c895aa888f580c53f437b84320e8415e8732812f00b4365809705f2507407340978da65aac01686d10e921d3c24884af21f2468c0448097143a2b641bd844700de59ac66844af81ce1f5417e4491ad56348c92e4219a97e42aa016c6d30d961afc3a7802d05f20bb410c82e7092203340038dad1c6201d2173c2e70b61124e37c89cd133a39a4aa742b98a421fa45a04219805a0be436986bf0e925aac15c91a323c612442d8853321ce12bc9328219143a01ac56c4219843201ac1be929b15590ae636996ab005a0be436586bf0e921a5c8d184910b6214cc87384af03f632a46518ca71912124c32082b9192a08ac64d837d0ca6291a10cca0d0e5e2852016c6d30e9e00b410c96ab0722348c64d44af9a260ebc93290ff13511246a5e84ae84331d3c36982192d56288c8d1934116310866369874f0e921afc368802d021e478cb5591a30b6214bc29984af21ce033464780cf8c4a08641bf8a5e814b033c052409781122a2454c80971525111e044862514262b6487f8ad286232b1c567867d155500b601686d30e9e043c17e42b58b1e388a10ccbd717ba03462c78aa8819f2c0c58f80890cfa2a3426e8b16814b2c7c58c89b7231d00b636986d10d961afc3a4874f0d2e168413182f304fe0a2406780a501a2354c4d8802d1f7a086478440d19bfa37e467f8dbd01fa08644d840a584c61a5c2d080a501a20ad458189cd01ee03bc69a82191b0d034618889cd055e0342188c3111bea03f467d43118c8a06fc30084471bee33e46dc85e10052029c10c88db0f9623c458f940305661e7c37c86f300c61d742df8887062213e2223c44701fa33c467e82190bca1e9c3e540d18b3226c44e689f10cfa27a426a84af13ce14bc2a185410a6a18943098dc2819f0a2413f82f304c61b4c36886cb0d7e1a5c2d080cf005a3ef47848219136900b606880a91aa600b47a19085104e362a016c049092234e46c7802d0432111c3b887ca892300a4392877b0eca205c265908d1e8e17a4321866681a337f46fc8cff1b7a029c07e8826819f1b4c36886cb0d7e1d242d080a50992012489a87b50f46033c07b80ef1b1234d46c382190ae9033e89a87b70efa02a415a80d1135a275c06784912d5643444c544c98da61b4436586bf0e921a5c2d084c9109a1ebc6788cfb0432111c4d689bb0cfa135a3d7c029014e02e43bd8765102e132c6fd8dbb0bd21eba265c4470995213667c8db91bea029c41344c98da21b2c34b84c901fa33c467d8cfd0432178430088c689931b4c6d440a58d2e26cc42680a5092613246958d4f0432111c26b44c980521c943bd8817099102967828fb9014a3532426cdcd1b9637244268cf29aa703dc0778d8a936b3f0c6e78d531f76087c78449b39366353407b8cf2936703bc07e8dc889af26cc26b89b485630ac477e40a5814a209a789c59d0e7a1952787c11f06293bf68338cd9088a417a6aecd5d1dfa3c3a788c03d22b935766ae8cf49e1f37440798fe69abb357407c8d789e0f004c9934f01aa12067401d8ea89dfb03fc0788de49df73cd46bd826b1f513be665a8d189ddb0efc5f74da59b4a32720fac5c10b86515c0fa4ee784c60972220c4410d15369668c80ef1b493b9607a93fc9dbf01448854ed9807a5462765c04b1d95378682b869299af115c8c3496da25a25b2158cde120c2111c66b42ad85620ab26f0c43f0882336a158c2b11b820aac6e342b1856e0ac47aa42ad9bc23db41568fa299673b6483442219e6a32cc1108f268e874b643a14ed99f4e09b47994bada61a219a342c26304b517ae342826088af167c5d643598f42439a061c45708c6151a05fc30506b1000e05f80030185038e07185eb22b515fe29b857f0e7d3b2e01480729d53063c09e48eba81e16bc04f45eb80ae038a20cc5eb0072106499c88ea9d4703b40704e3384d638ca74dce33266206ea735ce3326625002719c03322e903060538e33018121362f0896d1cd621340018779017d0016321829b2656001274cc17127b53a5e1129410904f00b4a1f87ca8f4f1e9c4138e869d131834114911c9d0f1a64a144e858bf20a2c7a44e77806a48c420c48f5806a09d447a89649ceb098c06c4e739c8a0a42736c171034139ae061912b0f5d02ee2f080ba8e4b02943924c7798ee3552153c2a7158939a644488290fbd398e2e195629cc35a6c8364e578cae56fa4aac06912a9033672b9447018e03344f44e57933a2b1c0658aaa9c8f267c31089a69c8b193c05a919104c1390688885889c7b38f41e083a717e138f656683a915d938ee05a91629c6744f447b4e3184be122a717d499090a468a715c5c523191c6e32b871a9c471be428b4b5b9d163a741338d2685530bcc15492890cde2b6c5ad9139052611dcadf4e218abe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x54e2c495610852339c2464097abf61372045c08b2bd2025c02f8153047e168c1c595aa847f022c04b805f02a61132100d0f901122b142df8ac88117022c04b85a300be054c16d82011142261c4ec8af3075e0e2c1cf8309092a56b48bf900a8253163c09442018116054c04b805f0b460e2c1cf95ab2346157ca4a818d0b321254ad69499097e45fc23f827f10ce1cdcb48408b812e017c0a982db005a080453389ef159a57b45f4855f09222f6c04595fb17c508ae29395ed17ad080616d8153012e017c2f89289040226744f3814105a6157cafd89e908662732100c2db02a6025c02f84cb07160cb41c8839f04c6180441e8289047e08ac3ea80e7019a36b46ce8c891b56367c330861b0401180648c86010abe57ec0734601806e32ac69380fb1d3917c650889872512297c26286210e1e218c432880b239e1c8438f856d0cba240457c8a6089970b6c0a9809700be4a24265899d13ce1884169870f0abe218cafd880b13d205744e644cb82a60e7c25f84cb0faa039a2dfc6210b535384b0145938f4242aa2a0d1811d5514867498d1b01f6327a26ad3411591132e64d8d1701de368a25fcc9b137e345a168c2d128a62eda22dc3c109a9024e331858f01261aca1a3c4fb1c210b4e1d79341130d025e0a9809685a30f0426541538b320fcc1fe874d05a206348558a9b02a60d1cad542d1805a0fcc1ff83fd0e9a0b4c1ce8599097e13ecaf4875908b614845ba8a0705a22cba290cebd2a6e1b7c48189fd13be150455244bf87fa56aa224c0d114f90b4ead586ab05a642ac0a983479d7a59bc0c6958f0dbe1f14a6c80b10b250b4e1ce95ab08b61d64af484fb097e16641a382d31d7a54dc36f890313fa277c22489c885a728fc1698a2c868f0e74ad5845b0df214842ae87df0b524e8c4329537262e455433a91cf120638fc40183468b53157437c87df1fbe4e8c2bac57510c914861ce84bf2b561d6427d85991d7a54dc36f890313fa277c08185211415116e3ac91a30abe13ec2cc845b049e17c4a4c86eb2a6e1b7c98c8e2b13fa10e43c48102886328fc53986630c4241242189042897f05e409b95aa8923157424892bb10da0494a8b41a5897e16a443192630e1e1a640d24491ac6a1242224d6590892326a2bad1cf100515061e08eb08a5f1314310806b0ece491a290c3c10ab23492283c6631021116e127824508b6183488a44dd94c234bc521444985ae1122265c3bb156d1246270960e88970e9455a444980d6040a187d5e909d2112c8d042db87be00b418782db031a112487c84dd0ea615441ba91a109d257a40cc85490432045409283a1057a0f943f587ed21ba20a4248858f0a0d12469848bb9178212dc5dc8bc116c62df2224c2db031a0f7c0168753087615441ba838b2b560b6c0c683df005a1d4c2a8843b073e06648bf84cb00464a241c5830f0b32468c24a949908fe219c39b84490c3e261452a8a531a5e2902224c2db07be00b43a9843b031a15441ba839f0996008c24a8503033245fc944838b061e12442244495a34606340cc92890b32563c6ad84950ce212045d64495831a066409d855f09f6166498992c10f420d640a390ab0e72335a224d1a309664a240c685510b32526420a847f10ce1cdcb3780c50c3e276c4ee855d0c4210ac40084488923098c16f8e8f19360a240348ebd1cb6356c54e42db87be00b421d83df05b611368d084e92bd2043c08a844b873e20f43ea92f722c20664883844c85b70f7c0168753061e4a2416d8d1305be49941ba90f714260d0c38791030ab21314507886510d60e8438391cf21f6216438f86b10cba19d44808747142a4c6c96042dba5120f7c016830f06e60e7c16d92651c8e4d041d7855f234657ec3f742db86e64a2416f83ed0fd643740e7926505b6468c01b934915a50b6e1b982df07da1fb440288290fd6473c3f4880b04c64a2425984cf0a960b6caf787df0e1e1c7c568852310561252187c3df005a10ec187818d07be00b43a9855106570d0c193430f8a4a0f7c0168375061e43e427495e91da2045401b82eb072218f4044876920850c3e01684910a4a14bc1ba83df1dfe13e4616852125120e2c1c8926503f6238456b806b268232ac572830f024a356c0b08ca10f16106c3e4832a861f468c259855f0e0e066498594b921c61054ac2844b18ee0e84187452f950a55f4576452587be033a290d289185a13e464d806b24ca2b5a27cd2651435132e23a84cf2bf657f4599873511b112461ef802d0e521d4a15ac67d14ed033e131839e814b0df4310806b098a149204bc753005b025c01687490e9e02940678f3714d1033e27380cf09222b3a067c4e702d2468c5f540a59e6e00b406780970e921d3c05284e70432468c1d082b509ce08641d08446814b132c33784e725ee00b43a791e323460664052812512c613ce99e83ae89af0de404544d5877e2aaa265c0970e9e00b42658a11133a2aac42d91e3247e2b12265c4e7012e1d243a791a3095e132652183c9056912be25783c926822e22257c447056912ae37c92a3285d025e04b802d0e9e139c248c18d23c6468c173837b814a0e7a080d341075d0296afa866f0162123c0cc804317f9025e79b80a5005a1d249328097019e26a204bd1e3014a1d249328ad9143a00b403580971931029601680a5019f13cc08a40a5805a) (ReplayFast.packedGroup 6 0x1d2427396ab14d2026496584c881330b6c5084097812e57a404c874900ca022c016806102d2041c1bc8200820f056c016809709d257a487c8467020200ec41a809d01160e7c175826303f6026401b806525de1d2407681070b461f9c05a8a51071635c47cf8fdf209a029c47d4099812e022c044809709d243e4af4802d08ce040401d819701162ccc0ad8065106a135404e82e705f20dea04bc09702b60194045802d00c21d4c0b081ab0abe446c944809900a21bd4383870114a24e9c092955a8357056c032808b005a01840d583af024e46e20d5c02d00c2022c032809702d24a241bc822a82d3056c5f494af23710586016815b05b6025c032808b159a26741bc92890a4e2b1204bc02d02b60b5c3a4806501164b2c04b84d502b612ba04bcbeb02d22b3a032c08b012e10ec0d58065005a43e427484672bd204049b5803b106a4f6c55e830e80cb022c04b8753087600b40d58065073643e40c6810721ea168c3f3838b073e06649ed82eb06ea13a4af48037207a05847ef439b88761d4c27c832b8b460caa187c39f05d652aa169d19926110586351904c80cb022c0b082d3035643e401684e908ce57a40808037024a00ec55e90f901120df40328ee112822b4a080c1990202161400492ee82c306ac0b0802c85a700b404b81ab011605840308089107e57a4572416186fa01840c6810707420f9c3f6922d209e05820d5c2d300be0c3c0d58d132afa00b403082d300be0c3c0d5889511260d0c41f899b075e1c1c2af911b00a20264055c59901550d6e2af911b06b506ae0d5839b05be0c3c169805f25120dd41f687ed10521c3c31089f283570e6c016806106e656d43f68829245a0dcc0d5439b85a6017c04b830f09f20b4c02f809706ea0c3c01680610b3246e494492651ce22b9419384fb0abe24221adc05101310c3e169805f005a0b6e944801885a7022c3a980979e6e022c04b87492b7600b416b82d305b64b2c57342db85a61d24add92cb2afa29fa169c02d05ae1d24add926505a50b5e8f1801885a70dd4af68a1c8553022c3a9412b9fae40cc3539030820306642c2865f001e4bba071c14d070a05f2055c4e12c150146028805521d9025e54f82a9073d00660c6809700322ef204bc18d177a3c1c0048017009e0d62045c08b0e9e1d341f9802d0156025caf48107006e040487c95e9258e038c53e8ae506f20f0448f40e3ac0621fc410812a812f02ac045874d0e9e0e741fe83ff07e600b404b80e3020330349a08a84812f166404b40e381c647f42b994e729fe1122071c2db2a7a2b92055c08b0e9a1d3c1f9922111d202ac5768c0d0fae153c19393cf267502ae47480370e9e022c1f9922101262b941e08ed48127034499e812528fe0d6a045c08b073a1d34071809321f257a496380ab0cc61c7c43f887b104220a4080812b89d20622080ca7f17f60de44a340ab947e4d045b7409381c60e743a783fd07fe00b42cc809701c6022c1ce874f0e9a0ff41ff83f3005a0184055803701260de408082d71fbd024e9448037012610c2055c1031392131405540e381160e743a7874d07e600b403096ab244212cc4748037015604ac33190f9011e1c7c07184652a8e3ba2095d6ab09660fcc910808b073a1d3401680610156198c38f928910fa216407183af17f6188435940e390fe208443d890723aa2b640928a8728fe2efa055c10316de241c43d9602812f157c3ac9289012d022e1ce80ab2bd200b41f9810701c643e4963812b0cc61be43a6874f07fa022cb0f887b10521c343ef862114d9022e2c7808b293a08fc72f412b8df2040c31085170b1e0e6a083d66f020e0862071d3f701570e743a7874d07fa0ffc1f9802d01560c3c944859901c604ac96383af006e0e6c16b82d3142e0de47ef439b8206577c550430f8a060b6e0688379012504ae2af8759012d038e0c690ab00a22ef2055c39d2442159c94495fb11d2022c01b83af01560b5c74e40ab8206113c5b24097a23613ec04f809923860144688408b8b1e153cb018e2310ea18848f591ff2a022b42016c09701c6022c16d802d09d24fdc2268b33021e02ac187412786f2261a055c5a314a1025e071808b05b600b421d875314a252bc2d1837900c74a244c38a5f116a22e4508818b0b2e018c531855f012d018e2ac8621098a13dc2c7960326764ac428b887510f604ac18f8127082e1bec37b87db0ebe241c1cd80630c8e02ac3b140e387fe038c226c4e902290d6e1b3832682a7159c98240e3873a1d341ff83f3011600b41bc835f01c64a24049855f2bf6054c8f891a309660d6c50d8a8514ee29c421584a514990d6e3ac835f06ee0d6c4c98a3f145a0b5c33190b91c5e3ff21adc2d312fa284c2278a1485a71be4a8088871112473c414961f1252040a0a9d4e706ce261452e8a53089e2952049d28906be024c8f8823f02a6286c5428a7d267a0f040c5858f0ca1054e9638153142e29fcaef8a6c847f1664afd95fd0a5614c4299953906b614648c941538b1e4b1c11f8e2302a643da11fc993147e29e4539960305ae198caf38d3c82a7163c90c83c103161942049d4e702a6024c1b38985098a294a0a9c36714ad024e1b389851462294c310809281c74a242cc85672d5648848eb8179237a0604afd8197026a14e4011815304be120423c894f01c6070c48c88cb112d)) (q (ReplayFast.packedGroup 6 0x19bc5b3887680ff16342ab81aa80df5a7403f806f2a120bbc1c6838107060f8a03fc3b900de542409282ef073a0e341c0835f00fe4d04269939f2d2a4a44233863d0a2e1da4a72891689a72ca4a728a9280ff01bca8482ef073a0e343fb838100fe4e7cb4a819d252215ec2c384d3070250ecab14517aab241aa269ce452a09119eaa688ba80ff01bc1c683832a1220d4af182ef073a55343fb8381033a3c0403f857b21c604542b5863d0082134c1a2c34510750ee6037950905de0e341c0838307720f8eaf490f926d620d474c810d26fe04521dcc06f2a120494177839d2a9a0e341c08383077228a4515858d25be21fc577920f144e491445d8a24877301bca84812505de0e74aa6838d07020e0c1dc83e315024b7c43d88bb1052259c53843e38c4622ec93343b987060ee43a28aef14f901be233855d07c60e341c08383073a0d7c28b9679277e468c200806f0a3e15d454b8a99274619dc2678a908aeb21c459792890a4e2c9228fc9950aee26ea037c55f00de15d416e92892bf62b5c28f8ade8aeb01a42af8599028249f43b5886f0fbe327437a8a1e80df157403789a71352188cadc93a30aea1d7a037c06f0c46189494489f680df1574ab39289013e18f44fc806f19b5145e1ce80371d99119e1f1838d07020e0c1ce835f08ce25f450d8a0905ba188c20085a9277e285a233c3e3071a0e041c1832d073a119cb3c93bf07ee100428b86b105ba187c51646b18c3e2a1216ec62305ba1d7a30fd2890782027c29045178ef626444c9862325120f04b00446787c60e341c0838306be00dc233851714fa28ac94486b10b51145e1c0838306be145c5139289289e16a228bc39d05ba41c42008fec88cf0e041c1832d06be0ebc3b3877a87c71c941c686f7070247e41f18ae9134a187c54a43e387020e748fc846714062cb41f1851701e23462233c14107020e741af8681077a119c8b68b0488cf26e4771886d232e4ebc2338125257627d237bc38d07060cb41ce91f9131e1df437b8a808e4b0e341c0876323f21e6c3928a948f374d040a083af165245b46044763a3f20ee61c1832d06be1df453d876315010e363f387cb073a0d7c3cd82ef2a125a54af4954d024a04cc1c687ef100615741dc8abf119e163496f939910010ee63e5879b05de0e743f396952bd25534a848133071a0d7c09287ef10060c9ca72893711764e645dd8ecf021a18841fb83b9220a08e482a48039166296496f93990aaa1634400c87f26a604523f7d33f0fdd1e6e3f387cb06be2004193879b2cf2200c2ae880515864e8c33a86772bfa2aea402c35f0aba4a2440288710a4e2efa402d46126aa2792401ca0f14ba54044449289254a294a3cdc39d0f962004401855d06be46cc3cd4803a3f22962400c39d0faa0c249c847efa63e1e9a3f3c7cb27a501fe272807e8f970e743e587d9826e06823e9d44321c51f2e1c3839d06be1f2c02f940f20ae0fdc20087d32a1259f40b89291021a098473191048fa700dc3e947d5a2fe405c18a47d38fa60c9c7f6905b0faa266c16e8a8a8fab51841e082dd16251f4e37e87d70a3628bc57347cba3f2056c1af87af0efa0c9c3b18bc88f5f1bf43eb8a2f15c51e9eb098a188f371a041dcc3b9157e0ef45bf478f87fa41d21dcc3b92a291df63be8381070e29623beca2907062c423bdc97f070626ba3b8c12512411d9e4c887638c4616a228dc3bb0fb2146c9aa475f9fda550c7f44667898e199a3aec9a50e871f5c4f0472f9fe2338407d8d82866f264c19b89848e030c9c4c889d50e02281a392c9a515c601a408347138aba4d52386c19f25220104148433793060cdc4be470b93960f244cd4701992e0f143e94337828a0cdc8f246fb988217cc41946f785ba145a00fc01f11311ace0a6859d0e0e184c45f46b18c4a29c2347ce59063e396a33fc0151235199e4b592a68cc3283450e925f1435194637e854c8c8f467452744dd8ed218f482283f9206110d626e902e8327169c21a81928c8b19e4395461f85ba25c428b461ba79a3ab2197cebf1d5a0cbc73c41f983f2486a30ac03d29c51806af2810c8be302d42c445bf8a621c049d345a789f61e6a2cbd31f130914ee0e88e828a33146425d868e8a3329dc2608a6a8a2f214c74840c184ce0302252c275094913e61ba8a5089ef178474344dd87e635f226ac02d0eb5132e24f82f7000d12b61318b8282db0af40b641af835e12b2264c02d197512be1078b78894b235c464443d898a10f2189c5d90625051e29d8146893707ec5104495841e1852248c28b12950a86150867e849757e412544678aba0dfcac1445b84c606cc0b5820a88930ffc0d9443184c60fb4428841796b22e8c9e843ed967e2e945d0439b8752116a1bdcd5704ee3c32187c663058a1ab2115c22b174d0b9e28d91b285b7071c991887285af062ca7742d187a248820d5c167245e1692063c3b90316031c0d594e885533a341ff8e7a8457062c385950680eb01d47784201905220142a541aba5665a220b4d3c70e8505861ba85a6820f0de48dc40998df21f7a04bce0701e2400a045d43d05a100b6016952280cb1c4c52640638df2126a016c09700ca022c016806321f24fdc8d095e909d2119c2a48a631fe60402031c09701160194083805f005a026453382db00c617c2083c2a90133025c032808b005a) (ReplayFast.packedGroup 6 0x18c4c741818aaa16ac4168831222e47ac41486f30fbe264c3238a1c80d301dc0348079010605cc1ce840507420684092819d030a01bc8fe875108161c2c174818113fe303c501818315d106062c68181150a06a64348a1a83030dfca7284dc82e70e7403781ab2cee05cc178872482e700dc03787510e160ddc8284083873a01e420283a1033a16142bd905700d201dc03791fd010657dc3a8870b034204943a8801f02e653ac542860b14f9020e1ce819d0af6160403b806f035605348b4856921c22d0c359849103fe0d5a03cc39d034204940ce85870b0a01a403b806f23fa1c1c1e6926908061d743a382e90c2237844278499052e197403c818101062e9c5018ae9127a2a02041c0831322293450d8a71098606a20c0c1ab2cee4bbca6084b3261e20dc6044079a4d20f34269850f00f2020e1bf8eae80f320dc53e406980d20e7434b806f00f21d44205870b05d2188c93a4079873a0684092819d0b0e15ec2c0807700de1c1c1e684030eba1d1c15e82e90c4619d4308865509320a5c32e86ad10ae01e41ce81a1024a01bc03b83cd08060af40ce85870e0e1d1c33a875d0c460ba430884990b0215ec32a82970cba1ab442a90dd23aa215c414885d1012483c427869700d218f4424858520ae020c928813b2226176418994bb0b160c14a028613096615242d590412055020e31194c1075e0c2c0d592ef096616ac91e8bf680d30e740ce857b20ae1a5c03b806f23fa01a43a8801f0e1605cca75808282e70684287841d2b1e21dcabf87032755020e0378077073a415c0d080690d2e47f400f87510e1610141d0833708160ba4092819d02e648640418a1715f629ea041c39d033a063c82b806f035605342b48083030200dc30a910d1e7505ce311869702e61d146054173824a163c8ea87e310321bd488b91eb02e6191c3304173829a15a40b98180866f0cdc379960511110cde4c988a92d5101a61ce81a1024a06742c3857b0b0201dc03791fd0e0e0f34201875d0e8e0af417486230cea184432a84d30932213c14b850f0cba1ab442a885d21ba483c8cb91d5075e0c2c854837f00d25554571430b8a2e29ea03bd69d06160cdc03b83dd00de221419383e3073a0684092836d158627945df814109ae34845e3878b099e43748d191d517990f76944830a86db15741b683dd06fe1d721f1c06f110a0e74b3c874d0b5e1c2cab6837f0c464ad203bc30b066e01bc442832707c614bc1ce928900ee01bc1ee84070eba0ba4311863d1cbe3b4a03bc30b066e01bc442832707c614bc52e807708cd14be0378885064e0e7402f96790e9a16bc385956d11d6294c311863d2ad10f8e4c2856700be5aac94484cf13ca12cc4ed857113b90cdeb4e833686df29b46278a48866f0c2c19b83e3073a4a24298874d06de0e740d0812506e21bf494485310e9a01bc44287d715da14bc56c453182b601bc389870a89930d9c3e343e386160f8c264853106df01bc20383dd1cbe0d5c1b78eb08a631f5c50e44c9873a0c2c0d08137006e119e1ce819d00de101c174872a87c70e740ce85870b0a160403796790e9a15ac20385b523a6133c298873f1e26132414588df262e19da1b6c06f080e397caae8356866f0c2c0378885066e0f8c3af815b2512101c1ee8e5f05d20d5c31e836d08ce1c021f1c39d061606742c38585251201bc44296790e9a101c2da91d30e1655b447584cf0a620db431e873f2896378426488df262e1ac219bc30b073a068409283e30ebe01bc2038e5f06ae0cdc47487638c160eba3afc7d713510f8e1ce96790e9a0ebc1f1870a871b0e348f3475d80de2a3a389c1fb06da01a440d470b80de0d5c205430bad3a0c2a30fc71314090c2e30f91f9269e0c2c3ae870a880b01bc202461f8c3e0c2c8fc875d157e29640a089e1073a01bc1bc875f064e1d2c817475f86f20e74037852722da2eec58892bb05d2049448e878b0ed6473c4378d071fa91d768fc830b0f4e0dc41ce806f205a5a3447f470b93c22f4455f8a590282542a30fc39d0c3e0ba4385472b892219da358c97b2085187e185839d00de1ac40ce81a1031e20d409e81d119910c2e0d5839d00de1bdc174840b0c3e0c2c3a88725833a19bc58e954d21c621dc14c80832271187e1ce87d8861758bc37b82e906161d7401b962f00de0e74205874b098e187c7f644c786ce1eba185c6f705d201bc1ce840b0e9606742c2858d0aaa0c2c98f8327098e1e1a185c58d075e0c2c8e3470b80de212a37bc06f073a212a359c19d20ae4a442c282610c9e4bcc6d846b180de0e7440a46819c76098233bcf3b22fe1e12333c08112590f1e1e38999078a1c2a1e1c9e513520f0c4eb461faa620c9a102c2051db2085a19bc337130915d633c932524de1caa28fc9a713321be41bf855d0c4619e428f456b805a594219bc36f066d147e9b4918e880b101420145178aaa163433344d3917e020c2b4943716aa1aca233c6232061101e016840308161d341ee43c7878e1c2a0ffc3f91cf2399c0ff8ebe87c70dbc9be41ab873a59f2037d69d00de0e040d5406f80de0bc41ce835f035626ac20383e323f20ee4575851b157d0f8e1af874b07c5101e20381ab135601bc1ce835f23f20ee4aa48680880f01bc3a582f1073a0d7c1f1c40707421a021dcc74f277d0e3609b84230fa506ae03782f1073a))) (q (q (ReplayFast.packedGroup 6 0xe54157839f16a23b3a0d5c1a70b4606120d3caa30302001c0c590bf094106160c080072b762dca0c0c185147606045a4855d0fae4c2455188650f8a1f243b84181830a28ec8fe8aa310e22dcc9a0837901be069c0c092bd1dee1c5c98693ab084a4b020c0d1fd154606041fe81831d61069e0c28a3b23fa2a8c4388b7306f23b3c757874b070210045b882dd093d06160c28aa3166e47f4b1780df169216cc5b941858fae2d241c19677029a037c2a79603267621d443d812523d605e40be950100c215a45b98b5f09de34dc3a58b7083070ef42504181879a31445b9417387820e643794147a98a1d52036c11b00d9027e87a964880db037c474806d0abe040c9df91a309d2589cafd89c7132e26044e1926506f2001c952874d025a2722036c8e90206027cb3c809f00da001c0a38a0b0b460d0c5184147800e0df4293855f00d6027c21c806d01da051c6578aa4828f00b40c0409f887201b4076802d013e051c0358173154e060600c8c9c82e701b404f81470b4206040b98aa48303027c0a3855f03022f3c8fe857329ce146a0c0c5a102e70ee4003837d253612820a3d2cb1479027e2d08621098a027c51f86f90aea128204fc55f0b4257ec04f8b690df2080444486450941027e31085a1087a1282036c55f028e001cb3c810300da23a4afd809f0c4205cc03584d721be2d120b9ca3f089e28da04fc147000e23a403683b92cf228f45ba90ef064d01b60a38007020610e43ac91a30772157c8e980ed0b3213ecb3b95fb02e6127c04f863f250e0ddc0368cd108020d120b9c147000e0e04b3b810308721d648d183b90abe474ca4a80ed005a166427d95fb02a604cc09d819d093a06440ab824b02e6005c85390d682e70e04012830503d21824ab883f92385055ea9b93f482a700b40d041478b420516aa584a081bf0514550926501bd05168fc8b6b023700b49b640dfa3f22dac06f8b6f000e040c2ac811b154246b48fe8a39168e0eec1b88d252a4a2db208dc0df16de47e45b586f90206046c1d7952516da113c5b284cf2d5628e40f88b3881bf47e45b580df000e489c3a6805f02062a842da8a3902360ebc26784d716c9037e8fc8b6b005a017c51c926515420634081819b0b46156c09280df168d046e5b580c5805a3dea061c45508be151a056c147015a016c07040a1ab122b2a047c1372711020ea2d8c4680f30e3c7464077a782278a037c8b70bda18e2034d0e5175d018e7338ef104ee34a200fc39d00c6147400f4063873a4db4031806f003e5424177954d08161d34448819d0b0a161c034811b2bd204f401d844c80d3159c921853e80c7018c00f82ef00de100c20587510e721674a84954d0fee01a4b4a813302e6044c03b94d92732043408a805700b612cc2a385490a164c3c0418a1880ef007c177950900de100c205875100c601a49cf96952a9a16741e687390fee01dc0b9819d030a04cc08994d92732043402b805900b609342a393190a92007c177954d02264e6408a84b3021a03140378403079a0e8403c80830f4d01e691b85ab105a445c0d68145100501de099856122ee52548b894d9278602840864069803e018c3fb82ef00de100c20587510e720f342ce9509106a0464034801f2a1220d4af182ef2a9a01bc0ce8f010a76438a034d5e50c02044406193da80c7007c03782ef0816100c3a883cd2a1204dc03180692d32007ca84813729820bbc0b9808f022a12cc9874069898e2f22031c01f2a125a64177806f0806102c3a883cd024a163c8ea881d10f6007ca84813700de0bbc0b9808f1696455c89c88770cba1c72029c2b5149901461e383c2803f007c0ad805100de01dc0348063073a22148fe928900a60ba41ab87690c7a027c03c8955194901e628f89a880a7100c1d08053088e2bb455a82cf06f23f52029c4471351007e028806f00ee01a4031888523fa4a2400f8053143625f450e8a130b2a283200fc39d00d20684944806f110a01dc8fe8063003e100c0ff83a1143625f450e8a13189e2832031c3cd0ad5014602882e90ded0146028839d00de100c1d08141033a06840c28125034e01e43cb405180a20ba40a98077073a01bc034888523fa4a240ce85872a66014c04f8063099e08fc1fc85b480c7039c6d24053873a01a40ce818f25120ba403b806f00a501460a98077073a01bc034888523fa100c1d083cd003e06742c292f30342049482b81732a9a06042c092890306182c0288a7d149a29c42af80632bf629da028c6f311161efc44488290df20494305954d0b320dbc2af94d902ae07a4304824d00a21c243818c81052a094415d89291489060e5428a4f14e60b3c6d7415385e20ba40378069110a01dc1ce9289033a161c0c795330306014e0d5814d281e054c02983f92ae10bc61ce806900ee01bc44291fd08060f3400f9289030651fc0ffd05702e655340c041839322264caf089888303159c33391d882e706740d086b30b0215ec2c38043008239cc43b408386f240b203cd22d105248aa034c39d033a16142bd85810342415c03b806f23fa01e420283a1010605cc03482f10cde5a1c58e840b2a9a0a6443b848b052a506402091390a1212cc130834f222202fc37a8181030615740ff830b15d62b54558806315b90c2e0738141054651545ca93b1173507fe1bc861e830729bc5418a751496) (ReplayFast.packedGroup 6 0x9a4137831f1ab10b3e3c482d9063e0b3a174d0491c9a0c7c81042dd9ffa36541338fc485b33f3c6b482671f250b4e727831f20450b3e5e98e28855b30fc7e782711ad1065600f819484ef0ab413b8ffd04e20ab215ac57b03310ab66ca82731ac905b64bc816d172635c214ac7b30fe20362132c075000d072600890f523ee53620e3c58d0dd900768fc801c80433a34733826b1a5100760e3801d0042499446e81c9068624d20e4c707038a07241e8815506b900860108949038f00b42ed85c90dd63b3200ec02104ca0a5408d88d1005a0f640448915038e00740e2801701c20ab2132c265052a0ad4167811b00420b6422388ad2d560b4ca0742d9856a1e4a169c6d30ea50b3e0108953056a0a5408d879311c90ad614a802d004207241d082b512a60cd41d3893923e2239215ac02107520efc48a4295804225244bb83a912ee099415e80210e662522132c021052a09940e381c3056a001c149865d0cde25dc4a483a906be25cc94182cd12450ad60e381c303650a5e6028e5084cb099414ac02d03dd099601089490bb6070c2e481c90eaa28cc49786f1026e23041b981c7038a3e847b58fe10536248a0f7c1c70386553415d40218042175c14a82650b92176c1ff801f000e071c0e1874b0ce61bac78540218022175c010829504ca0ff4007801d0b92176c1f981ef07fe007c0e181c503920a5c33986c3048e126c5808b3d11dd0a5e14a826507fe007c00381c70386232a132c297003e001c2ed85c90dd6071c0e190031f9209947a7429780220a5400f80070bb6175c0e18021001e00742e481c907e20fec0f78297056a19cc19386632046412c18e8f4c856b00442eb802107e2003c00e85c90bb60fec0f7801f000e0bdc47781cd1222007c00381c70386094c72a4297852a0fec0e281c9065d0a5600f8007038e072415a85d7038617241678295052e24ec78f826d22824042167c1c70386007c15dc159000d0ad600f80070bb6071c0e181c905762c8415a83f727563cea15dc3f9056b007c00381c70386072479e90151f5e234c18e826507ea10d214bc29503860e4c584840120b90a560e381c303923e3c781831d1f32100449d424b805a4e2211fc5c1276d07fe00881c7264506b69e081848357004400f806d116d060e12695b10489008e1be929a8023060c11f8011081e008c90e8295114e3a7a0c1c24b2af6522c008828d20e1004600886ab052a008c208875b25561d52089c01f000e07fc1ff80628023060c008410587661bca008c011020a0a54011840f243a5a1c003811305860b0445041138046004426881ab090d00462ea85c7291619cc011840f0022104c90e81ad25de12cc2ec85c70dd2173c31a82950eb6425c6cc81130b1a155416c85a503f620bc8e782972c0625ba14bc40f2106178c1318621127e228c73b868b05be029c7a7900304fa3f22089d48b052a044c452894d052e25d416f85d90b8e1ba43ad90030baa173c3398281051a06b486093d7212d0a5e14a894d0046103cb4390cd000e041416081ab852a17642e386e9052e06ac80142978eaa1b244414295803e092e11f85d50b8e19cca45423f8046103c20984d10911025e04b8d9884030e843a08707118507fe00f820b000d06b6011840f08264d8a0d5c6cd0d7212a20d3c02d033906163738295000d060e011840f0826268a0c0c3d70eae022c76b41579cfe35247484145852e4f54003412d874e112a095c36106120f2c63a8c5882071674aa9410187460d02071d1f32969001e8fc800681a7158c09b80e2814b386c733406d89d62c8c698807b23b20402003c0d3005a04ac003810300da163c0ab8125014a1be4305921926ae1f8c1d0835f0c4a100c26584a107920f142b98aa4814b034c0958007014a04b4a928b74825b034c0368157024a475486e8865103e43ec0a2812d0256001c08180a5098a19442a5854d169a28fc29185671fee27020abc15301a505160698559020504b6069812b000e040c0529525018a27244e386f900da1534431882923d604b48c79637138504ae0a2812b06fa034c03680a5005a46acb018aa710fe0634410961903350516095837d01a601b4729951e8257034c036858f0a9e12ac1ef80a501a628fc06fc5672c4e10ea052c0d301be001c0958749028a3b4402f8e1702060df493286210e1e21ac43680c521f6465c0528996828b00b40c6819b024a4cf4036412baa46034a06fc0d32cf24e02069c0d31546060c0d38b49030a28ec2ae80d3154605140038181138a0de42bb8b730e0e0f34485934101be22ec5af891f2a6e055c4e882bd03562dc498c89030c421e3c09541ab8e9613acaf8874082af068424e905d0e96055a0d3c0d30fae2a8a069c1a7030a28ec1bc87c501a60184092855d027e05540b382d31691034e0d3818d033a05545a4818514760de43e2812501a64df406f40d382aa2d24485890d030227140c28a3b0f8a43d42ae8b0729b2035c06983a1021a0af41f88c59000d069e85583a1030a28ec2238b730b4648945a48343000d06160c089c5121624344a18aa303022714485890d01124bfc06f8a870a9e2d2499d8383024a2f0a0c0c1850302001c1d181ab169106160c08007030a28ec0d58f9b16924ecc1f341858302001c0d3818d030a482c2d184a11692216cb25836106121fa43e887db0662)) (q (ReplayFast.packedGroup 6 0x68c6018037019208ae0738dec829301b42708a71180223a40498bf8818f01b4063814109c2133c6008bf503be2e5a063c06d09ae05042678c070df244c45ce405380a61e02036c2f500da15cc0638ae91502007c1158006818f01b419382f52cee30248fe8ae9003e001cb0188750fb60b5c5d3406d86b201b450182f5003e001c5d382c3076e031c540836513a1031e17a801f000e01b45018ba7018e2ba412982c306120cb4910814907e2306c189406d865a0bd40368a8115e63024081892a86b34db449342f585ea0c9c1a18bec85eb2fb45d3835905ea168c60742f597da0ea417a879315d10bd61b682f515010db65f683a9088d0d66aa58ae886273e0cb468f8a85eb48841d08bed05ea12c439942f592e6021a16dc479004909960be8265057710ec3ad4265829248948d6875082fb0994566817d15d2017c4748aed01262b920bec265159a01b44d382bb15ca4c7c193814d07062bbc37f8125098605f42b48ad6857759dc98f832684cb09941ef805f0eb509961ef843b0ead07ce00f826482e7062c0b94103803a07ca008c0110205027e008809e852b00441c641938022064a13bc01105b502ae00880aa817f004405f425d8022115a110c01106b1085e0088c8081bb004406e420d802247120fbc0110e09035600880d483eb00443d041f38022436a0ebc0112c1507560089018839b0044a6a41c58022536206bc01101ad06b600888248307004457a412f8022488a06cc01121c5034600885dc804b004401240b78022007401b850d2b6501ee21b94f304da0dea03bc1a11e46439443b405380a62a12037d5fd113645ac480406d80da0e1c03b406d80da01bc0ad801f000e0074041807b00ee0d7c1c18b0f064e153cb0f858f01a221fc43d8b13241e2084414805f0a0a1c3c3be84150c3218849888b0d0966583203dd3f700de01b400e808300f602dc00f800716520d9c28340b7965a2cac02f91ad0a9e2cbca8e8a9680f70074041806d00de01ec5958087150e2a5a043c011128501ee00f807b000d020e00892fe80f715541b386fd0cc61634393406d803a004417d92ff00d901de0088077026a007403d924100f6020c0098077026a007c12c8185003e001c06c9342810701dc09b8037002601ec00f82f505f609640ea81451c56251203dc077003e001c043801300f60bd417d808304b22bc44ab407b810e01ec0098077003e001c086825900b2060c57888cb003e0a5400388510365021e008808700ee00748ec813708f202dc036d38d00d902de03b8135026e007c003832f0ffa123489c84291702232a043c01100ee00748ec8197026a04dc097801f05f6020c05b84790ffa2364977810b0a7d01de008801d25fe007c61d81d5006e0c8a037c1ad010e214c03781ad03f6007c00381d500ee0734110407780ee07ec31e9565010e007c500806f035a001c0e293d5224e139408741c5803e01dc909406f835a39b40088087035a042c0eb806f1d0a01ec10681c50cbe0672037c1d700ee007c03741d7803e001c0d68ce5010e007c9c241ad810e0fec03b8083010e007c1fd81fb03aa044a05bc011003a160c2c3916125820424021802525b202da043c01f010e07ec0eb93c100ee0e0c0d683fd03e6001c1f6864f0fca19cc0cc81f71261075e04381ad07fa007c0038417010e0e0c0d6801f07fa07ec8a984df1a02075c2e086070df507ce0fd81f2835b01dc0fd81ad03e718f40489396835b06b40fd801f28ba06b404381fb003e39b441d85cb021906b60fd801f035a0aea043c1fb003e0754043801f000e34cc043807703f6007c45b93f703ea085caa281f283eb22dc8ca4087802209741f9801d03f6007c5608077000e4bfc18988cb04be447c24687fd021a021c9f5842903ea085a12ec011003a07ec00f8ac100ee00b40038409065e097410b92ff1196097c2e5848d0ffa0434043842903ee2e44398875084bb01dc197840903f6007c560801f000e232c12f848b0ffa18fa0d5c2771a7501de008836d05f6007c00381ab06de0ff403b843083ef17042e1825d002607da03bc01f05f607ec003945d00ed0dbe17d81fb003e0dbc1bfd45d03590dbe17d825b803e001c12d885102b1096e00f8d33000d06ae0d581fb05f630d20d5c01f03f6075417d8217271a007c0fd81d5003a534412d836f0bda18ec98b920d03550dbe17d801f1196001a1b6c01d0e5a59dc0364357805a1d5a1a3c39b2b3e2b3a1a2d0d917b22f8425b8bec8647386475e83231cc90d061a084ed0d1d0d067068e0f063a382219bcf1b1fc20c747e9433598c6310c18e8c5a866331ac623831d18bd0cbe350801f000e0cbc2248312865f007c71586a10106001ca7b8b5a8627007c18980830862001a189c083115e007c003807980f23a7a177cc2b18aa099c60e4083803e22dc71583ff07e2020ca898313115e17e43d9946b0c96193415a82f105de3b5c1c98eac8627007c71580832a260ffc185ca332abe59a2182c0110b25020e00f8e2b010654a4182867321ca193c154408387fe007c71580070f660c2c041850b2abe28ca041c473068e19cc327808286171ecc3f282a987fe0af400f80071a52399c13582a8860b4eac28a42f18ade3902177cc2b0b1224cc8898bf2854f0ec4153426f84de359216cc2d905de0c7c2528e2685df305c6a342d997a6) (q (ReplayFast.packedGroup 6 0x2920c0d43f213d03762a08e1881ab007c26a4097803e13549ad8181051a0074016801f026e04ec099875b07160e4406e81c91176025c06a811500fa02dc84541c982aa072206ec181003e04dc1c881fb07160cb4016875b026604ec0cb8287051a007410885a302aa42ac87380dd067e1a447468d291d3e39e477a80a7054a45144ad4211803e00b43ad8c3d03020e440fd8503051e0a347338e9f0422084c433848308363b72109c71727563bda108c3d91dae38f41cd8cbd068d075e9fc83d918e1035600e84b30656035408841bb909e3bda0c0c28f005a007c3ad81d7030206ec0fe8a330dba4eaa0fec6e32abd075e00f802d0eb60a1c147828d006e59a4519900318fe065c2b7955f0dca1e448288fc91e9e420c6cc82111d350606016875b03023bdc016875b0376065c27d801d0bea4c349d591470a16169c19885d310ce46dc39f847906ae065419541bbacd224bca94914683034aec2b08473005a1d6c0c086eb061506060cb856108e613ec016875b003a1734287939b261a0cc44998d05236e11e439f81d7032a060205ec03304ad025e2428287051e0a3401681fd006e084c10a90831f923d3c6cc81bb014e00e4345879f0f4a10e43d8877911ee02f484e80ed2642025a10acf1b1ace3e3474d8ff4842700dc801803703f63d3c620821508ca425a0fec485051e0a3428183e70a5a315c62383e32422084c0fe81fb262e304ca208c4887cf12140a4828f07ce14548a380a487cf13ec240893302924c3477b43e3988e106c6394257814e38cc3bb87750f461ec484f85bb04ad0d5e1ab908b1e8a40fc427831d20350f3e1a283cf24ca1bfc58c43cf8dfe2a4a1ddca93268228221aec70706b90a5e14b9026872b3a5468f80f11b510d160168a9524ca2c6a195c02d068a4994195806d15ae12d456f432b805a0e5419584b715a90e5626084bb15a10cae0168add24ca2f82190cc2718460c8461842fb805a269493289ec857330a46128321186509be6148c2f04e2305212ec137121d07d6278961c8353033c1c141a7aa6e3b9a0cac13b09f60714110805b04b9062639b85f082071784301820f0c4d036e5ef826f1ff9035e17f848e8187178c22284ae80cb063487a801d09d6066403281032c120712032c18d0332007404384eb01b6167c9b58065022a00ec06b813d03ea14040c4848f25f64fac23b86d70db21cec34a85c10c1e030c2144189831a066400e808709d6019408a803b26d6074c73a816b0365019617d80cf04b1014e0c4801f14ce019450d805306562a120c4c0651436014c542818914ce0f3c8fe8573244a065478783091f2229320c4c52500ca4db450d4065835212f400f8053150a0f3438381a700da01941c08bc51456049496f87cf1bfd0196032899100a62a140d3806d0aaa1634383859d118a0ae4197962b25be21fc90788210b4a12cc28c818903ae29f215cc1a700da1634a7683e280cb06a4032801e834f014c54295330b0e069a0d4ca4d2a96299a029c37f00a6299c0d48a1b0e5221e415c41a98352046c03641a9831a0dfcb1e819880a7007c02983272526221c3ee83bb06120e541298a4c80a71ca4029858d03510f8e8fe8a1b003e06740c88a4d018e0b5c12987db1f46352c43a872313790ae615c806e86ff1ca48fc806d00a610ec53e855f179d0ae615c8a4c835347f40d4426384c60dfa1efc26311990f76131916a80ef098c03b43c984c64d0a034c26300d1001eafb8006878f441400343c58e1a001a00fc01f000d05a613181688787098c45b43c184c651721dfc2631c550ee66a88006842f085c00341d984c607621dbcadb000d0ec613195b0873f098c4fe434d84c60d321cec263083d05ae131816a8733098cb29439384c628021c7c26322a50e3613188bc870f098c96c4383ad0e001a1bdc26326e10dc6131890286df571c003436d8cda001a1b1c2631e450d661318b5286274f8c00342ff84c64f0217ec26326e50bd613190a285e743cc00342ed84c6448a12fc26304bd0bae33480068533098c852428f851e001a145c28b000d07460e880068527098c89f428d851a001a144c289000d0a1e1438006850b0a1400342838506001a13ec27d000d0a06140800684ff09fc003429184c60bf2132c26305fd0966179800684570bb400341d38cde001a0b7c299000d059e1498006829319c4003414383a6001a083c291000d03261318672818f098c12c409385d6001a037c05300da1d4c954875313de281c21d86f913220df461693bf04964d141d7405380da03140298a0700de26444748093075d01be036806f23460ebc37c812880df01b494489f70966133c4fd842b023637144d3405380da014c03780c91436031c54240c984ca503a037d28900de2b5c60080c78ae6092c09284c880df01bc26780c715da2b7c1bc855b274619f455940c78ab601ac8fe8573049653f40a18371024a49b40b3406f818a4a2403585b50b6214cc8d1806f020e2b92037c15b003e001c2b990ab00320dc41b183f907ee0b0c662405380a601b406385b10aca468c037934117f101be26b806f180e1be40f88b9c80df007c037405380da031c2d885652d56007c5428a7100de014a063c06d018e0524062802d099e014c54288e9034628d401b822a80a7054c09286f9018a00b40b782f511d229dc064805285eb) (ReplayFast.packedGroup 6 0x19144458859061e4a243108988837f05a44c9898325be21d48f58df12a9e26148fe897c82d305a408d91f9131d05a64c1897d02d2007caa5898682d3260c0b482bd05820b1415f898700a625fc3a59525131e06fc20483810b2d06fe1e6859682d306fc6898987018e25f44c181d907e205a474041d99a260a4c4c341bf92fa16744c1825305ae1f843ed87bd10ea06fc0678f8718a609b20dfc1bf00a6549496f898e837f260c12986632a4209e44c781cb005a096a0d9caef075d06b62c080d39dbe0362015d1f9005a034c01583af2c0621d43ed91eb019e4a4c4f091fd134a0b5c4e9402b81a600b4015898f019e53fc4f091fd10e22692015c02d0ac604dc0d691b5134a00acb3b89e0835b04dc3e282fa81a700b400f89ed0752034c38a89e081a700b400f89ed0752203c22381f1075e263c06982c6833f13ec280953e808f08d41324007808e14d4295819f0f5a08dc02288f308de13842be8e0b000e17fc0d981ac833f011c0cf87ac835b13fc27d81d8833f011c27d85ff09fe14d429582ed033e08d4119846f09c613840ec419f850a011c0cf8e0b012e06b20cfc19f050a011c0d6c1ad11fa09320d6c57d08ba122a0cfc285008e011427d81c30b0213fc28081bf05d606b41268095027a067a0dfc5350a6e0d440df88af053e13f2176c34d008d0a7e30b86b518d90a16023834d09f6011c29a852b0452089c23784e109c617fc27f81d98de2574a0e0c5e1000b180c00241bf8a6a13ec295804712c20bb41a8862d09f903d614f85b701ea012465c87b6808f07040df84e109c615f429a852b091a39d41b182ff007a11b41c9804703b20cbc14241d98bf20bbc61584fd0c9e18b40ec435198560bbe60c826718a50a16457875b05dd07060e185810afa123404b828505d60a2c0cf80410b02067c27f84fb0a0214d429583c5027a06b485841bf8afa12220dec1bd037e07047a94293818e3b3a146c28d1d7906ce149801e8327031c0d9801e830f373c6e5869f1b91031e00f819307fe031c77c40ada94202b40c3434d9c16007a0c9c193003e0ffc0638c7883270ffc1a640ad832602b21a6c3111cea007a063c3ff003e06740c880c6862301040d042d58342067401d80d8858703640ce426d84be0e1c8c880c684d70f0caca42558b0e3be41a68ce484970d8c0d040bd84d602f2110c26b1cd50866b498158818700bc06141f585f207d20f8c3a90e65077e372871a82eb0f7c141416f9196059a0acc159020d00161348004825300b476640d79a6605ba065c01d031a11449b582208047139caf5802302ea549406289f103e2008caf5952502ea03144f880d709ce26740a08129075e47ec06589e903be2732094d52502ea008c06295eb13e21be409480d682eb03140ba80d700460df437c821929b6319a10cc1750046139c0f8c24b0432468c1d081250ec505d601184e702ea092c8d1812509e505d601195eb24ca26a206bc0c51e6e549406b80232bd6264c0b5c11b072e25f206bc4e72d56008c06289868047046c01193350197139c3c686b52bf9008e1bd84e72d56035c99a874f01da039caf5802d02d609540ba8023143a2b3c5708ab500d60df416a80cb076d008e0ba80ed01ce1be40f882d5004612e46f28fe707361b2c0358cb30466328a011ca1500462aba0f8c0ed019a0c443c08ac682eb10e407680e704da1be40ba80cd06a207c41ca426d962a09b425c8de484db2f9453c8bcb173d0956076816b01ae4cd407395eb005a09b416a82c316ee2c546e886d104a90b0e13682d501da05ac06b933501ce57ac01682c315c22b6455a863301960952161c26d05aa4cd43a795eb23c60a9c399426d81da05ac06b93350e9e039caf5802d019a0efc1368ac505862aaa1dfcb8f17ba0b0e161863304a909b6016816b09ce5aac06b874f2bd609b43198255057a3572136c6f906a207c45c242558d2e371c6f38dd10d7e1b2c6f58de90cca09b46db82330446322c12a8dc086a329a45218a6114be1be41a84395872a2aaa1dbcdd1191608f46ee439b8ca657145064395970e273426b8b84871f074c24740d7ac4e1594062855f2a4a139c016837b052234c406b83c886f700b424e83b681af0bb406b416b84be139c245816b2c4e15942af8d3086e3349c1abcee101fe3a720ffc04f03fd0cae1ca832b19de03fc6d0432b81f25a8216cce911c3a3462167c62b251906de0b5828481d306dc028835f1c160bf4a95803706e201a4167832b05b20d7c1ab840903321b2407443719c160bf401b85110a5a17f498695372a56599c028835f2a720e7c067835787e601e20dbc069036d0b669e284f8836f197402882fd0bfa54ac16c41a79ada0c7c68640e59a523bc413a8e9e80d30dec00581a680a3014417e819880a30dec01e800b0012382c1c785850b0e04841ab87e529ee1b741df84890d6e1b2427584d1019e0dc42048381135601a40728533123206dc02893c886e30fbc256435786f6002c06389e2865754dc1b841b1832e05540d880b51cae24ca185c375024d0a9612f848a851f311418e8c5c851b399418e8eaa850f186c75f4257a7f230e204ec439013905c60b88114842b3a9c18e8eb28427142c01b421181f602e204bc1d3012d07260168755052d03561a3839b0259025e00f828f012e072404b80d50332048477b41c989aa))))) (q (q (q (ReplayFast.packedGroup 6 0x48c56587d71765048e0918529096605ba0b6c02d0eaa1d6c00692210b461cec067811f006e058c0b2812317cd059601686ff1766580c1aa83ca82c7025c25986d70456096c1c48ebc82474c7c5d8411f831a4f82060c0c105b9036e2138eed17150306134827501b502b612f81f0811b02340068286811b023400681ba811b0034b349173125e0036016800d011a047c04b8165015a048c3ad86cf022a044459d816701822deca9b95be8183059408f8097015a0234016875b0d9e045459d8111053e013c3aa8123018205b4006801d038a00dc0a586290c564f6a0a5cc6904e22dec00e812f02f20342091c0c1015a0594046802d07221d6c12194a88183047c0568165012e0234016875b0d9e0dbc186811503520442056c11f011a00b43ad86cf012e4bdc0b1811f006e02b40b8802d011a1d542ce953702da4c343778165012e00342c4812303564f1400e8b3b008a05fc0a582da815b0234016811f02c61d542ce953702da4c343778165012e06ac046802d023e058c0b6930d006e05c43ad86bb0d9e059400e8b3b05060304185879906ea0ed431981d1015a094a060ce8f1a2e326c75d8e7d005203020b8c163023e00b404687550b3a54dc0b6930d0dde059404b81712cd608e40d5c2ed05dd05c60b18037005a02343ad86cf02df1e0cafa41639a4e0234016875b0d9e05941ab816302de0d7c30c85a9075d058e0b1800d011a05bc9068391047203720b1c08d02da05bc08f802d0eaa1d6c0068c69032e025c0b2816302ce06ac3678e9d02e203fc770417182de05b40b18197024a0234016811f0eb61b3c3aa81710366154417d41ab8b3a007490683910c560734068865910cd05c61c4838b03f6090c319920d026a5a941a6416f82da0234006801d005a05c4634875b02de06ac068862b120a0a320d5c08d005a047c3ad86bb0b3a059404b800d0e3205e4141964682df0234016875b001a05c4634816f02da007410481ab01a10826006811f16f60a3c1418bf302ca0ab404b82e90d761a5c306862b03b61eb4013903910be030416441ab823e00345bd8283011a00b43ad809702e24a0432d4179812e0cd40b38659126505be0b7811f001a02340b2828d167600b43ad830b0d9e0d2c1da4171811a0c3a0b7c00d051a2cec0bc800d011a05941468b3b005a01040ed8229295a1d6c0b786cf06e105be1ba81d482db00342f985ef02da00b44af828c82db17bc2f9800d051a05b40cb81250bde023401687550eb61b3c317838907221544906817106e20a520b6c5ef0be6003406e4165811a00b4b21411f819e0236006801f07fa031c139808d02de05b45d5820904be17bc377930d1265023613980c707fa007c00680e907620b02006d173001a007c0638273011a05d40d5408d801a09cc06389e3003d019e940848c801b033c006802d0eb61b3cb21917306e100360068067061e00b43ad86bb023e1b3cb218097011a059491482f3022a06a6a688b3b2b7e059a0b2c08d001a019c187802d0eb61aec08f856f0b3a05940d486e308b210b20d4c56f0b3a0c5c18d870708b219fa0b2d0e102f210b4aaf408d80ce00b43ad86cf2c860594016875b0d760c3c00e81cd058a019c1a48633001a45cc90686cf2c8606a41228175016a02349774245a2e6019c90683af005a590c04b830725c20bec12281250652072c0b7424580ce00348b98323167605e20d4c02d0eb61aec187801d039a0b141a4917300ce48341d7800d2c86025c18381a905f60d4412281cb0cd60ca6194933726cd0d4659d829f2ae506a6945917f0f8900368b98067241a00b43ad86cf03520e2418a8633001a5a941c7434d9db63b8465584411cc906a6016875b0d760c3c19c82c50e2e557ca674067805a1d6c35d830f003a019c1c8838b067207341624067a2e60c3c04b802d2c861d6c36786bb0352019c08a8b3b0645019e34b8323167605d41a8834b097e3a3c64d8ebb1cfa345c1bb816900ce03021a5c02d0f320c2c1ba86330706094a0d4c697005a557c1a685c502de0d2c59d816303f618cc08a835106ee0c2c1ba81a904a50dde25f8e8f1d7639f49ff8d1686a304541da830b1d690d362b7859d023a065c86585f0858f00b49a08be6823f047c78782c7219658fa1a5c49902dd0c3e016875485e3444413042ef84c2059a176d10902cd0b5e1ec80d518dd0b1e1a58f0e858b1d1cb1f8c7a842300a410842c185d20a3c13a82ad858a3f7a104c20917510a3e1608d0a84e70ff4361832e84e30a3c63241038bc21a9c0178445270e040a104c2711c3e082461f8275063e340a138c27104e635bc18e82ac858b38d418f8fd084d30b746b2826917bd0b066b5831f1ae10afe0168757052d0a7e057816e852b06cc17d41d9a0f634247f8402b805649940ec4293874258fc4614107820e391406b41df83be16220eac9d903aa046c3eb899c83ab27b498f89d8811f0afc1d7829f13da27c4015889f0526155404791e7026e0a544ce8191031e279c0ea95c30c4a26c215fc29f10f227b214fc02308760a4e015936d13e2124c0b44285acfa0b0a13cd1f913d9096e1ba837706ce2c2a129d6a3098653d20f8c2f1073d00ae01589f083b300ac4d441bf90821fe4411416b8b8a4e9a0b4c169132606fc4c381c702d6263a0dfc1691326260c00f81bf131e1be4a9280530cf2) (ReplayFast.packedGroup 6 0x33c020806100ca07ec01c800d012e0a0c01280191d3a3ba477786a71d3a3bbc7458ebd1a4e3b5414e80a707c21f0ca284019804a018414180390032003474e8ee91d16349c05383d90e521cec1508ef2810f3af470c831f1d5500960308283008200940a3809b010e5a4204dc02500ca01840a381d10082006400e855307a62d7404d4087804a01040328061028e021c0e88019003a2d5c46187072292026e06c8198810f0104012801907b203547098eb1063e051c752404182c6018401280411c16019a020c02d0eb60184141804100ca0894012830f299e0342020c02525ee0662012c0610396019401c8019010e00b4092809b060e04740ba90cb22fe1d6c3aa802506be089411b8339064a034416287cd022a1a1c90780e712320becac58168804b026c03080390f6605d408e917f219600b400687550eb602c4012913301a21cec36b4025810e026c058863700c2010408e80650f6645fc00e81e926260092058c08700c2026c08e819f219600b4032804126ba00e43d9817522fe213c3aa859d12661d6c34b81fb003a02fc11381e9004a04cc058811512320c2c0758eee817f026c01c8061010e0474020819f219600b4006806503fa1d542ce8933003a093476f82da813700b43aa8061017e026c18c85fd0f6600b43ad930d22de123c068c4b30072006404386bd03f20a4c09f409b80c202fc2fe8041010e067c032803900320074113809b01da246402c80e70db603842cd813d0162142c49980d1025e07ac06e40d187b20354290409b805a1d5404d806101a22d3ca7b40d181a201940308227044a0c643d981fb0072006404384d50d7a1a1c08a80e706163ae4075cc9b1cfa3a3c1728da281a300b434b875a813701843d98039001a00b404d8697227606d204dc06500c2089c112831903f600e400c83d901361cec1bb409b80c20bf40688087033e00641ec859d00ca021c016875b061600dc04d81f50a160d3a068c01907a502fe03080bf019e0a0a05fc06500c202fc1138225010e067c3d981fb0072006400e800d13c6050c0cb811903d607a40a583d90b3a31a439d873701a206d41bb858908f611f4075810d12320c2a0a5c019023200740168ed501aa31a4097963f0d061d6a05fc0610f6602fc043802d07161d5403080cf050601940a180390032021c00e800d005a1d6c10686d7096607e409f83a105260d740978543059d04fe016816f005a28345589167155504ce23f9210817f01840208087033e006400e830f0b3a04643838353017e1cdc23c89328233230c1e98ed481bb07b41e9825702324e82030c0650072021c006806101ba13e475e93171c71037606e800d00720194030824f0076091c01687550b3a1d6c0678097010e07ac03f80b5032e04cc09e886721960a348b7848c8267006c099811d06da00dc0a5407f812e059a030c087071600b43aa859d01ba033c04b8065007200340b38061067e1cdc05a824911c624ca030c0cf012e00e406e8167032e00b43aa808707161c1c1af859d0eb604940328019001a05c409980b502da219c057873521961b5c2598061045e043448c82fb02d2155c2d58831107248b43f9879d133a46244cc406187160d7c016824906ba0a8c030813f02de283403f8ab082e31c1c9b5816d84c21a4c9bd40dd810e00b406e856f02da059415a94cf0eaa0e2c19c86552c7d05b606780970072059a06ec0cf012e00e406e82b9064254dc0b6816682df49948fc8b8a82db025ca6782ed04c105961a08323028f04840cc413b8ade077a032c019010e01941a2813b24ca59145044065828e019401c800d040a051c0328039001a59b4004d51929ee00248044147819e019401c8019010e00340b2879902da0ccc0a3416d89f6025c01c8167016a0c8c0cb828d186e17446c84165812e0a0c3d68e9d0f323adc75c8d171cfa3accab78a5a828f0d1409d92650775048e4898a10807300e4067808709aa08ac1c84039805a033c01c822b0eb500e609180388277288c581898d151900e6067828904fe025c006813b00723aec75c8d171d6e39f472d80a7006625b209dc4d5019e09fc04b800d0d2e1afc68b8ebb1d623adc75c8e7d0c82178405382b3108d048e043879880cb021c1c84039805a1cec4584019810e00641c5802d0b461d5200cc30f010e00642d184f88033051c00e85a30f8a04ec8bf8019060a11c4b484019828e1f1406780970b4645fc0c684fb0b3e003439d818900320a2468b828d1d723adc75d8e7d1cb6029c8b7896d0072085200cc73b07421f1406780970b4645fc26a8065010e003436b84b30772006425f8122828f00dc043818d0aa213e475e4123805a07540b4837322ce4d94750409b812e003401681470625021e04d802d0eaa048c168811f23f248841d0801d005a05940b682cb0686021c4f0416d805a0d0c5bf4165805a0dd41f287e90fd61fb43e891cf1052498c0b296031791059637e90b4824700b404d875523f200b4932837506862afc0918ae32c0622043f991891561058e06780968247007402a409b803a00b43aa812300aa033c04d81398b1e025c390854f267621fc09288211026019a04dc02d23f22f9a02ac14d09f604dc9e292510ac6020c8dd8139070a05ec02a809a824705b401687550eb600340918503006e033c0b281630e76230c76a4123805a)) (q (ReplayFast.packedGroup 6 0x3e04a288349053a41f2045d52b001a069c045808d800200340468c908117022c04b80af0bc2028a059c00d1c6e0c7c7e940af801a0b4a051c08b0512002c00680af063e38b40518e36815f022c144800b001a3e5c7e980a38c86028a045c00d0116392a056ce371c9e3894054c643014244f49ba40a381421a9cb1940a1814e0842043cd671ffe3fc405382ab28a100ae02581e103ce0a6c7fd400380560cb40438002811b00040068cd5063e333a045c00d208a0c7c80f4087ab7a079a03fc0a901e901a65da89aa80cb0bdc19740058bc208740024061801600340f94001800200de0068d28806b002c00683ed00fd00060058001006a007c04b816700c23d440058035012e00040b38061047a019400f801d072200dc0bb84fb274e446c0cc82b50dba034a030c001001a0a1c03286e10002557c0b24035801a00040058020800300d400689eb167600f4016809700021eb48ae85df1d3e3bc47758edd0c861a9c8a840358016003474640018016003474689eb001a000474f402d9cea0392000c9eb046e01840fd8b3b001a099c04b8069011600d4000802d0d4e025c05b402d8d2e0a6c1338097014e003401690910c86218435482e10f62421c07680f11c02128c27a912108ba021a000c29b04ce025c053800d06c20b7c046909110c21ed43db87610ef2078400080b8811b1a9c778408b80d20a6c133809713d608dc03081fb1676003404590910c060dd41b383ac811701a414d826713d608dc03081fb10c21ed43dc87b10ec21d943e082e306c216e40f14069844e003473c4061801600347f08fa104ce025c0b3904b007a2cec82286a700c245743d685c12076217c14d94411ed5018682585e10d4e07ec11380051ed5004e11b8f108017004c0059221003a42ac29985390a8a053c2388133032a0472005d1f9001500ce1bf8aec801700cc9328013001601a413f800d005a01b455882cd074a3fc2019d1f900d2007c016806114ca00cc5f780db088d00ce034801f005a018453282c700662ecc0098097001a1c1ca978741282e06e49608425261a028483e406180d2007c01680331766004c128800d24422b2c0b98bef0e0e1d0438b825d02722f9a019c01300d2007c016931f0066299491087d7159500ce1b2815b065a01a4141801f001a0e2c045968d06124032009c013006e0192009c4fb001601a4141801f016a50d401983d507b206340d888670196004a019c069003e50d405a84fb0a0600347898033031a347434088670196028c057871725c201a4141809704fe007c006838b09f2022c19b8ddf209635cc37585fb01e2006c81d4033816a13ec7898069003e025c00687a90e2e00cc032403581a24254848869d1ff500ce37585fb0919004e36f82be801701a4141809704fe007c00e800d00c213ec046800b0b3a044c17680130e7a1b540e6839102324832009c00b00c2023408980b3015e028c00e800d002607da00dc035108a44a405c40138bbe01a4141801f001a066409b839103f6004c6948e6700660602009c06904fe0034b4f400b811a018427d8069003e003406e80ad0016004c0c781970251004e0068069015a007c03084fb011a037400580d5016a219c36f907c8017063491086810716004c005801b02aa09da056c00d00d2007c06e808d00c213ec05a828307aa0f6419c818d0362219c36f81c8811b018427d80690506025c13f801f001a023436a80ad0caa167c2ce853d05ae02fca0d80c907b502b6034827f012e0034141808d0daa1a4c059806109f615e40658069050602b2089c59d016a01a404b827f003e003434982610daa46a42bf865707120e2c499873f04864be2030c03700c2044c05982f08227003463e8113019702d409d86810b121c5c91a4061801a01a4141803718fa025c13f801f052e28cc63f81970d02002c00d80af26d6032c3bf80611882426c6cc8f4f1c0e0e1410f83ce826701a4141800d1dee433c052412980d20a0c00f800d07b2035483e90cf1c9104760c6859f26d61a0208cc037113a0e44b318389278a05342299170817f166c29e859d00d20a0c04b827f001a023463f83310daa505405f40698d4201a2089c00d18fd01a6034806481d704dc01b406980d2003403140e5801a0392045c00d146645fcb34402b803e0034015838b026e158c57f920d0b7e05ac98695cc8057007c00e800d071604dc2b18aff0106022c1eb872f005503860068ebe81bb167c0eb40d1a1323ffc34c86a72001011e023828a8083010406f40c987b202fc1a940c7a0ae07140d040c183423aa40ce40bf8dc20544b464041805a1fdc020801f0b3206840ce82f504a901de32780c8808300b40208077003d010602085f50251010601687f7003e00b42cc804127a902de0068ef08163080c73c40ad801a0a1a04dcd970d4e364a043d0810d4e41fa032c00d1ded018600683d3118641f2020c26d003d00e66bd8b351fd10096063801f001a055c006801f018e006416c819d032206da00ccec91d2209d468c400d80320034063801f004a03a43d982990d0a0302012c025003200341fe80c7003e044c22d828d065e1b2400980b6804b006400680c7003e557c2b786e5032609bc0564019801a0ff4063801f00320094074808702ea2d6a012c323275a0d0200cc00d07fa031c00f820b01d2021c0ba83e8801b) (ReplayFast.packedGroup 6 0x54a0cdc02502c349945ec4131804a04c45ec94b7111a46c40b08ad5233a2e520b0c02517b2047c0a9d4c102c104c60128bd914de0ea40a98ad5031a0dcc827813082a70094abe8bd8824b009418040e3824a054c0718ad310f22b52071c153024a2b540cd8ad90b3a13ec07183a1034204dc2b196b115721c1c2898924834304940a98ad52c8a284a071cad50aaa0684509837d01c506860cd8ad911aa5ac402a8ab88337476c0128729054d054e0928153033647e45ff81a107662e520d0ca6f06fa2564379951f111e2fdc3f9809f07d6576c4fa419b823e4884a6083a123662fdc4078bfe82a704940a9811f05a253048d98bbb2c762fda0a9c12502a6168c0cd419f804a06763ad802a83372eecb228a5282a700941b5832d0716029a092c025024a037c08d8a12824b054c08d81250e220e9455641998332002c5684199804a49945ea4197804a02220cac16f03b5064e0128264831f00941c44189804a096a0c2c84309ed06062c380be82ff049401b400180020ac200cc0010031031e00080c681830004060417b800236fa01cc0010071041e000810682f30004161417780023bea0bac00105a905ce00082d882e30004736416f80020c420b6c001049505ae000828482cf000473041658002415a0b1c00104c5057e00081ee813f000404f4159800212720abc0010fa9055600083c682a300046f0414f800236920a6c0010bd5052e000884a828f000410c4145800206120a1c00111fd04fe0008cb4827b000443b40d78002035a09dc00111f104e600090b28267000469f4129800235ea08ec0011ae904660008d76822f00046f141138002414a081c00120c903d60008fa481e300047f240eb80023b0a074c00120c103960008f6e81c300046f240dd8002418a06dc0011afd0356000906e81a7000482c40d180020512067c0011cb9032e0008fe28193000476040bf8002067205dc001033502e60008fe8816f00046bc40b58002320a059c0011a3102c60008cd8815f00046e040ad80023a42054c0011939029e0008eae814b000466340a38002379a050c00119e9026e0008cc0812f0004645408d800240a2045c00120d9021e0008f7080ff0004817407b80023372038c00120b90096012802a80d30004762406780024f62032c00102b101860008ecc80bb00040ab40518d7e5a9a01bc001034100d6234899a80630004acd402d800239ba015c0011d9d009e39d801f804a1d4a00dc4391ab500360008ec8801700049b6400980023b1a002c00119c9000e63c8001801600040018001003e00241af83fb00a20012004c001003e382c00482fd01d200340334009801200340308000801b000400f806505fd002601b8001003e002c00680711f910016072802d00d20bfa001c2a9006900060068d2900060034000916f1ded00060068ef7001a3b74006800b02c6002403d80050bce000473b80a71d190006006800300160024075884f000200a401a8005024a1114221801b1e1a3e5c7e0831d2b4a3e8200dd1250eee1fec99d884480030034001800b02c6002403d80050002330c6098c1119da32dc053884f22de17a46678ce31cee0c74110843919aa07ecb31821319d20174058400980020034656800d019e0a2492480cf0512001400181250016003477b8e8d1d3e45bc0538edd11ea006c221933a800b058c05b40038002002c00680cf012e01fc1448009011a000c6758fc71ffe3dfc050829b040e012c3bb87750ec21ec42de81e4800702340048005019e01fc04582890016003400187ad2a3253dc01880270dc200ac07d808718923d5c7bb8119014e02ec7be4087819e01fc1448009011a001400187ad0062022ca8c802729ee1b84015800b001a02a40438c4d023100ae00581bd001a3e3471b8ff51ebe3f4c0539125081a012c08b918a8007022c144800b001a07ec11c8003006200a404d8f8d1ebe00ac892409b8016003407d80871eae3df47bb80a70175021e005800d01523edc0818fc080630004005800d0061000e1448001001600340018031998632446668cbf053600c44064003851200340018e9e805700340058f8d012e1ddc3ba87610f6200ac043830911563f4a001c239001600340018f7d01523f02001c0fb0116002c00685e10d4e000c7ab86432c660282001c02903a20a2400084af0872000c97a408d8012033c03f8289012e0014000800b001a321c6ab8d971ace350c103808d0472026c0e08d92811b033c03f8289001a359c0008c870012350c04b8d97183e001404587ad023236140818d9280130014067807f01160894004408b8512025c000800b001a3f246768d992006426c05380a10eea1ec42db886111ee381c7c08e97213901fe0068ef7028e0292002c0cf000901c61339002800b00349f6809701c2002c0068289000a01c40d380af0166023403f808b063e3e5c05380a10eea1ec443088f71ec62544812408b811a0a2404b800b001a38b474480ac80ff086c04b80af00160034045831f1c5a01fc6cd408b801600347cb8ddb00ff190c03f92651dc901c60708005028e0a2404b8001001600347288fc919da400c6cc909b02be029c050821b0eee1dd43b787b100e2218447b8e071f02254484e40058512025c000800b001a022c7288fc919da400c6cc909721360c7c05380a10d4e409c3ba80050f62))) (q (q (ReplayFast.packedGroup 6 0xd404d8001009201462728054809302ec0524029808e0062006c0a9016202ec05b8019001a000403d802b014a012408c80e501d20494107804b00520154076810909b212540c28117056e037402881128093015409280ed0212136402489650ffe1dcc04580a3015e083c765408b92ca1ffc3b9968503f6064a024c02f014204a40998049041e1eac0c282b701b6014408e407b817602dc00080190d821b4c00680b1015201ec0918103011603540df84f6816f0064078809b81360062058c019100e000c00c82230176064c1ac86cd0001026e11a8192811b03dc07e80a080bb02c407080f701de02da01cc1250033006409a848500ba015407d813b0072023407a84450135017602e8134827704d409d805d89ca017209dc1350d8a09aa09ac0fb00ca382c07d806506c6493204dc0b504ce026a07ac11904ce03d207dc64f0d09017601a801912320e6402e40b989c60152052c0a900121114075408d814a023405c40c389d600d4056c0a9015a03ec05940878232030c094407b811601ec1078086824702ec0b3411f8d960012086c0a3088a045a078c6d100550336066814a81bf04441958034819b03340b88152819b032c01b80cd01be055473195be81bf058c1cc80d6819b051c0b780648197043448c8034818f03b40ce813b06a603340d28da6811f060c06f408d888a03c2044c06901d610fc004400188d6000402a40118846059400880c6806b0234065808f1996032c93280890196023c5938035134902260b48089011e01044d2808d0e8502160428054811b032c09a8089819602340659265011e071c4d440358046032c1be808f006a46ac4d34035806a0222065c08f02e606cc02081692682032c1d7408f823e048c047411f811a023c0ae81690082047c91083af0742477c1b091f51409057604791df023628148ef858d0756527a047c08f0316046c4f0815d038e27920aec08f011a062a047c5a3011e47c41d081350b1a42da09bc42f00a904d609a8023011a007ca914135a4ca26942d180df0055023604691f91a8a49942d189a4811b046c0468088824f04dc01b40d38176074a065c1a3011b032c431880b011a468c011926502da1384267805502c2057409a40cba3460104011808d24ca05b427080550c42049c387408d8046269c01a8172811301041d7934102d100d6044804102d20df4011859909f600740da865d023624044d081bb006a26646aa83a50cf6032c038808d01a6066411887350caa03420ddd25d135106d6020816906fa008c08d89991aaa0e949414089808255f40b440358112046c020816906fa0e8401180350e0e06d41d7957d1aaa572cb0141b5808205a41be80230f2635541f287ed015620a4723870e806b0e843c98041006a05a20a0c56500a9022604483d103690226944804102d205cc0a08135004605b402a843302c2133c23a808915ed048e19681b481cf031408d890101cd00960128122808f009402341b9804a0a4a047c025011d06d601281d48367009413c41b1804a07720d7c025068d06ae0128200824f009409341a9804a52ba066c0250199069e0128b32834b009446141a1804a1ea20cec0250aa5066e012829083330094181418b804a27620b9c025133905b601289ee82c300944f44157804a1d6a0a9c0250721050e01283d8827300945c64135804a2732098c025148504ae0128acc824300945f841018176074c01840e38d8610c206fc0250ea9001e27d8007227102ee0308e0b22de02ec0908138819300640b681728123024402a4095812a0152053d28900a9027e23a930300a9022639d8737035d017e30e822080ab015401191f9026101560cc80a700aa022456b80c9064e0e8c04f805300be047c5fc94c102562e5a04fc08900aa0324193836b0dfa066456b895d01be027c5178bf881bf022402a89f70aba032419383a302c23162064c0a7033201542d18ad6814f00940ce808903460f641d380c880ab054c02a836b01110156071813101be0154053802500be0e2a071c0890202038c0a983a30b1a2c9c2c88989023e062c1d7960315fa592a080c0e30112054c1d18199133e0404098858d0b21040604480e30332267c0a980df00be284c9d9810081c700940a9819901be015400580e30262017c509838b02ae050a071c199001623540a98089164e038c5098083026a2af20a9c0550332002c55c40df82a6066c06f89f88337066c062813081bf00940448153033604c406f8a73033a01545df836916c22e620cec1530339066e01286970b421d5c015405580aa054c0cd819d80162b620cdc025011201540a9957d033604c406f8a7280ab0224932808901c61a5c2d180551426067409893411c422b4a0cec0250b42067202ac0250b46235434b82bb00aa4d6a0c5c18b0111066e1d39217222e0b9c8e64153804a054c394875300550666932808882a70224011815283170b7c16689ce82c30b2c5cb408980160094562808913ce05840988b85233a445c24b4089804a02245624161804a046c56280c513ce2e148ce81610f2a473cad4890082c300940cc811b158a037c52f80c513ce008c5ed818b12d21e548e783790e421c7c2b681a4826b04d401b4153838e04c6012813102c22b52098c02517b204c41a18bba826304c42d18bfe826300944ac8bd9026227d40cd8ad5013e) (ReplayFast.packedGroup 6 0x17c694401b800600a401c80190052001405f81650302002c00a8003015611d424684a3015a0a2c140802f1d46016400d402982ae0066002801503a604f2002c0030192006436686d300c6032402380048007000c05980b1033d00861de83a70261006e0148020802705141528035091d000e01880b700260124022800301d202dc0018193016e000c0ac801b0911004e0ac8013016e000c24480050035004e00980b70006004474280bf02b20644244954100ce006a024c5f7001901160538044802702dc0018013014e067a009c0b70006012c23a878d091219242fb839d0092024c14080bf002600da025c0b7000608fc0228049816e000c05f803702b24bdc1ee804a808b00ac05b800302ad010e3619615017600d600380d6803700d40cf40138af61604021800b003602a49068509003a036400980c500f6020201ac01500e100866c1907b19c23dd47a084db1f69005600a807f004200540504021802a029400a8035001601140519431013600842bc942d00e60302010c045006a0054242800b000e008406880a3017e161c32a815700b5008605180a502ae50c40104045802a02e201ccd29195a03bc6d94035802a0142014c587031a0682010cc1d182203bc610401580c2006c01b4007800e00da009c059230a067404780491c85001e00a8011005217fc02280210f5a001c41a8509014202fc005818102b215ec01a84850026024c025807d028a032c0a89185007206740ab81d8802702fc2bd81810016070c00980ad04fa053c476918501ce591c03dc1fd033a023c72140138016070c11982270026013c057814503fa01ecafd80c680f702ac0a8928e806b008401480bf106a028400a80110f5a4bdc1458035098a01a201ac07d006900560148021006e20d405085ff008a02a43d6822b0052005403d81d3028a07fc05f80c325ed01ee28487ad04560e0c01480450bfe070c05f80cb001602bc03e8227002607f4063402180f617fc02280210f5a070c09380a902d602543338231015901ee3d680450bfe070c0418093015201ea02dd43100b5007e0c1801e816b00ec057406782f605dc34f8066813305042af80a8804300842b180a881231a5c06e408b8b6201a4262814080f70244028803480ef0044262808d012e01ec07c80f3016a1a6c34f80771b1a03b46b1407780ee037468a407783f602f46b0808b013208ec6af806500ee34b205ec1fb003208b414082411a82353c3029118816b03cc06d407b89660044046809700f633fc07f8dd901ba006411981fb048236f46fe86a50bca380c1108281030d01ee008808d012e1a8c34d869f016a38146fd8dd7048201ea05ac0110d3e1a8c25984c5011a025c05a80dd01bd02d60fd80b51baa022c11d80991ba601946da807780ee1a2a05ac1fb002200641168233050209040c38dbb19f6370c15780bc812f02d4079809680e3010401b91a300860302026c071009901ce020815700b700e40d0807280af1a5c00c40498ade005402d8057062a0124ab840b782be00d405b804f02e903b612080dc81d332c41e18092813b08d40ca40819dbe027203dc6d101b901d6040816a80db0374066405383a60042025c0b1234616c424584890282052402180a8806704dc02a40118016012c03680332c3620b488b801100ea01ea025c0530082012a029c0330082014c008855d02720ef40bf87f481cb03b462540ab81da02aa070c0ed11cd0376076819881ab03b40cd4035822a00d2062c10f006902de088803480a3014401a4091812200d2059c4eb006902c627480348127024c01a407d80fa00d2001c003006902be2bd81ac805f06ac01740ab887213d2054c439085101562378054814b133402a40a388ba0152050c41d00a9026e2108054813318c402a408b88c20152037c46300a900ce9328011a3f201b4019812b23f201b402080530022022c1934011833e0044019c0c500690046008805302fa00aa008c0330e0e2384037805500224d040558ae4802301bc02a88e1006601b4ac5882f21ba00440e78ae480df00cc383806f15ca067c21c80ed02b60d6c03580a880df01ac41f812a806701bc09080330082014c438812a80df4994576803300821684037805306fa4a6c559403380da00cc2ab94b5105a47ac04c809b15da0414559409ba4ca026603680330aae52d4418882901320482041c083006900ce04d80a124ca00ca050c09b06fe048204dc87900d9022e6308ab2810f1a5c0ab407f89c2015203dc197006901d68ce813880e7360caba8df280e301c464280f3191901c607b80fd19ed01366f78d8101de337a025c3750351012619e833a808f042c119819a807306e401740218ad20152001c25900421b2c001825905f20f0412c811f0043002c010814300e200be01781ae8043096417c8039071a008201cc189031e01fa010c00500ea3a14010402f875204b2014c1c302de05e2006c1590911001600680fb00090036059800d027d00660768124800b0014006c0bb0032003401486cd0d8e0002014c0bb003200e40148393000100a62598019057a072c006865d008e09ec3dd8855015202c4099804b0176046401780ed021202840148129010e111410780730eda453c02686ae808f0064054800d0092011c05d8019000201ec01c8109021901ee02a84e50249012605480bb01de)) (q (ReplayFast.packedGroup 4 0x2e015800b0022000c002808a8023021c005c00b0022002c009800b000a009c00e80531c2a06dc03c4013800a004a005c0050016027459880d0802f00140118016803b0074029402f8d2e067a008c043002100a634b8076804f034c00840238202004200fc697004d0076071801080331a5c11f4017871e004200ac697034d003e34b868c80171b1c0084005800a0054001800b00fe010400e800f002e006417584770919005e0028015029204f2007c017001e039200cc003001601fc020801d01c207ec0118011003e00641198241005e00a200cc01d003200c400580410abe0302018c00b003e474a00cc03b007a006200fc01d0016008c2d6801f017e02d401b401d8016046c26780032862053a00cc14d00c9002e00280150006006400e800b027a0a2c06680350159002e002802f01a20bac0a48031006e007400c80b9017e002c037803b015e007c733400b800600640528031001650c46498d9d01de343a01ac08502e900c60028015027a0594aa081cb00ca000c0028015003202e406e81fb0d1606c4081402f800a005409e81652a81006e001800b286100660018019005e007400d807500d900be00c81570036000c01b803b01ca013cb4f801b000600640558475000a03840fd8015091a00441458281048200a67758e671d1a) (q (ReplayFast.packedGroup 3 0x42003c005001a001c00c80050011002e0018007023650c2003c001000a11d448084890292001c01f8009813216c2003c005000e1a2400a4007800e001400f85b4800f046c02080032826000448082eb001e002404881fb0502002c2628005000e328c03580210049002e0058005028200ca003c001000a11d424480070016000c0268023094e050402a40238016001400184c520e636047d8805f1e7d0026000800508ea122400389010292057c10b812f09fe041a000c00b000a02ec04480c90006015c06a80050176002c0008233045a002c0678009005a1064075401d800a01a2009c05d011a025a008c03b2499) (ReplayFast.packedGroup 1 0x8017000a000c003801d098a00a404f801a800f00bc001800b000a004c0028007007e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30443 : (runProg 6 (evenMask 217) (s30443,get4 s30443 0) p30443).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [15, 27] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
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
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h29 h60 h62 h64 h70 h78 h80 h87 h90 h93 h102 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u30 := (R u62 (R u29 (R u26 Z1526 26) 29) 62)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u102 (R u78 Z2364 78) 102) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u58 := (R u62 (R u60 (R u26 Z2959 26) 60) 62)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s30443 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3652,(R Z7686 u64 64),(R u1 Z3 1)⟩,⟨Z992,Z4893,Z992,Z992⟩,⟨Z1669,Z5813,Z1669,Z1669⟩,⟨(R u49 Z2576 49),(R Z7166 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z175,Z3879,(R Z7829 u64 64),Z175⟩,⟨Z1125,Z5047,Z1125,Z1125⟩,⟨(R u102 Z1972 102),(R (R (R Z6715 u16 16) u70 70) u80 80),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2810,(R (R Z7324 u16 16) u80 80),Z2810,Z2810⟩⟩,⟨⟨Z372,Z4324,Z372,Z372⟩,⟨(R Z1251 u87 87),(R Z5328 u87 87),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z6901 u16 16) u70 70) u80 80),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3037 107),Z7413,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z616 u80 80),Z4736,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1444,(R Z5528 u87 87),Z1444,Z1444⟩,⟨(R u109 Z2324 109),(R Z7010 u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3395,(R (R Z7566 u58 58) u64 64),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3713,(R Z7728 u58 58),(R u65 Z31 65)⟩,⟨Z1009,(R Z4938 u87 87),Z1009,Z1009⟩,⟨(R u102 Z1770 102),(R Z6166 u64 64),(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u60 Z2645 60),(R Z7200 u58 58),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z193,Z4012,Z193,Z193⟩,⟨Z1152,Z5216,Z1152,Z1152⟩,⟨Z2029,(R (R Z6772 u16 16) u80 80),Z2029,Z2029⟩,⟨Z2847,(R (R Z7343 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨(R u65 Z449 65),(R Z4400 u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1315 26),Z5384,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2221 43),(R (R (R Z6927 u16 16) u70 70) u80 80),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R (R u62 (R (R (R Z3181 u30 30) u58 58) u61 61) 62) u64 64),Z7440,(R (R u62 (R (R (R Z3181 u30 30) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u30 30) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110),Z4777,(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110)⟩,⟨Z1572,(R Z5572 u87 87),Z1572,Z1572⟩,⟨Z2435,(R (R Z7056 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3489,(R Z7596 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3794,Z7759,(R u65 Z69 65)⟩,⟨Z1034,(R Z4967 u87 87),Z1034,Z1034⟩,⟨Z1850,Z6336,Z1850,Z1850⟩,⟨(R u49 Z2682 49),(R Z7255 u58 58),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z4102,(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨Z1203,Z5254,Z1203,Z1203⟩,⟨Z2066,(R Z6809 u30 30),Z2066,Z2066⟩,⟨Z2876,(R (R (R Z7362 u16 16) u30 30) u80 80),Z2876,Z2876⟩⟩,⟨⟨(R u43 Z519 43),Z4564,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1392,Z5444,Z1392,Z1392⟩,⟨(R u107 Z2238 107),(R Z6954 u70 70),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3260,(R Z7467 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4804,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1588 29),Z5687,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u113 Z2506 113),(R Z7086 u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3545,(R Z7626 u64 64),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z141,Z3854,(R Z7777 u30 30),Z141⟩,⟨(R (R Z1094 u87 87) u93 93),Z5014,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1879,Z6556,Z1879,Z1879⟩,⟨(R u62 Z2745 62),(R (R Z7302 u16 16) u80 80),(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨(R Z347 u87 87),Z4238,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1222,Z5297,Z1222,Z1222⟩,⟨(R u102 Z2086 102),(R Z6862 u64 64),(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨(R u113 Z2928 113),(R (R (R Z7386 u16 16) u58 58) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z586 u16 16),Z4620,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u26 Z1414 26),Z5477,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u107 Z2270 107),(R Z6977 u70 70),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3322,(R Z7520 u58 58),Z3322,Z3322⟩⟩,⟨⟨Z957,Z4844,Z957,Z957⟩,⟨Z1630,Z5769,Z1630,Z1630⟩,⟨(R u49 Z2523 49),(R Z7137 u30 30),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3594,(R Z7651 u64 64),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3658,Z7693,(R u65 Z19 65)⟩,⟨Z996,Z4921,Z996,Z996⟩,⟨(R Z1676 u80 80),Z5853,(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u113 Z2603 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z179,Z3883,(R Z7841 u64 64),Z179⟩,⟨Z1132,(R Z5194 u87 87),Z1132,Z1132⟩,⟨(R (R u102 (R Z1991 u70 70) 102) u110 110),(R (R Z6732 u16 16) u80 80),(R (R u102 (R Z1991 u70 70) 102) u110 110),(R (R u102 (R Z1991 u70 70) 102) u110 110)⟩,⟨Z2830,(R (R Z7329 u16 16) u80 80),Z2830,Z2830⟩⟩,⟨⟨Z389,Z4332,Z389,Z389⟩,⟨(R u29 (R u26 Z1255 26) 29),(R Z5339 u87 87),(R u29 (R u26 Z1255 26) 29),(R u29 (R u26 Z1255 26) 29)⟩,⟨Z2196,(R Z6913 u70 70),Z2196,Z2196⟩,⟨(R u107 Z3045 107),Z7420,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u45 Z633 45),Z4742,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z5545 u87 87),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z7023 u70 70),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3432,Z7574,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3739,(R Z7733 u30 30),(R u1 Z36 1)⟩,⟨Z1019,Z4947,Z1019,Z1019⟩,⟨Z1781,(R (R Z6236 u16 16) u80 80),Z1781,Z1781⟩,⟨Z2660,Z7223,Z2660,Z2660⟩⟩,⟨⟨(R u1 Z206 1),Z4046,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1158,(R Z5223 u87 87),Z1158,Z1158⟩,⟨Z2043,(R (R Z6776 u16 16) u80 80),Z2043,Z2043⟩,⟨Z2856,(R (R Z7349 u16 16) u80 80),Z2856,Z2856⟩⟩,⟨⟨(R u26 Z475 26),(R Z4418 u87 87),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R (R (R u26 Z1332 26) u30 30) u58 58),Z5403,(R (R (R u26 Z1332 26) u30 30) u58 58),(R (R (R u26 Z1332 26) u30 30) u58 58)⟩,⟨(R u43 Z2225 43),(R (R (R (R Z6931 u16 16) u64 64) u70 70) u80 80),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3211,Z7448,Z3211,Z3211⟩⟩,⟨⟨(R Z748 u16 16),Z4783,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1576 29),(R Z5580 u87 87),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7062 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3498,(R Z7600 u30 30),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3811,(R Z7764 u58 58),(R u1 Z89 1)⟩,⟨Z1038,(R Z4973 u87 87),Z1038,Z1038⟩,⟨Z1858,(R Z6400 u64 64),Z1858,Z1858⟩,⟨(R u113 Z2708 113),(R Z7271 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z309,Z4120,Z309,Z309⟩,⟨Z1207,Z5271,Z1207,Z1207⟩,⟨(R Z2073 u38 38),Z6824,(R Z2073 u38 38),(R Z2073 u38 38)⟩,⟨Z2880,(R (R (R Z7366 u16 16) u30 30) u80 80),Z2880,Z2880⟩⟩,⟨⟨(R u107 Z545 107),Z4570,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1397,Z5449,Z1397,Z1397⟩,⟨Z2242,(R Z6961 u70 70),Z2242,Z2242⟩,⟨Z3298,(R Z7481 u58 58),Z3298,Z3298⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4812,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1592,Z5693,Z1592,Z1592⟩,⟨(R u113 Z2510 113),Z7101,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3564,(R (R Z7632 u58 58) u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z158,Z3861,(R Z7783 u30 30),Z158⟩,⟨Z1099,Z5020,Z1099,Z1099⟩,⟨Z1885,(R Z6566 u64 64),Z1885,Z1885⟩,⟨(R u102 Z2770 102),(R (R Z7307 u16 16) u80 80),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R Z351 u87 87),Z4254,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1238,Z5303,Z1238,Z1238⟩,⟨(R u102 Z2090 102),(R Z6877 u64 64),(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R (R Z7390 u16 16) u58 58) u80 80),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R Z590 u16 16),Z4672,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1419,Z5493,Z1419,Z1419⟩,⟨(R u107 Z2277 107),(R Z6988 u70 70),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3337,(R Z7529 u58 58),Z3337,Z3337⟩⟩,⟨⟨Z970,Z4861,Z970,Z970⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5775,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2529 49),(R Z7141 u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3614,(R Z7655 u30 30),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3684,(R Z7701 u30 30),(R u65 Z23 65)⟩,⟨Z1000,Z4927,Z1000,Z1000⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6026 u64 64),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2614 113),(R (R (R Z7179 u16 16) u30 30) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z185,Z3976,(R Z7845 u64 64),Z185⟩,⟨(R Z1142 u70 70),Z5201,(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1996,(R Z6763 u64 64),Z1996,Z1996⟩,⟨(R Z2837 u87 87),(R (R (R Z7334 u16 16) u30 30) u80 80),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),(R Z4374 u87 87),(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨(R u29 Z1273 29),Z5358,(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨(R Z2203 u110 110),(R (R (R Z6918 u16 16) u70 70) u80 80),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R (R u60 (R Z3075 u58 58) 60) u64 64),Z7424,(R (R u60 (R Z3075 u58 58) 60) u64 64),(R (R u60 (R Z3075 u58 58) 60) u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4747,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R Z1465 u90 90) u124 124),(R Z5552 u87 87),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7029 u58 58) u70 70),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3439,Z7580,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3760,Z7743,(R u1 Z40 1)⟩,⟨Z1026,Z4954,Z1026,Z1026⟩,⟨(R u107 Z1818 107),(R (R Z6250 u16 16) u80 80),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2670,Z7228,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z233 65),(R Z4068 u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1162,(R Z5230 u87 87),Z1162,Z1162⟩,⟨Z2048,Z6781,Z2048,Z2048⟩,⟨(R Z2865 u64 64),(R (R Z7354 u16 16) u80 80),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z489,Z4480,Z489,Z489⟩,⟨Z1381,(R Z5419 u87 87),Z1381,Z1381⟩,⟨(R u107 Z2229 107),(R Z6936 u70 70),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z3236 u64 64),(R Z7453 u30 30),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R Z772 u80 80),Z4789,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1580,Z5666,Z1580,Z1580⟩,⟨(R (R Z2483 u80 80) u110 110),(R (R (R Z7066 u16 16) u58 58) u80 80),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3517,Z7606,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3825,(R (R Z7768 u58 58) u64 64),(R u65 Z116 65)⟩,⟨Z1042,Z4992,Z1042,Z1042⟩,⟨Z1863,Z6456,Z1863,Z1863⟩,⟨(R u113 Z2718 113),(R (R Z7292 u58 58) u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z323,Z4214,Z323,Z323⟩,⟨Z1213,Z5278,Z1213,Z1213⟩,⟨(R u102 Z2078 102),Z6843,(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨Z2884,(R (R Z7371 u16 16) u80 80),Z2884,Z2884⟩⟩,⟨⟨(R u107 Z554 107),Z4576,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1404,Z5466,Z1404,Z1404⟩,⟨(R u43 Z2246 43),(R Z6967 u70 70),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R Z3311 u124 124) u126 126),Z7489,(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨Z921,(R Z4820 u87 87),Z921,Z921⟩,⟨Z1617,Z5701,Z1617,Z1617⟩,⟨(R u113 Z2514 113),(R Z7109 u30 30),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3572,(R Z7641 u58 58),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z162,Z3866,(R (R (R Z7796 u30 30) u58 58) u64 64),Z162⟩,⟨Z1107,Z5025,Z1107,Z1107⟩,⟨Z1889,(R Z6628 u64 64),Z1889,Z1889⟩,⟨(R u102 Z2779 102),(R (R Z7314 u16 16) u80 80),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z356,Z4275,Z356,Z356⟩,⟨Z1242,Z5315,Z1242,Z1242⟩,⟨Z2094,(R Z6886 u70 70),Z2094,Z2094⟩,⟨(R (R Z2997 u90 90) u126 126),(R (R (R Z7394 u16 16) u64 64) u80 80),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z605,Z4692,Z605,Z605⟩,⟨(R u60 Z1423 60),Z5499,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2306 45),(R (R Z6999 u58 58) u70 70),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3357,(R (R Z7538 u30 30) u64 64),Z3357,Z3357⟩⟩,⟨⟨(R Z983 u87 87),Z4867,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1653,Z5785,Z1653,Z1653⟩,⟨(R u113 Z2551 113),(R Z7150 u58 58),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3618,(R Z7666 u64 64),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3707,(R Z7711 u64 64),(R u65 Z27 65)⟩,⟨Z1005,Z4932,Z1005,Z1005⟩,⟨(R Z1754 u38 38),(R (R Z6066 u30 30) u70 70),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨Z2628,(R (R (R Z7186 u16 16) u58 58) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z189,Z3992,(R Z7850 u64 64),Z189⟩,⟨(R Z1147 u70 70),Z5207,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z2020,(R (R Z6767 u16 16) u80 80),Z2020,Z2020⟩,⟨Z2841,(R (R Z7339 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z434 65),(R Z4386 u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1304 u90 90),Z5376,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2213 43),(R (R (R (R Z6923 u16 16) u30 30) u70 70) u80 80),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u109 Z3145 109),(R Z7432 u58 58),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110),(R Z4770 u87 87),(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110),(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110)⟩,⟨(R (R (R u29 Z1490 29) u30 30) u61 61),(R Z5558 u87 87),(R (R (R u29 Z1490 29) u30 30) u61 61),(R (R (R u29 Z1490 29) u30 30) u61 61)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R (R Z7036 u58 58) u64 64) u70 70),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3464,(R Z7588 u30 30),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3764,(R Z7752 u58 58),(R u1 Z45 1)⟩,⟨Z1030,Z4960,Z1030,Z1030⟩,⟨Z1837,(R (R Z6264 u16 16) u80 80),Z1837,Z1837⟩,⟨Z2677,Z7244,Z2677,Z2677⟩⟩,⟨⟨(R Z268 u14 14),Z4083,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1167,Z5249,Z1167,Z1167⟩,⟨Z2056,Z6794,Z2056,Z2056⟩,⟨Z2870,(R (R Z7358 u16 16) u80 80),Z2870,Z2870⟩⟩,⟨⟨Z500,Z4510,Z500,Z500⟩,⟨Z1387,(R Z5425 u87 87),Z1387,Z1387⟩,⟨(R u107 Z2234 107),(R Z6943 u70 70),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3244,(R Z7458 u30 30),Z3244,Z3244⟩⟩,⟨⟨Z776,Z4794,Z776,Z776⟩,⟨(R u29 Z1584 29),Z5674,(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u49 Z2490 49),Z7076,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3525,Z7618,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3829,(R Z7773 u30 30),(R u65 Z126 65)⟩,⟨(R (R Z1089 u87 87) u93 93),Z4997,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1873,Z6520,Z1873,Z1873⟩,⟨(R u113 Z2726 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z333,Z4228,Z333,Z333⟩,⟨Z1218,Z5284,Z1218,Z1218⟩,⟨Z2082,(R Z6850 u30 30),Z2082,Z2082⟩,⟨Z2892,(R (R Z7379 u16 16) u80 80),Z2892,Z2892⟩⟩,⟨⟨Z559,Z4602,Z559,Z559⟩,⟨Z1410,Z5472,Z1410,Z1410⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z6971 u70 70),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨(R Z3315 u124 124),Z7502,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨Z932,Z4839,Z932,Z932⟩,⟨(R (R Z1622 u87 87) u93 93),Z5756,(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u113 Z2518 113),Z7115,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3579,Z7647,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z167,Z3875,(R Z7814 u64 64),Z167⟩,⟨(R Z1117 u30 30),Z5041,(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨(R u109 (R u102 Z1925 102) 109),(R Z6694 u58 58),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨Z2796,(R (R (R Z7319 u16 16) u64 64) u80 80),Z2796,Z2796⟩⟩,⟨⟨Z363,Z4294,Z363,Z363⟩,⟨Z1246,Z5321,Z1246,Z1246⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6895 u70 70),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u60 (R u43 Z3005 43) 60),Z7399,(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨(R Z612 u80 80),Z4708,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u60 (R u26 Z1429 26) 60),(R Z5523 u87 87),(R u60 (R u26 Z1429 26) 60),(R u60 (R u26 Z1429 26) 60)⟩,⟨(R u109 Z2320 109),(R (R Z7003 u30 30) u70 70),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3378,Z7558,Z3378,Z3378⟩⟩,⟨⟨(R Z988 u87 87),Z4875,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1660,Z5803,Z1660,Z1660⟩,⟨(R u113 Z2555 113),Z7160,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3633,(R Z7680 u58 58),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3653,(R (R Z7687 u58 58) u64 64),(R u1 Z4 1)⟩,⟨Z993,Z4894,Z993,Z993⟩,⟨(R Z1672 u80 80),Z5839,(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u49 Z2579 49),Z7167,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z176,Z3880,(R (R Z7832 u58 58) u64 64),Z176⟩,⟨Z1126,Z5050,Z1126,Z1126⟩,⟨(R u102 Z1975 102),(R (R Z6722 u30 30) u70 70),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2815,(R (R Z7325 u16 16) u80 80),Z2815,Z2815⟩⟩,⟨⟨(R Z377 u16 16),Z4329,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1252 u87 87),(R Z5330 u87 87),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2155,(R Z6902 u70 70),Z2155,Z2155⟩,⟨(R u107 Z3041 107),(R Z7414 u30 30),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4737 u87 87),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1445,(R Z5531 u87 87),Z1445,Z1445⟩,⟨(R u109 Z2325 109),(R (R Z7015 u64 64) u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3397,Z7567,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3716,(R Z7729 u64 64),(R u65 Z32 65)⟩,⟨Z1016,Z4942,Z1016,Z1016⟩,⟨Z1772,(R (R Z6170 u16 16) u80 80),Z1772,Z1772⟩,⟨(R u60 Z2646 60),(R Z7201 u64 64),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z194,Z4016,Z194,Z194⟩,⟨Z1154,Z5217,Z1154,Z1154⟩,⟨Z2032,(R (R Z6773 u16 16) u80 80),Z2032,Z2032⟩,⟨Z2850,(R (R (R Z7344 u16 16) u30 30) u80 80),Z2850,Z2850⟩⟩,⟨⟨Z455,(R Z4402 u87 87),Z455,Z455⟩,⟨(R u26 Z1321 26),Z5385,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u43 Z2222 43),(R (R (R Z6928 u16 16) u70 70) u80 80),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64),(R Z7442 u58 58),(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨Z724,Z4778,Z724,Z724⟩,⟨(R u29 Z1573 29),(R Z5573 u87 87),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R Z2456 u64 64),(R (R Z7058 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3491,(R Z7597 u30 30),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3799,(R Z7761 u58 58),(R u65 Z70 65)⟩,⟨Z1035,(R Z4969 u87 87),Z1035,Z1035⟩,⟨Z1852,(R Z6342 u58 58),Z1852,Z1852⟩,⟨(R u49 Z2688 49),(R Z7256 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R Z273 u14 14) u38 38),Z4104,(R (R Z273 u14 14) u38 38),(R (R Z273 u14 14) u38 38)⟩,⟨Z1204,Z5257,Z1204,Z1204⟩,⟨Z2067,(R Z6817 u64 64),Z2067,Z2067⟩,⟨Z2877,(R (R (R Z7363 u16 16) u30 30) u80 80),Z2877,Z2877⟩⟩,⟨⟨(R u43 Z522 43),Z4566,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1393,Z5445,Z1393,Z1393⟩,⟨(R u107 Z2239 107),(R (R Z6958 u64 64) u70 70),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3261,Z7476,Z3261,Z3261⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4806,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1589,Z5688,Z1589,Z1589⟩,⟨(R u113 Z2507 113),Z7090,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3546,Z7627,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z148,Z3858,(R Z7779 u30 30),Z148⟩,⟨Z1095,Z5015,Z1095,Z1095⟩,⟨Z1881,(R Z6562 u58 58),Z1881,Z1881⟩,⟨(R u62 Z2749 62),(R (R Z7303 u16 16) u80 80),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z348,Z4240,Z348,Z348⟩,⟨Z1223,Z5298,Z1223,Z1223⟩,⟨(R u102 Z2087 102),(R Z6868 u64 64),(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨(R u113 Z2934 113),(R (R (R Z7387 u16 16) u64 64) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z587 u16 16),Z4652,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u26 Z1415 26),Z5480,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u107 Z2272 107),(R Z6978 u70 70),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3325,(R Z7521 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z958,Z4845,Z958,Z958⟩,⟨(R (R Z1646 u16 16) u30 30),Z5770,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u49 Z2525 49),(R Z7138 u30 30),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3595,(R Z7652 u30 30),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3680,(R Z7695 u58 58),(R u65 Z20 65)⟩,⟨Z997,Z4922,Z997,Z997⟩,⟨(R Z1677 u80 80),Z5856,(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u113 Z2604 113),(R (R Z7175 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z180,Z3884,(R (R Z7842 u58 58) u64 64),Z180⟩,⟨Z1134,Z5196,Z1134,Z1134⟩,⟨(R (R u102 (R Z1993 u70 70) 102) u110 110),(R Z6739 u30 30),(R (R u102 (R Z1993 u70 70) 102) u110 110),(R (R u102 (R Z1993 u70 70) 102) u110 110)⟩,⟨Z2834,(R (R (R Z7330 u16 16) u58 58) u80 80),Z2834,Z2834⟩⟩,⟨⟨Z398,Z4350,Z398,Z398⟩,⟨(R u29 (R u26 Z1260 26) 29),Z5353,(R u29 (R u26 Z1260 26) 29),(R u29 (R u26 Z1260 26) 29)⟩,⟨Z2197,(R (R Z6915 u58 58) u70 70),Z2197,Z2197⟩,⟨(R Z3047 u124 124),(R Z7421 u58 58),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4744,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1462 u90 90) u124 124),(R Z5546 u87 87),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u45 Z2330 45),(R Z7024 u70 70),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3433,(R Z7576 u58 58),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3756,(R Z7736 u30 30),(R u1 Z37 1)⟩,⟨Z1020,Z4948,Z1020,Z1020⟩,⟨(R u43 Z1789 43),(R (R Z6242 u16 16) u80 80),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2661,(R Z7225 u58 58),Z2661,Z2661⟩⟩,⟨⟨(R u1 Z213 1),Z4048,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1159,(R Z5225 u87 87),Z1159,Z1159⟩,⟨Z2044,(R (R (R Z6777 u16 16) u58 58) u80 80),Z2044,Z2044⟩,⟨(R Z2861 u64 64),(R (R (R Z7351 u16 16) u58 58) u80 80),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u26 Z479 26),(R Z4420 u87 87),(R u26 Z479 26),(R u26 Z479 26)⟩,⟨(R (R (R u26 Z1333 26) u30 30) u58 58),Z5404,(R (R (R u26 Z1333 26) u30 30) u58 58),(R (R (R u26 Z1333 26) u30 30) u58 58)⟩,⟨(R u107 Z2226 107),(R Z6933 u70 70),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7449,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z749 u16 16),Z4784,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1577,(R Z5583 u87 87),Z1577,Z1577⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7063 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3500,(R Z7601 u30 30),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3813,(R Z7765 u64 64),(R u1 Z91 1)⟩,⟨Z1039,(R Z4974 u87 87),Z1039,Z1039⟩,⟨Z1859,(R Z6442 u58 58),Z1859,Z1859⟩,⟨(R u113 Z2712 113),(R Z7286 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z310,Z4196,Z310,Z310⟩,⟨Z1209,Z5272,Z1209,Z1209⟩,⟨(R Z2075 u38 38),(R Z6827 u58 58),(R Z2075 u38 38),(R Z2075 u38 38)⟩,⟨Z2881,(R (R (R Z7367 u16 16) u30 30) u80 80),Z2881,Z2881⟩⟩,⟨⟨(R u107 Z547 107),Z4571,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1398,Z5450,Z1398,Z1398⟩,⟨(R u43 Z2243 43),(R (R Z6962 u30 30) u70 70),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3299,(R Z7484 u58 58),Z3299,Z3299⟩⟩,⟨⟨Z883,(R Z4814 u87 87),Z883,Z883⟩,⟨Z1604,Z5694,Z1604,Z1604⟩,⟨(R u113 Z2511 113),Z7102,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3566,Z7633,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z159,Z3862,(R (R Z7789 u30 30) u58 58),Z159⟩,⟨Z1101,Z5022,Z1101,Z1101⟩,⟨Z1886,(R Z6568 u64 64),Z1886,Z1886⟩,⟨(R u102 Z2772 102),(R (R Z7308 u16 16) u80 80),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R Z352 u87 87),Z4256,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1239,Z5306,Z1239,Z1239⟩,⟨(R u102 Z2091 102),(R Z6880 u64 64),(R u102 Z2091 102),(R u102 Z2091 102)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z7391 u16 16) u64 64) u80 80),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z591 u16 16),Z4674,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u60 Z1420 60),Z5494,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R Z2294 u124 124),(R (R Z6990 u58 58) u70 70),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3339,(R Z7530 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z971,Z4862,Z971,Z971⟩,⟨(R (R Z1650 u16 16) u64 64),Z5778,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2532 49),(R Z7142 u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3615,(R Z7656 u30 30),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3686,(R (R Z7703 u30 30) u58 58),(R u65 Z24 65)⟩,⟨Z1001,Z4928,Z1001,Z1001⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6028 u64 64),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2616 113),(R (R Z7180 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z186,Z3982,(R Z7846 u58 58),Z186⟩,⟨(R Z1144 u70 70),Z5202,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z2006,(R (R Z6764 u16 16) u80 80),Z2006,Z2006⟩,⟨(R Z2838 u87 87),(R (R Z7335 u16 16) u80 80),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4376 u87 87),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1296,Z5362,Z1296,Z1296⟩,⟨(R Z2204 u110 110),(R (R (R Z6919 u16 16) u70 70) u80 80),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7425 u30 30),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u109 Z657 109),Z4750,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u29 Z1477 29),(R Z5553 u87 87),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7030 u64 64) u70 70),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3460,Z7584,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3761,Z7744,(R u1 Z41 1)⟩,⟨Z1027,Z4956,Z1027,Z1027⟩,⟨(R u107 Z1819 107),(R (R Z6252 u16 16) u80 80),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2673,Z7234,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z237 65),Z4076,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1163,(R Z5231 u87 87),Z1163,Z1163⟩,⟨Z2049,(R Z6784 u30 30),Z2049,Z2049⟩,⟨(R Z2866 u64 64),(R (R Z7355 u16 16) u80 80),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u78 Z492 78),Z4488,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1382,(R Z5421 u87 87),Z1382,Z1382⟩,⟨(R u107 Z2230 107),(R (R Z6937 u30 30) u70 70),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3238,(R Z7455 u30 30),Z3238,Z3238⟩⟩,⟨⟨(R Z773 u80 80),Z4790,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1581,Z5667,Z1581,Z1581⟩,⟨(R (R Z2484 u80 80) u110 110),(R (R (R Z7067 u16 16) u64 64) u80 80),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3519,(R Z7610 u58 58),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3826,(R Z7769 u30 30),(R u65 Z117 65)⟩,⟨(R u29 Z1044 29),Z4993,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1866,(R Z6458 u30 30),Z1866,Z1866⟩,⟨(R u113 Z2719 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z328,Z4216,Z328,Z328⟩,⟨Z1214,Z5279,Z1214,Z1214⟩,⟨(R u102 Z2079 102),(R Z6846 u58 58),(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨Z2886,(R (R Z7372 u16 16) u80 80),Z2886,Z2886⟩⟩,⟨⟨(R u107 Z556 107),Z4586,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1407,Z5467,Z1407,Z1407⟩,⟨(R u43 Z2247 43),(R Z6968 u70 70),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R (R Z3312 u124 124) u126 126),Z7490,(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨Z922,(R Z4821 u87 87),Z922,Z922⟩,⟨(R (R Z1619 u87 87) u93 93),Z5704,(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u113 Z2515 113),Z7111,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3574,(R Z7642 u64 64),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z164,Z3868,Z7803,Z164⟩,⟨Z1108,Z5028,Z1108,Z1108⟩,⟨Z1890,(R Z6652 u64 64),Z1890,Z1890⟩,⟨(R Z2782 u126 126),(R (R Z7315 u16 16) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z357,Z4276,Z357,Z357⟩,⟨Z1243,Z5317,Z1243,Z1243⟩,⟨Z2095,(R Z6888 u70 70),Z2095,Z2095⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z7395 u16 16) u58 58) u80 80),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z606,Z4694,Z606,Z606⟩,⟨(R u26 Z1425 26),Z5502,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u45 Z2308 45),(R (R Z7000 u64 64) u70 70),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3359,(R Z7544 u58 58),Z3359,Z3359⟩⟩,⟨⟨(R Z984 u87 87),Z4870,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1655,Z5796,Z1655,Z1655⟩,⟨(R u113 Z2552 113),(R Z7151 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3619,(R Z7671 u58 58),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3708,(R Z7722 u64 64),(R u65 Z28 65)⟩,⟨Z1006,Z4933,Z1006,Z1006⟩,⟨(R Z1756 u38 38),(R (R Z6094 u58 58) u70 70),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u60 Z2633 60),(R (R (R Z7187 u16 16) u64 64) u80 80),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z190,(R Z3996 u87 87),(R (R Z7851 u58 58) u64 64),Z190⟩,⟨Z1149,(R Z5208 u87 87),Z1149,Z1149⟩,⟨Z2021,(R (R Z6769 u16 16) u80 80),Z2021,Z2021⟩,⟨Z2843,(R (R Z7340 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z437 65),(R Z4388 u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1305 u90 90) u93 93),Z5377,(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u43 Z2214 43),(R (R (R Z6924 u16 16) u70 70) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R Z3153 u93 93) u126 126),(R Z7433 u64 64),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u110 110),Z4772,(R (R (R u78 Z720 78) u80 80) u110 110),(R (R (R u78 Z720 78) u80 80) u110 110)⟩,⟨(R (R (R u29 Z1491 29) u30 30) u61 61),(R Z5567 u87 87),(R (R (R u29 Z1491 29) u30 30) u61 61),(R (R (R u29 Z1491 29) u30 30) u61 61)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7052 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3465,Z7589,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3765,(R Z7753 u64 64),(R u65 Z63 65)⟩,⟨Z1031,Z4961,Z1031,Z1031⟩,⟨Z1840,(R (R Z6269 u16 16) u80 80),Z1840,Z1840⟩,⟨(R Z2678 u124 124),(R Z7246 u58 58),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z4084,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1172,Z5251,Z1172,Z1172⟩,⟨Z2057,Z6796,Z2057,Z2057⟩,⟨Z2871,(R (R Z7359 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨(R u78 Z503 78),Z4512,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1389,(R Z5426 u87 87),Z1389,Z1389⟩,⟨(R u107 Z2235 107),(R (R Z6944 u58 58) u70 70),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3246,(R (R Z7459 u30 30) u58 58),Z3246,Z3246⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4798,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1585 29),Z5675,(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u49 Z2491 49),Z7077,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3528,Z7620,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3830,(R (R Z7774 u30 30) u58 58),(R u65 Z127 65)⟩,⟨(R (R Z1090 u87 87) u93 93),Z4998,(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1875,(R Z6526 u58 58),Z1875,Z1875⟩,⟨Z2731,(R (R Z7297 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z335,Z4232,Z335,Z335⟩,⟨Z1219,Z5292,Z1219,Z1219⟩,⟨Z2083,(R Z6851 u30 30),Z2083,Z2083⟩,⟨(R (R Z2916 u58 58) u61 61),(R (R (R Z7381 u16 16) u58 58) u80 80),(R (R Z2916 u58 58) u61 61),(R (R Z2916 u58 58) u61 61)⟩⟩,⟨⟨Z565,Z4604,Z565,Z565⟩,⟨Z1411,Z5474,Z1411,Z1411⟩,⟨(R u43 Z2251 43),(R Z6972 u70 70),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R (R Z3316 u124 124) u126 126),Z7507,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R Z933 u90 90),Z4840,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R Z1623 u87 87),Z5757,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2519 113),(R Z7127 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3589,Z7648,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z172,Z3876,(R Z7816 u64 64),Z172⟩,⟨(R Z1121 u30 30),Z5042,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨(R u109 Z1930 109),(R Z6702 u58 58),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2797,(R (R Z7320 u16 16) u80 80),Z2797,Z2797⟩⟩,⟨⟨Z365,Z4296,Z365,Z365⟩,⟨Z1247,Z5322,Z1247,Z1247⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6896 u70 70),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u60 (R u43 Z3007 43) 60),Z7401,(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨(R Z613 u80 80),Z4720,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u60 Z1431 60),(R Z5525 u87 87),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2321 109),(R (R Z7004 u30 30) u70 70),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3380,(R Z7559 u58 58),Z3380,Z3380⟩⟩,⟨⟨Z989,Z4885,Z989,Z989⟩,⟨Z1662,Z5806,Z1662,Z1662⟩,⟨(R u113 Z2556 113),Z7163,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3635,(R Z7681 u64 64),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3654,(R Z7688 u30 30),(R u1 Z8 1)⟩,⟨Z994,Z4897,Z994,Z994⟩,⟨(R Z1674 u80 80),Z5843,(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u49 Z2588 49),(R Z7169 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z177,Z3881,Z7834,Z177⟩,⟨Z1128,Z5053,Z1128,Z1128⟩,⟨(R u102 Z1981 102),(R Z6723 u70 70),(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨Z2818,(R (R Z7327 u16 16) u80 80),Z2818,Z2818⟩⟩,⟨⟨(R Z378 u16 16),Z4330,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1253,(R Z5335 u87 87),Z1253,Z1253⟩,⟨(R Z2176 u58 58),(R Z6904 u70 70),(R Z2176 u58 58),(R Z2176 u58 58)⟩,⟨(R u107 Z3042 107),Z7417,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z618,Z4739,Z618,Z618⟩,⟨Z1447,(R Z5542 u87 87),Z1447,Z1447⟩,⟨(R u109 Z2326 109),(R (R Z7021 u64 64) u70 70),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3399,Z7568,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3719,(R Z7731 u64 64),(R u65 Z34 65)⟩,⟨Z1017,Z4943,Z1017,Z1017⟩,⟨(R u102 Z1774 102),(R (R Z6172 u16 16) u80 80),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u60 Z2648 60),(R Z7214 u64 64),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u1 Z195 1),Z4032,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1155,Z5218,Z1155,Z1155⟩,⟨Z2035,(R (R Z6774 u16 16) u80 80),Z2035,Z2035⟩,⟨Z2852,(R (R Z7345 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨Z459,(R Z4404 u87 87),Z459,Z459⟩,⟨(R (R u26 Z1328 26) u30 30),Z5389,(R (R u26 Z1328 26) u30 30),(R (R u26 Z1328 26) u30 30)⟩,⟨(R u43 Z2223 43),(R (R (R Z6929 u16 16) u70 70) u80 80),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u62 (R (R (R Z3183 u30 30) u58 58) u61 61) 62),(R Z7443 u64 64),(R u62 (R (R (R Z3183 u30 30) u58 58) u61 61) 62),(R u62 (R (R (R Z3183 u30 30) u58 58) u61 61) 62)⟩⟩,⟨⟨(R Z746 u16 16),Z4779,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1574 29),(R Z5576 u87 87),(R u29 Z1574 29),(R u29 Z1574 29)⟩,⟨(R Z2457 u16 16),(R (R (R Z7059 u16 16) u30 30) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3495,(R Z7598 u30 30),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3800,(R Z7762 u64 64),(R u65 Z71 65)⟩,⟨Z1036,(R Z4970 u87 87),Z1036,Z1036⟩,⟨Z1853,(R Z6344 u58 58),Z1853,Z1853⟩,⟨(R u49 Z2694 49),(R Z7257 u30 30),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z300,Z4106,Z300,Z300⟩,⟨Z1205,Z5268,Z1205,Z1205⟩,⟨Z2068,Z6819,Z2068,Z2068⟩,⟨Z2878,(R (R (R Z7364 u16 16) u30 30) u80 80),Z2878,Z2878⟩⟩,⟨⟨(R u43 Z531 43),Z4568,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1394,Z5447,Z1394,Z1394⟩,⟨(R u107 Z2240 107),(R Z6959 u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3262,(R Z7478 u64 64),Z3262,Z3262⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4808,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1590,Z5689,Z1590,Z1590⟩,⟨(R u113 Z2508 113),Z7095,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3547,(R Z7628 u58 58),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z150,Z3859,(R (R Z7781 u30 30) u64 64),Z150⟩,⟨Z1096,Z5016,Z1096,Z1096⟩,⟨Z1882,(R Z6564 u58 58),Z1882,Z1882⟩,⟨(R u62 Z2752 62),(R (R (R Z7305 u16 16) u58 58) u80 80),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R Z349 u87 87),Z4250,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1224,Z5299,Z1224,Z1224⟩,⟨(R u102 Z2088 102),(R Z6873 u64 64),(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨(R u113 Z2937 113),(R (R Z7388 u16 16) u80 80),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z588 u16 16),Z4656,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u26 Z1416 26),Z5488,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u107 Z2273 107),(R (R Z6980 u58 58) u70 70),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3328,Z7526,Z3328,Z3328⟩⟩,⟨⟨Z959,Z4848,Z959,Z959⟩,⟨(R (R Z1647 u30 30) u64 64),Z5773,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u49 Z2526 49),(R Z7139 u30 30),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3596,(R Z7653 u30 30),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3682,(R Z7696 u64 64),(R u65 Z21 65)⟩,⟨Z998,(R Z4923 u87 87),Z998,Z998⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5859,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2605 113),(R (R Z7177 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z181,Z3885,Z7843,Z181⟩,⟨Z1136,Z5198,Z1136,Z1136⟩,⟨(R (R u102 (R Z1994 u70 70) 102) u110 110),Z6740,(R (R u102 (R Z1994 u70 70) 102) u110 110),(R (R u102 (R Z1994 u70 70) 102) u110 110)⟩,⟨(R Z2835 u87 87),(R (R (R Z7331 u16 16) u64 64) u80 80),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z4352,(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨(R u29 (R u26 Z1261 26) 29),Z5354,(R u29 (R u26 Z1261 26) 29),(R u29 (R u26 Z1261 26) 29)⟩,⟨Z2201,(R (R Z6916 u64 64) u70 70),Z2201,Z2201⟩,⟨(R (R u60 (R Z3073 u58 58) 60) u64 64),(R Z7422 u64 64),(R (R u60 (R Z3073 u58 58) 60) u64 64),(R (R u60 (R Z3073 u58 58) 60) u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4745,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R Z1463 u90 90) u124 124),(R Z5547 u87 87),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z7027 u70 70),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3434,(R Z7577 u64 64),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3758,(R (R Z7739 u30 30) u58 58),(R u1 Z38 1)⟩,⟨Z1021,Z4951,Z1021,Z1021⟩,⟨(R u43 Z1792 43),(R (R Z6246 u16 16) u80 80),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2664,(R Z7226 u64 64),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z231 65),Z4054,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1160,(R Z5226 u87 87),Z1160,Z1160⟩,⟨Z2046,(R (R (R Z6778 u16 16) u64 64) u80 80),Z2046,Z2046⟩,⟨(R Z2862 u64 64),(R (R (R Z7352 u16 16) u64 64) u80 80),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R Z481 u14 14),Z4474,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1360,Z5408,Z1360,Z1360⟩,⟨(R u107 Z2227 107),(R Z6934 u70 70),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7451 u58 58),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z750,(R Z4785 u87 87),Z750,Z750⟩,⟨Z1578,Z5663,Z1578,Z1578⟩,⟨Z2478,(R (R Z7064 u16 16) u80 80),Z2478,Z2478⟩,⟨Z3501,(R Z7602 u30 30),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3816,(R Z7766 u58 58),(R u1 Z100 1)⟩,⟨Z1040,(R Z4975 u87 87),Z1040,Z1040⟩,⟨Z1861,(R Z6448 u64 64),Z1861,Z1861⟩,⟨(R u113 Z2713 113),(R Z7288 u58 58),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z320,(R Z4200 u87 87),Z320,Z320⟩,⟨Z1210,Z5273,Z1210,Z1210⟩,⟨(R u102 Z2076 102),(R Z6828 u64 64),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨Z2882,(R (R (R (R Z7368 u16 16) u30 30) u58 58) u80 80),Z2882,Z2882⟩⟩,⟨⟨(R u107 Z548 107),Z4572,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1399,Z5453,Z1399,Z1399⟩,⟨(R u43 Z2244 43),(R Z6965 u70 70),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3300,(R Z7485 u64 64),Z3300,Z3300⟩⟩,⟨⟨(R u26 Z894 26),(R Z4816 u87 87),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1605,Z5697,Z1605,Z1605⟩,⟨(R u113 Z2512 113),Z7103,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3569,Z7638,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z160,Z3863,(R (R Z7790 u30 30) u64 64),Z160⟩,⟨Z1102,Z5023,Z1102,Z1102⟩,⟨Z1887,(R (R Z6598 u30 30) u64 64),Z1887,Z1887⟩,⟨Z2773,(R (R Z7310 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z353,(R Z4258 u87 87),Z353,Z353⟩,⟨Z1240,Z5309,Z1240,Z1240⟩,⟨Z2092,(R (R Z6883 u58 58) u64 64),Z2092,Z2092⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R Z7392 u16 16) u80 80),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z593,Z4676,Z593,Z593⟩,⟨Z1421,Z5495,Z1421,Z1421⟩,⟨(R u45 Z2299 45),(R (R Z6991 u64 64) u70 70),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3351,(R Z7531 u30 30),Z3351,Z3351⟩⟩,⟨⟨Z972,Z4863,Z972,Z972⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5779,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2549 113),(R (R Z7143 u30 30) u58 58),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3616,(R (R Z7658 u30 30) u58 58),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3688,(R (R Z7704 u30 30) u64 64),(R u65 Z25 65)⟩,⟨Z1002,Z4930,Z1002,Z1002⟩,⟨Z1731,(R (R (R Z6040 u16 16) u70 70) u80 80),Z1731,Z1731⟩,⟨(R u113 Z2617 113),(R (R Z7182 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z187,Z3984,(R Z7847 u64 64),Z187⟩,⟨(R Z1145 u70 70),Z5203,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z2017,(R (R Z6765 u16 16) u80 80),Z2017,Z2017⟩,⟨(R Z2839 u87 87),(R (R Z7337 u16 16) u80 80),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),(R Z4382 u87 87),(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨(R (R Z1301 u90 90) u93 93),Z5373,(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R Z2206 u110 110),(R (R (R Z6920 u16 16) u70 70) u80 80),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R (R u60 (R Z3078 u58 58) 60) u64 64),Z7429,(R (R u60 (R Z3078 u58 58) 60) u64 64),(R (R u60 (R Z3078 u58 58) 60) u64 64)⟩⟩,⟨⟨(R u109 Z659 109),Z4768,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R (R u29 Z1488 29) u30 30) u61 61),(R Z5554 u87 87),(R (R (R u29 Z1488 29) u30 30) u61 61),(R (R (R u29 Z1488 29) u30 30) u61 61)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7032 u58 58) u70 70),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3462,(R Z7586 u58 58),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3762,(R Z7746 u58 58),(R u1 Z42 1)⟩,⟨Z1028,Z4957,Z1028,Z1028⟩,⟨(R u107 Z1828 107),(R (R Z6255 u16 16) u80 80),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2675 u124 124),(R Z7236 u58 58),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u65 Z239 65),Z4081,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1164,(R Z5234 u87 87),Z1164,Z1164⟩,⟨Z2054,Z6788,Z2054,Z2054⟩,⟨Z2868,(R (R Z7356 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨(R u78 Z496 78),Z4494,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1383,(R Z5422 u87 87),Z1383,Z1383⟩,⟨(R u107 Z2232 107),(R Z6940 u70 70),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3239,(R Z7456 u30 30),Z3239,Z3239⟩⟩,⟨⟨(R Z774 u80 80),Z4792,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1582,Z5668,Z1582,Z1582⟩,⟨(R (R Z2485 u80 80) u110 110),Z7070,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3521,(R Z7611 u64 64),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3827,(R Z7771 u30 30),(R u65 Z118 65)⟩,⟨Z1045,Z4995,Z1045,Z1045⟩,⟨Z1867,(R Z6490 u64 64),Z1867,Z1867⟩,⟨(R u113 Z2720 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z330,Z4218,Z330,Z330⟩,⟨Z1215,Z5280,Z1215,Z1215⟩,⟨Z2080,(R Z6847 u64 64),Z2080,Z2080⟩,⟨Z2888,(R (R (R Z7375 u16 16) u58 58) u80 80),Z2888,Z2888⟩⟩,⟨⟨(R u107 Z557 107),Z4588,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1408,Z5468,Z1408,Z1408⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R Z6969 u58 58) u70 70),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R (R Z3313 u124 124) u126 126),(R Z7492 u30 30),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨(R Z930 u90 90),(R Z4822 u87 87),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R (R Z1620 u87 87) u93 93),Z5754,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u113 Z2516 113),Z7113,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3575,(R Z7643 u30 30),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z165,Z3873,(R Z7811 u64 64),Z165⟩,⟨Z1111,Z5037,Z1111,Z1111⟩,⟨(R u109 (R u102 Z1918 102) 109),Z6677,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨Z2787,(R (R Z7316 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z359,Z4280,Z359,Z359⟩,⟨Z1244,Z5318,Z1244,Z1244⟩,⟨Z2100,(R (R Z6892 u30 30) u70 70),Z2100,Z2100⟩,⟨Z2999,(R (R (R Z7396 u16 16) u64 64) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z607,Z4696,Z607,Z607⟩,⟨(R u60 (R u26 Z1426 26) 60),Z5505,(R u60 (R u26 Z1426 26) 60),(R u60 (R u26 Z1426 26) 60)⟩,⟨(R u45 Z2310 45),(R (R Z7001 u30 30) u70 70),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3372,(R Z7545 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R Z985 u87 87),Z4871,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1656,Z5798,Z1656,Z1656⟩,⟨(R u113 Z2553 113),Z7158,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3620,(R Z7672 u64 64),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3710,(R Z7725 u58 58),(R u65 Z29 65)⟩,⟨Z1007,Z4936,Z1007,Z1007⟩,⟨(R u102 Z1768 102),(R (R Z6098 u64 64) u70 70),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨Z2640,Z7190,Z2640,Z2640⟩⟩,⟨⟨Z191,Z4004,(R (R Z7852 u58 58) u64 64),Z191⟩,⟨Z1150,Z5212,Z1150,Z1150⟩,⟨Z2022,(R (R (R Z6770 u16 16) u30 30) u80 80),Z2022,Z2022⟩,⟨Z2844,(R (R (R Z7341 u16 16) u58 58) u80 80),Z2844,Z2844⟩⟩,⟨⟨(R u65 Z440 65),(R Z4394 u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1309 26),Z5378,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u43 Z2217 43),(R (R (R Z6925 u16 16) u70 70) u80 80),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),Z7434,(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110),Z4774,(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110)⟩,⟨(R u78 Z1559 78),(R Z5568 u87 87),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7053 u16 16) u80 80),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3467,Z7593,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3773,(R Z7757 u58 58),(R u65 Z64 65)⟩,⟨Z1032,Z4962,Z1032,Z1032⟩,⟨Z1841,(R (R (R Z6292 u16 16) u64 64) u80 80),Z1841,Z1841⟩,⟨(R Z2679 u124 124),(R Z7247 u64 64),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R Z270 u38 38),Z4088,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1201,Z5252,Z1201,Z1201⟩,⟨Z2058,Z6801,Z2058,Z2058⟩,⟨Z2874,(R (R (R Z7360 u16 16) u58 58) u80 80),Z2874,Z2874⟩⟩,⟨⟨(R Z509 u90 90),Z4554,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1390,(R Z5427 u87 87),Z1390,Z1390⟩,⟨(R u107 Z2236 107),(R (R Z6945 u64 64) u70 70),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3252,(R (R Z7460 u30 30) u64 64),Z3252,Z3252⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4799 u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1586 29),Z5676,(R u29 Z1586 29),(R u29 Z1586 29)⟩,⟨(R u49 Z2495 49),Z7079,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3531,Z7624,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3831,(R (R Z7775 u30 30) u64 64),(R u65 Z128 65)⟩,⟨(R Z1091 u87 87),Z5001,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1876,(R Z6528 u58 58),Z1876,Z1876⟩,⟨Z2734,(R (R (R Z7298 u16 16) u30 30) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z341,Z4234,Z341,Z341⟩,⟨Z1220,Z5293,Z1220,Z1220⟩,⟨Z2084,(R (R Z6855 u30 30) u64 64),Z2084,Z2084⟩,⟨(R u113 Z2921 113),(R (R (R Z7382 u16 16) u64 64) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z567,Z4606,Z567,Z567⟩,⟨Z1412,Z5475,Z1412,Z1412⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R Z6973 u30 30) u70 70),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨Z3317,Z7509,Z3317,Z3317⟩⟩,⟨⟨(R Z934 u90 90),Z4842,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R (R Z1624 u87 87) u93 93),Z5760,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u113 Z2521 113),(R Z7128 u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3591,Z7649,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z173,Z3877,(R (R Z7817 u58 58) u64 64),Z173⟩,⟨Z1122,Z5043,Z1122,Z1122⟩,⟨(R u109 Z1936 109),(R (R Z6710 u58 58) u64 64),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2807,(R (R Z7322 u16 16) u80 80),Z2807,Z2807⟩⟩,⟨⟨Z366,Z4300,Z366,Z366⟩,⟨(R Z1248 u87 87),Z5323,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6897 u70 70),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u60 (R u43 Z3009 43) 60),Z7406,(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨(R Z614 u80 80),Z4734,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u60 Z1432 60),(R Z5526 u87 87),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2322 109),(R (R Z7005 u30 30) u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3388,(R Z7560 u64 64),Z3388,Z3388⟩⟩,⟨⟨Z990,Z4889,Z990,Z990⟩,⟨Z1664,Z5807,Z1664,Z1664⟩,⟨(R u113 Z2557 113),Z7164,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3639,(R Z7683 u58 58),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3656,Z7689,(R u1 Z18 1)⟩,⟨Z995,Z4900,Z995,Z995⟩,⟨(R Z1675 u80 80),Z5849,(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u113 Z2602 113),(R (R Z7172 u58 58) u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z178,Z3882,(R Z7836 u64 64),Z178⟩,⟨Z1130,Z5193,Z1130,Z1130⟩,⟨(R (R u102 Z1990 102) u110 110),(R (R Z6730 u64 64) u70 70),(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,⟨Z2821,(R (R Z7328 u16 16) u80 80),Z2821,Z2821⟩⟩,⟨⟨Z386,Z4331,Z386,Z386⟩,⟨Z1254,(R Z5336 u87 87),Z1254,Z1254⟩,⟨(R Z2178 u58 58),(R Z6905 u70 70),(R Z2178 u58 58),(R Z2178 u58 58)⟩,⟨(R u107 Z3044 107),Z7419,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u45 Z631 45),Z4741,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1456,(R Z5544 u87 87),Z1456,Z1456⟩,⟨(R u109 Z2327 109),(R Z7022 u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3415,(R Z7569 u30 30),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z35,Z3733,(R (R Z7732 u58 58) u64 64),Z35⟩,⟨Z1018,Z4946,Z1018,Z1018⟩,⟨(R u102 Z1775 102),(R (R Z6234 u16 16) u80 80),(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨Z2651,Z7215,Z2651,Z2651⟩⟩,⟨⟨(R u1 Z200 1),Z4036,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1157,Z5221,Z1157,Z1157⟩,⟨Z2041,(R (R Z6775 u16 16) u80 80),Z2041,Z2041⟩,⟨Z2853,(R (R Z7346 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨(R u26 Z469 26),(R Z4408 u87 87),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R (R (R u26 Z1330 26) u30 30) u58 58),Z5397,(R (R (R u26 Z1330 26) u30 30) u58 58),(R (R (R u26 Z1330 26) u30 30) u58 58)⟩,⟨(R u43 Z2224 43),(R (R (R (R Z6930 u16 16) u58 58) u70 70) u80 80),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64),(R Z7444 u30 30),(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4780,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1575 29),(R Z5577 u87 87),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7060 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3496,(R Z7599 u30 30),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3810,Z7763,(R Z87 u70 70)⟩,⟨Z1037,(R Z4972 u87 87),Z1037,Z1037⟩,⟨Z1856,(R Z6348 u64 64),Z1856,Z1856⟩,⟨(R u49 Z2700 49),(R (R Z7263 u30 30) u58 58),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z308,Z4108,Z308,Z308⟩,⟨Z1206,Z5270,Z1206,Z1206⟩,⟨Z2069,(R Z6820 u30 30),Z2069,Z2069⟩,⟨Z2879,(R (R (R Z7365 u16 16) u30 30) u80 80),Z2879,Z2879⟩⟩,⟨⟨(R u107 Z542 107),Z4569,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1395,Z5448,Z1395,Z1395⟩,⟨(R u107 Z2241 107),(R Z6960 u70 70),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3263,Z7480,Z3263,Z3263⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4809,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1591,Z5692,Z1591,Z1591⟩,⟨(R u113 Z2509 113),(R Z7098 u30 30),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3563,(R Z7629 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z155,Z3860,(R Z7782 u30 30),Z155⟩,⟨Z1098,Z5017,Z1098,Z1098⟩,⟨Z1884,(R Z6565 u64 64),Z1884,Z1884⟩,⟨(R Z2757 u38 38),(R (R (R Z7306 u16 16) u64 64) u80 80),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R Z350 u87 87),Z4252,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1227,Z5302,Z1227,Z1227⟩,⟨(R u102 Z2089 102),(R Z6876 u58 58),(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨Z2942,(R (R Z7389 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z589,Z4670,Z589,Z589⟩,⟨(R u60 (R u26 Z1417 26) 60),Z5489,(R u60 (R u26 Z1417 26) 60),(R u60 (R u26 Z1417 26) 60)⟩,⟨(R u107 Z2275 107),(R (R Z6981 u64 64) u70 70),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3335,Z7528,Z3335,Z3335⟩⟩,⟨⟨Z960,Z4859,Z960,Z960⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5774,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2528 49),(R Z7140 u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3613,(R Z7654 u30 30),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3683,(R Z7697 u30 30),(R u65 Z22 65)⟩,⟨Z999,Z4925,Z999,Z999⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5865,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2612 113),(R (R Z7178 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z184,Z3886,(R Z7844 u58 58),Z184⟩,⟨Z1139,Z5199,Z1139,Z1139⟩,⟨(R (R u102 (R Z1995 u70 70) 102) u110 110),Z6743,(R (R u102 (R Z1995 u70 70) 102) u110 110),(R (R u102 (R Z1995 u70 70) 102) u110 110)⟩,⟨(R Z2836 u87 87),(R (R Z7333 u16 16) u80 80),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z4368,(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1270,Z5357,Z1270,Z1270⟩,⟨(R Z2202 u110 110),(R (R (R Z6917 u16 16) u70 70) u80 80),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R (R u60 (R Z3074 u58 58) 60) u64 64),Z7423,(R (R u60 (R Z3074 u58 58) 60) u64 64),(R (R u60 (R Z3074 u58 58) 60) u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4746,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R Z1464 u124 124),(R Z5550 u87 87),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z7028 u70 70),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3437,(R Z7579 u30 30),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3759,(R (R Z7740 u30 30) u64 64),(R u1 Z39 1)⟩,⟨Z1023,(R Z4952 u87 87),Z1023,Z1023⟩,⟨(R u107 Z1815 107),(R (R Z6248 u16 16) u80 80),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2667,Z7227,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z232 65),Z4056,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1161,(R Z5228 u87 87),Z1161,Z1161⟩,⟨Z2047,Z6779,Z2047,Z2047⟩,⟨(R Z2864 u64 64),(R (R (R Z7353 u16 16) u30 30) u80 80),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u78 Z486 78),Z4476,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1362,Z5414,Z1362,Z1362⟩,⟨(R u107 Z2228 107),(R Z6935 u70 70),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7452 u64 64),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z764,Z4787,Z764,Z764⟩,⟨Z1579,Z5665,Z1579,Z1579⟩,⟨(R Z2482 u110 110),(R (R Z7065 u16 16) u80 80),(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3506,(R (R Z7604 u30 30) u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3817,(R Z7767 u64 64),(R u65 Z115 65)⟩,⟨Z1041,(R Z4978 u87 87),Z1041,Z1041⟩,⟨Z1862,Z6452,Z1862,Z1862⟩,⟨(R u113 Z2714 113),(R Z7289 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z321,Z4208,Z321,Z321⟩,⟨Z1211,Z5276,Z1211,Z1211⟩,⟨(R u102 Z2077 102),(R Z6838 u64 64),(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨Z2883,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u80 80),Z2883,Z2883⟩⟩,⟨⟨(R u107 Z551 107),Z4574,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1403,Z5464,Z1403,Z1403⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z6966 u70 70),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨Z3310,(R (R Z7488 u58 58) u64 64),Z3310,Z3310⟩⟩,⟨⟨Z906,(R Z4817 u87 87),Z906,Z906⟩,⟨Z1608,Z5698,Z1608,Z1608⟩,⟨(R u113 Z2513 113),Z7104,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3570,Z7639,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z161,Z3864,(R (R Z7795 u30 30) u64 64),Z161⟩,⟨Z1105,Z5024,Z1105,Z1105⟩,⟨Z1888,(R Z6624 u58 58),Z1888,Z1888⟩,⟨(R u102 Z2776 102),(R (R (R Z7311 u16 16) u30 30) u80 80),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z354,Z4266,Z354,Z354⟩,⟨Z1241,(R Z5313 u87 87),Z1241,Z1241⟩,⟨Z2093,(R (R (R Z6885 u16 16) u70 70) u80 80),Z2093,Z2093⟩,⟨(R (R Z2996 u90 90) u124 124),(R (R (R Z7393 u16 16) u58 58) u80 80),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z594,Z4680,Z594,Z594⟩,⟨(R u60 Z1422 60),Z5498,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2301 45),(R Z6997 u70 70),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3353,(R Z7532 u30 30),Z3353,Z3353⟩⟩,⟨⟨Z982,Z4864,Z982,Z982⟩,⟨Z1652,Z5782,Z1652,Z1652⟩,⟨(R u113 Z2550 113),Z7146,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3617,(R (R Z7659 u30 30) u64 64),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3696,(R Z7710 u58 58),(R u65 Z26 65)⟩,⟨Z1004,Z4931,Z1004,Z1004⟩,⟨Z1745,(R Z6044 u70 70),Z1745,Z1745⟩,⟨Z2626,(R (R Z7184 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z188,Z3990,(R (R Z7848 u58 58) u64 64),Z188⟩,⟨(R Z1146 u70 70),Z5204,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z2018,(R (R Z6766 u16 16) u80 80),Z2018,Z2018⟩,⟨Z2840,(R (R Z7338 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨(R u1 Z414 1),(R Z4384 u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1302 u90 90) u93 93),Z5375,(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u43 Z2212 43),(R (R (R Z6922 u16 16) u70 70) u80 80),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u109 Z3143 109),Z7430,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u78 Z703 78),Z4769,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R (R (R u29 Z1489 29) u30 30) u61 61),(R Z5555 u87 87),(R (R (R u29 Z1489 29) u30 30) u61 61),(R (R (R u29 Z1489 29) u30 30) u61 61)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7033 u64 64) u70 70),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3463,(R Z7587 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3763,(R Z7747 u64 64),(R u1 Z43 1)⟩,⟨Z1029,Z4959,Z1029,Z1029⟩,⟨Z1833,(R (R Z6256 u16 16) u80 80),Z1833,Z1833⟩,⟨(R Z2676 u124 124),(R Z7237 u64 64),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R Z244 u70 70),Z4082,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1165,Z5248,Z1165,Z1165⟩,⟨Z2055,(R Z6792 u64 64),Z2055,Z2055⟩,⟨Z2869,(R (R Z7357 u16 16) u80 80),Z2869,Z2869⟩⟩,⟨⟨(R u78 Z498 78),Z4496,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1385,(R Z5424 u87 87),Z1385,Z1385⟩,⟨(R u107 Z2233 107),(R Z6942 u70 70),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3241,(R Z7457 u30 30),Z3241,Z3241⟩⟩,⟨⟨(R Z775 u80 80),Z4793,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u29 Z1583 29),Z5671,(R u29 Z1583 29),(R u29 Z1583 29)⟩,⟨(R Z2486 u80 80),(R Z7073 u30 30),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3524,(R Z7617 u64 64),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3828,(R Z7772 u30 30),(R u65 Z125 65)⟩,⟨Z1065,Z4996,Z1065,Z1065⟩,⟨Z1870,(R Z6492 u64 64),Z1870,Z1870⟩,⟨(R u113 Z2725 113),(R (R Z7295 u16 16) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z331,Z4220,Z331,Z331⟩,⟨Z1217,Z5281,Z1217,Z1217⟩,⟨Z2081,(R Z6849 u30 30),Z2081,Z2081⟩,⟨Z2889,(R (R (R Z7376 u16 16) u64 64) u80 80),Z2889,Z2889⟩⟩,⟨⟨(R u107 Z558 107),Z4600,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1409,Z5469,Z1409,Z1409⟩,⟨(R u43 Z2249 43),(R (R Z6970 u64 64) u70 70),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3314 u126 126),(R Z7500 u64 64),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨(R Z931 u90 90),(R Z4825 u87 87),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R Z1621 u93 93),Z5755,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u113 Z2517 113),Z7114,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3578,Z7644,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z166,Z3874,(R Z7813 u58 58),Z166⟩,⟨Z1114,Z5038,Z1114,Z1114⟩,⟨(R u109 (R u102 Z1924 102) 109),(R Z6682 u58 58),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨Z2795,(R (R Z7317 u16 16) u80 80),Z2795,Z2795⟩⟩,⟨⟨Z360,Z4288,Z360,Z360⟩,⟨Z1245,Z5320,Z1245,Z1245⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6893 u70 70),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u60 (R u43 Z3002 43) 60),(R (R (R (R Z7397 u16 16) u58 58) u64 64) u80 80),(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨Z611,Z4706,Z611,Z611⟩,⟨(R u60 (R u26 Z1428 26) 60),(R Z5522 u87 87),(R u60 (R u26 Z1428 26) 60),(R u60 (R u26 Z1428 26) 60)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z7002 u30 30) u70 70),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3375,(R Z7551 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z986,Z4872,Z986,Z986⟩,⟨Z1658,Z5802,Z1658,Z1658⟩,⟨(R u113 Z2554 113),Z7159,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3632,(R Z7677 u64 64),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3712,(R Z7726 u64 64),(R u65 Z30 65)⟩,⟨Z1008,Z4937,Z1008,Z1008⟩,⟨(R u102 Z1769 102),(R (R Z6100 u64 64) u70 70),(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u60 Z2642 60),Z7198,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z192,Z4010,Z192,Z192⟩,⟨Z1151,Z5213,Z1151,Z1151⟩,⟨Z2026,(R (R Z6771 u16 16) u80 80),Z2026,Z2026⟩,⟨Z2846,(R (R (R Z7342 u16 16) u64 64) u80 80),Z2846,Z2846⟩⟩,⟨⟨(R u65 Z446 65),(R Z4396 u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1310 26),Z5381,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u43 Z2218 43),(R (R (R Z6926 u16 16) u70 70) u80 80),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64),(R Z7435 u30 30),(R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u110 110),Z4775,(R (R u78 (R Z722 u70 70) 78) u110 110),(R (R u78 (R Z722 u70 70) 78) u110 110)⟩,⟨(R (R (R Z1567 u90 90) u93 93) u126 126),(R Z5571 u87 87),(R (R (R Z1567 u90 90) u93 93) u126 126),(R (R (R Z1567 u90 90) u93 93) u126 126)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7054 u16 16) u80 80),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3488,(R Z7595 u58 58),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3793,(R Z7758 u64 64),(R u65 Z65 65)⟩,⟨Z1033,Z4965,Z1033,Z1033⟩,⟨Z1849,Z6304,Z1849,Z1849⟩,⟨(R Z2680 u124 124),Z7253,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),Z4096,(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨Z1202,Z5253,Z1202,Z1202⟩,⟨Z2059,(R Z6805 u64 64),Z2059,Z2059⟩,⟨Z2875,(R (R (R Z7361 u16 16) u64 64) u80 80),Z2875,Z2875⟩⟩,⟨⟨Z512,Z4556,Z512,Z512⟩,⟨Z1391,(R Z5430 u87 87),Z1391,Z1391⟩,⟨(R u107 Z2237 107),(R (R Z6950 u30 30) u70 70),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3258,Z7462,Z3258,Z3258⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4803,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1587 29),Z5679,(R u29 Z1587 29),(R u29 Z1587 29)⟩,⟨(R u49 Z2505 49),Z7083,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3540,(R Z7625 u58 58),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3835,(R Z7776 u30 30),(R u65 Z130 65)⟩,⟨(R Z1093 u93 93),Z5012,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1878,(R Z6532 u64 64),Z1878,Z1878⟩,⟨(R u62 Z2736 62),(R (R Z7301 u16 16) u80 80),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z344,Z4236,Z344,Z344⟩,⟨Z1221,Z5294,Z1221,Z1221⟩,⟨Z2085,Z6857,Z2085,Z2085⟩,⟨(R u113 Z2924 113),(R (R Z7383 u16 16) u80 80),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z579,Z4608,Z579,Z579⟩,⟨Z1413,Z5476,Z1413,Z1413⟩,⟨(R u107 Z2269 107),(R Z6975 u70 70),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3321,(R Z7511 u64 64),Z3321,Z3321⟩⟩,⟨⟨Z941,Z4843,Z941,Z941⟩,⟨Z1625,Z5768,Z1625,Z1625⟩,⟨Z2522,(R Z7136 u64 64),Z2522,Z2522⟩,⟨Z3593,(R Z7650 u58 58),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z174,Z3878,(R Z7826 u64 64),Z174⟩,⟨Z1123,Z5046,Z1123,Z1123⟩,⟨(R u102 Z1970 102),(R (R Z6712 u58 58) u64 64),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2809,(R (R (R Z7323 u16 16) u30 30) u80 80),Z2809,Z2809⟩⟩,⟨⟨Z369,(R Z4316 u87 87),Z369,Z369⟩,⟨(R Z1249 u87 87),Z5326,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6898 u70 70),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u43 Z3018 43),Z7411,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z615,Z4735,Z615,Z615⟩,⟨(R u60 Z1433 60),(R Z5527 u87 87),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2323 109),(R (R Z7006 u30 30) u70 70),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3394,(R Z7563 u64 64),Z3394,Z3394⟩⟩,⟨⟨Z991,Z4890,Z991,Z991⟩,⟨Z1666,Z5810,Z1666,Z1666⟩,⟨(R u113 Z2558 113),(R Z7165 u58 58),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3641,(R Z7684 u64 64),Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30443 ok30443)
